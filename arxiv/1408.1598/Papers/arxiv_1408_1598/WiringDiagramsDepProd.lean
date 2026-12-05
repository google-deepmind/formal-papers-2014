module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.DepProd
public import Papers.arxiv_1408_1598.LinEuc
public import Papers.arxiv_1408_1598.WiringDiagramsMonoidal

/-!
# Functoriality and Dependent Products of Wiring Diagrams

This module formalizes the faithful strong symmetric monoidal functor `WiringBox.mapFunctor F`
induced by a functor `F : C ⥤ D` between port-typing categories (specialized to the inclusion
`linToManWiringFunctor : WiringBox LinEuc ⥤ WiringBox SmoothMan`), and the dependent product
presentation `(depProdIso, depProdIn, depProdOut)` of wiring diagrams, their composition,
monoidal products, and braidings in any Cartesian monoidal category.

## Main declarations

* `Papers.arxiv_1408_1598.WiringBox.mapFunctor`,
  `Papers.arxiv_1408_1598.WiringBox.instFaithfulMapFunctor`,
  `Papers.arxiv_1408_1598.WiringBox.mapFunctorCoreMonoidal`,
  `Papers.arxiv_1408_1598.WiringBox.instMonoidalMapFunctor`,
  `Papers.arxiv_1408_1598.WiringBox.instBraidedMapFunctor`,
  `Papers.arxiv_1408_1598.linToManWiringFunctor`: strong symmetric monoidal functoriality in the
  typing category and `W_i : W_L ⥤ W`.
* `Papers.arxiv_1408_1598.WiringDiagram.depProdIso`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIn`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdOut`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIso_hom_fst`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIso_hom_snd`: dependent product isomorphism of a
  wiring diagram and its component projections.
* `Papers.arxiv_1408_1598.WiringDiagram.depProdIn_id`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdOut_id`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIn_ofTypedIso`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdOut_ofTypedIso`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdOut_comp`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIn_comp`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIn_comp_diag`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdOut_tensorHom`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIn_tensorHom`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdOut_braiding_hom`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIn_braiding_hom`: characterization of identities,
  typed isomorphisms, composition, monoidal products, and braidings under dependent products.

## Source correspondence

Corresponds to Remark 3.2, the dependent-product presentation in Section 3, and Remark 5.6 of
`main.tex` (`arXiv:1408.1598`):

* Remark 3.2, Remark 5.6 (Eq. (16)):
  `Papers.arxiv_1408_1598.WiringBox.mapFunctor`,
  `Papers.arxiv_1408_1598.WiringBox.instFaithfulMapFunctor`,
  `Papers.arxiv_1408_1598.WiringBox.instMonoidalMapFunctor`,
  `Papers.arxiv_1408_1598.WiringBox.instBraidedMapFunctor`,
  `Papers.arxiv_1408_1598.linToManWiringFunctor`.
* Eq. (7), Eq. (8):
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIso`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIn`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdOut`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdOut_comp`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIn_comp`,
  `Papers.arxiv_1408_1598.WiringDiagram.depProdIn_comp_diag`.
-/

@[expose] public section

namespace Papers.arxiv_1408_1598

open CategoryTheory MonoidalCategory BraidedCategory Limits Opposite

universe u u₁ u₂ v v₁ v₂

/-! ### Change-of-typing functor `WiringBox.mapFunctor` and `linToManWiringFunctor` -/

namespace WiringBox

section MapFunctor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Typing map of `(TypedFinSet.mapFunctor F).obj A` on a disjoint union `(A.sum B).carrier`. -/
lemma typing_sum_mapFunctor (F : C ⥤ D) (A B : TypedFinSet C)
    (q : (A.sum B).carrier) :
    (((TypedFinSet.mapFunctor F).obj A).sum ((TypedFinSet.mapFunctor F).obj B)).typing q =
      F.obj ((A.sum B).typing q) := by
  rcases q with (a | b) <;> rfl

/-- Underlying morphism action of `WiringBox.mapFunctor F` on a wiring diagram. -/
def mapDiagram (F : C ⥤ D) {X Y : WiringBox C} (Φ : X ⟶ Y) :
    WiringDiagram
      ⟨(TypedFinSet.mapFunctor F).obj X.input, (TypedFinSet.mapFunctor F).obj X.output⟩
      ⟨(TypedFinSet.mapFunctor F).obj Y.input, (TypedFinSet.mapFunctor F).obj Y.output⟩ where
  toIso := TypedFinSet.isoOfEquiv (TypedFinSet.equivOfIso (C := C) Φ.toIso) fun p ↦
    (typing_sum_mapFunctor F X.output Y.input (Φ.toIso.hom.toFun p)).trans
      ((congrArg F.obj (Φ.toIso.hom.typing_comp p)).trans
        (typing_sum_mapFunctor F X.input Y.output p).symm)
  noPassingWires := Φ.noPassingWires

private lemma mapDiagram_outMap (F : C ⥤ D) {X Y : WiringBox C} (Φ : X ⟶ Y) :
    (mapDiagram F Φ).outMap = (TypedFinSet.mapFunctor F).map Φ.outMap := by
  ext y
  exact WiringDiagram.outMap_toFun_eq_of_eq_inl (mapDiagram F Φ)
    (x := Φ.outMap.toFun y) (Φ.inl_outMapFun y).symm

private lemma mapDiagram_inMap (F : C ⥤ D) {X Y : WiringBox C} (Φ : X ⟶ Y) :
    (mapDiagram F Φ).inMap = (TypedFinSet.mapFunctor F).map Φ.inMap ≫
      Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor F) X.output Y.input := by
  ext a; rfl

/-- A functor `F : C ⥤ D` induces a functor `WiringBox C ⥤ WiringBox D` by postcomposing the
port typings with `F.obj`. -/
def mapFunctor (F : C ⥤ D) : WiringBox C ⥤ WiringBox D where
  obj X := ⟨(TypedFinSet.mapFunctor F).obj X.input, (TypedFinSet.mapFunctor F).obj X.output⟩
  map Φ := mapDiagram F Φ
  map_id X := by
    apply WiringDiagram.ext_components
    · ext a; rfl
    · rw [mapDiagram_outMap, WiringDiagram.id_outMap, WiringDiagram.id_outMap,
        CategoryTheory.Functor.map_id]
  map_comp {X Y Z} Φ Ψ := by
    apply WiringDiagram.ext_components
    · ext a
      let a₀ : X.input.carrier := a
      have hcomp : (Φ ≫ Ψ).inMap.toFun a₀ = (WiringDiagram.compInMap Φ Ψ).toFun a₀ := by
        rw [WiringDiagram.comp_inMap]
      rw [WiringDiagram.compInMap_toFun] at hcomp
      rw [WiringDiagram.comp_inMap, WiringDiagram.compInMap_toFun]
      have h1 : (mapDiagram F (Φ ≫ Ψ)).inMap.toFun a = (Φ ≫ Ψ).inMap.toFun a₀ := rfl
      cases hφ : Φ.inMap.toFun a₀ with
      | inl x =>
        have hφ' : (mapDiagram F Φ).inMap.toFun a = Sum.inl x := hφ
        rw [hφ']
        have h2 : (Φ ≫ Ψ).inMap.toFun a₀ = Sum.inl x := by rw [hcomp, hφ]
        exact h1.trans h2
      | inr y' =>
        have hφ' : (mapDiagram F Φ).inMap.toFun a = Sum.inr y' := hφ
        rw [hφ']; dsimp only
        cases hψ : Ψ.inMap.toFun y' with
        | inl y =>
          have hψ' : (mapDiagram F Ψ).inMap.toFun y' = Sum.inl y := hψ
          rw [hψ']; dsimp only
          have hout : ((mapDiagram F Φ).outMap.toFun y : X.output.carrier) = Φ.outMap.toFun y := by
            rw [mapDiagram_outMap]; rfl
          have h2 : (Φ ≫ Ψ).inMap.toFun a₀ = Sum.inl (Φ.outMap.toFun y) := by
            rw [hcomp, hφ]; dsimp only; rw [hψ]
          exact h1.trans (h2.trans (congrArg Sum.inl hout.symm))
        | inr z =>
          have hψ' : (mapDiagram F Ψ).inMap.toFun y' = Sum.inr z := hψ
          rw [hψ']
          have h2 : (Φ ≫ Ψ).inMap.toFun a₀ = Sum.inr z := by
            rw [hcomp, hφ]; dsimp only; rw [hψ]
          exact h1.trans h2
    · rw [WiringDiagram.comp_outMap, mapDiagram_outMap, WiringDiagram.comp_outMap,
        mapDiagram_outMap, mapDiagram_outMap, Functor.map_comp]

@[simp] lemma mapFunctor_obj_input (F : C ⥤ D) (X : WiringBox C) :
    ((mapFunctor F).obj X).input = (TypedFinSet.mapFunctor F).obj X.input := rfl

@[simp] lemma mapFunctor_obj_output (F : C ⥤ D) (X : WiringBox C) :
    ((mapFunctor F).obj X).output = (TypedFinSet.mapFunctor F).obj X.output := rfl

@[simp] lemma mapFunctor_map_inMap (F : C ⥤ D) {X Y : WiringBox C} (Φ : X ⟶ Y) :
    ((mapFunctor F).map Φ).inMap = (TypedFinSet.mapFunctor F).map Φ.inMap ≫
      Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor F) X.output Y.input :=
  mapDiagram_inMap F Φ

@[simp] lemma mapFunctor_map_outMap (F : C ⥤ D) {X Y : WiringBox C} (Φ : X ⟶ Y) :
    ((mapFunctor F).map Φ).outMap = (TypedFinSet.mapFunctor F).map Φ.outMap :=
  mapDiagram_outMap F Φ

/-- `WiringBox.mapFunctor F` is faithful for any functor `F : C ⥤ D`. -/
instance instFaithfulMapFunctor (F : C ⥤ D) : (mapFunctor F).Faithful where
  map_injective {X Y} Φ Ψ h := by
    apply WiringDiagram.ext; apply Iso.ext; apply TypedFinSet.hom_ext; intro p
    exact congrFun
      (congrArg (fun Γ : (mapFunctor F).obj X ⟶ (mapFunctor F).obj Y ↦ Γ.toIso.hom.toFun) h) p

/-- Unit morphism `𝟙_ (WiringBox D) ⟶ (mapFunctor F).obj (𝟙_ (WiringBox C))`. -/
def mapFunctorεHom (F : C ⥤ D) :
    𝟙_ (WiringBox D) ⟶ (mapFunctor F).obj (𝟙_ (WiringBox C)) where
  toIso := TypedFinSet.isoOfEquiv
    (Equiv.sumComm PEmpty PEmpty) fun p ↦ by rcases p with (e | e) <;> exact e.elim
  noPassingWires e := e.elim

/-- Inverse unit morphism `(mapFunctor F).obj (𝟙_ (WiringBox C)) ⟶ 𝟙_ (WiringBox D)`. -/
def mapFunctorεInv (F : C ⥤ D) :
    (mapFunctor F).obj (𝟙_ (WiringBox C)) ⟶ 𝟙_ (WiringBox D) where
  toIso := TypedFinSet.isoOfEquiv
    (Equiv.sumComm PEmpty PEmpty) fun p ↦ by rcases p with (e | e) <;> exact e.elim
  noPassingWires e := e.elim

/-- Coherence morphism
`(mapFunctor F).obj X ⊗ (mapFunctor F).obj Y ⟶ (mapFunctor F).obj (X ⊗ Y)`. -/
def mapFunctorμHom (F : C ⥤ D) (X Y : WiringBox C) :
    (mapFunctor F).obj X ⊗ (mapFunctor F).obj Y ⟶ (mapFunctor F).obj (X ⊗ Y) where
  toIso := TypedFinSet.isoOfEquiv
    (Equiv.sumComm (X.input.carrier ⊕ Y.input.carrier) (X.output.carrier ⊕ Y.output.carrier))
    fun p ↦ by rcases p with ((a | b) | (x | y)) <;> rfl
  noPassingWires | .inl x => ⟨Sum.inl x, rfl⟩ | .inr y => ⟨Sum.inr y, rfl⟩

/-- Inverse coherence morphism
`(mapFunctor F).obj (X ⊗ Y) ⟶ (mapFunctor F).obj X ⊗ (mapFunctor F).obj Y`. -/
def mapFunctorμInv (F : C ⥤ D) (X Y : WiringBox C) :
    (mapFunctor F).obj (X ⊗ Y) ⟶ (mapFunctor F).obj X ⊗ (mapFunctor F).obj Y where
  toIso := TypedFinSet.isoOfEquiv
    (Equiv.sumComm (X.input.carrier ⊕ Y.input.carrier) (X.output.carrier ⊕ Y.output.carrier))
    fun p ↦ by rcases p with ((a | b) | (x | y)) <;> rfl
  noPassingWires | .inl x => ⟨Sum.inl x, rfl⟩ | .inr y => ⟨Sum.inr y, rfl⟩

private lemma mapFunctorμHom_outMap (F : C ⥤ D) (X Y : WiringBox C) :
    (mapFunctorμHom F X Y).outMap =
      Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor F) X.output Y.output := by
  ext (x | y)
  · exact WiringDiagram.outMap_toFun_eq_of_eq_inl (mapFunctorμHom F X Y) (x := Sum.inl x) rfl
  · exact WiringDiagram.outMap_toFun_eq_of_eq_inl (mapFunctorμHom F X Y) (x := Sum.inr y) rfl

private lemma mapFunctorμInv_outMap (F : C ⥤ D) (X Y : WiringBox C) :
    (mapFunctorμInv F X Y).outMap =
      Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor F) X.output Y.output := by
  ext (x | y)
  · exact WiringDiagram.outMap_toFun_eq_of_eq_inl (mapFunctorμInv F X Y) (x := Sum.inl x) rfl
  · exact WiringDiagram.outMap_toFun_eq_of_eq_inl (mapFunctorμInv F X Y) (x := Sum.inr y) rfl

/-- Explicit `CoreMonoidal` witness exhibiting `WiringBox.mapFunctor F` as strong monoidal. -/
def mapFunctorCoreMonoidal (F : C ⥤ D) : (mapFunctor F).CoreMonoidal where
  εIso :=
    { hom := mapFunctorεHom F, inv := mapFunctorεInv F
      hom_inv_id := by apply WiringDiagram.ext_components <;> [ext e; ext e] <;> exact e.elim
      inv_hom_id := by apply WiringDiagram.ext_components <;> [ext e; ext e] <;> exact e.elim }
  μIso X Y :=
    { hom := mapFunctorμHom F X Y, inv := mapFunctorμInv F X Y
      hom_inv_id := by
        apply WiringDiagram.ext_components
        · rw [WiringDiagram.comp_inMap]; ext (a | b) <;> rfl
        · rw [WiringDiagram.comp_outMap, mapFunctorμHom_outMap, mapFunctorμInv_outMap]
          ext (x | y) <;> rfl
      inv_hom_id := by
        apply WiringDiagram.ext_components
        · rw [WiringDiagram.comp_inMap]; ext (a | b) <;> rfl
        · rw [WiringDiagram.comp_outMap, mapFunctorμHom_outMap, mapFunctorμInv_outMap]
          ext (x | y) <;> rfl }
  μIso_hom_natural_left {X Y} Φ Z := by
    apply WiringDiagram.ext_components
    · rw [WiringDiagram.comp_inMap, WiringDiagram.comp_inMap]; ext (a | c)
      · let a₀ : X.input.carrier := a
        let ab : ((mapFunctor F).obj (X ⊗ Z)).input.carrier := Sum.inl a₀
        have hlhs : (Φ ▷ Z).inMap.toFun (Sum.inl a₀) =
            Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (Φ.inMap.toFun a₀) := by
          change (WiringDiagram.sumMap Φ (𝟙 Z)).inMap.toFun (Sum.inl a₀) = _
          rw [WiringDiagram.sumMap_inMap_inl]
        have hμ : (mapFunctorμHom F X Z).inMap.toFun (Sum.inl a) = Sum.inr ab := rfl
        rw [WiringDiagram.compInMap_toFun, WiringDiagram.compInMap_toFun, whiskerRight_inMap, hμ]
        simp only [TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun,
          Sum.map_inl, WiringDiagram.sumFourIso_hom_toFun]
        cases hφ : Φ.inMap.toFun a₀ with
        | inl x =>
          have h1 : ((mapFunctor F).map Φ).inMap.toFun a = Sum.inl x := hφ
          have h2 : ((mapFunctor F).map (Φ ▷ Z)).inMap.toFun ab = Sum.inl (Sum.inl x) :=
            hlhs.trans (by rw [hφ]; rfl)
          rw [h1, h2]; rfl
        | inr y' =>
          have h1 : ((mapFunctor F).map Φ).inMap.toFun a = Sum.inr y' := hφ
          have h2 : ((mapFunctor F).map (Φ ▷ Z)).inMap.toFun ab = Sum.inr (Sum.inl y') :=
            hlhs.trans (by rw [hφ]; rfl)
          rw [h1, h2]; rfl
      · rfl
    · rw [WiringDiagram.comp_outMap, WiringDiagram.comp_outMap, mapFunctorμHom_outMap,
        mapFunctorμHom_outMap, whiskerRight_outMap, mapFunctor_map_outMap,
        mapFunctor_map_outMap, whiskerRight_outMap]; ext (y | z) <;> rfl
  μIso_hom_natural_right {Y Z} X Ψ := by
    apply WiringDiagram.ext_components
    · rw [WiringDiagram.comp_inMap, WiringDiagram.comp_inMap]; ext (a | b)
      · rfl
      · let b₀ : Y.input.carrier := b
        let ab : ((mapFunctor F).obj (X ⊗ Y)).input.carrier := Sum.inr b₀
        have hrhs : (X ◁ Ψ).inMap.toFun (Sum.inr b₀) =
            Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr) (Ψ.inMap.toFun b₀) := by
          change (WiringDiagram.sumMap (𝟙 X) Ψ).inMap.toFun (Sum.inr b₀) = _
          rw [WiringDiagram.sumMap_inMap_inr]
        have hμ : (mapFunctorμHom F X Y).inMap.toFun (Sum.inr b) = Sum.inr ab := rfl
        rw [WiringDiagram.compInMap_toFun, WiringDiagram.compInMap_toFun, whiskerLeft_inMap, hμ]
        simp only [TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun,
          Sum.map_inr, WiringDiagram.sumFourIso_hom_toFun]
        cases hψ : Ψ.inMap.toFun b₀ with
        | inl y =>
          have h1 : ((mapFunctor F).map Ψ).inMap.toFun b = Sum.inl y := hψ
          have h2 : ((mapFunctor F).map (X ◁ Ψ)).inMap.toFun ab = Sum.inl (Sum.inr y) :=
            hrhs.trans (by rw [hψ]; rfl)
          rw [h1, h2]; rfl
        | inr z' =>
          have h1 : ((mapFunctor F).map Ψ).inMap.toFun b = Sum.inr z' := hψ
          have h2 : ((mapFunctor F).map (X ◁ Ψ)).inMap.toFun ab = Sum.inr (Sum.inr z') :=
            hrhs.trans (by rw [hψ]; rfl)
          rw [h1, h2]; rfl
    · rw [WiringDiagram.comp_outMap, WiringDiagram.comp_outMap, mapFunctorμHom_outMap,
        mapFunctorμHom_outMap, whiskerLeft_outMap, mapFunctor_map_outMap,
        mapFunctor_map_outMap, whiskerLeft_outMap]; ext (x | y) <;> rfl
  associativity X Y Z := by
    apply WiringDiagram.ext_components
    · ext ((x | y) | z) <;> rfl
    · rw [WiringDiagram.comp_outMap, WiringDiagram.comp_outMap]
      ext (x | (y | z)) <;> rfl
  left_unitality X := by
    apply WiringDiagram.ext_components
    · ext (e | a) <;> [exact e.elim; rfl]
    · rw [WiringDiagram.comp_outMap]; ext x; rfl
  right_unitality X := by
    apply WiringDiagram.ext_components
    · ext (a | e) <;> [rfl; exact e.elim]
    · rw [WiringDiagram.comp_outMap]; ext x; rfl

/-- Strong monoidal structure on `WiringBox.mapFunctor F`. -/
instance instMonoidalMapFunctor (F : C ⥤ D) : (mapFunctor F).Monoidal :=
  (mapFunctorCoreMonoidal F).toMonoidal

/-- Braided monoidal structure on `WiringBox.mapFunctor F`. -/
instance instBraidedMapFunctor (F : C ⥤ D) : (mapFunctor F).Braided where
  braided X Y := by
    apply WiringDiagram.ext_components
    · ext (a | b) <;> rfl
    · ext (y | x) <;> rfl

end MapFunctor

end WiringBox

/-- The faithful strong symmetric monoidal inclusion `WiringBox LinEuc ⥤ WiringBox SmoothMan`
induced by `linToMan : LinEuc ⥤ SmoothMan`. -/
noncomputable abbrev linToManWiringFunctor : WiringBox LinEuc ⥤ WiringBox SmoothMan :=
  WiringBox.mapFunctor linToMan

/-! ### Section 3: Dependent product of wiring diagrams -/

namespace WiringDiagram

section DepProd

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The dependent product isomorphism
`depProdObj X.output ⊗ depProdObj Y.input ≅ depProdObj X.input ⊗ depProdObj Y.output`
associated to a wiring diagram `Φ : X ⟶ Y`. -/
noncomputable def depProdIso {X Y : WiringBox C} (Φ : X ⟶ Y) :
    TypedFinSet.depProdObj X.output ⊗ TypedFinSet.depProdObj Y.input ≅
      TypedFinSet.depProdObj X.input ⊗ TypedFinSet.depProdObj Y.output :=
  TypedFinSet.depProdSumIso X.output Y.input ≪≫
    { hom := TypedFinSet.depProdMap Φ.toIso.hom
      inv := TypedFinSet.depProdMap Φ.toIso.inv
      hom_inv_id := by
        rw [← TypedFinSet.depProdMap_comp, Φ.toIso.inv_hom_id, TypedFinSet.depProdMap_id]
      inv_hom_id := by
        rw [← TypedFinSet.depProdMap_comp, Φ.toIso.hom_inv_id, TypedFinSet.depProdMap_id] } ≪≫
    (TypedFinSet.depProdSumIso X.input Y.output).symm

/-- The dependent product of the input component of `Φ : X ⟶ Y`,
`depProdObj X.output ⊗ depProdObj Y.input ⟶ depProdObj X.input`. -/
noncomputable def depProdIn {X Y : WiringBox C} (Φ : X ⟶ Y) :
    TypedFinSet.depProdObj X.output ⊗ TypedFinSet.depProdObj Y.input ⟶
      TypedFinSet.depProdObj X.input :=
  (TypedFinSet.depProdSumIso X.output Y.input).hom ≫ TypedFinSet.depProdMap Φ.inMap

/-- The dependent product of the output component of `Φ : X ⟶ Y`,
`depProdObj X.output ⟶ depProdObj Y.output`. -/
noncomputable def depProdOut {X Y : WiringBox C} (Φ : X ⟶ Y) :
    TypedFinSet.depProdObj X.output ⟶ TypedFinSet.depProdObj Y.output :=
  TypedFinSet.depProdMap Φ.outMap

/-- First projection of `Φ.depProdIso.hom` recovers `Φ.depProdIn`. -/
@[reassoc (attr := simp)]
theorem depProdIso_hom_fst {X Y : WiringBox C} (Φ : X ⟶ Y) :
    Φ.depProdIso.hom ≫ CartesianMonoidalCategory.fst _ _ = Φ.depProdIn := by
  dsimp only [depProdIso, depProdIn, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, TypedFinSet.depProdSumIso_inv_fst,
    ← TypedFinSet.depProdMap_comp]
  rfl

/-- Second projection of `Φ.depProdIso.hom` factors through `fst` and `Φ.depProdOut`
(dependent-product form of the no-passing-wires condition). -/
@[reassoc (attr := simp)]
theorem depProdIso_hom_snd {X Y : WiringBox C} (Φ : X ⟶ Y) :
    Φ.depProdIso.hom ≫ CartesianMonoidalCategory.snd _ _ =
      CartesianMonoidalCategory.fst _ _ ≫ Φ.depProdOut := by
  dsimp only [depProdIso, depProdOut, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, TypedFinSet.depProdSumIso_inv_snd,
    ← TypedFinSet.depProdMap_comp, ← Φ.outMap_comp_inl, TypedFinSet.depProdMap_comp,
    ← Category.assoc, ← TypedFinSet.depProdSumIso_inv_fst, Iso.hom_inv_id_assoc]

/-- Dependent product of the input component on an identity wiring diagram is `snd`. -/
@[simp]
theorem depProdIn_id (X : WiringBox C) :
    (𝟙 X : X ⟶ X).depProdIn =
      CartesianMonoidalCategory.snd (TypedFinSet.depProdObj X.output)
        (TypedFinSet.depProdObj X.input) := by
  dsimp only [depProdIn]
  rw [id_inMap, ← TypedFinSet.depProdSumIso_inv_snd, Iso.hom_inv_id_assoc]

/-- Dependent product of the output component on an identity wiring diagram is `𝟙`. -/
@[simp]
theorem depProdOut_id (X : WiringBox C) :
    (𝟙 X : X ⟶ X).depProdOut = 𝟙 (TypedFinSet.depProdObj X.output) := by
  dsimp only [depProdOut]
  rw [id_outMap, TypedFinSet.depProdMap_id]

/-- Dependent product of the input component on `ofTypedIso eIn eOut`. -/
@[simp]
theorem depProdIn_ofTypedIso {X Y : WiringBox C}
    (eIn : X.input ≅ Y.input) (eOut : Y.output ≅ X.output) :
    (ofTypedIso eIn eOut).depProdIn =
      CartesianMonoidalCategory.snd (TypedFinSet.depProdObj X.output)
        (TypedFinSet.depProdObj Y.input) ≫ TypedFinSet.depProdMap eIn.hom := by
  dsimp only [depProdIn]
  rw [ofTypedIso_inMap, TypedFinSet.depProdMap_comp, ← Category.assoc,
    ← TypedFinSet.depProdSumIso_inv_snd, Iso.hom_inv_id_assoc]

/-- Dependent product of the output component on `ofTypedIso eIn eOut`. -/
@[simp]
theorem depProdOut_ofTypedIso {X Y : WiringBox C}
    (eIn : X.input ≅ Y.input) (eOut : Y.output ≅ X.output) :
    (ofTypedIso eIn eOut).depProdOut = TypedFinSet.depProdMap eOut.hom := by
  dsimp only [depProdOut]; rw [ofTypedIso_outMap]

/-- Functoriality of `depProdOut` with respect to wiring diagram composition. -/
@[simp]
theorem depProdOut_comp {X Y Z : WiringBox C} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    (Φ ≫ Ψ).depProdOut = Φ.depProdOut ≫ Ψ.depProdOut := by
  dsimp only [depProdOut]; rw [comp_outMap, TypedFinSet.depProdMap_comp]

@[reassoc]
private lemma depProdSumIso_hom_comp_depProdMap_sumMap {A₁ A₂ B₁ B₂ : TypedFinSet C}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (TypedFinSet.depProdSumIso B₁ B₂).hom ≫
        TypedFinSet.depProdMap (TypedFinSet.sumMap f g) =
      (TypedFinSet.depProdMap f ⊗ₘ TypedFinSet.depProdMap g) ≫
        (TypedFinSet.depProdSumIso A₁ A₂).hom := by
  have h := (Functor.LaxMonoidal.μ_natural (TypedFinSet.depProdFunctor (C := C)) f.op g.op).symm
  simpa only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, TypedFinSet.tensorObj_eq,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, Quiver.Hom.unop_op,
    unop_op, unop_tensorHom, TypedFinSet.tensorHom_eq_sumMap] using h

/-- Commutative composition diagram for `depProdIn`. -/
theorem depProdIn_comp {X Y Z : WiringBox C} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    (Φ ≫ Ψ).depProdIn =
      (CartesianMonoidalCategory.lift (𝟙 (TypedFinSet.depProdObj X.output)) Φ.depProdOut ⊗ₘ
          𝟙 (TypedFinSet.depProdObj Z.input)) ≫
        (α_ (TypedFinSet.depProdObj X.output) (TypedFinSet.depProdObj Y.output)
          (TypedFinSet.depProdObj Z.input)).hom ≫
        (TypedFinSet.depProdObj X.output ◁ Ψ.depProdIn) ≫ Φ.depProdIn := by
  have hcomp : (Φ ≫ Ψ).depProdIn =
      (TypedFinSet.depProdSumIso X.output Z.input).hom ≫
        TypedFinSet.depProdMap (TypedFinSet.sumMap (TypedFinSet.codiag X.output) (𝟙 Z.input)) ≫
        TypedFinSet.depProdMap
          (TypedFinSet.sumMap (TypedFinSet.sumMap (𝟙 X.output) Φ.outMap) (𝟙 Z.input)) ≫
        TypedFinSet.depProdMap (α_ X.output Y.output Z.input).inv ≫
        TypedFinSet.depProdMap (TypedFinSet.sumMap (𝟙 X.output) Ψ.inMap) ≫
        TypedFinSet.depProdMap Φ.inMap := by
    dsimp only [depProdIn]; rw [comp_inMap, compInMap_def]
    simp only [TypedFinSet.depProdMap_comp, Category.assoc]
  rw [hcomp, ← Category.assoc, depProdSumIso_hom_comp_depProdMap_sumMap, Category.assoc,
    depProdSumIso_hom_comp_depProdMap_sumMap_assoc, TypedFinSet.depProdMap_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have hcod : TypedFinSet.depProdMap (TypedFinSet.codiag X.output) ≫
        TypedFinSet.depProdMap (TypedFinSet.sumMap (𝟙 X.output) Φ.outMap) =
      CartesianMonoidalCategory.lift (𝟙 (TypedFinSet.depProdObj X.output)) Φ.depProdOut ≫
        (TypedFinSet.depProdSumIso X.output Y.output).hom := by
    calc
      TypedFinSet.depProdMap (TypedFinSet.codiag X.output) ≫
          TypedFinSet.depProdMap (TypedFinSet.sumMap (𝟙 X.output) Φ.outMap)
        = (TypedFinSet.depProdMap (TypedFinSet.codiag X.output) ≫
            (TypedFinSet.depProdSumIso X.output X.output).inv) ≫
            ((TypedFinSet.depProdSumIso X.output X.output).hom ≫
              TypedFinSet.depProdMap (TypedFinSet.sumMap (𝟙 X.output) Φ.outMap)) := by
            simp [Category.assoc]
      _ = CartesianMonoidalCategory.lift (𝟙 (TypedFinSet.depProdObj X.output))
            (𝟙 (TypedFinSet.depProdObj X.output)) ≫
            ((𝟙 (TypedFinSet.depProdObj X.output) ⊗ₘ Φ.depProdOut) ≫
              (TypedFinSet.depProdSumIso X.output Y.output).hom) := by
            rw [TypedFinSet.depProdMap_codiag_comp_inv,
              depProdSumIso_hom_comp_depProdMap_sumMap, TypedFinSet.depProdMap_id]; rfl
      _ = CartesianMonoidalCategory.lift (𝟙 (TypedFinSet.depProdObj X.output)) Φ.depProdOut ≫
            (TypedFinSet.depProdSumIso X.output Y.output).hom := by
            rw [← Category.assoc]; congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hcod, MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.tensorHom_id (CartesianMonoidalCategory.lift _ _)]
  congr 1
  have hassoc :
      ((TypedFinSet.depProdSumIso X.output Y.output).hom ▷ TypedFinSet.depProdObj Z.input) ≫
        (TypedFinSet.depProdSumIso (X.output.sum Y.output) Z.input).hom ≫
        TypedFinSet.depProdMap (α_ X.output Y.output Z.input).inv =
      (α_ (TypedFinSet.depProdObj X.output) (TypedFinSet.depProdObj Y.output)
          (TypedFinSet.depProdObj Z.input)).hom ≫
        (TypedFinSet.depProdObj X.output ◁ (TypedFinSet.depProdSumIso Y.output Z.input).hom) ≫
        (TypedFinSet.depProdSumIso X.output (Y.output.sum Z.input)).hom := by
    have ha := Functor.LaxMonoidal.associativity (TypedFinSet.depProdFunctor (C := C))
      (op X.output) (op Y.output) (op Z.input)
    simpa only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, TypedFinSet.tensorObj_eq,
      TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, unop_op,
      unop_hom_associator] using ha
  slice_lhs 1 3 => rw [hassoc]
  simp only [Category.assoc]; congr 1
  calc
    TypedFinSet.depProdObj X.output ◁ (TypedFinSet.depProdSumIso Y.output Z.input).hom ≫
        (TypedFinSet.depProdSumIso X.output (Y.output.sum Z.input)).hom ≫
        TypedFinSet.depProdMap (TypedFinSet.sumMap (𝟙 X.output) Ψ.inMap) ≫
        TypedFinSet.depProdMap Φ.inMap
      = TypedFinSet.depProdObj X.output ◁ (TypedFinSet.depProdSumIso Y.output Z.input).hom ≫
          (TypedFinSet.depProdMap (𝟙 X.output) ⊗ₘ TypedFinSet.depProdMap Ψ.inMap) ≫
          (TypedFinSet.depProdSumIso X.output Y.input).hom ≫ TypedFinSet.depProdMap Φ.inMap := by
          rw [depProdSumIso_hom_comp_depProdMap_sumMap_assoc]
    _ = TypedFinSet.depProdObj X.output ◁ (TypedFinSet.depProdSumIso Y.output Z.input).hom ≫
          (TypedFinSet.depProdObj X.output ◁ TypedFinSet.depProdMap Ψ.inMap) ≫
          (TypedFinSet.depProdSumIso X.output Y.input).hom ≫ TypedFinSet.depProdMap Φ.inMap := by
          rw [TypedFinSet.depProdMap_id, MonoidalCategory.id_tensorHom]
    _ = TypedFinSet.depProdObj X.output ◁ Ψ.depProdIn ≫ Φ.depProdIn := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]; rfl

/-- Explicit diagonal decomposition of `depProdIn_comp`. -/
theorem depProdIn_comp_diag {X Y Z : WiringBox C} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    (Φ ≫ Ψ).depProdIn =
      (CartesianMonoidalCategory.lift (𝟙 (TypedFinSet.depProdObj X.output))
          (𝟙 (TypedFinSet.depProdObj X.output)) ⊗ₘ 𝟙 (TypedFinSet.depProdObj Z.input)) ≫
        ((TypedFinSet.depProdObj X.output ◁ Φ.depProdOut) ⊗ₘ 𝟙 (TypedFinSet.depProdObj Z.input)) ≫
        (α_ (TypedFinSet.depProdObj X.output) (TypedFinSet.depProdObj Y.output)
          (TypedFinSet.depProdObj Z.input)).hom ≫
        (TypedFinSet.depProdObj X.output ◁ Ψ.depProdIn) ≫ Φ.depProdIn := by
  rw [depProdIn_comp,
    ← MonoidalCategory.id_tensorHom (TypedFinSet.depProdObj X.output) Φ.depProdOut,
    ← Category.assoc ((CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) ⊗ₘ 𝟙 _) : _),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  congr 2
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Dependent product of the output component on a monoidal product of wiring diagrams. -/
theorem depProdOut_tensorHom {X₁ X₂ Y₁ Y₂ : WiringBox C} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) :
    (Φ₁ ⊗ₘ Φ₂).depProdOut =
      (TypedFinSet.depProdSumIso X₁.output X₂.output).inv ≫
        (Φ₁.depProdOut ⊗ₘ Φ₂.depProdOut) ≫
        (TypedFinSet.depProdSumIso Y₁.output Y₂.output).hom := by
  dsimp only [depProdOut]
  rw [WiringBox.tensorHom_outMap, Iso.eq_inv_comp, depProdSumIso_hom_comp_depProdMap_sumMap]

private lemma depProdMap_sumFourIso_hom {A B C' D : TypedFinSet C} :
    (TypedFinSet.depProdSumIso (A.sum C') (B.sum D)).hom ≫
        TypedFinSet.depProdMap (sumFourIso A B C' D).hom =
      ((TypedFinSet.depProdSumIso A C').inv ⊗ₘ (TypedFinSet.depProdSumIso B D).inv) ≫
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _))
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _)) ≫
        ((TypedFinSet.depProdSumIso A B).hom ⊗ₘ (TypedFinSet.depProdSumIso C' D).hom) ≫
        (TypedFinSet.depProdSumIso (A.sum B) (C'.sum D)).hom := by
  rw [← Category.assoc, ← Category.assoc, ← Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · have hinl : TypedFinSet.inl (A.sum B) (C'.sum D) ≫ (sumFourIso A B C' D).hom =
        TypedFinSet.sumMap (TypedFinSet.inl A C') (TypedFinSet.inl B D) := by ext (a | b) <;> rfl
    have hfst :
        CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst A.depProdObj
              C'.depProdObj)
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst B.depProdObj
              D.depProdObj) =
          CartesianMonoidalCategory.fst A.depProdObj C'.depProdObj ⊗ₘ
            CartesianMonoidalCategory.fst B.depProdObj D.depProdObj := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      TypedFinSet.depProdSumIso_inv_fst, ← TypedFinSet.depProdMap_comp, hinl,
      ← Category.assoc, depProdSumIso_hom_comp_depProdMap_sumMap,
      CartesianMonoidalCategory.tensorHom_fst,
      Category.assoc ((TypedFinSet.depProdSumIso A C').inv ⊗ₘ _),
      CartesianMonoidalCategory.lift_fst_assoc, hfst,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, TypedFinSet.depProdSumIso_inv_fst,
      TypedFinSet.depProdSumIso_inv_fst]
  · have hinr : TypedFinSet.inr (A.sum B) (C'.sum D) ≫ (sumFourIso A B C' D).hom =
        TypedFinSet.sumMap (TypedFinSet.inr A C') (TypedFinSet.inr B D) := by ext (c | d) <;> rfl
    have hsnd :
        CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd A.depProdObj
              C'.depProdObj)
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd B.depProdObj
              D.depProdObj) =
          CartesianMonoidalCategory.snd A.depProdObj C'.depProdObj ⊗ₘ
            CartesianMonoidalCategory.snd B.depProdObj D.depProdObj := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      TypedFinSet.depProdSumIso_inv_snd, ← TypedFinSet.depProdMap_comp, hinr,
      ← Category.assoc, depProdSumIso_hom_comp_depProdMap_sumMap,
      CartesianMonoidalCategory.tensorHom_snd,
      Category.assoc ((TypedFinSet.depProdSumIso A C').inv ⊗ₘ _),
      CartesianMonoidalCategory.lift_snd_assoc, hsnd,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, TypedFinSet.depProdSumIso_inv_snd,
      TypedFinSet.depProdSumIso_inv_snd]

/-- Dependent product of the input component on a monoidal product of wiring diagrams. -/
theorem depProdIn_tensorHom {X₁ X₂ Y₁ Y₂ : WiringBox C} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) :
    (Φ₁ ⊗ₘ Φ₂).depProdIn =
      ((TypedFinSet.depProdSumIso X₁.output X₂.output).inv ⊗ₘ
          (TypedFinSet.depProdSumIso Y₁.input Y₂.input).inv) ≫
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _))
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _)) ≫
        (Φ₁.depProdIn ⊗ₘ Φ₂.depProdIn) ≫
        (TypedFinSet.depProdSumIso X₁.input X₂.input).hom := by
  have h : ((X₁ ⊗ X₂).output.depProdSumIso (Y₁ ⊗ Y₂).input).hom ≫
        TypedFinSet.depProdMap (Φ₁ ⊗ₘ Φ₂).inMap =
      ((X₁.output.sum X₂.output).depProdSumIso (Y₁.input.sum Y₂.input)).hom ≫
        TypedFinSet.depProdMap (TypedFinSet.sumMap Φ₁.inMap Φ₂.inMap ≫
          (sumFourIso X₁.output Y₁.input X₂.output Y₂.input).hom) := by
    rw [WiringBox.tensorHom_inMap]; rfl
  dsimp only [depProdIn]
  rw [h, TypedFinSet.depProdMap_comp, ← Category.assoc, depProdMap_sumFourIso_hom, Category.assoc,
    Category.assoc, Category.assoc, depProdSumIso_hom_comp_depProdMap_sumMap,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]

private lemma depProdMap_braiding_hom [BraidedCategory C] (A B : TypedFinSet C) :
    TypedFinSet.depProdMap (β_ A B).hom =
      (TypedFinSet.depProdSumIso B A).inv ≫
        (β_ (TypedFinSet.depProdObj B) (TypedFinSet.depProdObj A)).hom ≫
        (TypedFinSet.depProdSumIso A B).hom := by
  ext (a | b)
  · have hrhs : TypedFinSet.depProdMap (β_ A B).hom ≫ Pi.π (A ⊗ B).typing (Sum.inl a) =
        Pi.π (B ⊗ A).typing ((β_ A B).hom.toFun (Sum.inl a)) ≫
          eqToHom ((β_ A B).hom.typing_comp (Sum.inl a)) := TypedFinSet.depProdMap_comp_π _ _
    have hL : TypedFinSet.depProdMap (β_ A B).hom ≫ Pi.π (A ⊗ B).typing (Sum.inl a) =
        Pi.π (B.sum A).typing (Sum.inr a) := by
      rw [hrhs]
      have hsub : (B.sum A).typing (Sum.inr a) = A.typing a := rfl
      have hπ : Pi.π (B ⊗ A).typing ((β_ A B).hom.toFun (Sum.inl a)) ≫
          eqToHom ((β_ A B).hom.typing_comp (Sum.inl a)) =
          Pi.π (B.sum A).typing (Sum.inr a) ≫ eqToHom hsub := rfl
      rw [hπ, eqToHom_refl, Category.comp_id]
    rw [hL, show Pi.π (A ⊗ B).typing (Sum.inl a) = Pi.π (A.sum B).typing (Sum.inl a) from rfl,
      Category.assoc, Category.assoc, TypedFinSet.depProdSumIso_hom_π_inl,
      CartesianMonoidalCategory.braiding_hom_fst_assoc, TypedFinSet.depProdSumIso_inv_snd_assoc,
      TypedFinSet.depProdMap_inr_comp_π]
  · have hrhs : TypedFinSet.depProdMap (β_ A B).hom ≫ Pi.π (A ⊗ B).typing (Sum.inr b) =
        Pi.π (B ⊗ A).typing ((β_ A B).hom.toFun (Sum.inr b)) ≫
          eqToHom ((β_ A B).hom.typing_comp (Sum.inr b)) := TypedFinSet.depProdMap_comp_π _ _
    have hL : TypedFinSet.depProdMap (β_ A B).hom ≫ Pi.π (A ⊗ B).typing (Sum.inr b) =
        Pi.π (B.sum A).typing (Sum.inl b) := by
      rw [hrhs]
      have hsub : (B.sum A).typing (Sum.inl b) = B.typing b := rfl
      have hπ : Pi.π (B ⊗ A).typing ((β_ A B).hom.toFun (Sum.inr b)) ≫
          eqToHom ((β_ A B).hom.typing_comp (Sum.inr b)) =
          Pi.π (B.sum A).typing (Sum.inl b) ≫ eqToHom hsub := rfl
      rw [hπ, eqToHom_refl, Category.comp_id]
    rw [hL, show Pi.π (A ⊗ B).typing (Sum.inr b) = Pi.π (A.sum B).typing (Sum.inr b) from rfl,
      Category.assoc, Category.assoc, TypedFinSet.depProdSumIso_hom_π_inr,
      CartesianMonoidalCategory.braiding_hom_snd_assoc, TypedFinSet.depProdSumIso_inv_fst_assoc,
      TypedFinSet.depProdMap_inl_comp_π]

private lemma depProdMap_braiding_inv [BraidedCategory C] (A B : TypedFinSet C) :
    TypedFinSet.depProdMap (β_ A B).inv =
      (TypedFinSet.depProdSumIso A B).inv ≫
        (β_ (TypedFinSet.depProdObj A) (TypedFinSet.depProdObj B)).hom ≫
        (TypedFinSet.depProdSumIso B A).hom := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding A B]; exact depProdMap_braiding_hom B A

/-- Dependent product of the output component on the braiding `(β_ X Y).hom`. -/
theorem depProdOut_braiding_hom [BraidedCategory C] (X Y : WiringBox C) :
    (β_ X Y).hom.depProdOut =
      (TypedFinSet.depProdSumIso X.output Y.output).inv ≫
        (β_ (TypedFinSet.depProdObj X.output) (TypedFinSet.depProdObj Y.output)).hom ≫
        (TypedFinSet.depProdSumIso Y.output X.output).hom := by
  dsimp only [depProdOut]; rw [WiringBox.braiding_hom_outMap]
  exact depProdMap_braiding_inv X.output Y.output

/-- Dependent product of the input component on the braiding `(β_ X Y).hom`. -/
theorem depProdIn_braiding_hom [BraidedCategory C] (X Y : WiringBox C) :
    (β_ X Y).hom.depProdIn =
      CartesianMonoidalCategory.snd (TypedFinSet.depProdObj (X.output.sum Y.output))
          (TypedFinSet.depProdObj (Y.input.sum X.input)) ≫
        (TypedFinSet.depProdSumIso Y.input X.input).inv ≫
        (β_ (TypedFinSet.depProdObj Y.input) (TypedFinSet.depProdObj X.input)).hom ≫
        (TypedFinSet.depProdSumIso X.input Y.input).hom := by
  have h : ((X ⊗ Y).output.depProdSumIso (Y ⊗ X).input).hom ≫
        TypedFinSet.depProdMap (β_ X Y).hom.inMap =
      ((X.output.sum Y.output).depProdSumIso (Y.input.sum X.input)).hom ≫
        TypedFinSet.depProdMap ((β_ X.input Y.input).hom ≫
          TypedFinSet.inr (X.output.sum Y.output) (Y.input.sum X.input)) := by
    rw [WiringBox.braiding_hom_inMap]; rfl
  have hsnd : ((X.output.sum Y.output).depProdSumIso (Y.input.sum X.input)).hom ≫
        TypedFinSet.depProdMap (TypedFinSet.inr (X.output.sum Y.output) (Y.input.sum X.input)) =
      CartesianMonoidalCategory.snd (X.output.sum Y.output).depProdObj
        (Y.input.sum X.input).depProdObj := by
    rw [← TypedFinSet.depProdSumIso_inv_snd, Iso.hom_inv_id_assoc]
  dsimp only [depProdIn]
  rw [h, TypedFinSet.depProdMap_comp, ← Category.assoc, hsnd]
  exact congrArg (CartesianMonoidalCategory.snd _ _ ≫ ·)
    (depProdMap_braiding_hom X.input Y.input)

end DepProd

end WiringDiagram

end Papers.arxiv_1408_1598
