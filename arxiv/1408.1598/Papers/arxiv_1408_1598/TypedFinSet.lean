module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Typed Finite Sets

This module formalizes the category `TypedFinSet C` of `C`-typed finite sets, typed functions,
and typed bijections, constructs its initial object, binary coproducts, and finite indexed
coproducts with colimit witnesses, equips `TypedFinSet C` with its cocartesian symmetric monoidal
category structure, and establishes strong braided monoidal functoriality `TypedFinSet.mapFunctor`
with respect to functors on the typing category.

## Main declarations

* `Papers.arxiv_1408_1598.TypedFinSet`, `Papers.arxiv_1408_1598.TypedFinSet.Hom`,
  `Papers.arxiv_1408_1598.TypedFinSet.instCategory`: `C`-typed finite sets, typed functions, and
  their category structure.
* `Papers.arxiv_1408_1598.TypedFinSet.IsTypedBijection`,
  `Papers.arxiv_1408_1598.TypedFinSet.isoOfEquiv`,
  `Papers.arxiv_1408_1598.TypedFinSet.equivOfIso`,
  `Papers.arxiv_1408_1598.TypedFinSet.isIso_iff_isTypedBijection`: typed bijections and their
  equivalence with categorical isomorphisms in `TypedFinSet C`.
* `Papers.arxiv_1408_1598.TypedFinSet.empty`,
  `Papers.arxiv_1408_1598.TypedFinSet.isInitialEmpty`,
  `Papers.arxiv_1408_1598.TypedFinSet.sum`,
  `Papers.arxiv_1408_1598.TypedFinSet.isColimitSum`,
  `Papers.arxiv_1408_1598.TypedFinSet.sigma`,
  `Papers.arxiv_1408_1598.TypedFinSet.isColimitSigma`: initial object, binary coproducts, and
  indexed finite coproducts in `TypedFinSet C`.
* `Papers.arxiv_1408_1598.TypedFinSet.instMonoidalCategoryStruct`,
  `Papers.arxiv_1408_1598.TypedFinSet.instMonoidalCategory`,
  `Papers.arxiv_1408_1598.TypedFinSet.instBraidedCategory`,
  `Papers.arxiv_1408_1598.TypedFinSet.instSymmetricCategory`: cocartesian symmetric monoidal
  structure on `TypedFinSet C`.
* `Papers.arxiv_1408_1598.TypedFinSet.mapFunctor`,
  `Papers.arxiv_1408_1598.TypedFinSet.mapFunctorCoreMonoidal`,
  `Papers.arxiv_1408_1598.TypedFinSet.instMonoidalMapFunctor`,
  `Papers.arxiv_1408_1598.TypedFinSet.instBraidedMapFunctor`: postcomposition functoriality on
  typing categories and its strong braided monoidal structure.

## Source correspondence

Corresponds to Section 2.2 (part 1) of `main.tex`
(`arXiv:1408.1598`):

* Definition 2.4: `Papers.arxiv_1408_1598.TypedFinSet`,
  `Papers.arxiv_1408_1598.TypedFinSet.Hom`,
  `Papers.arxiv_1408_1598.TypedFinSet.instCategory`,
  `Papers.arxiv_1408_1598.TypedFinSet.IsTypedBijection`,
  `Papers.arxiv_1408_1598.TypedFinSet.isoOfEquiv`,
  `Papers.arxiv_1408_1598.TypedFinSet.equivOfIso`,
  `Papers.arxiv_1408_1598.TypedFinSet.isIso_iff_isTypedBijection`,
  `Papers.arxiv_1408_1598.TypedFinSet.empty`,
  `Papers.arxiv_1408_1598.TypedFinSet.isInitialEmpty`,
  `Papers.arxiv_1408_1598.TypedFinSet.sum`,
  `Papers.arxiv_1408_1598.TypedFinSet.isColimitSum`,
  `Papers.arxiv_1408_1598.TypedFinSet.sigma`,
  `Papers.arxiv_1408_1598.TypedFinSet.isColimitSigma`,
  `Papers.arxiv_1408_1598.TypedFinSet.instMonoidalCategory`,
  `Papers.arxiv_1408_1598.TypedFinSet.instSymmetricCategory`.
* Remark 2.8 (change of typing category):
  `Papers.arxiv_1408_1598.TypedFinSet.mapFunctor`,
  `Papers.arxiv_1408_1598.TypedFinSet.instMonoidalMapFunctor`,
  `Papers.arxiv_1408_1598.TypedFinSet.instBraidedMapFunctor`.
-/

@[expose] public section

namespace Papers.arxiv_1408_1598

open CategoryTheory MonoidalCategory BraidedCategory Limits

universe u u₁ u₂ v₁ v₂

/-- A `C`-typed finite set consists of a finite type `carrier` together with a typing map
`typing : carrier → C`. -/
structure TypedFinSet (C : Type u) : Type (max u 1) where
  /-- The underlying finite set of elements. -/
  carrier : Type
  /-- Finiteness of the underlying carrier type. -/
  [fintype : Fintype carrier]
  /-- The typing map assigning an object of `C` to each element. -/
  typing : carrier → C

attribute [scoped instance] TypedFinSet.fintype

namespace TypedFinSet

section Category

variable {C : Type u}

/-- A `C`-typed function between `C`-typed finite sets is a function on carriers commuting with
the typing maps. -/
@[ext]
structure Hom (X Y : TypedFinSet C) : Type where
  /-- The underlying function on carriers. -/
  toFun : X.carrier → Y.carrier
  /-- Compatibility of the underlying function with the typing maps. -/
  typing_comp : ∀ a : X.carrier, Y.typing (toFun a) = X.typing a

/-- Category structure on `TypedFinSet C` with typed functions as morphisms. -/
instance instCategory : Category.{0, max u 1} (TypedFinSet C) where
  Hom X Y := Hom X Y
  id X := ⟨id, fun _ ↦ rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun a ↦ (g.typing_comp (f.toFun a)).trans (f.typing_comp a)⟩

/-- Extensionality for morphisms in `TypedFinSet C`. -/
@[ext]
lemma hom_ext {X Y : TypedFinSet C} {f g : X ⟶ Y} (h : ∀ a, f.toFun a = g.toFun a) : f = g :=
  Hom.ext (funext h)

/-- The identity morphism in `TypedFinSet C` has `id` as its underlying function. -/
@[simp]
lemma id_toFun (X : TypedFinSet C) : (𝟙 X : X ⟶ X).toFun = id := rfl

/-- Composition of morphisms in `TypedFinSet C` acts by function composition on carriers. -/
@[simp]
lemma comp_toFun {X Y Z : TypedFinSet C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- A `C`-typed function is a `C`-typed bijection if its underlying function is bijective. -/
def IsTypedBijection {X Y : TypedFinSet C} (q : X ⟶ Y) : Prop :=
  Function.Bijective q.toFun

/-- Unfolding characterization of `IsTypedBijection`. -/
lemma isTypedBijection_iff {X Y : TypedFinSet C} (q : X ⟶ Y) :
    IsTypedBijection q ↔ Function.Bijective q.toFun := Iff.rfl

/-- Construct an isomorphism in `TypedFinSet C` from a typing-preserving equivalence of
carriers. -/
def isoOfEquiv {X Y : TypedFinSet C} (e : X.carrier ≃ Y.carrier)
    (he : ∀ a : X.carrier, Y.typing (e a) = X.typing a) : X ≅ Y where
  hom := ⟨e, he⟩
  inv := ⟨e.symm, fun b ↦ (he (e.symm b)).symm.trans (congrArg Y.typing (e.apply_symm_apply b))⟩
  hom_inv_id := by ext a; simp
  inv_hom_id := by ext b; simp

/-- The forward underlying function of `isoOfEquiv e he` is `e`. -/
@[simp]
lemma isoOfEquiv_hom_toFun {X Y : TypedFinSet C} (e : X.carrier ≃ Y.carrier)
    (he : ∀ a : X.carrier, Y.typing (e a) = X.typing a) :
    (isoOfEquiv e he).hom.toFun = e := rfl

/-- The inverse underlying function of `isoOfEquiv e he` is `e.symm`. -/
@[simp]
lemma isoOfEquiv_inv_toFun {X Y : TypedFinSet C} (e : X.carrier ≃ Y.carrier)
    (he : ∀ a : X.carrier, Y.typing (e a) = X.typing a) :
    (isoOfEquiv e he).inv.toFun = e.symm := rfl

/-- Extract the underlying equivalence of carriers from an isomorphism in `TypedFinSet C`. -/
def equivOfIso {X Y : TypedFinSet C} (e : X ≅ Y) : X.carrier ≃ Y.carrier where
  toFun := e.hom.toFun
  invFun := e.inv.toFun
  left_inv a := congrFun (congrArg Hom.toFun e.hom_inv_id) a
  right_inv b := congrFun (congrArg Hom.toFun e.inv_hom_id) b

/-- Forward application of `equivOfIso e`. -/
@[simp]
lemma equivOfIso_apply {X Y : TypedFinSet C} (e : X ≅ Y) (a : X.carrier) :
    equivOfIso e a = e.hom.toFun a := rfl

/-- Inverse application of `equivOfIso e`. -/
@[simp]
lemma equivOfIso_symm_apply {X Y : TypedFinSet C} (e : X ≅ Y) (b : Y.carrier) :
    (equivOfIso e).symm b = e.inv.toFun b := rfl

/-- A morphism in `TypedFinSet C` is an isomorphism if and only if it is a typed bijection. -/
theorem isIso_iff_isTypedBijection {X Y : TypedFinSet C} (q : X ⟶ Y) :
    IsIso q ↔ IsTypedBijection q := by
  constructor
  · intro _
    exact Function.bijective_iff_has_inverse.mpr
      ⟨(inv q).toFun,
        fun a ↦ congrFun (congrArg Hom.toFun (IsIso.hom_inv_id q)) a,
        fun b ↦ congrFun (congrArg Hom.toFun (IsIso.inv_hom_id q)) b⟩
  · intro hq
    let e := Equiv.ofBijective q.toFun hq
    have hiso : (isoOfEquiv e q.typing_comp).hom = q := by
      ext a
      rfl
    rw [← hiso]
    infer_instance

end Category

section Coproducts

variable {C : Type u}

/-- The empty `C`-typed finite set. -/
@[reducible]
def empty : TypedFinSet C where
  carrier := PEmpty
  typing := PEmpty.elim

/-- The unique morphism from `empty` to any `C`-typed finite set `Y`. -/
def emptyTo (Y : TypedFinSet C) : empty ⟶ Y :=
  ⟨PEmpty.elim, fun a ↦ a.elim⟩

/-- The empty `C`-typed finite set is initial in `TypedFinSet C`. -/
def isInitialEmpty : IsInitial (empty (C := C)) :=
  IsInitial.ofUniqueHom emptyTo fun _ _ ↦ hom_ext fun a ↦ a.elim

/-- The disjoint union (binary coproduct) of two `C`-typed finite sets. -/
@[reducible]
def sum (X Y : TypedFinSet C) : TypedFinSet C where
  carrier := X.carrier ⊕ Y.carrier
  typing p := Sum.casesOn p X.typing Y.typing

/-- The typing map of `TypedFinSet.sum X Y` equals `Sum.elim X.typing Y.typing`. -/
lemma sum_typing (X Y : TypedFinSet C) :
    (sum X Y).typing = Sum.elim X.typing Y.typing := by
  ext (a | b) <;> rfl

/-- Left inclusion into `TypedFinSet.sum`. -/
def inl (X Y : TypedFinSet C) : X ⟶ sum X Y :=
  ⟨Sum.inl, fun _ ↦ rfl⟩

/-- Right inclusion into `TypedFinSet.sum`. -/
def inr (X Y : TypedFinSet C) : Y ⟶ sum X Y :=
  ⟨Sum.inr, fun _ ↦ rfl⟩

/-- Typing of a left summand element in `TypedFinSet.sum`. -/
lemma sum_typing_inl (X Y : TypedFinSet C) (a : X.carrier) :
    (sum X Y).typing (Sum.inl a) = X.typing a := rfl

/-- Typing of a right summand element in `TypedFinSet.sum`. -/
lemma sum_typing_inr (X Y : TypedFinSet C) (b : Y.carrier) :
    (sum X Y).typing (Sum.inr b) = Y.typing b := rfl

/-- Copairing of two typed functions out of `TypedFinSet.sum`. -/
def sumDesc {X Y Z : TypedFinSet C} (f : X ⟶ Z) (g : Y ⟶ Z) : sum X Y ⟶ Z :=
  ⟨Sum.elim f.toFun g.toFun, fun s ↦ by
    rcases s with a | b
    · exact f.typing_comp a
    · exact g.typing_comp b⟩

/-- Functorial action of `TypedFinSet.sum` on pairs of morphisms. -/
def sumMap {X₁ X₂ Y₁ Y₂ : TypedFinSet C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    sum X₁ X₂ ⟶ sum Y₁ Y₂ :=
  ⟨Sum.map f.toFun g.toFun, fun s ↦ by
    rcases s with a | b
    · exact f.typing_comp a
    · exact g.typing_comp b⟩

/-- The codiagonal morphism `sum X X ⟶ X`. -/
def codiag (X : TypedFinSet C) : sum X X ⟶ X :=
  sumDesc (𝟙 X) (𝟙 X)

/-- Underlying function of `inl X Y`. -/
@[simp]
lemma inl_toFun (X Y : TypedFinSet C) : (inl X Y).toFun = Sum.inl := rfl

/-- Underlying function of `inr X Y`. -/
@[simp]
lemma inr_toFun (X Y : TypedFinSet C) : (inr X Y).toFun = Sum.inr := rfl

/-- Underlying function of `sumDesc f g`. -/
@[simp]
lemma sumDesc_toFun {X Y Z : TypedFinSet C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (sumDesc f g).toFun = Sum.elim f.toFun g.toFun := rfl

/-- Underlying function of `sumMap f g`. -/
@[simp]
lemma sumMap_toFun {X₁ X₂ Y₁ Y₂ : TypedFinSet C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (sumMap f g).toFun = Sum.map f.toFun g.toFun := rfl

/-- Underlying function of `codiag X`. -/
@[simp]
lemma codiag_toFun (X : TypedFinSet C) : (codiag X).toFun = Sum.elim id id := rfl

/-- Precomposing `sumDesc f g` with `inl` recovers `f`. -/
@[simp, reassoc]
lemma inl_comp_sumDesc {X Y Z : TypedFinSet C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    inl X Y ≫ sumDesc f g = f := by
  ext a; rfl

/-- Precomposing `sumDesc f g` with `inr` recovers `g`. -/
@[simp, reassoc]
lemma inr_comp_sumDesc {X Y Z : TypedFinSet C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    inr X Y ≫ sumDesc f g = g := by
  ext b; rfl

/-- Precomposing `codiag X` with `inl` is the identity. -/
@[reassoc (attr := simp)]
lemma inl_comp_codiag (X : TypedFinSet C) :
    inl X X ≫ codiag X = 𝟙 X := by
  ext a; rfl

/-- Precomposing `codiag X` with `inr` is the identity. -/
@[reassoc (attr := simp)]
lemma inr_comp_codiag (X : TypedFinSet C) :
    inr X X ≫ codiag X = 𝟙 X := by
  ext a; rfl

/-- Postcomposing `sumDesc f g` distributes into both components. -/
@[simp]
lemma sumDesc_comp {X Y Z W : TypedFinSet C} (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    sumDesc f g ≫ h = sumDesc (f ≫ h) (g ≫ h) := by
  ext (a | b) <;> rfl

/-- Copairing of the canonical inclusions is the identity on `sum X Y`. -/
@[simp]
lemma sumDesc_inl_inr (X Y : TypedFinSet C) : sumDesc (inl X Y) (inr X Y) = 𝟙 (sum X Y) := by
  ext (a | b) <;> rfl

/-- Precomposing `sumMap f g` with `inl`. -/
@[reassoc (attr := simp)]
lemma inl_comp_sumMap {X₁ X₂ Y₁ Y₂ : TypedFinSet C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    inl X₁ X₂ ≫ sumMap f g = f ≫ inl Y₁ Y₂ := by
  ext a; rfl

/-- Precomposing `sumMap f g` with `inr`. -/
@[reassoc (attr := simp)]
lemma inr_comp_sumMap {X₁ X₂ Y₁ Y₂ : TypedFinSet C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    inr X₁ X₂ ≫ sumMap f g = g ≫ inr Y₁ Y₂ := by
  ext b; rfl

/-- `sumMap` sends identity morphisms to the identity. -/
@[simp]
lemma sumMap_id (X Y : TypedFinSet C) : sumMap (𝟙 X) (𝟙 Y) = 𝟙 (sum X Y) := by
  ext (a | b) <;> rfl

/-- `sumMap` commutes with composition. -/
@[reassoc]
lemma sumMap_comp_sumMap {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : TypedFinSet C}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    sumMap f₁ f₂ ≫ sumMap g₁ g₂ = sumMap (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  ext (a | b) <;> rfl

/-- Composing `sumMap f g` with `sumDesc h k` simplifies to a single `sumDesc`. -/
@[simp, reassoc]
lemma sumMap_comp_sumDesc {X₁ X₂ Y₁ Y₂ Z : TypedFinSet C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : Y₁ ⟶ Z) (k : Y₂ ⟶ Z) :
    sumMap f g ≫ sumDesc h k = sumDesc (f ≫ h) (g ≫ k) := by
  ext (a | b) <;> rfl

/-- The binary cofan `(inl X Y, inr X Y)` is colimiting in `TypedFinSet C`. -/
def isColimitSum (X Y : TypedFinSet C) : IsColimit (BinaryCofan.mk (inl X Y) (inr X Y)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g ↦ sumDesc f g)
    (fun _ _ ↦ inl_comp_sumDesc _ _)
    (fun _ _ ↦ inr_comp_sumDesc _ _)
    (fun _ _ _ hm₁ hm₂ ↦ by
      ext (a | b)
      · exact congrFun (congrArg Hom.toFun hm₁) a
      · exact congrFun (congrArg Hom.toFun hm₂) b)

/-- Indexed finite coproduct of a family of `C`-typed finite sets. -/
@[reducible]
def sigma {I : Type} [Fintype I] (X : I → TypedFinSet C) : TypedFinSet C where
  carrier := Σ i : I, (X i).carrier
  typing p := (X p.1).typing p.2

/-- Canonical inclusion of the `i`-th summand into `TypedFinSet.sigma`. -/
def sigmaIn {I : Type} [Fintype I] (X : I → TypedFinSet C) (i : I) : X i ⟶ sigma X :=
  ⟨fun a ↦ ⟨i, a⟩, fun _ ↦ rfl⟩

/-- Universal morphism out of `TypedFinSet.sigma` induced by a family of morphisms. -/
def sigmaDesc {I : Type} [Fintype I] {X : I → TypedFinSet C} {Z : TypedFinSet C}
    (f : ∀ i, X i ⟶ Z) : sigma X ⟶ Z :=
  ⟨fun p ↦ (f p.1).toFun p.2, fun p ↦ (f p.1).typing_comp p.2⟩

/-- Typing of an element in `TypedFinSet.sigma`. -/
lemma sigma_typing {I : Type} [Fintype I] (X : I → TypedFinSet C) (p : (sigma X).carrier) :
    (sigma X).typing p = (X p.1).typing p.2 := rfl

/-- Underlying function of `sigmaIn X i`. -/
@[simp]
lemma sigmaIn_toFun {I : Type} [Fintype I] (X : I → TypedFinSet C) (i : I) :
    (sigmaIn X i).toFun = fun a ↦ ⟨i, a⟩ := rfl

/-- Underlying function of `sigmaDesc f`. -/
@[simp]
lemma sigmaDesc_toFun {I : Type} [Fintype I] {X : I → TypedFinSet C} {Z : TypedFinSet C}
    (f : ∀ i, X i ⟶ Z) :
    (sigmaDesc f).toFun = fun p ↦ (f p.1).toFun p.2 := rfl

/-- Precomposing `sigmaDesc f` with `sigmaIn X i` recovers `f i`. -/
@[simp, reassoc]
lemma sigmaIn_comp_sigmaDesc {I : Type} [Fintype I] {X : I → TypedFinSet C} {Z : TypedFinSet C}
    (f : ∀ i, X i ⟶ Z) (i : I) :
    sigmaIn X i ≫ sigmaDesc f = f i := by
  ext a; rfl

/-- Copairing of the canonical sigma inclusions is the identity on `sigma X`. -/
@[simp]
lemma sigmaDesc_sigmaIn {I : Type} [Fintype I] (X : I → TypedFinSet C) :
    sigmaDesc (sigmaIn X) = 𝟙 (sigma X) := by
  apply hom_ext
  intro p
  rfl

/-- Postcomposing `sigmaDesc f` distributes into each component. -/
@[simp]
lemma sigmaDesc_comp {I : Type} [Fintype I] {X : I → TypedFinSet C} {Z W : TypedFinSet C}
    (f : ∀ i, X i ⟶ Z) (h : Z ⟶ W) :
    sigmaDesc f ≫ h = sigmaDesc (fun i ↦ f i ≫ h) := by
  ext ⟨i, a⟩; rfl

/-- The cofan `(sigma X, sigmaIn X)` is colimiting in `TypedFinSet C`. -/
def isColimitSigma {I : Type} [Fintype I] (X : I → TypedFinSet C) :
    IsColimit (Cofan.mk (sigma X) (sigmaIn X)) :=
  Cofan.IsColimit.mk _
    (fun s ↦ sigmaDesc fun i ↦ s.inj i)
    (fun _ _ ↦ by simp)
    (fun _ _ hm ↦ by
      ext ⟨i, a⟩
      exact congrFun (congrArg Hom.toFun (hm i)) a)

end Coproducts

section Monoidal

variable {C : Type u}

/-- Monoidal category data on `TypedFinSet C` given by disjoint union and the empty set. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (TypedFinSet C) where
  tensorObj := sum
  whiskerLeft X {_ _} g := sumMap (𝟙 X) g
  whiskerRight {_ _} f Y := sumMap f (𝟙 Y)
  tensorHom := sumMap
  tensorUnit := empty
  associator X Y Z := isoOfEquiv (Equiv.sumAssoc X.carrier Y.carrier Z.carrier) fun p ↦ by
    rcases p with ((a | b) | c) <;> rfl
  leftUnitor X := isoOfEquiv (Equiv.emptySum PEmpty X.carrier) fun p ↦ by
    rcases p with (a | b)
    · exact a.elim
    · rfl
  rightUnitor X := isoOfEquiv (Equiv.sumEmpty X.carrier PEmpty) fun p ↦ by
    rcases p with (a | b)
    · rfl
    · exact b.elim

/-- Cocartesian monoidal category structure on `TypedFinSet C`. -/
instance instMonoidalCategory : MonoidalCategory (TypedFinSet C) where
  tensorHom_def _ _ := by ext (a | b) <;> rfl
  id_tensorHom_id _ _ := by ext (a | b) <;> rfl
  tensorHom_comp_tensorHom _ _ _ _ := by ext (a | b) <;> rfl
  whiskerLeft_id _ _ := by ext (a | b) <;> rfl
  id_whiskerRight _ _ := by ext (a | b) <;> rfl
  associator_naturality _ _ _ := by ext ((a | b) | c) <;> rfl
  leftUnitor_naturality _ := by
    ext (a | b)
    · exact a.elim
    · rfl
  rightUnitor_naturality _ := by
    ext (a | b)
    · rfl
    · exact b.elim
  pentagon _ _ _ _ := by ext (((a | b) | c) | d) <;> rfl
  triangle _ _ := by
    ext ((a | b) | c)
    · rfl
    · exact b.elim
    · rfl

/-- Braided monoidal category structure on `TypedFinSet C` via `Equiv.sumComm`. -/
instance instBraidedCategory : BraidedCategory (TypedFinSet C) where
  braiding X Y := isoOfEquiv (Equiv.sumComm X.carrier Y.carrier) fun p ↦ by
    rcases p with (a | b) <;> rfl
  braiding_naturality_right := by
    intro _ _ _ _
    ext (a | b) <;> rfl
  braiding_naturality_left := by
    intro _ _ _ _
    ext (a | b) <;> rfl
  hexagon_forward _ _ _ := by ext ((a | b) | c) <;> rfl
  hexagon_reverse _ _ _ := by ext (a | (b | c)) <;> rfl

/-- Symmetric monoidal category structure on `TypedFinSet C`. -/
instance instSymmetricCategory : SymmetricCategory (TypedFinSet C) where
  symmetry _ _ := by ext (a | b) <;> rfl

/-- Tensor product of objects in `TypedFinSet C` is `TypedFinSet.sum`. -/
@[simp]
lemma tensorObj_eq (X Y : TypedFinSet C) : X ⊗ Y = sum X Y := rfl

/-- Tensor unit in `TypedFinSet C` is `TypedFinSet.empty`. -/
@[simp]
lemma tensorUnit_eq : 𝟙_ (TypedFinSet C) = empty (C := C) := rfl

/-- Underlying function of a tensor product of morphisms in `TypedFinSet C`. -/
@[simp]
lemma tensorHom_toFun {X₁ X₂ Y₁ Y₂ : TypedFinSet C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).toFun = Sum.map f.toFun g.toFun := rfl

/-- Underlying function of left whiskering in `TypedFinSet C`. -/
@[simp]
lemma whiskerLeft_toFun (X : TypedFinSet C) {Y₁ Y₂ : TypedFinSet C} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).toFun = Sum.map id g.toFun := rfl

/-- Underlying function of right whiskering in `TypedFinSet C`. -/
@[simp]
lemma whiskerRight_toFun {X₁ X₂ : TypedFinSet C} (f : X₁ ⟶ X₂) (Y : TypedFinSet C) :
    (f ▷ Y).toFun = Sum.map f.toFun id := rfl

/-- Tensor product of morphisms in `TypedFinSet C` coincides with `sumMap`. -/
lemma tensorHom_eq_sumMap {X₁ X₂ Y₁ Y₂ : TypedFinSet C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = sumMap f g := rfl

/-- Underlying function of the forward associator in `TypedFinSet C`. -/
@[simp]
lemma associator_hom_toFun (X Y Z : TypedFinSet C) :
    (α_ X Y Z).hom.toFun = Equiv.sumAssoc X.carrier Y.carrier Z.carrier := rfl

/-- Underlying function of the inverse associator in `TypedFinSet C`. -/
@[simp]
lemma associator_inv_toFun (X Y Z : TypedFinSet C) :
    (α_ X Y Z).inv.toFun = (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).symm := rfl

/-- Underlying function of the forward left unitor in `TypedFinSet C`. -/
@[simp]
lemma leftUnitor_hom_toFun (X : TypedFinSet C) :
    (λ_ X).hom.toFun = Equiv.emptySum PEmpty X.carrier := rfl

/-- Underlying function of the inverse left unitor in `TypedFinSet C`. -/
@[simp]
lemma leftUnitor_inv_toFun (X : TypedFinSet C) :
    (λ_ X).inv.toFun = Sum.inr := rfl

/-- Underlying function of the forward right unitor in `TypedFinSet C`. -/
@[simp]
lemma rightUnitor_hom_toFun (X : TypedFinSet C) :
    (ρ_ X).hom.toFun = Equiv.sumEmpty X.carrier PEmpty := rfl

/-- Underlying function of the inverse right unitor in `TypedFinSet C`. -/
@[simp]
lemma rightUnitor_inv_toFun (X : TypedFinSet C) :
    (ρ_ X).inv.toFun = Sum.inl := rfl

/-- Underlying function of the forward braiding in `TypedFinSet C`. -/
@[simp]
lemma braiding_hom_toFun (X Y : TypedFinSet C) :
    (β_ X Y).hom.toFun = Equiv.sumComm X.carrier Y.carrier := rfl

/-- Underlying function of the inverse braiding in `TypedFinSet C`. -/
@[simp]
lemma braiding_inv_toFun (X Y : TypedFinSet C) :
    (β_ X Y).inv.toFun = Equiv.sumComm Y.carrier X.carrier := rfl

end Monoidal

section MapFunctor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `F : C ⥤ D` induces a functor `TypedFinSet C ⥤ TypedFinSet D` by postcomposing the
typing function with `F.obj`. -/
def mapFunctor (F : C ⥤ D) : TypedFinSet C ⥤ TypedFinSet D where
  obj X := ⟨X.carrier, F.obj ∘ X.typing⟩
  map q := ⟨q.toFun, fun a ↦ congrArg F.obj (q.typing_comp a)⟩

/-- Typing function of `(mapFunctor F).obj X`. -/
@[simp]
lemma mapFunctor_obj_typing (F : C ⥤ D) (X : TypedFinSet C) (a : X.carrier) :
    ((mapFunctor F).obj X).typing a = F.obj (X.typing a) := rfl

/-- Underlying function of `(mapFunctor F).map q`. -/
@[simp]
lemma mapFunctor_map_toFun (F : C ⥤ D) {X Y : TypedFinSet C} (q : X ⟶ Y) :
    ((mapFunctor F).map q).toFun = q.toFun := rfl

/-- Explicit `CoreMonoidal` witness exhibiting `TypedFinSet.mapFunctor F` as strong monoidal. -/
def mapFunctorCoreMonoidal (F : C ⥤ D) : (mapFunctor F).CoreMonoidal where
  εIso := isoOfEquiv (Equiv.refl PEmpty) fun a ↦ a.elim
  μIso X Y := isoOfEquiv (Equiv.refl (X.carrier ⊕ Y.carrier)) fun p ↦ by
    rcases p with a | b <;> rfl
  μIso_hom_natural_left _ _ := by ext (a | b) <;> rfl
  μIso_hom_natural_right _ _ := by ext (a | b) <;> rfl
  associativity _ _ _ := by ext ((a | b) | c) <;> rfl
  left_unitality _ := by
    ext (a | b)
    · exact a.elim
    · rfl
  right_unitality _ := by
    ext (a | b)
    · rfl
    · exact b.elim

/-- Strong monoidal structure on `TypedFinSet.mapFunctor F`. -/
instance instMonoidalMapFunctor (F : C ⥤ D) : (mapFunctor F).Monoidal :=
  (mapFunctorCoreMonoidal F).toMonoidal

/-- Braided monoidal structure on `TypedFinSet.mapFunctor F`. -/
instance instBraidedMapFunctor (F : C ⥤ D) : (mapFunctor F).Braided where
  braided _ _ := by ext (a | b) <;> rfl

/-- Underlying function of `ε (mapFunctor F)`. -/
@[simp]
lemma mapFunctor_ε_toFun (F : C ⥤ D) :
    (Functor.LaxMonoidal.ε (mapFunctor F)).toFun = id := rfl

/-- Underlying function of `η (mapFunctor F)`. -/
@[simp]
lemma mapFunctor_η_toFun (F : C ⥤ D) :
    (Functor.OplaxMonoidal.η (mapFunctor F)).toFun = id := rfl

/-- Underlying function of `μ (mapFunctor F) X Y`. -/
@[simp]
lemma mapFunctor_μ_toFun (F : C ⥤ D) (X Y : TypedFinSet C) :
    (Functor.LaxMonoidal.μ (mapFunctor F) X Y).toFun = id := rfl

/-- Underlying function of `δ (mapFunctor F) X Y`. -/
@[simp]
lemma mapFunctor_δ_toFun (F : C ⥤ D) (X Y : TypedFinSet C) :
    (Functor.OplaxMonoidal.δ (mapFunctor F) X Y).toFun = id := rfl

end MapFunctor

end TypedFinSet

end Papers.arxiv_1408_1598

end
