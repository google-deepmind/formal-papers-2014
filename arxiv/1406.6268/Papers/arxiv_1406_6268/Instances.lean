module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v3 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1406_6268.Defs
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

import Mathlib.Basic.Finite.Sigma

/-!
# Relational Instances, Categories of Elements, and the Indexed Category `Rel(-)`

Formalization of Section 2.2 (lines 246–280), Section 2.3 (lines 421–444), and Appendix
Part 1 (Lemma 6, restating Lemma 1) of Forssell, Gylterud, and Spivak, *Type theoretical databases*
(`arXiv:1406.6268v3`, `database-model.tex`, lines 246–280,
421–444, and 1228–1235).

## Main declarations

* **Relational instances (Definition 2, lines 251–253)**:
  - `Papers.«arxiv-1406.6268».IsRelationalInstance`,
    `Papers.«arxiv-1406.6268».isRelationalInstance_def`,
    `Papers.«arxiv-1406.6268».isRelationalInstance_iff`, `IsRelationalInstance.of_iso`,
    `IsRelationalInstance.of_subsingleton_obj`, `IsRelationalInstance.comp`.
  - `Papers.«arxiv-1406.6268».relObjectProperty`, `Papers.«arxiv-1406.6268».RelCat`, `RelCat.mk`,
    `RelCat.hom_ext`, `RelCat.ext_on_attr`, `RelCat.id_app`, `RelCat.comp_app`, `RelCat.isoMk`.
* **Category of elements and Lemma 1 / Lemma 6 (lines 260–262, 1228–1234)**:
  - `Papers.«arxiv-1406.6268».SchemaElem`: poset wrapper around `(F ⋙ FintypeCat.incl).Elements`
    avoiding any category diamond with `Functor.Elements.category`, equipped with
    `SchemaElem.mk'`, `SchemaElem.obj`, `SchemaElem.val`, `SchemaElem.ext'`, `PartialOrder`,
    `Finite`, `SchemaElem.equivElements`, `SchemaElem.catEquivalence`, and `SchemaElem.proj`.
  - `Papers.«arxiv-1406.6268».isSimplicialComplex_dual_elements_iff`,
    `Papers.«arxiv-1406.6268».elements_isSimplicialSchema_and_display_iff`: both directions of
    Lemma 1.
  - `Papers.«arxiv-1406.6268».elementsSchema`, `Papers.«arxiv-1406.6268».elementsProj`,
    `Papers.«arxiv-1406.6268».isDisplay_elementsProj`,
    `Papers.«arxiv-1406.6268».isAttr_elementsSchema_iff`,
    `Papers.«arxiv-1406.6268».attrs_elementsSchema`,
    `Papers.«arxiv-1406.6268».dimLevel_elementsSchema`.
* **Terminal instance, full tuples, and sections (Definition 3, lines 264–278)**:
  - `Papers.«arxiv-1406.6268».terminalInstance`,
    `Papers.«arxiv-1406.6268».terminalInstanceIsoSingleton`.
  - `Papers.«arxiv-1406.6268».Trm`, `Trm.app`, `Trm.mk`, `Trm.app_mk`, `Trm.naturality`, `Trm.ext`,
    `Trm.ext_on_attr`, `Trm.equivHom`.
  - `Papers.«arxiv-1406.6268».sectionHom`, `Papers.«arxiv-1406.6268».sectionHom_apply`,
    `Papers.«arxiv-1406.6268».isDisplay_sectionHom`,
    `Papers.«arxiv-1406.6268».sectionHom_comp_elementsProj`.
* **Indexed category $\mathrm{Rel}(-) : \mathbb{S}^{\mathrm{op}} \to \mathbf{Cat}$**:
  - `Papers.«arxiv-1406.6268».substInstance`, `Papers.«arxiv-1406.6268».substInstance_id`,
    `Papers.«arxiv-1406.6268».substInstance_comp`.
  - `Papers.«arxiv-1406.6268».substInstanceFunctor`,
    `Papers.«arxiv-1406.6268».substInstanceFunctor_id`,
    `Papers.«arxiv-1406.6268».substInstanceFunctor_comp`,
    `Papers.«arxiv-1406.6268».relIndexedCat`.
  - `Papers.«arxiv-1406.6268».nonempty_relCat_and_elements_simplexSchema`: non-vacuity sanity check
    on $\Delta_2$.

## Source correspondence

* Definition 2 (lines 251–253): `IsRelationalInstance`, `RelCat`.
* Lemma 1 / Lemma 6 (lines 260–262, 1228–1234):
  `isSimplicialComplex_dual_elements_iff`, `elements_isSimplicialSchema_and_display_iff`,
  `elementsSchema`, `elementsProj`, `isDisplay_elementsProj`.
* Definition 3(1)–(4) (lines 264–278): `terminalInstance`,
  `Trm`, `elementsSchema`, `elementsProj`, `sectionHom`, `isDisplay_sectionHom`.
* Section 2.2 opening and Substitution item 1 (lines 425–433): `substInstance`,
  `substInstanceFunctor`, `relIndexedCat`, `substInstance_comp`.

## Formalization Notes

1. **Appendix Part 1 proof of Lemma 6 (restating Lemma 1, line 1232)**: The source writes that if
   $F$ is not relational, condition `1.b` of Definition 1 (the antichain condition on the basis) is
   violated. In fact, two distinct keys in $F(x)$ with identical attribute projections violate
   condition `1.a` (order characterization $u \le v \iff B_{\le u} \subseteq B_{\le v}$, hence
   uniqueness of elements with a given basis downset), whereas the basis of
   $(\int_X F)^{\mathrm{op}}$ (consisting of maximal elements $\langle A, a \rangle$ with
   $A \in X_0$) remains an antichain.
2. **Terminal instance representation (line 266)**: The source defines $1_X(x) = \{x\}$, which is
   canonically isomorphic (`terminalInstanceIsoSingleton`) to the constant `PUnit` functor used in
   `terminalInstance`.
-/

public section

namespace Papers.arxiv_1406_6268

open CategoryTheory

universe u

/-! ### 1. Relational instances and the category `RelCat X` -/

/-- **Definition 2** (`database-model.tex`, Section 2.2,
lines 251–253): a functor `F : X ⥤ FintypeCat` on a simplicial schema `X` is a *relational
instance* if elements of `F.obj x` are jointly separated by the projections `F.map (homOfLE h)` to
all attributes `A` with `x ≤ A`. -/
@[expose] def IsRelationalInstance {X : SimplicialSchema.{u}} (F : X ⥤ FintypeCat.{u}) : Prop :=
  ∀ (x : X) (a b : F.obj x),
    (∀ A : X, IsAttr X A → ∀ h : x ≤ A, F.map (homOfLE h) a = F.map (homOfLE h) b) → a = b

/-- Definitional characterization of `IsRelationalInstance`. -/
theorem isRelationalInstance_def {X : SimplicialSchema.{u}} (F : X ⥤ FintypeCat.{u}) :
    IsRelationalInstance F ↔
      ∀ (x : X) (a b : F.obj x),
        (∀ A : X, IsAttr X A → ∀ h : x ≤ A, F.map (homOfLE h) a = F.map (homOfLE h) b) →
          a = b :=
  Iff.rfl

/-- A functor `F : X ⥤ FintypeCat` is a relational instance iff for every `x : X`, the canonical
tuple map `F.obj x → (A : attrs X x) → F.obj A.1` is injective. -/
theorem isRelationalInstance_iff {X : SimplicialSchema.{u}} (F : X ⥤ FintypeCat.{u}) :
    IsRelationalInstance F ↔
      ∀ x : X, Function.Injective
        (fun (k : F.obj x) (A : attrs X x) ↦ F.map (homOfLE A.2.2) k) := by
  constructor
  · intro hF x a b hab
    refine hF x a b fun A hA hxA ↦ ?_
    exact congrFun hab ⟨A, hA, hxA⟩
  · intro hinj x a b hab
    refine hinj x (funext fun ⟨A, hA, hxA⟩ ↦ hab A hA hxA)

namespace IsRelationalInstance

/-- Being a relational instance is invariant under natural isomorphism. -/
theorem of_iso {X : SimplicialSchema.{u}} {F G : X ⥤ FintypeCat.{u}} (e : F ≅ G)
    (hF : IsRelationalInstance F) : IsRelationalInstance G := by
  intro x a b hab
  have hinv : e.inv.app x a = e.inv.app x b := by
    refine hF x _ _ fun A hA hxA ↦ ?_
    have hn₁ : F.map (homOfLE hxA) (e.inv.app x a) = e.inv.app A (G.map (homOfLE hxA) a) :=
      (FunctorToFintypeCat.naturality _ _ e.inv (homOfLE hxA) a).symm
    have hn₂ : F.map (homOfLE hxA) (e.inv.app x b) = e.inv.app A (G.map (homOfLE hxA) b) :=
      (FunctorToFintypeCat.naturality _ _ e.inv (homOfLE hxA) b).symm
    rw [hn₁, hn₂, hab A hA hxA]
  calc
    a = e.hom.app x (e.inv.app x a) := (FintypeCat.inv_hom_id_apply (e.app x) a).symm
    _ = e.hom.app x (e.inv.app x b) := congrArg (e.hom.app x) hinv
    _ = b := FintypeCat.inv_hom_id_apply (e.app x) b

/-- Any functor whose object values are subsingletons is a relational instance. -/
theorem of_subsingleton_obj {X : SimplicialSchema.{u}} (F : X ⥤ FintypeCat.{u})
    (h : ∀ x : X, Subsingleton (F.obj x)) : IsRelationalInstance F :=
  fun x a b _ ↦ @Subsingleton.elim _ (h x) a b

/-- Pullback of a relational instance along any simplicial schema morphism `f : X ⟶ Y` is a
relational instance on `X`. -/
theorem comp {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) {J : Y ⥤ FintypeCat.{u}}
    (hJ : IsRelationalInstance J) : IsRelationalInstance (f.toFunctor ⋙ J) := by
  intro x a b hab
  refine hJ (f x) a b fun B hB hfxB ↦ ?_
  have hBmem : B ∈ f '' attrs X x := by
    rw [SimplicialSchemaHom.hom_map_attrs, mem_attrs]
    exact ⟨hB, hfxB⟩
  obtain ⟨A, hAx, hAB⟩ := hBmem
  have hA : IsAttr X A := (mem_attrs.mp hAx).1
  have hxA : x ≤ A := (mem_attrs.mp hAx).2
  have hcomp : J.map (homOfLE (f.monotone hxA)) a = J.map (homOfLE (f.monotone hxA)) b :=
    hab A hA hxA
  have hhom : homOfLE hfxB = homOfLE (f.monotone hxA) ≫ eqToHom hAB := Subsingleton.elim _ _
  rw [hhom, Functor.map_comp]
  change (J.map (eqToHom hAB)) (J.map (homOfLE (f.monotone hxA)) a) =
    (J.map (eqToHom hAB)) (J.map (homOfLE (f.monotone hxA)) b)
  rw [hcomp]

end IsRelationalInstance

/-- The object property of `X ⥤ FintypeCat` selecting relational instances. -/
@[expose] def relObjectProperty (X : SimplicialSchema.{u}) : ObjectProperty (X ⥤ FintypeCat.{u}) :=
  IsRelationalInstance

/-- Definitional equation for `relObjectProperty`. -/
theorem relObjectProperty_def (X : SimplicialSchema.{u}) :
    relObjectProperty X = IsRelationalInstance := rfl

/-- The category `Rel(X)` of relational instances over a simplicial schema `X` and natural
transformations between them. -/
abbrev RelCat (X : SimplicialSchema.{u}) := (relObjectProperty X).FullSubcategory

namespace RelCat

/-- Construct an object of `RelCat X` from a functor `X ⥤ FintypeCat` and a proof that it is a
relational instance. -/
@[expose] def mk {X : SimplicialSchema.{u}} (obj : X ⥤ FintypeCat.{u})
    (property : IsRelationalInstance obj) : RelCat X :=
  ⟨obj, property⟩

/-- Underlying functor of `RelCat.mk obj property`. -/
@[simp, grind =]
theorem mk_obj {X : SimplicialSchema.{u}} (obj : X ⥤ FintypeCat.{u})
    (property : IsRelationalInstance obj) : (mk obj property).obj = obj := rfl

/-- Componentwise extensionality for morphisms in `RelCat X`. -/
@[ext]
theorem hom_ext {X : SimplicialSchema.{u}} {F G : RelCat X} {α β : F ⟶ G}
    (h : ∀ x : X, α.hom.app x = β.hom.app x) : α = β :=
  ObjectProperty.hom_ext (P := relObjectProperty X) (NatTrans.ext (funext h))

/-- Two morphisms in `RelCat X` that agree on all attributes of `X` are equal. -/
theorem ext_on_attr {X : SimplicialSchema.{u}} {F G : RelCat X} {α β : F ⟶ G}
    (h : ∀ A : X, IsAttr X A → α.hom.app A = β.hom.app A) : α = β := by
  ext x k
  refine G.property x (α.hom.app x k) (β.hom.app x k) fun A hA hxA ↦ ?_
  have hn₁ : G.obj.map (homOfLE hxA) (α.hom.app x k) = α.hom.app A (F.obj.map (homOfLE hxA) k) :=
    (FunctorToFintypeCat.naturality _ _ α.hom (homOfLE hxA) k).symm
  have hn₂ : G.obj.map (homOfLE hxA) (β.hom.app x k) = β.hom.app A (F.obj.map (homOfLE hxA) k) :=
    (FunctorToFintypeCat.naturality _ _ β.hom (homOfLE hxA) k).symm
  rw [hn₁, hn₂, h A hA]

/-- Evaluation of the identity morphism in `RelCat X` at an object `x : X`. -/
theorem id_app {X : SimplicialSchema.{u}} (F : RelCat X) (x : X) :
    (𝟙 F : F ⟶ F).hom.app x = 𝟙 (F.obj.obj x) := rfl

/-- Evaluation of a composite morphism in `RelCat X` at an object `x : X`. -/
theorem comp_app {X : SimplicialSchema.{u}} {F G H : RelCat X} (α : F ⟶ G) (β : G ⟶ H) (x : X) :
    (α ≫ β).hom.app x = α.hom.app x ≫ β.hom.app x := rfl

/-- Construct an isomorphism in `RelCat X` from a natural isomorphism of underlying functors. -/
@[expose] def isoMk {X : SimplicialSchema.{u}} {F G : RelCat X} (e : F.obj ≅ G.obj) : F ≅ G :=
  ObjectProperty.isoMk (relObjectProperty X) e

/-- Forward component of `RelCat.isoMk`. -/
@[simp]
theorem isoMk_hom {X : SimplicialSchema.{u}} {F G : RelCat X} (e : F.obj ≅ G.obj) :
    (isoMk e).hom.hom = e.hom := rfl

/-- Inverse component of `RelCat.isoMk`. -/
@[simp]
theorem isoMk_inv {X : SimplicialSchema.{u}} {F G : RelCat X} (e : F.obj ≅ G.obj) :
    (isoMk e).inv.hom = e.inv := rfl

end RelCat

/-! ### 2. Category of elements and Lemma 1 -/

/-- Wrapper around `(F ⋙ FintypeCat.incl).Elements` carrying the schema partial order without
creating a category diamond with `Functor.Elements.category`. -/
@[ext]
structure SchemaElem {X : SimplicialSchema.{u}} (F : X ⥤ FintypeCat.{u}) : Type u where
  /-- The underlying object in Mathlib's category of elements `(F ⋙ FintypeCat.incl).Elements`. -/
  toElements : (F ⋙ FintypeCat.incl).Elements

namespace SchemaElem

section Basic

variable {X : SimplicialSchema.{u}} {F : X ⥤ FintypeCat.{u}}

/-- The underlying schema object `x : X` of an element `⟨x, a⟩` of `F`. -/
@[expose] def obj (e : SchemaElem F) : X := e.toElements.obj

/-- The underlying value `a : F.obj e.obj` of an element `⟨x, a⟩` of `F`. -/
@[expose] def val (e : SchemaElem F) : F.obj e.obj := e.toElements.val

/-- Construct an element of `SchemaElem F` from `x : X` and `a : F.obj x`. -/
@[expose] def mk' (x : X) (a : F.obj x) : SchemaElem F :=
  ⟨Functor.elementsMk (F ⋙ FintypeCat.incl) x a⟩

/-- The underlying `Functor.Elements` of `SchemaElem.mk' x a`. -/
@[simp, grind =]
theorem mk'_toElements (x : X) (a : F.obj x) :
    (mk' (F := F) x a).toElements = Functor.elementsMk (F ⋙ FintypeCat.incl) x a := rfl

/-- The base object of `SchemaElem.mk' x a` is `x`. -/
@[simp, grind =]
theorem mk'_obj (x : X) (a : F.obj x) : (mk' (F := F) x a).obj = x := rfl

/-- The element value of `SchemaElem.mk' x a` is `a`. -/
@[simp, grind =]
theorem mk'_val (x : X) (a : F.obj x) : (mk' (F := F) x a).val = a := rfl

/-- Eta rule reconstructing a `SchemaElem F` from its `obj` and `val`. -/
@[simp]
theorem mk'_obj_val (e : SchemaElem F) : mk' e.obj e.val = e := rfl

/-- Extensionality for `SchemaElem F` via base equality and transported value equality. -/
theorem ext' {e₁ e₂ : SchemaElem F} (h₁ : e₁.obj = e₂.obj)
    (h₂ : F.map (eqToHom h₁) e₁.val = e₂.val) : e₁ = e₂ :=
  SchemaElem.ext (Functor.Elements.ext _ _ h₁ h₂)

/-- The schema partial order on `SchemaElem F`: `e₁ ≤ e₂` holds iff there is an arrow `e₁.obj ≤
e₂.obj` whose action under `F` maps `e₁.val` to `e₂.val`. -/
instance instPartialOrder (F : X ⥤ FintypeCat.{u}) : PartialOrder (SchemaElem F) where
  le e₁ e₂ := ∃ h : e₁.obj ≤ e₂.obj, F.map (homOfLE h) e₁.val = e₂.val
  le_refl e := ⟨le_rfl, by simp⟩
  le_trans e₁ e₂ e₃ h₁₂ h₂₃ := by
    obtain ⟨h₁, hv₁⟩ := h₁₂
    obtain ⟨h₂, hv₂⟩ := h₂₃
    refine ⟨h₁.trans h₂, ?_⟩
    rw [← homOfLE_comp h₁ h₂, Functor.map_comp, FintypeCat.comp_apply, hv₁, hv₂]
  le_antisymm e₁ e₂ h₁₂ h₂₁ := by
    obtain ⟨h₁, hv₁⟩ := h₁₂
    obtain ⟨h₂, _⟩ := h₂₁
    have hobj : e₁.obj = e₂.obj := le_antisymm h₁ h₂
    refine ext' hobj ?_
    rwa [Subsingleton.elim (eqToHom hobj) (homOfLE h₁)]

/-- Characterization of the partial order on `SchemaElem F`. -/
@[simp, grind =]
theorem le_iff {e₁ e₂ : SchemaElem F} :
    e₁ ≤ e₂ ↔ ∃ h : e₁.obj ≤ e₂.obj, F.map (homOfLE h) e₁.val = e₂.val :=
  Iff.rfl

/-- `SchemaElem F` is finite because `X` and every `F.obj x` are finite. -/
instance instFinite (F : X ⥤ FintypeCat.{u}) : Finite (SchemaElem F) :=
  Finite.of_injective (fun e : SchemaElem F ↦ (⟨e.obj, e.val⟩ : Σ x : X, F.obj x))
    fun e₁ e₂ h ↦ by
      cases e₁ with
      | mk t₁ =>
        cases t₁ with
        | mk v₁ =>
          cases e₂ with
          | mk t₂ =>
            cases t₂ with
            | mk v₂ =>
              simp only [obj, val, Sigma.mk.inj_iff] at h
              obtain ⟨rfl, hv⟩ := h
              rw [heq_iff_eq] at hv
              subst hv
              rfl

/-- Canonical bijection between `SchemaElem F` and `(F ⋙ FintypeCat.incl).Elements`. -/
@[expose] def equivElements (F : X ⥤ FintypeCat.{u}) :
    SchemaElem F ≃ (F ⋙ FintypeCat.incl).Elements where
  toFun := SchemaElem.toElements
  invFun := SchemaElem.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward map of `SchemaElem.equivElements`. -/
@[simp, grind =]
theorem equivElements_apply (F : X ⥤ FintypeCat.{u}) (e : SchemaElem F) :
    equivElements F e = e.toElements := rfl

/-- Inverse map of `SchemaElem.equivElements`. -/
@[simp, grind =]
theorem equivElements_symm_apply (F : X ⥤ FintypeCat.{u})
    (e : (F ⋙ FintypeCat.incl).Elements) :
    (equivElements F).symm e = ⟨e⟩ := rfl

/-- Equivalence of categories between the preorder category `SchemaElem F` and Mathlib's
category of elements `(F ⋙ FintypeCat.incl).Elements`. -/
@[expose] def catEquivalence (F : X ⥤ FintypeCat.{u}) :
    SchemaElem F ≌ (F ⋙ FintypeCat.incl).Elements where
  functor :=
    { obj := fun e ↦ e.toElements
      map := fun {e₁ e₂} f ↦
        let hobj : e₁.obj ≤ e₂.obj := let ⟨h, _⟩ := leOfHom f; h
        Functor.Elements.homMk (homOfLE hobj) (let ⟨_, hv⟩ := leOfHom f; hv)
      map_id := fun _ ↦ Functor.Elements.hom_ext (Subsingleton.elim _ _)
      map_comp := fun _ _ ↦ Functor.Elements.hom_ext (Subsingleton.elim _ _) }
  inverse :=
    { obj := SchemaElem.mk
      map := fun f ↦ homOfLE ⟨f.hom.le, f.map_val⟩ }
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    Functor.Elements.hom_ext (Subsingleton.elim _ _)

/-- Object action of the forward functor in `SchemaElem.catEquivalence`. -/
@[simp, grind =]
theorem catEquivalence_functor_obj (F : X ⥤ FintypeCat.{u}) (e : SchemaElem F) :
    (catEquivalence F).functor.obj e = e.toElements := rfl

/-- Object action of the inverse functor in `SchemaElem.catEquivalence`. -/
@[simp, grind =]
theorem catEquivalence_inverse_obj (F : X ⥤ FintypeCat.{u})
    (e : (F ⋙ FintypeCat.incl).Elements) :
    (catEquivalence F).inverse.obj e = ⟨e⟩ := rfl

/-- The projection order homomorphism `SchemaElem F →o X` sending `⟨x, a⟩` to `x`. -/
@[expose] def proj (F : X ⥤ FintypeCat.{u}) : SchemaElem F →o X where
  toFun e := e.obj
  monotone' _ _ h := h.1

/-- Evaluation of `SchemaElem.proj`. -/
@[simp, grind =]
theorem proj_apply (F : X ⥤ FintypeCat.{u}) (e : SchemaElem F) : proj F e = e.obj := rfl

/-- The functor induced by `SchemaElem.proj F` agrees with `(catEquivalence F).functor ⋙
Functor.Elements.π (F ⋙ FintypeCat.incl)`. -/
theorem proj_toFunctor_eq (F : X ⥤ FintypeCat.{u}) :
    (proj F).toFunctor = (catEquivalence F).functor ⋙ Functor.Elements.π (F ⋙ FintypeCat.incl) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

end Basic

end SchemaElem

private theorem isMax_schemaElem_iff {X : SimplicialSchema.{u}} (F : X ⥤ FintypeCat.{u})
    (e : SchemaElem F) : IsMax e ↔ IsAttr X e.obj := by
  refine ⟨fun hmax ↦ ?_, fun hA e' hle ↦ ?_⟩
  · obtain ⟨A, hA, heA⟩ := nonempty_attrs X e.obj
    have he : e ≤ SchemaElem.mk' A (F.map (homOfLE heA) e.val) := ⟨heA, rfl⟩
    have hback : SchemaElem.mk' A (F.map (homOfLE heA) e.val) ≤ e := hmax he
    have hobj : e.obj = A := le_antisymm heA hback.1
    exact hobj ▸ hA
  · obtain ⟨h, hv⟩ := hle
    have hback : e'.obj ≤ e.obj := (isAttr_iff_isMax.mp hA) h
    have hobj : e.obj = e'.obj := le_antisymm h hback
    have heq : e = e' := by
      refine SchemaElem.ext' hobj ?_
      rwa [Subsingleton.elim (eqToHom hobj) (homOfLE h)]
    exact heq ▸ le_rfl

private theorem isBasedPoset_dual_schemaElem {X : SimplicialSchema.{u}}
    {F : X ⥤ FintypeCat.{u}} (hF : IsRelationalInstance F) :
    IsBasedPoset {z : (SchemaElem F)ᵒᵈ | IsAttr X (OrderDual.ofDual z).obj} := by
  let B : Set (SchemaElem F)ᵒᵈ := {z | IsAttr X (OrderDual.ofDual z).obj}
  refine ⟨fun x' y' ↦ ?_, fun z₁ hz₁ z₂ hz₂ hne hle ↦ ?_, fun x' ↦ ?_⟩
  · obtain ⟨e₁, rfl⟩ := OrderDual.toDual.surjective x'
    obtain ⟨e₂, rfl⟩ := OrderDual.toDual.surjective y'
    refine ⟨fun h z ⟨hzB, hzx⟩ ↦ ⟨hzB, hzx.trans h⟩, fun hsub ↦ ?_⟩
    have hattrs : attrs X e₁.obj ⊆ attrs X e₂.obj := by
      intro A hA
      obtain ⟨hA_attr, he₁A⟩ := mem_attrs.mp hA
      let a := SchemaElem.mk' (F := F) A (F.map (homOfLE he₁A) e₁.val)
      have ha_sub : OrderDual.toDual a ∈ {z ∈ B | z ≤ OrderDual.toDual e₁} :=
        ⟨hA_attr, ⟨he₁A, rfl⟩⟩
      have he₂a : e₂ ≤ a := OrderDual.toDual_le_toDual.mp (hsub ha_sub).2
      exact mem_attrs.mpr ⟨hA_attr, he₂a.1⟩
    have h₂₁ : e₂.obj ≤ e₁.obj := (le_iff_attrs_subset X).mpr hattrs
    refine ⟨h₂₁, ?_⟩
    refine hF e₁.obj (F.map (homOfLE h₂₁) e₂.val) e₁.val fun A hA he₁A ↦ ?_
    let a := SchemaElem.mk' (F := F) A (F.map (homOfLE he₁A) e₁.val)
    have ha_sub : OrderDual.toDual a ∈ {z ∈ B | z ≤ OrderDual.toDual e₁} :=
      ⟨hA, ⟨he₁A, rfl⟩⟩
    have he₂a : e₂ ≤ a := OrderDual.toDual_le_toDual.mp (hsub ha_sub).2
    obtain ⟨he₂A, hv₂A⟩ := he₂a
    have he₂A' : e₂.obj ≤ A := he₂A
    have hv₂A' : F.map (homOfLE he₂A') e₂.val = F.map (homOfLE he₁A) e₁.val := hv₂A
    rw [← FintypeCat.comp_apply, ← Functor.map_comp, homOfLE_comp h₂₁ he₁A, hv₂A']
  · obtain ⟨e₁, rfl⟩ := OrderDual.toDual.surjective z₁
    obtain ⟨e₂, rfl⟩ := OrderDual.toDual.surjective z₂
    have he₂₁ : e₂ ≤ e₁ := OrderDual.toDual_le_toDual.mp hle
    obtain ⟨h, hv⟩ := he₂₁
    have hback : e₁.obj ≤ e₂.obj := (isAttr_iff_isMax.mp hz₂) h
    have hobj : e₂.obj = e₁.obj := le_antisymm h hback
    apply hne
    congr 1
    refine (SchemaElem.ext' hobj ?_).symm
    rwa [Subsingleton.elim (eqToHom hobj) (homOfLE h)]
  · obtain ⟨e, rfl⟩ := OrderDual.toDual.surjective x'
    obtain ⟨A, hA, heA⟩ := nonempty_attrs X e.obj
    exact ⟨OrderDual.toDual (SchemaElem.mk' A (F.map (homOfLE heA) e.val)), hA, ⟨heA, rfl⟩⟩

/-- **Lemma 1 (simplicial complex equivalence)**: For any functor `F : X ⥤ FintypeCat`, the order
dual `(SchemaElem F)ᵒᵈ` of its elements poset is a finite simplicial complex if and only if `F`
is a relational instance. -/
theorem isSimplicialComplex_dual_elements_iff {X : SimplicialSchema.{u}}
    (F : X ⥤ FintypeCat.{u}) :
    IsSimplicialComplex (SchemaElem F)ᵒᵈ ↔ IsRelationalInstance F := by
  constructor
  · intro hsc
    obtain ⟨B, hB, _⟩ := (isSimplicialComplex_iff (SchemaElem F)ᵒᵈ).mp hsc
    have hB_mem : ∀ e : SchemaElem F, OrderDual.toDual e ∈ B ↔ IsAttr X e.obj := by
      intro e
      rw [hB.mem_basis_iff_minimal, isMin_toDual_iff]
      exact isMax_schemaElem_iff F e
    intro x a b hab
    have hbd : basisDown B (OrderDual.toDual (SchemaElem.mk' (F := F) x a)) =
        basisDown B (OrderDual.toDual (SchemaElem.mk' (F := F) x b)) := by
      ext z
      obtain ⟨c, rfl⟩ := OrderDual.toDual.surjective z
      simp only [mem_basisDown, OrderDual.toDual_le_toDual, hB_mem c]
      refine and_congr_right fun hcA ↦ ?_
      refine ⟨fun ⟨hxc, hv⟩ ↦ ⟨hxc, ?_⟩, fun ⟨hxc, hv⟩ ↦ ⟨hxc, ?_⟩⟩
      · exact (hab c.obj hcA hxc).symm.trans hv
      · exact (hab c.obj hcA hxc).trans hv
    have heq : SchemaElem.mk' (F := F) x a = SchemaElem.mk' (F := F) x b :=
      OrderDual.toDual.injective (hB.eq_iff_basisDown_eq.mpr hbd)
    have hle : SchemaElem.mk' (F := F) x a ≤ SchemaElem.mk' (F := F) x b := le_of_eq heq
    obtain ⟨h, hv⟩ := hle
    change F.map (𝟙 x) a = b at hv
    rwa [CategoryTheory.Functor.map_id, FintypeCat.id_apply] at hv
  · intro hF
    let B : Set (SchemaElem F)ᵒᵈ := {z | IsAttr X (OrderDual.ofDual z).obj}
    refine ⟨⟨B, isBasedPoset_dual_schemaElem hF, fun x' Y hYne hYx ↦ ?_⟩⟩
    obtain ⟨e, rfl⟩ := OrderDual.toDual.surjective x'
    let YX : Set X := (fun z : (SchemaElem F)ᵒᵈ ↦ (OrderDual.ofDual z).obj) '' Y
    have hYXne : YX.Nonempty := hYne.image _
    have hYXsub : YX ⊆ attrs X e.obj := by
      rintro _ ⟨z, hzY, rfl⟩
      obtain ⟨hzB, hze⟩ := hYx hzY
      have hez : e ≤ OrderDual.ofDual z := OrderDual.toDual_le_toDual.mp hze
      exact mem_attrs.mpr ⟨hzB, hez.1⟩
    obtain ⟨y, hy, -⟩ := existsUnique_of_nonempty_subset_attrs hYXne hYXsub
    have hey : e.obj ≤ y := (le_iff_attrs_subset X).mpr (hy ▸ hYXsub)
    let ey := SchemaElem.mk' (F := F) y (F.map (homOfLE hey) e.val)
    refine ⟨OrderDual.toDual ey, ?_⟩
    ext z
    obtain ⟨c, rfl⟩ := OrderDual.toDual.surjective z
    simp only [Set.mem_sep_iff, OrderDual.toDual_le_toDual]
    constructor
    · rintro ⟨hcA, heyc⟩
      have hcy : c.obj ∈ attrs X y := mem_attrs.mpr ⟨hcA, heyc.1⟩
      rw [hy] at hcy
      obtain ⟨z₀, hz₀Y, hz₀obj⟩ := hcy
      obtain ⟨c₀, rfl⟩ := OrderDual.toDual.surjective z₀
      have hec₀ : e ≤ c₀ := OrderDual.toDual_le_toDual.mp (hYx hz₀Y).2
      have heey : e ≤ ey := ⟨hey, rfl⟩
      have hec : e ≤ c := heey.trans heyc
      obtain ⟨h₀, hv₀⟩ := hec₀
      obtain ⟨hc, hvc⟩ := hec
      have hc₀obj : c₀.obj = c.obj := hz₀obj
      have hcc₀ : c₀ = c := by
        refine SchemaElem.ext' hc₀obj ?_
        have hcomp : homOfLE h₀ ≫ eqToHom hc₀obj = homOfLE hc := Subsingleton.elim _ _
        rw [← hv₀, ← FintypeCat.comp_apply, ← Functor.map_comp, hcomp, hvc]
      exact hcc₀ ▸ hz₀Y
    · intro hcY
      have hcB : OrderDual.toDual c ∈ B := (hYx hcY).1
      have hec : e ≤ c := OrderDual.toDual_le_toDual.mp (hYx hcY).2
      obtain ⟨h₁, hv₁⟩ := hec
      have hcYX : c.obj ∈ attrs X y := by
        rw [hy]
        exact ⟨OrderDual.toDual c, hcY, rfl⟩
      have hyc : y ≤ c.obj := (mem_attrs.mp hcYX).2
      refine ⟨hcB, hyc, ?_⟩
      change F.map (homOfLE hyc) (F.map (homOfLE hey) e.val) = c.val
      rw [← FintypeCat.comp_apply, ← Functor.map_comp, homOfLE_comp hey hyc, hv₁]

private theorem isAttr_schemaElem_schema_iff {X : SimplicialSchema.{u}}
    (F : X ⥤ FintypeCat.{u}) (h : IsSimplicialComplex (SchemaElem F)ᵒᵈ) (e : SchemaElem F) :
    IsAttr (⟨SchemaElem F, h⟩ : SimplicialSchema.{u}) e ↔ IsAttr X e.obj := by
  rw [isAttr_iff_isMax (X := ⟨SchemaElem F, h⟩)]
  exact isMax_schemaElem_iff F e

/-- **Definition 3(3)** (`database-model.tex`, Section 2.2, lines 270–271): the induced
simplicial schema $\int_X F$
associated to a relational instance `F : RelCat X`. -/
@[expose, reducible]
def elementsSchema {X : SimplicialSchema.{u}} (F : RelCat X) : SimplicialSchema.{u} where
  carrier := SchemaElem F.obj
  partialOrder := inferInstance
  finite := inferInstance
  isSimplicialComplex_dual := (isSimplicialComplex_dual_elements_iff F.obj).mpr F.property

/-- An element `e : elementsSchema F` is an attribute iff `e.obj` is an attribute of `X`. -/
@[simp, grind =]
theorem isAttr_elementsSchema_iff {X : SimplicialSchema.{u}} {F : RelCat X}
    {e : elementsSchema F} :
    IsAttr (elementsSchema F) e ↔ IsAttr X e.obj :=
  isAttr_schemaElem_schema_iff F.obj (elementsSchema F).isSimplicialComplex_dual e

/-- **Definition 3(3)** (`database-model.tex`, Section 2.2, lines 270–271): the canonical
projection morphism
$p : \int_X F \to X$ from the induced schema of a relational instance `F : RelCat X` to `X`. -/
@[expose] def elementsProj {X : SimplicialSchema.{u}} (F : RelCat X) : elementsSchema F ⟶ X where
  toFun e := e.obj
  monotone' _ _ hle := hle.1
  map_attrs' e := by
    ext A
    simp only [Set.mem_image, mem_attrs]
    constructor
    · rintro ⟨a, ⟨ha, hea⟩, rfl⟩
      rw [isAttr_elementsSchema_iff] at ha
      exact ⟨ha, hea.1⟩
    · rintro ⟨hA, heA⟩
      refine ⟨SchemaElem.mk' A (F.obj.map (homOfLE heA) e.val), ⟨?_, ⟨heA, rfl⟩⟩, rfl⟩
      rw [isAttr_elementsSchema_iff]
      exact hA

/-- Evaluation of `elementsProj`. -/
@[simp, grind =]
theorem elementsProj_apply {X : SimplicialSchema.{u}} (F : RelCat X) (e : elementsSchema F) :
    elementsProj F e = e.obj := rfl

/-- The canonical projection `elementsProj F : elementsSchema F ⟶ X` is a display map. -/
theorem isDisplay_elementsProj {X : SimplicialSchema.{u}} (F : RelCat X) :
    IsDisplay (elementsProj F) := by
  rw [isDisplay_iff_injOn_attrs]
  intro e a₁ ha₁ a₂ ha₂ heq
  have ha₁' : e ≤ a₁ := (mem_attrs.mp ha₁).2
  have ha₂' : e ≤ a₂ := (mem_attrs.mp ha₂).2
  obtain ⟨h₁, hv₁⟩ := ha₁'
  obtain ⟨h₂, hv₂⟩ := ha₂'
  have hobj : a₁.obj = a₂.obj := heq
  refine SchemaElem.ext' hobj ?_
  have hcomp : homOfLE h₁ ≫ eqToHom hobj = homOfLE h₂ := Subsingleton.elim _ _
  rw [← hv₁, ← FintypeCat.comp_apply, ← Functor.map_comp, hcomp, hv₂]

/-- **Lemma 1** (`database-model.tex`,
Section 2.2, lines 260–262; restated in Appendix Part 1 as **Lemma 6**, lines 1228–1234): for any
functor `F : X ⥤ FintypeCat`, `(SchemaElem F)ᵒᵈ` is a simplicial complex and the canonical
projection `e ↦ e.obj` is a display morphism of simplicial schemas if and only if `F` is a
relational instance. -/
theorem elements_isSimplicialSchema_and_display_iff {X : SimplicialSchema.{u}}
    (F : X ⥤ FintypeCat.{u}) :
    (∃ (h : IsSimplicialComplex (SchemaElem F)ᵒᵈ),
      let S : SimplicialSchema.{u} := ⟨SchemaElem F, h⟩;
      ∃ p : S ⟶ X, (∀ e, p e = e.obj) ∧ IsDisplay p) ↔ IsRelationalInstance F := by
  constructor
  · rintro ⟨h, _, _, _⟩
    exact (isSimplicialComplex_dual_elements_iff F).mp h
  · intro hF
    let I : RelCat X := RelCat.mk F hF
    exact ⟨(elementsSchema I).isSimplicialComplex_dual, elementsProj I,
      fun _ ↦ rfl, isDisplay_elementsProj I⟩

/-- Characterization of the attribute set of an element `e : elementsSchema F`. -/
theorem attrs_elementsSchema {X : SimplicialSchema.{u}} (F : RelCat X) (e : elementsSchema F) :
    attrs (elementsSchema F) e = {a : elementsSchema F | IsAttr X a.obj ∧ e ≤ a} := by
  ext a
  rw [mem_attrs, isAttr_elementsSchema_iff, Set.mem_ofPred_eq]

/-- Dimension level `n` of `elementsSchema F` consists of elements `e` whose base `e.obj` lies
in dimension level `n` of `X`. -/
theorem dimLevel_elementsSchema {X : SimplicialSchema.{u}} (F : RelCat X) (n : ℕ) :
    dimLevel (elementsSchema F) n = {e : elementsSchema F | e.obj ∈ dimLevel X n} := by
  ext e
  rw [mem_dimLevel, ← (isDisplay_iff (elementsProj F)).mp (isDisplay_elementsProj F) e,
    elementsProj_apply, Set.mem_ofPred_eq, mem_dimLevel]

/-! ### 3. Terminal instance, full tuples `Trm`, and induced sections -/

/-- **Definition 3(1)** (`database-model.tex`, Section 2.2, lines 264–266): the terminal instance
$1_X$ on a simplicial schema `X`, mapping every object to `PUnit` (canonically isomorphic to
`x ↦ {x}` via `terminalInstanceIsoSingleton`). -/
@[expose] def terminalInstance (X : SimplicialSchema.{u}) : RelCat X :=
  RelCat.mk
    { obj := fun _ ↦ FintypeCat.of PUnit.{u + 1}
      map := fun _ ↦ 𝟙 _ }
    (IsRelationalInstance.of_subsingleton_obj _ fun _ ↦ inferInstance)

/-- Object value of `terminalInstance X`. -/
@[simp]
theorem terminalInstance_obj_obj (X : SimplicialSchema.{u}) (x : X) :
    (terminalInstance X).obj.obj x = FintypeCat.of PUnit.{u + 1} := rfl

/-- Morphism action of `terminalInstance X`. -/
@[simp]
theorem terminalInstance_obj_map (X : SimplicialSchema.{u}) {x y : X} (f : x ⟶ y) :
    (terminalInstance X).obj.map f = 𝟙 (FintypeCat.of PUnit.{u + 1}) := rfl

/-- `terminalInstance X` is indeed terminal in `RelCat X`. -/
instance instUniqueHomTerminalInstance (X : SimplicialSchema.{u}) (I : RelCat X) :
    Unique (I ⟶ terminalInstance X) where
  default := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun _ ↦ PUnit.unit
      naturality := fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }
  uniq _ := RelCat.hom_ext fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦
    @Subsingleton.elim PUnit.{u + 1} inferInstance _ _

/-- Canonical isomorphism between `terminalInstance X` and the singleton-fiber functor
`x ↦ {y : X // y = x}`. -/
@[expose] def terminalInstanceIsoSingleton (X : SimplicialSchema.{u}) :
    terminalInstance X ≅
      RelCat.mk
        { obj := fun x ↦ FintypeCat.of {y : X // y = x}
          map := fun {_ y} _ ↦ FintypeCat.homMk fun _ ↦ ⟨y, rfl⟩
          map_id := fun _ ↦ FintypeCat.hom_ext _ _ fun a ↦ Subtype.ext a.2.symm
          map_comp := fun _ _ ↦ rfl }
        (IsRelationalInstance.of_subsingleton_obj _ fun _ ↦
          ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩) :=
  RelCat.isoMk <|
    NatIso.ofComponents
      (fun x ↦ FintypeCat.equivEquivIso
        { toFun := fun _ ↦ ⟨x, rfl⟩
          invFun := fun _ ↦ PUnit.unit
          left_inv := fun _ ↦ rfl
          right_inv := fun y ↦ Subtype.ext y.2.symm })
      fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl

/-- Forward map of `terminalInstanceIsoSingleton` at `x : X`. -/
theorem terminalInstanceIsoSingleton_hom_app_apply (X : SimplicialSchema.{u}) (x : X)
    (u : PUnit.{u + 1}) :
    (terminalInstanceIsoSingleton X).hom.hom.app x u = ⟨x, rfl⟩ := rfl

/-- Inverse map of `terminalInstanceIsoSingleton` at `x : X`. -/
theorem terminalInstanceIsoSingleton_inv_app_apply (X : SimplicialSchema.{u}) (x : X)
    (y : {y : X // y = x}) :
    (terminalInstanceIsoSingleton X).inv.hom.app x y = PUnit.unit := rfl

/-- **Definition 3(2)** (`database-model.tex`, Section 2.2, lines 268–269): the type `Trm I` of
full tuples of a relational instance `I : RelCat X`, i.e., natural transformations
`terminalInstance X ⟶ I`. -/
@[expose] def Trm {X : SimplicialSchema.{u}} (I : RelCat X) : Type u :=
  (terminalInstance X ⟶ I)

namespace Trm

section Basic

variable {X : SimplicialSchema.{u}} {I : RelCat X}

/-- Evaluate a full tuple `t : Trm I` at `x : X` to obtain an element of `I.obj.obj x`. -/
@[expose] def app (t : Trm I) (x : X) : I.obj.obj x :=
  t.hom.app x PUnit.unit

/-- Construct a full tuple `t : Trm I` from a family of elements `val x : I.obj.obj x`
compatible with all schema projections `x ≤ y`. -/
@[expose] def mk (val : ∀ x : X, I.obj.obj x)
    (nat : ∀ {x y : X} (h : x ≤ y), I.obj.map (homOfLE h) (val x) = val y) : Trm I :=
  ObjectProperty.homMk
    { app := fun x ↦ FintypeCat.homMk fun _ ↦ val x
      naturality := fun {_ _} f ↦ FintypeCat.hom_ext _ _ fun _ ↦ (nat f.le).symm }

/-- Evaluation of `Trm.mk` at `x : X`. -/
@[simp, grind =]
theorem app_mk (val : ∀ x : X, I.obj.obj x)
    (nat : ∀ {x y : X} (h : x ≤ y), I.obj.map (homOfLE h) (val x) = val y) (x : X) :
    (mk val nat).app x = val x := rfl

/-- Naturality of a full tuple along a schema inequality `x ≤ y`. -/
theorem naturality (t : Trm I) {x y : X} (h : x ≤ y) :
    I.obj.map (homOfLE h) (t.app x) = t.app y := by
  let t' : terminalInstance X ⟶ I := t
  exact (FunctorToFintypeCat.naturality _ _ t'.hom (homOfLE h) PUnit.unit).symm

/-- Extensionality for full tuples: two full tuples agreeing at all objects `x : X` are
equal. -/
@[ext]
theorem ext {t₁ t₂ : Trm I} (h : ∀ x : X, t₁.app x = t₂.app x) : t₁ = t₂ := by
  refine RelCat.hom_ext fun x ↦ FintypeCat.hom_ext _ _ fun u ↦ ?_
  cases u
  exact h x

/-- Two full tuples agreeing on all attributes `A` of `X` are equal. -/
theorem ext_on_attr {t₁ t₂ : Trm I} (h : ∀ A : X, IsAttr X A → t₁.app A = t₂.app A) :
    t₁ = t₂ := by
  refine RelCat.ext_on_attr fun A hA ↦ FintypeCat.hom_ext _ _ fun u ↦ ?_
  cases u
  exact h A hA

/-- Equivalence between `Trm I` and morphisms `terminalInstance X ⟶ I` in `RelCat X`. -/
@[expose] def equivHom (I : RelCat X) : Trm I ≃ (terminalInstance X ⟶ I) where
  toFun t := t
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl

/-- Component evaluation of `Trm.equivHom`. -/
theorem equivHom_apply_app (t : Trm I) (x : X) :
    (equivHom I t).hom.app x PUnit.unit = t.app x := rfl

/-- Component evaluation of `(Trm.equivHom I).symm`. -/
@[simp]
theorem equivHom_symm_apply_app (f : terminalInstance X ⟶ I) (x : X) :
    ((equivHom I).symm f).app x = f.hom.app x PUnit.unit := rfl

end Basic

end Trm

/-- **Definition 3(4)** (`database-model.tex`, Section 2.2, lines 272–273): the induced section
$\hat{t} : X \to \int_X I$ of a full tuple `t : Trm I`, mapping `x` to
`SchemaElem.mk' x (t.app x)`. -/
@[expose]
def sectionHom {X : SimplicialSchema.{u}} {I : RelCat X} (t : Trm I) : X ⟶ elementsSchema I where
  toFun x := SchemaElem.mk' x (t.app x)
  monotone' _ _ h := ⟨h, t.naturality h⟩
  map_attrs' x := by
    ext a
    rw [Set.mem_image, mem_attrs, isAttr_elementsSchema_iff, SchemaElem.le_iff]
    constructor
    · rintro ⟨A, hAx, rfl⟩
      rw [mem_attrs] at hAx
      exact ⟨hAx.1, hAx.2, t.naturality hAx.2⟩
    · rintro ⟨haA, hxa, hva⟩
      refine ⟨a.obj, mem_attrs.mpr ⟨haA, hxa⟩, ?_⟩
      refine SchemaElem.ext' rfl ?_
      change I.obj.map (𝟙 a.obj) (t.app a.obj) = a.val
      rw [CategoryTheory.Functor.map_id, FintypeCat.id_apply]
      exact (t.naturality hxa).symm.trans hva

/-- Evaluation of `sectionHom t`. -/
@[simp, grind =]
theorem sectionHom_apply {X : SimplicialSchema.{u}} {I : RelCat X} (t : Trm I) (x : X) :
    sectionHom t x = SchemaElem.mk' x (t.app x) := rfl

/-- Every induced section `sectionHom t : X ⟶ elementsSchema I` is a display morphism. -/
theorem isDisplay_sectionHom {X : SimplicialSchema.{u}} {I : RelCat X} (t : Trm I) :
    IsDisplay (sectionHom t) := by
  rw [isDisplay_iff_injOn_attrs]
  intro x a₁ _ a₂ _ heq
  have hobj : (sectionHom t a₁).obj = (sectionHom t a₂).obj :=
    congrArg SchemaElem.obj heq
  simpa only [sectionHom_apply, SchemaElem.mk'_obj] using hobj

/-- **Lemma 2(1a)** (`database-model.tex`,
Section 2.3, line 451; restated in Appendix Part 1 as **Lemma 7(1)**, line 1239):
the induced section `sectionHom t` is a section of `elementsProj I` (`p ∘ t↑ = id_X`). -/
@[simp]
theorem sectionHom_comp_elementsProj {X : SimplicialSchema.{u}} {I : RelCat X} (t : Trm I) :
    sectionHom t ≫ elementsProj I = 𝟙 X := by
  ext x
  rfl

/-! ### 4. Indexed category `Rel(-) : Sᵒᵖ ⥤ Cat` -/

/-- **Definition 4(1)** (`database-model.tex`, Section 2.3, line 433): substitution (pullback) of
a relational instance `J : RelCat Y` along a schema morphism `f : X ⟶ Y`, written `J[f]` in the
source. -/
@[expose] def substInstance {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y) : RelCat X :=
  RelCat.mk (f.toFunctor ⋙ J.obj) (IsRelationalInstance.comp f J.property)

/-- Underlying functor of `substInstance f J`. -/
@[simp, grind =]
theorem substInstance_obj {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y) :
    (substInstance f J).obj = f.toFunctor ⋙ J.obj := rfl

/-- Strict identity law for instance substitution: `J[𝟙 X] = J`. -/
@[simp]
theorem substInstance_id {X : SimplicialSchema.{u}} (J : RelCat X) :
    substInstance (𝟙 X) J = J := by
  ext1
  rw [substInstance_obj, SimplicialSchemaHom.toFunctor_id, Functor.id_comp]

/-- Strict associativity law for instance substitution: `J[f ≫ g] = J[g][f]`. -/
@[simp]
theorem substInstance_comp {X Y Z : SimplicialSchema.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (J : RelCat Z) :
    substInstance (f ≫ g) J = substInstance f (substInstance g J) := by
  ext1
  rw [substInstance_obj, substInstance_obj, substInstance_obj, SimplicialSchemaHom.toFunctor_comp,
    Functor.assoc]

/-- The pullback functor `Rel(f) : RelCat Y ⥤ RelCat X` induced by a schema morphism
`f : X ⟶ Y`. -/
@[expose]
def substInstanceFunctor {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) : RelCat Y ⥤ RelCat X where
  obj J := substInstance f J
  map α := ObjectProperty.homMk (Functor.whiskerLeft f.toFunctor α.hom)

/-- Object action of `substInstanceFunctor f`. -/
@[simp]
theorem substInstanceFunctor_obj {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y) :
    (substInstanceFunctor f).obj J = substInstance f J := rfl

/-- Morphism action of `substInstanceFunctor f`. -/
@[simp]
theorem substInstanceFunctor_map {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) {J K : RelCat Y}
    (α : J ⟶ K) :
    ((substInstanceFunctor f).map α).hom = Functor.whiskerLeft f.toFunctor α.hom := rfl

/-- Strict functoriality on identities: `Rel(𝟙 X) = 𝟭 (RelCat X)`. -/
@[simp]
theorem substInstanceFunctor_id (X : SimplicialSchema.{u}) :
    substInstanceFunctor (𝟙 X) = 𝟭 (RelCat X) := by
  refine CategoryTheory.Functor.ext (fun J ↦ substInstance_id J) fun J K α ↦ ?_
  ext x a
  simp only [substInstanceFunctor_map, Functor.whiskerLeft_app, SimplicialSchemaHom.toFunctor_obj,
    Functor.id_obj, Functor.id_map, RelCat.comp_app, ObjectProperty.eqToHom_hom, eqToHom_app]
  rfl

/-- Strict functoriality on composition: `Rel(f ≫ g) = Rel(g) ⋙ Rel(f)`. -/
@[simp]
theorem substInstanceFunctor_comp {X Y Z : SimplicialSchema.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    substInstanceFunctor (f ≫ g) = substInstanceFunctor g ⋙ substInstanceFunctor f := by
  refine CategoryTheory.Functor.ext (fun J ↦ substInstance_comp f g J) fun J K α ↦ ?_
  ext x a
  simp only [substInstanceFunctor_map, Functor.whiskerLeft_app, SimplicialSchemaHom.toFunctor_obj,
    Functor.comp_obj, Functor.comp_map, RelCat.comp_app, ObjectProperty.eqToHom_hom, eqToHom_app]
  rfl

/-- The strict contravariant indexed category $\mathrm{Rel}(-) : \mathbb{S}^{\mathrm{op}} \to
\mathbf{Cat}$ sending each simplicial schema `X` to `RelCat X`. -/
@[expose] def relIndexedCat : SimplicialSchema.{u}ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj X := Cat.of (RelCat X.unop)
  map f := (substInstanceFunctor f.unop).toCatHom
  map_id X := by
    ext1
    exact substInstanceFunctor_id X.unop
  map_comp f g := by
    ext1
    exact substInstanceFunctor_comp g.unop f.unop

/-- Object action of `relIndexedCat`. -/
@[simp]
theorem relIndexedCat_obj (X : SimplicialSchema.{u}ᵒᵖ) :
    relIndexedCat.obj X = Cat.of (RelCat X.unop) := rfl

/-- Morphism action of `relIndexedCat`. -/
@[simp]
theorem relIndexedCat_map {X Y : SimplicialSchema.{u}ᵒᵖ} (f : X ⟶ Y) :
    relIndexedCat.map f = (substInstanceFunctor f.unop).toCatHom := rfl

/-! ### 5. Non-vacuity sanity check -/

/-- Non-vacuity sanity check on the standard 2-simplex `Δ_2`: constructs a nontrivial
Boolean-valued relational instance `I : RelCat (simplexSchema 2)` with at least two distinct
full tuples `t₁ ≠ t₂`, verifies display maps `elementsProj I` and `sectionHom t₁`, and exhibits
a 2-dimensional face in `elementsSchema I`. -/
theorem nonempty_relCat_and_elements_simplexSchema :
    ∃ (I : RelCat (simplexSchema 2)) (t₁ t₂ : Trm I),
      t₁ ≠ t₂ ∧
      IsDisplay (elementsProj I) ∧
      IsDisplay (sectionHom t₁) ∧
      ∃ e : elementsSchema I, e ∈ dimLevel (elementsSchema I) 2 := by
  let F : simplexSchema 2 ⥤ FintypeCat.{0} :=
    { obj := fun s ↦ FintypeCat.of (s.1 → Bool)
      map := fun {_ _} f ↦ FintypeCat.homMk fun k i ↦ k ⟨i.1, f.le i.2⟩ }
  have hF : IsRelationalInstance F := by
    intro s a b hab
    funext i
    let A : simplexSchema 2 := ⟨{i.1}, Finset.singleton_nonempty i.1⟩
    have hA : IsAttr (simplexSchema 2) A :=
      isAttr_simplexSchema_iff.mpr ⟨i.1, rfl⟩
    have hsA : s ≤ A := (simplexSchema_le_iff s A).mpr (Finset.singleton_subset_iff.mpr i.2)
    exact congrFun (hab A hA hsA) ⟨i.1, Finset.mem_singleton_self i.1⟩
  let I : RelCat (simplexSchema 2) := RelCat.mk F hF
  let t₁ : Trm I := Trm.mk (fun _ _ ↦ true) fun _ ↦ rfl
  let t₂ : Trm I := Trm.mk (fun _ _ ↦ false) fun _ ↦ rfl
  refine ⟨I, t₁, t₂, ?_, isDisplay_elementsProj I, isDisplay_sectionHom t₁, ?_⟩
  · intro hne
    let s₀ : simplexSchema 2 := ⟨Finset.univ, Finset.univ_nonempty⟩
    have hv := congrFun (congrArg (fun t : Trm I ↦ t.app s₀) hne) ⟨0, Finset.mem_univ 0⟩
    simp only [t₁, t₂] at hv
    exact Bool.noConfusion hv
  · let s₀ : simplexSchema 2 := ⟨Finset.univ, Finset.univ_nonempty⟩
    refine ⟨SchemaElem.mk' s₀ (t₁.app s₀), ?_⟩
    rw [dimLevel_elementsSchema, Set.mem_ofPred_eq, SchemaElem.mk'_obj,
      mem_dimLevel_simplexSchema_iff, Finset.card_univ, Fintype.card_fin]

end Papers.arxiv_1406_6268
