module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v3 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/


public import Papers.arxiv_1406_6268.Instances

/-!
# Substitution, Isomorphism Functoriality, and Tuplification on Simplicial Databases

Formalization of Section 2.3 (lines 428–487) and
Appendix Part 1 (Lemmas 7–8, restating Lemmas 2–3, lines 1236–1268) of Forssell, Gylterud, and
Spivak, *Type theoretical databases* (`arXiv:1406.6268v3`, `database-model.tex`). Dependent
products (`xiProd`, `piProd`) and other type formers (`0`, `1`, `Σ`, `Id`, `+`) live in
`PiOperations.lean` and `TypeFormers.lean`.

## Main declarations

* **Substitution & Lemma 2**: `substTrm`, `genericVar`, `liftHom`, `isDisplay_liftHom`, Lemma 2
  equations (`substTrm_sectionHom_genericVar`, `liftHom_comp_elementsProj`,
  `sectionHom_substTrm_comp_liftHom`, `substTrm_liftHom_genericVar`, `liftHom_comp`,
  `sectionHom_genericVar_comp_liftHom_elementsProj`, `soundness_for_substitution`).
* **Isomorphism functoriality**: `elementsHom`, `elementsIso`, `isDisplay_elementsHom`,
  `isDisplay_elementsIso_hom`, `elementsIso_hom_comp_elementsProj`, `elementsHom_map_trm`,
  `liftIso`.
* **Tuplification & Repaired Lemma 3**: `tupleMap`, `tuplify`, `tuplifyIso`, `tuplifyCong`,
  `isDisplay_iff_bijective_tupleReindex`, `substTuplifyIso`.

## Formalization Notes

1. Section 2.3 (line 437) prints `$p_J : \int_Y J \to X$` for `$\to Y$`.
2. Lemma 3 (line 473; restated in Appendix Part 1 as Lemma 8, line 1261) holds up to bijective
   attribute reindexing and canonical isomorphism `substTuplifyIso` rather than strict literal
   tuple-form equality.
-/

public section

namespace Papers.arxiv_1406_6268

open CategoryTheory

universe u

/-! ### Coherence helpers -/

/-- Canonical morphism `⟨x, a⟩ ⟶ ⟨y, J.obj.map (homOfLE h) a⟩` in `elementsSchema J`. -/
@[expose] def schemaElemHom {X : SimplicialSchema.{u}} (J : RelCat X) {x y : X} (h : x ≤ y)
    (a : J.obj.obj x) :
    (SchemaElem.mk' (F := J.obj) x a : elementsSchema J) ⟶
      SchemaElem.mk' y (J.obj.map (homOfLE h) a) := homOfLE ⟨h, rfl⟩
/-- Rewriting an induced schema along an equality of instances preserves base objects. -/
theorem schemaElem_eqToHom_obj {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (h : J₁ = J₂)
    (e : elementsSchema J₁) : (eqToHom (congrArg elementsSchema h) e).obj = e.obj := by subst h; rfl
/-- Rewriting an induced schema along an equality of instances preserves values heterogeneously. -/
theorem schemaElem_eqToHom_heq {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (h : J₁ = J₂)
    (e : elementsSchema J₁) : HEq (eqToHom (congrArg elementsSchema h) e).val e.val := by
  subst h; rfl
/-- Elements of `SchemaElem F` with equal base objects and heterogeneous-equal values are equal. -/
theorem mk'_eq_of_heq {X : SimplicialSchema.{u}} {F : X ⥤ FintypeCat.{u}} {x₁ x₂ : X}
    (hx : x₁ = x₂) {v₁ : F.obj x₁} {v₂ : F.obj x₂} (hv : HEq v₁ v₂) :
    SchemaElem.mk' (F := F) x₁ v₁ = SchemaElem.mk' x₂ v₂ := by subst hx; cases hv; rfl
/-- General extensionality for `SchemaElem F` without introducing `eqToHom`. -/
theorem schemaElem_ext_of_heq {X : SimplicialSchema.{u}} {F : X ⥤ FintypeCat.{u}}
    {e₁ e₂ : SchemaElem F} (hobj : e₁.obj = e₂.obj) (hval : HEq e₁.val e₂.val) : e₁ = e₂ := by
  rw [← SchemaElem.mk'_obj_val e₁, ← SchemaElem.mk'_obj_val e₂]; exact mk'_eq_of_heq hobj hval

/-- Componentwise isomorphism in `FintypeCat` extracted from `e : J₁ ≅ J₂` in `RelCat X`. -/
@[expose] def relIsoApp {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (e : J₁ ≅ J₂) (x : X) :
    J₁.obj.obj x ≅ J₂.obj.obj x where
  hom := e.hom.hom.app x; inv := e.inv.hom.app x
  hom_inv_id := congrArg (fun α : J₁ ⟶ J₁ ↦ α.hom.app x) e.hom_inv_id
  inv_hom_id := congrArg (fun α : J₂ ⟶ J₂ ↦ α.hom.app x) e.inv_hom_id
/-- Functorial coherence: `F.map (eqToHom h) v = v` when `h : x = x`. -/
theorem rel_map_eqToHom_self {S : Type*} [Category S] (F : S ⥤ FintypeCat.{u}) {x : S}
    (h : x = x) (v : F.obj x) : F.map (eqToHom h) v = v := by
  rw [Subsingleton.elim h rfl, eqToHom_refl]; exact ConcreteCategory.congr_hom (F.map_id x) v
/-- Functorial coherence: `F.map f (F.map g v) = F.map h v` when `g ≫ f = h`. -/
theorem rel_map_comp_eq {S : Type*} [Category S] (F : S ⥤ FintypeCat.{u}) {x y z : S}
    {g : x ⟶ y} {f : y ⟶ z} {h : x ⟶ z} (hcomp : g ≫ f = h) (v : F.obj x) :
    F.map f (F.map g v) = F.map h v := by
  subst hcomp; exact (ConcreteCategory.congr_hom (F.map_comp g f) v).symm
/-- Shared naturality step for eliminators defined via a section-projection equivalence. -/
private theorem isDisplay_of_comp_elementsProj {X Y : SimplicialSchema.{u}}
    {J₁ : RelCat X} {J₂ : RelCat Y} {h : elementsSchema J₁ ⟶ elementsSchema J₂}
    {g : X ⟶ Y} (hg : IsDisplay g) (hcomm : h ≫ elementsProj J₂ = elementsProj J₁ ≫ g) :
    IsDisplay h := by
  rw [isDisplay_iff]; intro e
  have h₁ := (isDisplay_iff (elementsProj J₂)).mp (isDisplay_elementsProj J₂) (h e)
  have h₂ := (isDisplay_iff g).mp hg (elementsProj J₁ e)
  have h₃ := (isDisplay_iff (elementsProj J₁)).mp (isDisplay_elementsProj J₁) e
  have heq : elementsProj J₂ (h e) = g (elementsProj J₁ e) := DFunLike.congr_fun hcomm e
  rw [← h₁, heq, h₂, ← h₃]
private theorem trm_comp_eqToHom_of_heq {X : SimplicialSchema.{u}} {K₁ K₂ : RelCat X}
    (h : K₁ = K₂) (s : Trm K₁) (t : Trm K₂) (happ : ∀ x, HEq (s.app x) (t.app x)) :
    s ≫ eqToHom h = t := by subst h; exact Trm.ext fun x ↦ eq_of_heq (happ x)

/-! ### 1. Substitution operations and Lemma 2 -/

/-- **Definition 4(2)** (`database-model.tex`, Section 2.3, line 435): substitution of a full
tuple `t : Trm J` along a schema morphism `f : X ⟶ Y`. -/
@[expose] def substTrm {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) {J : RelCat Y} (t : Trm J) :
    Trm (substInstance f J) := Trm.mk (fun x ↦ t.app (f x)) fun h ↦ t.naturality (f.monotone h)
@[simp, grind =] theorem substTrm_app {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) {J : RelCat Y}
    (t : Trm J) (x : X) : (substTrm f t).app x = t.app (f x) := rfl
/-- Pointwise identity law for `substTrm`. -/
theorem substTrm_id {X : SimplicialSchema.{u}} {J : RelCat X} (t : Trm J) (x : X) :
    (substTrm (𝟙 X) t).app x = t.app x := rfl
/-- Categorical identity law for `substTrm` in `RelCat X`. -/
theorem substTrm_id_eq {X : SimplicialSchema.{u}} {J : RelCat X} (t : Trm J) :
    substTrm (𝟙 X) t ≫ eqToHom (substInstance_id J) = t :=
  trm_comp_eqToHom_of_heq _ _ _ fun _ ↦ HEq.rfl
/-- **Definition 4(2)** (`database-model.tex`, Section 2.3, line 435): pointwise composition law
`t[f][g] = t[f ∘ g]` for `substTrm`. -/
theorem substTrm_comp {Z X Y : SimplicialSchema.{u}} (g : Z ⟶ X) (f : X ⟶ Y) {J : RelCat Y}
    (t : Trm J) (z : Z) : (substTrm g (substTrm f t)).app z = (substTrm (g ≫ f) t).app z := rfl
/-- Categorical composition law for `substTrm` in `RelCat Z`. -/
theorem substTrm_comp_eq {Z X Y : SimplicialSchema.{u}} (g : Z ⟶ X) (f : X ⟶ Y) {J : RelCat Y}
    (t : Trm J) : substTrm g (substTrm f t) ≫ eqToHom (substInstance_comp g f J).symm =
      substTrm (g ≫ f) t := trm_comp_eqToHom_of_heq _ _ _ fun _ ↦ HEq.rfl
/-- Naturality of `substTrm` with respect to morphisms of relational instances. -/
theorem substTrm_comp_hom {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) {J₁ J₂ : RelCat Y}
    (t : Trm J₁) (α : J₁ ⟶ J₂) :
    substTrm f (t ≫ α) = substTrm f t ≫ (substInstanceFunctor f).map α := Trm.ext fun _ ↦ rfl
/-- **Definition 4(3)** (`database-model.tex`, Section 2.3, line 437): the generic variable
`v_J : Trm (substInstance (elementsProj J) J)`. -/
@[expose] def genericVar {Y : SimplicialSchema.{u}} (J : RelCat Y) :
    Trm (substInstance (elementsProj J) J) := Trm.mk (fun e ↦ e.val) fun h ↦ h.2
@[simp, grind =] theorem genericVar_app {Y : SimplicialSchema.{u}} (J : RelCat Y)
    (e : elementsSchema J) : (genericVar J).app e = e.val := rfl

/-- **Definition 4(4)** (`database-model.tex`, Section 2.3, line 439): the lifted schema morphism
`f̃ : elementsSchema (substInstance f J) ⟶ elementsSchema J`. -/
@[expose] def liftHom {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y) :
    elementsSchema (substInstance f J) ⟶ elementsSchema J where
  toFun e := SchemaElem.mk' (f e.obj) e.val
  monotone' _ _ h := ⟨f.monotone h.1, h.2⟩
  map_attrs' e := by
    ext b; rw [Set.mem_image]; constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_attrs, isAttr_elementsSchema_iff, SchemaElem.le_iff] at ha
      rw [mem_attrs, isAttr_elementsSchema_iff, SchemaElem.le_iff]
      exact ⟨f.map_isAttr ha.1, f.monotone ha.2.1, ha.2.2⟩
    · intro hb; rw [mem_attrs, isAttr_elementsSchema_iff, SchemaElem.le_iff] at hb
      have hmem : b.obj ∈ f '' attrs X e.obj := by
        rw [SimplicialSchemaHom.hom_map_attrs, mem_attrs]; exact ⟨hb.1, hb.2.1⟩
      obtain ⟨A, hAx, hAb⟩ := hmem; have heA : e.obj ≤ A := (mem_attrs.mp hAx).2
      refine ⟨SchemaElem.mk' A ((substInstance f J).obj.map (homOfLE heA) e.val), ?_, ?_⟩
      · rw [mem_attrs, isAttr_elementsSchema_iff, SchemaElem.le_iff]
        exact ⟨(mem_attrs.mp hAx).1, heA, rfl⟩
      · refine SchemaElem.ext' hAb ?_; let v : J.obj.obj (f e.obj) := e.val
        exact (rel_map_comp_eq J.obj (Subsingleton.elim (homOfLE (f.monotone heA) ≫ eqToHom hAb)
          (homOfLE hb.2.1)) v).trans hb.2.2
@[grind =] theorem liftHom_apply {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y)
    (e : elementsSchema (substInstance f J)) : liftHom f J e = SchemaElem.mk' (f e.obj) e.val := rfl
/-- Lifting along a display map yields a display map. -/
theorem isDisplay_liftHom {X Y : SimplicialSchema.{u}} {f : X ⟶ Y} (hf : IsDisplay f)
    (J : RelCat Y) : IsDisplay (liftHom f J) := isDisplay_of_comp_elementsProj hf (by ext e; rfl)
/-- **Lemma 2(1b)** (`database-model.tex`,
Section 2.3, line 451; restated in Appendix Part 1 as **Lemma 7(2)**, line 1241):
`v[t↑] = t` pointwise. -/
theorem substTrm_sectionHom_genericVar {X : SimplicialSchema.{u}} {I : RelCat X} (t : Trm I)
    (x : X) : (substTrm (sectionHom t) (genericVar I)).app x = t.app x := rfl
/-- **Lemma 2(1b) (categorical form)** (`database-model.tex`, Section 2.3, line 451):
`v[t↑] = t` in `RelCat X`. -/
theorem substTrm_sectionHom_genericVar_eq {X : SimplicialSchema.{u}} {I : RelCat X} (t : Trm I) :
    substTrm (sectionHom t) (genericVar I) ≫
        eqToHom (by rw [← substInstance_comp, sectionHom_comp_elementsProj, substInstance_id]) =
      t := trm_comp_eqToHom_of_heq _ _ _ fun _ ↦ HEq.rfl
/-- **Lemma 2(2a)** (`database-model.tex`,
Section 2.3, line 455; restated in Appendix Part 1 as **Lemma 7(3)**, line 1243):
`p ∘ f̃ = f ∘ p`. -/
@[simp] theorem liftHom_comp_elementsProj {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y) :
    liftHom f J ≫ elementsProj J = elementsProj (substInstance f J) ≫ f := by ext e; rfl
/-- **Lemma 2(2b)** (`database-model.tex`,
Section 2.3, line 457; restated in Appendix Part 1 as **Lemma 7(4)**, line 1245):
`f̃ ∘ (t[f])↑ = t↑ ∘ f`. -/
@[simp] theorem sectionHom_substTrm_comp_liftHom {X Y : SimplicialSchema.{u}} (f : X ⟶ Y)
    {J : RelCat Y} (t : Trm J) :
    sectionHom (substTrm f t) ≫ liftHom f J = f ≫ sectionHom t := by ext x; rfl
/-- **Lemma 2(2c)** (`database-model.tex`,
Section 2.3, line 459; restated in Appendix Part 1 as **Lemma 7(5)**, line 1247):
`v_J[f̃] = v_{J[f]}` pointwise. -/
theorem substTrm_liftHom_genericVar {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y)
    (e : elementsSchema (substInstance f J)) :
    (substTrm (liftHom f J) (genericVar J)).app e = (genericVar (substInstance f J)).app e := rfl
/-- **Lemma 2(2c) (categorical form)** (`database-model.tex`, Section 2.3, line 459):
`v_J[f̃] = v_{J[f]}` via `eqToHom`. -/
theorem substTrm_liftHom_genericVar_eq {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y) :
    substTrm (liftHom f J) (genericVar J) ≫ eqToHom (by
      rw [← substInstance_comp, liftHom_comp_elementsProj, substInstance_comp]) =
      genericVar (substInstance f J) := trm_comp_eqToHom_of_heq _ _ _ fun _ ↦ HEq.rfl
/-- **Lemma 2(3) (on constructors)**: `(g ≫ f)~` agrees strictly with `f~ ∘ g~` on `mk'`. -/
theorem liftHom_comp_mk {Z X Y : SimplicialSchema.{u}} (g : Z ⟶ X) (f : X ⟶ Y) (J : RelCat Y)
    (z : Z) (a : J.obj.obj (f (g z))) : liftHom (g ≫ f) J (SchemaElem.mk' z a) =
      liftHom f J (liftHom g (substInstance f J) (SchemaElem.mk' z a)) := rfl
/-- **Lemma 2(3)** (`database-model.tex`,
Section 2.3, line 463; restated in Appendix Part 1 as **Lemma 7(6)**, line 1249):
lifting commutes with composition of schema morphisms. -/
theorem liftHom_comp {Z X Y : SimplicialSchema.{u}} (g : Z ⟶ X) (f : X ⟶ Y) (J : RelCat Y) :
    liftHom (g ≫ f) J = eqToHom (congrArg elementsSchema (substInstance_comp g f J)) ≫
      liftHom g (substInstance f J) ≫ liftHom f J := by
  refine SimplicialSchemaHom.hom_ext fun e ↦ ?_; have h := substInstance_comp g f J
  change SchemaElem.mk' (f (g e.obj)) e.val = SchemaElem.mk' (f (g (eqToHom
    (congrArg elementsSchema h) e).obj)) (eqToHom (congrArg elementsSchema h) e).val
  exact mk'_eq_of_heq (congrArg (g ≫ f) (schemaElem_eqToHom_obj h e).symm)
    (schemaElem_eqToHom_heq h e).symm
/-- **Lemma 2(3) (elementwise)**: lifting commutes with composition at every element `e`. -/
theorem liftHom_comp_apply {Z X Y : SimplicialSchema.{u}} (g : Z ⟶ X) (f : X ⟶ Y) (J : RelCat Y)
    (e : elementsSchema (substInstance (g ≫ f) J)) : liftHom (g ≫ f) J e = liftHom f J
      (liftHom g (substInstance f J) (eqToHom (congrArg elementsSchema
      (substInstance_comp g f J)) e)) := DFunLike.congr_fun (liftHom_comp g f J) e
/-- Identity law for `liftHom`. -/
theorem liftHom_id {X : SimplicialSchema.{u}} (J : RelCat X) :
    liftHom (𝟙 X) J = eqToHom (congrArg elementsSchema (substInstance_id J)) := by
  refine SimplicialSchemaHom.hom_ext fun e ↦ ?_; have h := substInstance_id J
  change SchemaElem.mk' e.obj e.val = SchemaElem.mk' (eqToHom (congrArg elementsSchema h) e).obj
    (eqToHom (congrArg elementsSchema h) e).val
  exact mk'_eq_of_heq (schemaElem_eqToHom_obj h e).symm (schemaElem_eqToHom_heq h e).symm
/-- **Lemma 2(4)** (`database-model.tex`,
Section 2.3, line 465; restated in Appendix Part 1 as **Lemma 7(7)**, line 1251):
`v↑ ≫ p̃ = id`. -/
@[simp] theorem sectionHom_genericVar_comp_liftHom_elementsProj {X : SimplicialSchema.{u}}
    (I : RelCat X) : sectionHom (genericVar I) ≫ liftHom (elementsProj I) I =
      𝟙 (elementsSchema I) := by ext e; rfl

/-- **Lemma 2** (`database-model.tex`, Section 2.3,
lines 446–469; restated in Appendix Part 1 as **Lemma 7**, lines 1236–1258): combined substitution
soundness identities for `elementsProj`, `sectionHom`, `genericVar`, and `liftHom`. -/
theorem soundness_for_substitution :
    (∀ {X : SimplicialSchema.{u}} {I : RelCat X} (t : Trm I),
      sectionHom t ≫ elementsProj I = 𝟙 X ∧
      substTrm (sectionHom t) (genericVar I) ≫
        eqToHom (by rw [← substInstance_comp, sectionHom_comp_elementsProj, substInstance_id]) =
          t) ∧
    (∀ {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y) (t : Trm J),
      liftHom f J ≫ elementsProj J = elementsProj (substInstance f J) ≫ f ∧
      sectionHom (substTrm f t) ≫ liftHom f J = f ≫ sectionHom t ∧
      substTrm (liftHom f J) (genericVar J) ≫ eqToHom (by
        rw [← substInstance_comp, liftHom_comp_elementsProj, substInstance_comp]) =
        genericVar (substInstance f J)) ∧
    (∀ {Z X Y : SimplicialSchema.{u}} (g : Z ⟶ X) (f : X ⟶ Y) (J : RelCat Y),
      liftHom (g ≫ f) J = eqToHom (congrArg elementsSchema (substInstance_comp g f J)) ≫
        liftHom g (substInstance f J) ≫ liftHom f J) ∧
    (∀ {X : SimplicialSchema.{u}} (I : RelCat X),
      sectionHom (genericVar I) ≫ liftHom (elementsProj I) I = 𝟙 (elementsSchema I)) :=
  ⟨fun t ↦ ⟨sectionHom_comp_elementsProj t, substTrm_sectionHom_genericVar_eq t⟩,
   fun f J t ↦ ⟨liftHom_comp_elementsProj f J, sectionHom_substTrm_comp_liftHom f t,
     substTrm_liftHom_genericVar_eq f J⟩,
   fun g f J ↦ liftHom_comp g f J,
   fun I ↦ sectionHom_genericVar_comp_liftHom_elementsProj I⟩

/-! ### 2. Schema and instance isomorphism functoriality -/

/-- Functorial action of `α : J₁ ⟶ J₂` in `RelCat X` on `elementsSchema`. -/
@[expose] def elementsHom {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (α : J₁ ⟶ J₂) :
    elementsSchema J₁ ⟶ elementsSchema J₂ where
  toFun e := SchemaElem.mk' e.obj (α.hom.app e.obj e.val)
  monotone' _ _ h := ⟨h.1, (FunctorToFintypeCat.naturality J₁.obj J₂.obj α.hom (homOfLE h.1)
    _).symm.trans (congrArg (α.hom.app _) h.2)⟩
  map_attrs' e := by
    ext b; rw [Set.mem_image]; constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_attrs, isAttr_elementsSchema_iff, SchemaElem.le_iff] at ha
      rw [mem_attrs, isAttr_elementsSchema_iff, SchemaElem.le_iff]
      exact ⟨ha.1, ha.2.1, (FunctorToFintypeCat.naturality J₁.obj J₂.obj α.hom (homOfLE ha.2.1)
        e.val).symm.trans (congrArg (α.hom.app a.obj) ha.2.2)⟩
    · intro hb; rw [mem_attrs, isAttr_elementsSchema_iff, SchemaElem.le_iff] at hb
      refine ⟨SchemaElem.mk' b.obj (J₁.obj.map (homOfLE hb.2.1) e.val), ?_, ?_⟩
      · rw [mem_attrs, isAttr_elementsSchema_iff, SchemaElem.le_iff]; exact ⟨hb.1, hb.2.1, rfl⟩
      · exact schemaElem_ext_of_heq rfl (heq_of_eq
          ((FunctorToFintypeCat.naturality J₁.obj J₂.obj α.hom (homOfLE hb.2.1) e.val).trans
            hb.2.2))

@[simp, grind =] theorem elementsHom_apply {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    (α : J₁ ⟶ J₂) (e : elementsSchema J₁) :
    elementsHom α e = SchemaElem.mk' e.obj (α.hom.app e.obj e.val) := rfl
@[simp] theorem elementsHom_id {X : SimplicialSchema.{u}} (J : RelCat X) :
    elementsHom (𝟙 J) = 𝟙 (elementsSchema J) := by ext e; rfl
@[simp] theorem elementsHom_comp {X : SimplicialSchema.{u}} {J₁ J₂ J₃ : RelCat X}
    (α : J₁ ⟶ J₂) (β : J₂ ⟶ J₃) :
    elementsHom (α ≫ β) = elementsHom α ≫ elementsHom β := by ext e; rfl
@[simp] theorem elementsHom_comp_elementsProj {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    (α : J₁ ⟶ J₂) : elementsHom α ≫ elementsProj J₂ = elementsProj J₁ := by ext e; rfl
/-- Every `elementsHom α` is a display morphism. -/
theorem isDisplay_elementsHom {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (α : J₁ ⟶ J₂) :
    IsDisplay (elementsHom α) := isDisplay_of_comp_elementsProj (IsDisplay.id X) (by ext e; rfl)
/-- Compatibility of `elementsHom` with `substTrm` of pulled-back full tuples. -/
theorem elementsHom_map_trm {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (α : J₁ ⟶ J₂)
    {I : RelCat X} (t : Trm I) (e : elementsSchema J₁) :
    (substTrm (elementsHom α) (substTrm (elementsProj J₂) t)).app e =
      (substTrm (elementsProj J₁) t).app e := rfl
/-- Compatibility of `elementsHom` with `substTrm` on the generic variable. -/
theorem substTrm_elementsHom_genericVar {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    (α : J₁ ⟶ J₂) (e : elementsSchema J₁) :
    (substTrm (elementsHom α) (genericVar J₂)).app e = α.hom.app e.obj e.val := rfl
/-- Compatibility of `elementsHom` with `sectionHom`. -/
theorem sectionHom_comp_elementsHom {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    (α : J₁ ⟶ J₂) (t : Trm J₁) :
    sectionHom t ≫ elementsHom α = sectionHom (t ≫ α) := by ext x; rfl
/-- Naturality square relating `elementsHom` and `liftHom`. -/
theorem elementsHom_substInstance_comp_liftHom {X Y : SimplicialSchema.{u}} (f : X ⟶ Y)
    {J₁ J₂ : RelCat Y} (α : J₁ ⟶ J₂) :
    elementsHom ((substInstanceFunctor f).map α) ≫ liftHom f J₂ =
      liftHom f J₁ ≫ elementsHom α := by ext e; rfl

/-- Isomorphism `elementsSchema J₁ ≅ elementsSchema J₂` induced by `e : J₁ ≅ J₂` in `RelCat X`. -/
@[expose] def elementsIso {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (e : J₁ ≅ J₂) :
    elementsSchema J₁ ≅ elementsSchema J₂ where
  hom := elementsHom e.hom; inv := elementsHom e.inv
  hom_inv_id := by rw [← elementsHom_comp, e.hom_inv_id, elementsHom_id]
  inv_hom_id := by rw [← elementsHom_comp, e.inv_hom_id, elementsHom_id]
@[simp] theorem elementsIso_hom {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (e : J₁ ≅ J₂) :
    (elementsIso e).hom = elementsHom e.hom := rfl
@[simp] theorem elementsIso_inv {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (e : J₁ ≅ J₂) :
    (elementsIso e).inv = elementsHom e.inv := rfl
/-- The forward morphism of `elementsIso e` is a display morphism. -/
theorem isDisplay_elementsIso_hom {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (e : J₁ ≅ J₂) :
    IsDisplay (elementsIso e).hom := isDisplay_elementsHom e.hom
/-- Compatibility of `(elementsIso e).hom` with `elementsProj`. -/
theorem elementsIso_hom_comp_elementsProj {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    (e : J₁ ≅ J₂) : (elementsIso e).hom ≫ elementsProj J₂ = elementsProj J₁ :=
  elementsHom_comp_elementsProj e.hom

/-- Lifting `e : X ≅ Y` along `J` yields `elementsSchema (J[e.hom]) ≅ elementsSchema J`. -/
@[expose] def liftIso {X Y : SimplicialSchema.{u}} (e : X ≅ Y) (J : RelCat Y) :
    elementsSchema (substInstance e.hom J) ≅ elementsSchema J where
  hom := liftHom e.hom J
  inv := eqToHom (congrArg elementsSchema
      (by rw [← substInstance_comp, e.inv_hom_id, substInstance_id])) ≫
    liftHom e.inv (substInstance e.hom J)
  hom_inv_id := by
    have hJ : J = substInstance e.inv (substInstance e.hom J) := by
      rw [← substInstance_comp, e.inv_hom_id, substInstance_id]
    refine SimplicialSchemaHom.hom_ext fun a ↦ ?_
    let c := eqToHom (congrArg elementsSchema hJ) (liftHom e.hom J a)
    change SchemaElem.mk' (e.inv c.obj) c.val = SchemaElem.mk' a.obj a.val
    refine mk'_eq_of_heq ?_ (schemaElem_eqToHom_heq hJ _)
    rw [schemaElem_eqToHom_obj hJ]; exact DFunLike.congr_fun e.hom_inv_id a.obj
  inv_hom_id := by
    have hJ : J = substInstance e.inv (substInstance e.hom J) := by
      rw [← substInstance_comp, e.inv_hom_id, substInstance_id]
    refine SimplicialSchemaHom.hom_ext fun b ↦ ?_
    let c := eqToHom (congrArg elementsSchema hJ) b
    change SchemaElem.mk' (e.hom (e.inv c.obj)) c.val = SchemaElem.mk' b.obj b.val
    refine mk'_eq_of_heq ?_ (schemaElem_eqToHom_heq hJ b)
    rw [schemaElem_eqToHom_obj hJ b]; exact DFunLike.congr_fun e.inv_hom_id b.obj
@[simp] theorem liftIso_hom {X Y : SimplicialSchema.{u}} (e : X ≅ Y) (J : RelCat Y) :
    (liftIso e J).hom = liftHom e.hom J := rfl
/-- The forward morphism of `liftIso e J` is a display morphism. -/
theorem isDisplay_liftIso_hom {X Y : SimplicialSchema.{u}} (e : X ≅ Y) (J : RelCat Y) :
    IsDisplay (liftIso e J).hom := IsDisplay.of_isIso (liftIso e J).hom
/-- Compatibility of `(liftIso e J).hom` with `elementsProj`. -/
theorem liftIso_hom_comp_elementsProj {X Y : SimplicialSchema.{u}} (e : X ≅ Y) (J : RelCat Y) :
    (liftIso e J).hom ≫ elementsProj J = elementsProj (substInstance e.hom J) ≫ e.hom :=
  liftHom_comp_elementsProj e.hom J
/-- Compatibility of `(liftIso e J).inv` with `elementsProj`. -/
theorem liftIso_inv_comp_elementsProj {X Y : SimplicialSchema.{u}} (e : X ≅ Y) (J : RelCat Y) :
    (liftIso e J).inv ≫ elementsProj (substInstance e.hom J) = elementsProj J ≫ e.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, liftIso_hom_comp_elementsProj, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-! ### 3. Tuplification and Repaired Lemma 3 -/

/-- Canonical projection sending `k : J.obj.obj x` to its attribute tuple. -/
@[expose] def tupleMap {X : SimplicialSchema.{u}} (J : RelCat X) (x : X) (k : J.obj.obj x) :
    (A : attrs X x) → J.obj.obj A.1 := fun A ↦ J.obj.map (homOfLE A.2.2) k
/-- Definitional equation for `tupleMap`. -/
theorem tupleMap_def {X : SimplicialSchema.{u}} (J : RelCat X) (x : X) (k : J.obj.obj x)
    (A : attrs X x) : tupleMap J x k A = J.obj.map (homOfLE A.2.2) k := rfl

/-- Tuplification of a relational instance `J : RelCat X`. -/
@[expose] def tuplify {X : SimplicialSchema.{u}} (J : RelCat X) : RelCat X := RelCat.mk
    { obj := fun x ↦ FintypeCat.of
        {t : (A : attrs X x) → J.obj.obj A.1 // ∃ k : J.obj.obj x, tupleMap J x k = t}
      map := fun {x _} f ↦ FintypeCat.homMk fun t ↦
        ⟨fun A ↦ t.1 ⟨A.1, (le_iff_attrs_subset X).mp f.le A.2⟩,
          let ⟨k, hk⟩ := t.2; ⟨J.obj.map f k, funext fun A ↦ by
            rw [tupleMap_def, ← hk, tupleMap_def]
            exact rel_map_comp_eq J.obj (Subsingleton.elim (f ≫ homOfLE A.2.2)
              (homOfLE (f.le.trans A.2.2))) k⟩⟩
      map_id := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
      map_comp := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }
    (fun _ _ _ hab ↦ Subtype.ext <| funext fun A ↦
      congrFun (congrArg Subtype.val (hab A.1 A.2.1 A.2.2)) ⟨A.1, A.2.1, le_rfl⟩)

/-- Underlying attribute-indexed function of an element of `(tuplify J).obj.obj x`. -/
@[expose, reducible] def tuplifyCoord {X : SimplicialSchema.{u}} {J : RelCat X} {x : X}
    (t : (tuplify J).obj.obj x) (A : attrs X x) : J.obj.obj A.1 :=
  (show {t : (A : attrs X x) → J.obj.obj A.1 // ∃ k : J.obj.obj x, tupleMap J x k = t} from t).1 A
/-- Extensionality for elements of `(tuplify J).obj.obj x`. -/
@[ext] theorem tuplify_ext {X : SimplicialSchema.{u}} {J : RelCat X} {x : X}
    {t₁ t₂ : (tuplify J).obj.obj x} (h : ∀ A, tuplifyCoord t₁ A = tuplifyCoord t₂ A) :
    t₁ = t₂ := Subtype.ext (funext h)
@[simp, grind =] theorem tuplify_obj_map_apply_val {X : SimplicialSchema.{u}} (J : RelCat X)
    {x y : X} (f : x ⟶ y) (t : (tuplify J).obj.obj x) (A : attrs X y) :
    tuplifyCoord ((tuplify J).obj.map f t) A =
      tuplifyCoord t ⟨A.1, (le_iff_attrs_subset X).mp f.le A.2⟩ := rfl

/-- Canonical isomorphism `J ≅ tuplify J` in `RelCat X`. -/
@[expose] noncomputable def tuplifyIso {X : SimplicialSchema.{u}} (J : RelCat X) : J ≅ tuplify J :=
  RelCat.isoMk <| NatIso.ofComponents
    (fun x ↦ FintypeCat.equivEquivIso <| Equiv.ofBijective (fun k ↦ (⟨tupleMap J x k, k, rfl⟩ :
        {t : (A : attrs X x) → J.obj.obj A.1 // ∃ k : J.obj.obj x, tupleMap J x k = t}))
      ⟨fun _ _ h ↦ (isRelationalInstance_iff J.obj).mp J.property x (congrArg Subtype.val h),
        fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩)
    fun {_ _} f ↦ FintypeCat.hom_ext _ _ fun k ↦ tuplify_ext fun A ↦
      rel_map_comp_eq J.obj (Subsingleton.elim (f ≫ homOfLE A.2.2) (homOfLE (f.le.trans A.2.2))) k
@[simp, grind =] theorem tuplifyIso_hom_app_apply_val {X : SimplicialSchema.{u}} (J : RelCat X)
    (x : X) (k : J.obj.obj x) : tuplifyCoord ((tuplifyIso J).hom.hom.app x k) = tupleMap J x k :=
  rfl
@[simp] theorem tupleMap_tuplifyIso_inv {X : SimplicialSchema.{u}} (J : RelCat X) (x : X)
    (t : (tuplify J).obj.obj x) :
    tupleMap J x ((tuplifyIso J).inv.hom.app x t) = tuplifyCoord t :=
  congrArg Subtype.val (FintypeCat.inv_hom_id_apply (relIsoApp (tuplifyIso J) x) t)

/-- Morphism action of `tuplify` on `α : J₁ ⟶ J₂` in `RelCat X`. -/
@[expose] def tuplifyMap {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (α : J₁ ⟶ J₂) :
    tuplify J₁ ⟶ tuplify J₂ := ObjectProperty.homMk
    { app := fun x ↦ FintypeCat.homMk fun t ↦
        (⟨fun A ↦ α.hom.app A.1 (tuplifyCoord t A),
          let ⟨k, hk⟩ := (show {t : (A : attrs X x) → J₁.obj.obj A.1 //
            ∃ k : J₁.obj.obj x, tupleMap J₁ x k = t} from t).2
          ⟨α.hom.app x k, funext fun A ↦ by
            have hkA : tupleMap J₁ x k A = tuplifyCoord t A := congrFun hk A
            rw [tupleMap_def, ← FunctorToFintypeCat.naturality _ _ α.hom (homOfLE A.2.2) k,
              ← hkA, tupleMap_def]⟩⟩ : {t : (A : attrs X x) → J₂.obj.obj A.1 //
              ∃ k : J₂.obj.obj x, tupleMap J₂ x k = t})
      naturality := fun {_ _} _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }
@[simp, grind =] theorem tuplifyMap_app_apply_val {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    (α : J₁ ⟶ J₂) (x : X) (t : (tuplify J₁).obj.obj x) (A : attrs X x) :
    tuplifyCoord ((tuplifyMap α).hom.app x t) A = α.hom.app A.1 (tuplifyCoord t A) := rfl
@[simp] theorem tuplifyMap_id {X : SimplicialSchema.{u}} (J : RelCat X) :
    tuplifyMap (𝟙 J) = 𝟙 (tuplify J) := by ext x t A; rfl
@[simp] theorem tuplifyMap_comp {X : SimplicialSchema.{u}} {J₁ J₂ J₃ : RelCat X}
    (α : J₁ ⟶ J₂) (β : J₂ ⟶ J₃) :
    tuplifyMap (α ≫ β) = tuplifyMap α ≫ tuplifyMap β := by ext x t A; rfl
/-- Naturality of `tuplifyIso` with respect to `tuplifyMap`. -/
theorem tuplifyIso_hom_naturality {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (α : J₁ ⟶ J₂) :
    (tuplifyIso J₁).hom ≫ tuplifyMap α = α ≫ (tuplifyIso J₂).hom := by
  ext x k A
  change α.hom.app A.1 (J₁.obj.map (homOfLE A.2.2) k) =
    J₂.obj.map (homOfLE A.2.2) (α.hom.app x k)
  exact FunctorToFintypeCat.naturality _ _ α.hom (homOfLE A.2.2) k
/-- Congruence of `tuplify` along an isomorphism `e : J₁ ≅ J₂` in `RelCat X`. -/
@[expose] def tuplifyCong {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (e : J₁ ≅ J₂) :
    tuplify J₁ ≅ tuplify J₂ where
  hom := tuplifyMap e.hom; inv := tuplifyMap e.inv
  hom_inv_id := by rw [← tuplifyMap_comp, e.hom_inv_id, tuplifyMap_id]
  inv_hom_id := by rw [← tuplifyMap_comp, e.inv_hom_id, tuplifyMap_id]
@[simp] theorem tuplifyCong_hom {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (e : J₁ ≅ J₂) :
    (tuplifyCong e).hom = tuplifyMap e.hom := rfl
/-- **Repaired Lemma 3** (`database-model.tex`,
Section 2.3, lines 473–481; restated in Appendix Part 1 as **Lemma 8**, lines 1261–1266):
`f : X ⟶ Y` is display iff tuple reindexing along `f` is bijective. -/
theorem isDisplay_iff_bijective_tupleReindex {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) :
    IsDisplay f ↔
      ∀ (J : RelCat Y) (x : X), Function.Bijective
        (fun (t : (B : attrs Y (f x)) → J.obj.obj B.1) (A : attrs X x) ↦ t ⟨f A.1, by
          rw [← SimplicialSchemaHom.hom_map_attrs]; exact Set.mem_image_of_mem f A.2⟩) := by
  constructor
  · intro hf J x; let e := hf.attrsEquiv x
    refine ⟨fun t₁ t₂ ht ↦ funext fun B ↦ ?_, fun u ↦ ?_⟩
    · have he := congrFun ht (e.symm B); change t₁ (e (e.symm B)) = t₂ (e (e.symm B)) at he
      rwa [e.apply_symm_apply] at he
    · refine ⟨fun B ↦ J.obj.map (eqToHom (congrArg Subtype.val (e.apply_symm_apply B)))
        (u (e.symm B)), funext fun A ↦ ?_⟩
      have hsub : ∀ {A₁ A₂ : attrs X x} (h : A₁ = A₂) (h' : f A₁.1 = f A₂.1),
          J.obj.map (eqToHom h') (u A₁) = u A₂ := by rintro A₁ _ rfl _; simp
      exact hsub (e.symm_apply_apply A) _
  · intro hbij
    classical
    rw [isDisplay_iff_injOn_attrs]; intro x A₁ hA₁ A₂ hA₂ heq; by_contra hne
    let Bconst : RelCat Y :=
      RelCat.mk { obj := fun _ ↦ FintypeCat.of (ULift.{u} Bool), map := fun _ ↦ 𝟙 _ }
        (fun y _ _ hab ↦ by obtain ⟨B, hB, hyB⟩ := nonempty_attrs Y y; exact hab B hB hyB)
    let u : (A : attrs X x) → Bconst.obj.obj (f A.1) :=
      fun A ↦ if A.1 = A₁ then ULift.up true else ULift.up false
    obtain ⟨t, ht⟩ := (hbij Bconst x).2 u
    have hB : (⟨f A₁, by
        rw [← SimplicialSchemaHom.hom_map_attrs]; exact Set.mem_image_of_mem f hA₁⟩ :
        attrs Y (f x)) = ⟨f A₂, by
        rw [← SimplicialSchemaHom.hom_map_attrs]; exact Set.mem_image_of_mem f hA₂⟩ :=
      Subtype.ext heq
    have hu : u ⟨A₁, hA₁⟩ = u ⟨A₂, hA₂⟩ :=
      (congrFun ht ⟨A₁, hA₁⟩).symm.trans ((congrArg t hB).trans (congrFun ht ⟨A₂, hA₂⟩))
    simp only [u, ↓reduceIte, Ne.symm hne] at hu; exact Bool.noConfusion (congrArg ULift.down hu)

/-- **Repaired Lemma 3 / Lemma 8** (`database-model.tex`, lines 473–481, 1261–1266): canonical
isomorphism `substInstance f (tuplify J) ≅ tuplify (substInstance f J)` for a display map
`f : X ⟶ Y`. -/
@[expose]
noncomputable def substTuplifyIso {X Y : SimplicialSchema.{u}} {f : X ⟶ Y} (hf : IsDisplay f)
    (J : RelCat Y) : substInstance f (tuplify J) ≅ tuplify (substInstance f J) :=
  RelCat.isoMk <| NatIso.ofComponents
    (fun x ↦ let e := hf.attrsEquiv x; FintypeCat.equivEquivIso
      { toFun := fun t ↦ (⟨fun A ↦ tuplifyCoord t (e A),
          let ⟨k, hk⟩ := (show {t : (B : attrs Y (f x)) → J.obj.obj B.1 //
            ∃ k : J.obj.obj (f x), tupleMap J (f x) k = t} from t).2
          ⟨k, funext fun A ↦ (by rfl : tupleMap (substInstance f J) x k A =
            J.obj.map (homOfLE (e A).2.2) k).trans (congrFun hk (e A))⟩⟩ :
          {s : (A : attrs X x) → J.obj.obj (f A.1) //
            ∃ k : (substInstance f J).obj.obj x, tupleMap (substInstance f J) x k = s})
        invFun := fun s ↦ (⟨fun B ↦ J.obj.map (eqToHom (congrArg Subtype.val
            (e.apply_symm_apply B))) (tuplifyCoord s (e.symm B)),
          let ⟨k, hk⟩ := (show {s : (A : attrs X x) → J.obj.obj (f A.1) //
            ∃ k : (substInstance f J).obj.obj x, tupleMap (substInstance f J) x k = s} from s).2
          ⟨k, funext fun B ↦ by
            let k' : J.obj.obj (f x) := k; have hA : x ≤ (e.symm B).1 := (e.symm B).2.2
            have h := congrFun hk (e.symm B)
            have hmap := rel_map_comp_eq J.obj (Subsingleton.elim (homOfLE (f.monotone hA) ≫
              eqToHom (congrArg Subtype.val (e.apply_symm_apply B))) (homOfLE B.2.2)) k'
            exact hmap.symm.trans (congrArg (J.obj.map (eqToHom _)) h)⟩⟩ :
          {t : (B : attrs Y (f x)) → J.obj.obj B.1 //
            ∃ k : J.obj.obj (f x), tupleMap J (f x) k = t})
        left_inv := fun t ↦ Subtype.ext <| funext fun B ↦ by
          let t' : (B' : attrs Y (f x)) → J.obj.obj B'.1 := tuplifyCoord t
          have hsub : ∀ {B₁ B₂ : attrs Y (f x)} (h : B₁ = B₂) (h' : B₁.1 = B₂.1),
              J.obj.map (eqToHom h') (t' B₁) = t' B₂ := by rintro B₁ _ rfl _; simp
          exact hsub (e.apply_symm_apply B) _
        right_inv := fun s ↦ Subtype.ext <| funext fun A ↦ by
          let s' : (A' : attrs X x) → J.obj.obj (f A'.1) := tuplifyCoord s
          have hsub : ∀ {A₁ A₂ : attrs X x} (h : A₁ = A₂) (h' : f A₁.1 = f A₂.1),
              J.obj.map (eqToHom h') (s' A₁) = s' A₂ := by rintro A₁ _ rfl _; simp
          exact hsub (e.symm_apply_apply A) _ })
    fun {_ _} _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
@[grind =] theorem substTuplifyIso_hom_app_apply_val {X Y : SimplicialSchema.{u}}
    {f : X ⟶ Y} (hf : IsDisplay f) (J : RelCat Y) (x : X)
    (t : (substInstance f (tuplify J)).obj.obj x) (A : attrs X x) :
    tuplifyCoord ((substTuplifyIso hf J).hom.hom.app x t) A =
      tuplifyCoord t ⟨f A.1, by
        rw [SimplicialSchemaHom.toFunctor_obj, ← SimplicialSchemaHom.hom_map_attrs]
        exact Set.mem_image_of_mem f A.2⟩ := rfl
/-- Compatibility of `substTuplifyIso` with `tuplifyIso`. -/
theorem substTuplifyIso_comp_tuplifyIso {X Y : SimplicialSchema.{u}} {f : X ⟶ Y}
    (hf : IsDisplay f) (J : RelCat Y) :
    (substInstanceFunctor f).map (tuplifyIso J).hom ≫ (substTuplifyIso hf J).hom =
      (tuplifyIso (substInstance f J)).hom := by ext x k A; rfl


end Papers.arxiv_1406_6268
