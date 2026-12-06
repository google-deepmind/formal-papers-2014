module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v1 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1406_6268.TypeFormers

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Pairing

/-!
# Canonical Attribute/Fiber Encodings and Coherence Algebra

Canonical natural-number attribute and fiber encodings (`SEnc`, `REnc`), schema and relation
coherence (`SC`, `RC`, `RO`, `TC`, `SL`, `TL`), encoded constructors (`dSE`, `eSE`, `piR`, `sgR`,
`idR`, `smR`, `zrR`, `tmR`), eliminator context abbreviations (`sgL`, `idL`, `slL`, `slR`, `SgC`,
`IdC`, `IlC`, `IrC`), and term-level coherence lemmas supporting `Interpretation.lean`.

## Main declarations

* **Coherence algebra**: `SEnc`, `REnc`, `PresS`, `SC`, `sIso`, `subE`, `PresR`, `RC`, `rIso`,
  `RO`, `roIso`, `TC`, `SL`, `TL`.
* **Encoded constructors & eliminator contexts**: `dSE`, `eSE`, `piR`, `sgR`, `idSE`, `idR`,
  `smR`, `zrR`, `tmR`, `sgL`, `idL`, `slL`, `slR`, `SgC`, `sgE`, `IdC`, `idE`, `IlC`, `ilE`,
  `IrC`, `irE`.
* **Coherence lemmas**: `elCoh`, `piRCoh`, `sgRCoh`, `smRCoh`, `zrRCoh`, `tmRCoh`, `idREncCoh`,
  `elProj`, `secTC`, `liftComm`, `substTC`, `varTC`, `lamTC`, `appTC`, `pairTC`, `recSigTC`,
  `reflTC`, `recIdTC`, `inlTC`, `inrTC`, `recSumTC`, `recZeroTC`, `starTC`, `recOneTC`.
-/

public section

namespace Papers.arxiv_1406_6268.TypeTheory

open Papers.arxiv_1406_6268 CategoryTheory

/-! ### 1. Canonical value encoding and coherence algebra -/

private abbrev Sch := SimplicialSchema.{0}
private abbrev El {X : Sch} (J : RelCat X) := elementsSchema J
private abbrev subI {X Y : Sch} (f : X ⟶ Y) (J : RelCat Y) := substInstance f J
private abbrev proj {X : Sch} (J : RelCat X) := elementsProj J
private abbrev sec {X : Sch} {I : RelCat X} (t : Trm I) := sectionHom t
private abbrev mk' {X : Sch} {F : X ⥤ FintypeCat.{0}} (x : X) (a : F.obj x) :=
  SchemaElem.mk' x a
private abbrev elExt := @schemaElem_ext_of_heq.{0}
private noncomputable abbrev piEv := @piProdAttrEquiv.{0}
private abbrev siCmp := @substInstance_comp.{0}
private abbrev ae {X : Sch} {J : RelCat X} {e : El J} : IsAttr (El J) e ↔ IsAttr X e.obj :=
  isAttr_elementsSchema_iff

/-- Canonical injective natural-number encoding of the attributes of a simplicial schema. -/
structure SEnc (X : SimplicialSchema.{0}) where
  /-- Injection assigning a canonical natural-number code to each attribute of `X`. -/
  enc : {x : X // IsAttr X x} → ℕ
  /-- Injectivity of the attribute code assignment. -/
  inj : Function.Injective enc

/-- Extract object equality from equal `SEnc` attribute codes. -/
theorem sEncInj {X : SimplicialSchema.{0}} (e : SEnc X) {x₁ x₂ : X} (h₁ : IsAttr X x₁)
    (h₂ : IsAttr X x₂) (h : e.enc ⟨x₁, h₁⟩ = e.enc ⟨x₂, h₂⟩) : x₁ = x₂ :=
  congrArg Subtype.val (e.inj h)

/-- Predicate stating that a schema morphism preserves canonical attribute codes. -/
@[expose] def PresS {X Y : SimplicialSchema.{0}} (eX : SEnc X) (eY : SEnc Y) (f : X ⟶ Y) : Prop :=
  ∀ (A : X) (hA : IsAttr X A), eY.enc ⟨f A, f.map_isAttr hA⟩ = eX.enc ⟨A, hA⟩

/-- Schema morphisms inducing equal `SEnc` attribute codes on `Y` are equal. -/
theorem extAttrEnc {X Y : SimplicialSchema.{0}} (eY : SEnc Y) {f g : X ⟶ Y}
    (h : ∀ (x : X) (hx : IsAttr X x),
      eY.enc ⟨f x, f.map_isAttr hx⟩ = eY.enc ⟨g x, g.map_isAttr hx⟩) : f = g :=
  SimplicialSchemaHom.ext_on_attr fun x hx ↦ sEncInj eY (f.map_isAttr hx) _ (h x hx)

/-- Uniqueness of code-preserving schema morphisms between `eX` and `eY`. -/
theorem presSExt {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} {f g : X ⟶ Y}
    (hf : PresS eX eY f) (hg : PresS eX eY g) : f = g :=
  extAttrEnc eY fun A hA ↦ (hf A hA).trans (hg A hA).symm

/-- Identity schema morphism preserves any attribute encoding. -/
theorem presSId {X : SimplicialSchema.{0}} (eX : SEnc X) : PresS eX eX (𝟙 X) := by
  let _ := eX.enc; exact fun _ _ ↦ rfl

/-- Composition of code-preserving schema morphisms preserves attribute codes. -/
theorem presSCmp {X Y Z : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} {eZ : SEnc Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : PresS eX eY f) (hg : PresS eY eZ g) :
    PresS eX eZ (f ≫ g) :=
  fun A hA ↦ (hg (f A) (f.map_isAttr hA)).trans (hf A hA)

/-- The inverse of a code-preserving schema isomorphism also preserves attribute codes. -/
theorem presSInv {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (e : X ≅ Y)
    (he : PresS eX eY e.hom) : PresS eY eX e.inv := fun B hB ↦ by
  refine (he (e.inv B) (e.inv.map_isAttr hB)).symm.trans ?_
  congr 1; exact Subtype.ext (DFunLike.congr_fun e.inv_hom_id B)

/-- Existence of a code-preserving isomorphism between two encoded schemas. -/
@[expose] def SC {X Y : SimplicialSchema.{0}} (eX : SEnc X) (eY : SEnc Y) : Prop :=
  ∃ e : X ≅ Y, PresS eX eY e.hom

/-- Chosen code-preserving schema isomorphism witnessing `SC eX eY`. -/
@[expose] noncomputable def sIso {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y}
    (h : SC eX eY) : X ≅ Y := Classical.choose h

/-- The chosen isomorphism `sIso h` preserves attribute codes. -/
theorem sPres {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (h : SC eX eY) :
    PresS eX eY (sIso h).hom := Classical.choose_spec h

/-- Any code-preserving morphism `f : X ⟶ Y` equals `(sIso h).hom`. -/
theorem sUniq {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (h : SC eX eY)
    {f : X ⟶ Y} (hf : PresS eX eY f) : f = (sIso h).hom := presSExt hf (sPres h)

/-- Reflexivity of schema code equivalence `SC`. -/
theorem scRf {X : SimplicialSchema.{0}} (eX : SEnc X) : SC eX eX := ⟨Iso.refl X, presSId eX⟩

/-- Symmetry of schema code equivalence `SC`. -/
theorem scSy {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (h : SC eX eY) :
    SC eY eX := ⟨(sIso h).symm, presSInv (sIso h) (sPres h)⟩

/-- Transitivity of schema code equivalence `SC`. -/
theorem scTr {X Y Z : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} {eZ : SEnc Z}
    (h₁ : SC eX eY) (h₂ : SC eY eZ) : SC eX eZ :=
  ⟨sIso h₁ ≪≫ sIso h₂, presSCmp (sPres h₁) (sPres h₂)⟩

/-- The forward morphism of `sIso (scRf eX)` is the identity morphism. -/
theorem sIso_scRf {X : SimplicialSchema.{0}} (eX : SEnc X) :
    (sIso (scRf eX)).hom = 𝟙 X := (sUniq (scRf eX) (presSId eX)).symm

/-- The forward morphism of `sIso (scSy h)` equals `(sIso h).inv`. -/
theorem sIso_scSy {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (h : SC eX eY) :
    (sIso (scSy h)).hom = (sIso h).inv :=
  (sUniq (scSy h) (presSInv (sIso h) (sPres h))).symm

/-- The forward morphism of `sIso (scTr h₁ h₂)` equals `(sIso h₁).hom ≫ (sIso h₂).hom`. -/
theorem sIso_scTr {X Y Z : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} {eZ : SEnc Z}
    (h₁ : SC eX eY) (h₂ : SC eY eZ) :
    (sIso (scTr h₁ h₂)).hom = (sIso h₁).hom ≫ (sIso h₂).hom :=
  (sUniq (scTr h₁ h₂) (presSCmp (sPres h₁) (sPres h₂))).symm

/-- Canonical injective natural-number encoding on the attribute fibers of `J : RelCat X`. -/
structure REnc {X : SimplicialSchema.{0}} (J : RelCat X) where
  /-- Injection assigning a natural-number code to each element of `J.obj.obj A` at an attribute
  `A`. -/
  enc : ∀ {A : X}, IsAttr X A → J.obj.obj A → ℕ
  /-- Injectivity of the fiber code assignment at every attribute `A`. -/
  inj : ∀ {A : X} (hA : IsAttr X A), Function.Injective (enc hA)

/-- Equal heterogeneous attribute-fiber elements under equal base attributes have equal `REnc`
codes. -/
theorem reEq {X : SimplicialSchema.{0}} {K : RelCat X} (eK : REnc K) {a b : X}
    (ha : IsAttr X a) (hb : IsAttr X b) (hab : a = b) {u : K.obj.obj a} {v : K.obj.obj b}
    (huv : HEq u v) : eK.enc ha u = eK.enc hb v := by
  let _ := eK.enc ha u; subst hab; cases huv; rfl

private theorem reMEq {X : Sch} {K : RelCat X} (eK : REnc K) {a b : X} (hab : a = b)
    (ha : IsAttr X a) (hb : IsAttr X b) (u : K.obj.obj a) :
    eK.enc hb (K.obj.map (eqToHom hab) u) = eK.enc ha u := by
  subst hab; rw [rel_map_eqToHom_self]

/-- Pullback of a relational-instance fiber encoding along a schema morphism `f : X ⟶ Y`. -/
@[expose] def subE {X Y : SimplicialSchema.{0}} (f : X ⟶ Y) {J : RelCat Y} (eJ : REnc J) :
    REnc (substInstance f J) :=
  ⟨fun hA v ↦ eJ.enc (f.map_isAttr hA) v, fun hA ↦ eJ.inj (f.map_isAttr hA)⟩

/-- Predicate stating that a morphism of relational instances preserves fiber codes. -/
@[expose] def PresR {X : SimplicialSchema.{0}} {J₁ J₂ : RelCat X} (e₁ : REnc J₁) (e₂ : REnc J₂)
    (α : J₁ ⟶ J₂) : Prop :=
  ∀ {A : X} (hA : IsAttr X A) (v : J₁.obj.obj A), e₂.enc hA (α.hom.app A v) = e₁.enc hA v

/-- Uniqueness of fiber-code-preserving morphisms in `RelCat X`. -/
theorem presRExt {X : SimplicialSchema.{0}} {J₁ J₂ : RelCat X} {e₁ : REnc J₁}
    {e₂ : REnc J₂} {α β : J₁ ⟶ J₂} (hα : PresR e₁ e₂ α) (hβ : PresR e₁ e₂ β) : α = β :=
  RelCat.ext_on_attr fun _ hA ↦
    FintypeCat.hom_ext _ _ fun v ↦ e₂.inj hA ((hα hA v).trans (hβ hA v).symm)

/-- Identity morphism in `RelCat X` preserves any fiber encoding. -/
theorem presRId {X : SimplicialSchema.{0}} {J : RelCat X} (eJ : REnc J) :
    PresR eJ eJ (𝟙 J) := by intro _ hA v; let _ := eJ.enc hA v; rfl

/-- Composition of code-preserving morphisms in `RelCat X` preserves fiber codes. -/
theorem presRCmp {X : SimplicialSchema.{0}} {J₁ J₂ J₃ : RelCat X} {e₁ : REnc J₁}
    {e₂ : REnc J₂} {e₃ : REnc J₃} {α : J₁ ⟶ J₂} {β : J₂ ⟶ J₃}
    (hα : PresR e₁ e₂ α) (hβ : PresR e₂ e₃ β) : PresR e₁ e₃ (α ≫ β) :=
  fun hA v ↦ by rw [RelCat.comp_app, FintypeCat.comp_apply, hβ hA, hα hA]

/-- The inverse of a code-preserving isomorphism in `RelCat X` also preserves fiber codes. -/
theorem presRInv {X : SimplicialSchema.{0}} {J₁ J₂ : RelCat X} {e₁ : REnc J₁}
    {e₂ : REnc J₂} (e : J₁ ≅ J₂) (he : PresR e₁ e₂ e.hom) : PresR e₂ e₁ e.inv :=
  fun {A} hA v ↦ by
    have h1 := he hA (e.inv.hom.app A v)
    have h2 : e.hom.hom.app A (e.inv.hom.app A v) = v :=
      FintypeCat.inv_hom_id_apply (relIsoApp e A) v
    rw [h2] at h1; exact h1.symm

/-- Existence of a fiber-code-preserving isomorphism in `RelCat X`. -/
@[expose]
def RC {X : SimplicialSchema.{0}} {J₁ J₂ : RelCat X} (e₁ : REnc J₁) (e₂ : REnc J₂) : Prop :=
  ∃ e : J₁ ≅ J₂, PresR e₁ e₂ e.hom

/-- Chosen fiber-code-preserving isomorphism witnessing `RC e₁ e₂`. -/
@[expose] noncomputable def rIso {X : SimplicialSchema.{0}} {J₁ J₂ : RelCat X} {e₁ : REnc J₁}
    {e₂ : REnc J₂} (h : RC e₁ e₂) : J₁ ≅ J₂ := Classical.choose h

/-- The chosen isomorphism `rIso h` preserves fiber codes. -/
theorem rPres {X : SimplicialSchema.{0}} {J₁ J₂ : RelCat X} {e₁ : REnc J₁} {e₂ : REnc J₂}
    (h : RC e₁ e₂) : PresR e₁ e₂ (rIso h).hom := Classical.choose_spec h

/-- Any fiber-code-preserving morphism `α : J₁ ⟶ J₂` equals `(rIso h).hom`. -/
theorem rUniq {X : SimplicialSchema.{0}} {J₁ J₂ : RelCat X} {e₁ : REnc J₁} {e₂ : REnc J₂}
    (h : RC e₁ e₂) {α : J₁ ⟶ J₂} (hα : PresR e₁ e₂ α) : α = (rIso h).hom :=
  presRExt hα (rPres h)

/-- Reflexivity of fiber code equivalence `RC`. -/
theorem rcRf {X : SimplicialSchema.{0}} {J : RelCat X} (eJ : REnc J) : RC eJ eJ :=
  ⟨Iso.refl J, presRId eJ⟩

/-- Symmetry of fiber code equivalence `RC`. -/
theorem rcSy {X : SimplicialSchema.{0}} {J₁ J₂ : RelCat X} {e₁ : REnc J₁} {e₂ : REnc J₂}
    (h : RC e₁ e₂) : RC e₂ e₁ := ⟨(rIso h).symm, presRInv (rIso h) (rPres h)⟩

/-- Transitivity of fiber code equivalence `RC`. -/
theorem rcTr {X : SimplicialSchema.{0}} {J₁ J₂ J₃ : RelCat X} {e₁ : REnc J₁} {e₂ : REnc J₂}
    {e₃ : REnc J₃} (h₁ : RC e₁ e₂) (h₂ : RC e₂ e₃) : RC e₁ e₃ :=
  ⟨rIso h₁ ≪≫ rIso h₂, presRCmp (rPres h₁) (rPres h₂)⟩

/-- The forward morphism of `rIso (rcRf eJ)` is the identity morphism. -/
theorem rIso_rcRf {X : SimplicialSchema.{0}} {J : RelCat X} (eJ : REnc J) :
    (rIso (rcRf eJ)).hom = 𝟙 J := (rUniq (rcRf eJ) (presRId eJ)).symm

/-- Relative fiber-code equivalence `RO f e₁ e₂` meaning `RC e₁ (subE f e₂)`. -/
@[expose] def RO {X Y : SimplicialSchema.{0}} (f : X ⟶ Y) {J₁ : RelCat X} {J₂ : RelCat Y}
    (e₁ : REnc J₁) (e₂ : REnc J₂) : Prop := RC e₁ (subE f e₂)

/-- Chosen relative isomorphism `J₁ ≅ substInstance f J₂` witnessing `RO f e₁ e₂`. -/
@[expose] noncomputable def roIso {X Y : SimplicialSchema.{0}} {f : X ⟶ Y} {J₁ : RelCat X}
    {J₂ : RelCat Y} {e₁ : REnc J₁} {e₂ : REnc J₂} (h : RO f e₁ e₂) :
    J₁ ≅ substInstance f J₂ := rIso h

/-- The chosen relative isomorphism `roIso h` preserves fiber codes. -/
theorem roPres {X Y : SimplicialSchema.{0}} {f : X ⟶ Y} {J₁ : RelCat X} {J₂ : RelCat Y}
    {e₁ : REnc J₁} {e₂ : REnc J₂} (h : RO f e₁ e₂) : PresR e₁ (subE f e₂) (roIso h).hom :=
  rPres h

/-- Equality-induced `RelCat` morphisms preserve fiber codes whenever heterogeneous values agree. -/
theorem presREq {X : SimplicialSchema.{0}} {J₁ J₂ : RelCat X} {e₁ : REnc J₁} {e₂ : REnc J₂}
    (h : J₁ = J₂) (henc : ∀ {A : X} (hA : IsAttr X A) (v₁ : J₁.obj.obj A) (v₂ : J₂.obj.obj A),
      HEq v₁ v₂ → e₂.enc hA v₂ = e₁.enc hA v₁) : PresR e₁ e₂ (eqToHom h) := fun {A} hA v ↦ by
  have aux : ∀ {K₁ K₂ : RelCat X} (hK : K₁ = K₂) (u : K₁.obj.obj A),
      HEq ((eqToHom hK).hom.app A u) u := by rintro _ _ rfl _; rfl
  exact henc hA v ((eqToHom h).hom.app A v) (aux h v).symm

/-- Identity pullback preserves fiber codes. -/
theorem rcSId {X : SimplicialSchema.{0}} {J : RelCat X} (eJ : REnc J) :
    RC (subE (𝟙 X) eJ) eJ :=
  ⟨eqToIso (substInstance_id J), presREq (substInstance_id J) fun _ _ _ h ↦ by cases h; rfl⟩

/-- Composition pullback preserves fiber codes. -/
theorem rcSC {X Y Z : SimplicialSchema.{0}} (g : X ⟶ Y) (f : Y ⟶ Z) {J : RelCat Z}
    (eJ : REnc J) : RC (subE (g ≫ f) eJ) (subE g (subE f eJ)) :=
  ⟨eqToIso (siCmp g f J), presREq (siCmp g f J) fun _ _ _ h ↦ by cases h; rfl⟩

/-- Whiskering a fiber-code-preserving morphism along `f : X ⟶ Y` preserves pulled-back codes. -/
theorem presRW {X Y : SimplicialSchema.{0}} (f : X ⟶ Y) {J₁ J₂ : RelCat Y} {e₁ : REnc J₁}
    {e₂ : REnc J₂} {α : J₁ ⟶ J₂} (hα : PresR e₁ e₂ α) :
    PresR (subE f e₁) (subE f e₂) ((substInstanceFunctor f).map α) :=
  fun hA v ↦ hα (f.map_isAttr hA) v

/-- Composition of relative fiber-code equivalences along `f ≫ g`. -/
theorem rcOnC {X Y Z : SimplicialSchema.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {J₁ : RelCat X}
    {J₂ : RelCat Y} {J₃ : RelCat Z} {e₁ : REnc J₁} {e₂ : REnc J₂} {e₃ : REnc J₃}
    (h₁ : RO f e₁ e₂) (h₂ : RO g e₂ e₃) : RO (f ≫ g) e₁ e₃ :=
  rcTr h₁ (rcTr ⟨(substInstanceFunctor f).mapIso (roIso h₂), presRW f (roPres h₂)⟩
    (rcSy (rcSC f g e₃)))

/-- Inversion of a relative fiber-code equivalence along a schema isomorphism `e : X ≅ Y`. -/
theorem rcOnInv {X Y : SimplicialSchema.{0}} {e : X ≅ Y} {J₁ : RelCat X} {J₂ : RelCat Y}
    {e₁ : REnc J₁} {e₂ : REnc J₂} (h : RO e.hom e₁ e₂) : RO e.inv e₂ e₁ := by
  have h2 := rcSC e.inv e.hom e₂; rw [e.inv_hom_id] at h2
  exact rcTr (rcTr (rcSy (rcSId e₂)) h2) ⟨(substInstanceFunctor e.inv).mapIso (roIso h).symm,
    presRW e.inv (presRInv (roIso h) (roPres h))⟩

/-- Transporting `RO` along an equality of schema morphisms. -/
theorem rcOnCg {X Y : SimplicialSchema.{0}} {f g : X ⟶ Y} (hfg : f = g) {J₁ : RelCat X}
    {J₂ : RelCat Y} {e₁ : REnc J₁} {e₂ : REnc J₂} : RO f e₁ e₂ ↔ RO g e₁ e₂ := by
  subst hfg; rfl

/-- Post-composing a relative fiber-code equivalence with an `RC` equivalence on the target. -/
theorem rcOnTS {X Y : SimplicialSchema.{0}} {f : X ⟶ Y} {J₁ : RelCat X} {J₂ J₃ : RelCat Y}
    {e₁ : REnc J₁} {e₂ : REnc J₂} {e₃ : REnc J₃} (h₁ : RO f e₁ e₂) (h₂ : RC e₂ e₃) :
    RO f e₁ e₃ :=
  rcTr h₁ ⟨(substInstanceFunctor f).mapIso (rIso h₂), presRW f (rPres h₂)⟩

/-- Pre-composing a relative fiber-code equivalence with an `RC` equivalence on the source. -/
theorem rcSTOn {X Y : SimplicialSchema.{0}} {f : X ⟶ Y} {J₁ J₂ : RelCat X} {J₃ : RelCat Y}
    {e₁ : REnc J₁} {e₂ : REnc J₂} {e₃ : REnc J₃} (h₁ : RC e₁ e₂) (h₂ : RO f e₂ e₃) :
    RO f e₁ e₃ := rcTr h₁ h₂

/-- Reflexivity of `RO` over the canonical identity schema equivalence `scRf eX`. -/
theorem ro_refl {X : SimplicialSchema.{0}} (eX : SEnc X) {J : RelCat X} (eJ : REnc J) :
    RO (sIso (scRf eX)).hom eJ eJ := by
  rw [sIso_scRf eX]; exact rcSy (rcSId eJ)

/-- Convert `RC e₁ e₂` into `RO (sIso (scRf eX)).hom e₁ e₂`. -/
theorem ro_id_of_rc {X : SimplicialSchema.{0}} (eX : SEnc X) {J₁ J₂ : RelCat X}
    {e₁ : REnc J₁} {e₂ : REnc J₂} (h : RC e₁ e₂) : RO (sIso (scRf eX)).hom e₁ e₂ :=
  rcSTOn h (ro_refl eX e₂)

/-- Convert `RO (sIso (scRf eX)).hom e₁ e₂` into `RC e₁ e₂`. -/
theorem rc_of_ro_id {X : SimplicialSchema.{0}} {eX : SEnc X} {J₁ J₂ : RelCat X}
    {e₁ : REnc J₁} {e₂ : REnc J₂} (h : RO (sIso (scRf eX)).hom e₁ e₂) : RC e₁ e₂ := by
  rw [sIso_scRf] at h; exact rcTr h (rcSId e₂)

/-- Invert `RO (sIso hS).hom e₁ e₂` across `scSy hS`. -/
theorem ro_symm {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (hS : SC eX eY)
    {J₁ : RelCat X} {J₂ : RelCat Y} {e₁ : REnc J₁} {e₂ : REnc J₂}
    (h : RO (sIso hS).hom e₁ e₂) : RO (sIso (scSy hS)).hom e₂ e₁ := by
  rw [sIso_scSy hS]; exact rcOnInv h

/-- Compose `RO` equivalences along `scTr h₁ h₂`. -/
theorem ro_trans {X Y Z : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y}
    {eZ : SEnc Z} (h₁ : SC eX eY) (h₂ : SC eY eZ) {JX : RelCat X} {JY : RelCat Y}
    {JZ : RelCat Z} {eJX : REnc JX} {eJY : REnc JY} {eJZ : REnc JZ}
    (r₁ : RO (sIso h₁).hom eJX eJY) (r₂ : RO (sIso h₂).hom eJY eJZ) :
    RO (sIso (scTr h₁ h₂)).hom eJX eJZ := by
  rw [sIso_scTr h₁ h₂]; exact rcOnC r₁ r₂

/-- Commutativity of `RO` with pullback along schema morphisms satisfying a commuting square. -/
theorem rcComm {X₁ X₂ Y₁ Y₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    {eY₁ : SEnc Y₁} {eY₂ : SEnc Y₂} (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂)
    {J₁ : RelCat X₁} {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂}
    (hJ : RO (sIso hX).hom eJ₁ eJ₂) {f₁ : Y₁ ⟶ X₁} {f₂ : Y₂ ⟶ X₂}
    (hcomm : f₁ ≫ (sIso hX).hom = (sIso hY).hom ≫ f₂) :
    RO (sIso hY).hom (subE f₁ eJ₁) (subE f₂ eJ₂) := by
  have h1 := rcOnC (rcRf (subE f₁ eJ₁)) hJ
  exact rcTr ((rcOnCg hcomm (e₁ := subE f₁ eJ₁) (e₂ := eJ₂)).mp h1) (rcSC (sIso hY).hom f₂ eJ₂)

/-- Double-pullback commutativity of `RO` along a two-step commuting square. -/
theorem rcComm2 {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁}
    {eX₂ : SEnc X₂} {eZ₁ : SEnc Z₁} {eZ₂ : SEnc Z₂} {hX : SC eX₁ eX₂} (hZ : SC eZ₁ eZ₂)
    {J₁ : RelCat X₁} {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂}
    (hJ : RO (sIso hX).hom eJ₁ eJ₂) {f₁ : Y₁ ⟶ X₁} {f₂ : Y₂ ⟶ X₂} {g₁ : Z₁ ⟶ Y₁}
    {g₂ : Z₂ ⟶ Y₂} (hg : (g₁ ≫ f₁) ≫ (sIso hX).hom = (sIso hZ).hom ≫ (g₂ ≫ f₂)) :
    RO (sIso hZ).hom (subE g₁ (subE f₁ eJ₁)) (subE g₂ (subE f₂ eJ₂)) := by
  have h1 := rcOnC (rcRf (subE (g₁ ≫ f₁) eJ₁)) hJ
  have h2 := (rcOnCg hg (e₁ := subE (g₁ ≫ f₁) eJ₁) (e₂ := eJ₂)).mp h1
  exact rcTr (rcSy (rcSC g₁ f₁ eJ₁))
    (rcOnTS (rcTr h2 (rcSC (sIso hZ).hom (g₂ ≫ f₂) eJ₂)) (rcSC g₂ f₂ eJ₂))

end Papers.arxiv_1406_6268.TypeTheory

end

/-! ### 2. Encoded constructors and preservation lemmas -/

public section

namespace Papers.arxiv_1406_6268.TypeTheory

open Papers.arxiv_1406_6268 CategoryTheory

private def tag1 (t a : ℕ) : ℕ := Nat.pair t a
private def tag2 (t a b : ℕ) : ℕ := Nat.pair t (Nat.pair a b)
private theorem tag1_inj {t a₁ a₂ : ℕ} (h : tag1 t a₁ = tag1 t a₂) : a₁ = a₂ :=
  (Nat.pair_eq_pair.mp h).2
private theorem tag2_inj {t a₁ b₁ a₂ b₂ : ℕ} (h : tag2 t a₁ b₁ = tag2 t a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
private theorem tag_ne {t₁ t₂ a b : ℕ} (ht : t₁ ≠ t₂) (h : Nat.pair t₁ a = Nat.pair t₂ b) :
    False := ht (Nat.pair_eq_pair.mp h).1
private def entriesCode : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, v) :: ts => Nat.pair (Nat.pair k v) (entriesCode ts) + 1
private theorem entriesCode_inj : ∀ {l₁ l₂ : List (ℕ × ℕ)},
    entriesCode l₁ = entriesCode l₂ → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.zero_ne_add_one _)
  | _ :: _, [], h => absurd h (Nat.add_one_ne_zero _)
  | _ :: _, _ :: _, h => by
    have h₁ := Nat.pair_eq_pair.mp (Nat.succ.inj h); have h₂ := Nat.pair_eq_pair.mp h₁.1
    exact congrArg₂ List.cons (congrArg₂ Prod.mk h₂.1 h₂.2) (entriesCode_inj h₁.2)
private def pairCode (p : ℕ × ℕ) : ℕ := Nat.pair p.1 p.2
private theorem pairCode_inj : Function.Injective pairCode := fun _ _ h ↦
  let hp := Nat.pair_eq_pair.mp h; Prod.ext hp.1 hp.2
private def pairLe (p q : ℕ × ℕ) : Prop := pairCode p ≤ pairCode q
private instance instDecidableRelPairLe : DecidableRel pairLe :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ≤ _))
private instance instIsTransPairLe : IsTrans (ℕ × ℕ) pairLe := ⟨fun _ _ _ ↦ le_trans⟩
private instance instAntisymmPairLe : Std.Antisymm pairLe :=
  ⟨fun _ _ h₁ h₂ ↦ pairCode_inj (le_antisymm h₁ h₂)⟩
private instance instTotalPairLe : Std.Total pairLe :=
  ⟨fun p q ↦ le_total (pairCode p) (pairCode q)⟩
private theorem finSortEq {s₁ s₂ : Finset (ℕ × ℕ)} (h : s₁.sort pairLe = s₂.sort pairLe) :
    s₁ = s₂ := by simpa using congrArg List.toFinset h
private theorem ak {X : Sch} {J : RelCat X} {A : X} (hA : IsAttr X A) (a : J.obj.obj A) :
    IsAttr (El J) (mk' A a) := ae.mpr hA

/-- Canonical attribute encoding on the standard `n`-simplex schema `simplexSchema n`. -/
noncomputable def dSE (n : ℕ) : SEnc (simplexSchema n) where
  enc s := tag1 0 (Classical.choose (isAttr_simplexSchema_iff.mp s.2)).val
  inj := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h
    have hi : Classical.choose (isAttr_simplexSchema_iff.mp hs₁) =
        Classical.choose (isAttr_simplexSchema_iff.mp hs₂) := Fin.ext (tag1_inj h)
    exact Subtype.ext (Subtype.ext ((Classical.choose_spec (isAttr_simplexSchema_iff.mp hs₁)).trans
      (hi ▸ (Classical.choose_spec (isAttr_simplexSchema_iff.mp hs₂)).symm)))

/-- Canonical attribute encoding on the induced schema `elementsSchema J`. -/
def eSE {X : SimplicialSchema.{0}} {J : RelCat X} (eX : SEnc X) (eJ : REnc J) :
    SEnc (elementsSchema J) where
  enc e := tag2 1 (eX.enc ⟨e.1.obj, ae.mp e.2⟩) (eJ.enc (ae.mp e.2) e.1.val)
  inj := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h; have hp := tag2_inj h
    have hobj : e₁.obj = e₂.obj := sEncInj eX _ _ hp.1
    exact Subtype.ext (elExt hobj (reHInj eJ hobj (ae.mp he₁) _ hp.2))
where
  reHInj {X : Sch} {J : RelCat X} (eJ : REnc J) {A₁ A₂ : X} (hA : A₁ = A₂)
      (h₁ : IsAttr X A₁) (h₂ : IsAttr X A₂) {v₁ : J.obj.obj A₁} {v₂ : J.obj.obj A₂}
      (hv : eJ.enc h₁ v₁ = eJ.enc h₂ v₂) : HEq v₁ v₂ := by subst hA; exact heq_of_eq (eJ.inj h₁ hv)

/-- Canonical fiber encoding for the dependent product `piProd J G`. -/
noncomputable def piR {X : SimplicialSchema.{0}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} (eJ : REnc J) (eG : REnc G) : REnc (piProd J G) where
  enc {A} hA t := tag1 6 (entriesCode (((@Finset.univ _ FintypeCat.fintype).image
    fun a : J.obj.obj A ↦ (eJ.enc hA a, eG.enc (ak hA a) (piEv J G hA t a))).sort pairLe))
  inj {A} hA t₁ t₂ h := by
    let u : Finset (J.obj.obj A) := @Finset.univ _ FintypeCat.fintype
    have hs := finSortEq (entriesCode_inj (tag1_inj h))
    refine (piEv J G hA).injective (funext fun a ↦ ?_)
    have hmem : (eJ.enc hA a, eG.enc (ak hA a) (piEv J G hA t₁ a)) ∈ u.image
        (fun a' : J.obj.obj A ↦
          (eJ.enc hA a', eG.enc (ak hA a') (piEv J G hA t₂ a'))) := by
      rw [← hs]; exact Finset.mem_image_of_mem _ (@Finset.mem_univ _ FintypeCat.fintype a)
    obtain ⟨a', -, ha'⟩ := Finset.mem_image.mp hmem
    have haeq : a' = a := eJ.inj hA (congrArg Prod.fst ha'); subst haeq
    exact (eG.inj (ak hA a') (congrArg Prod.snd ha')).symm

/-- Canonical fiber encoding for the dependent sum `sigmaProd J G`. -/
def sgR {X : SimplicialSchema.{0}} {J : RelCat X} {G : RelCat (elementsSchema J)}
    (eJ : REnc J) (eG : REnc G) : REnc (sigmaProd J G) where
  enc {A} hA p := tag2 3 (eJ.enc hA (sigmaProdFst p))
    (eG.enc (ak hA (sigmaProdFst p)) (sigmaProdSnd p))
  inj {A} hA p₁ p₂ h := by
    cases p₁ with | mk a₁ b₁ => cases p₂ with | mk a₂ b₂ =>
      have hp := tag2_inj h; have ha : a₁ = a₂ := eJ.inj hA hp.1
      subst ha; exact congrArg (Sigma.mk a₁) (eG.inj (ak hA a₁) hp.2)

/-- Canonical fiber encoding for the identity relational instance `idInstance J`. -/
def idR {X : SimplicialSchema.{0}} (J : RelCat X) : REnc (idInstance J) where
  enc _ _ := tag1 2 0
  inj _ a₁ a₂ _ := by change ULift.{0} (PLift _) at a₁ a₂; exact Subsingleton.elim a₁ a₂

/-- Canonical fiber encoding for the disjoint union `sumInstance I J`. -/
def smR {X : SimplicialSchema.{0}} {I J : RelCat X} (eI : REnc I) (eJ : REnc J) :
    REnc (sumInstance I J) where
  enc {A} hA s := match s with | .inl a => tag1 4 (eI.enc hA a) | .inr b => tag1 5 (eJ.enc hA b)
  inj {A} hA s₁ s₂ h := by
    cases s₁ with
    | inl a₁ => cases s₂ with
      | inl a₂ => exact congrArg Sum.inl (eI.inj hA (tag1_inj h))
      | inr _ => exact False.elim (tag_ne (by decide) h)
    | inr b₁ => cases s₂ with
      | inl _ => exact False.elim (tag_ne (by decide) h)
      | inr b₂ => exact congrArg Sum.inr (eJ.inj hA (tag1_inj h))

/-- Canonical fiber encoding for the empty relational instance `zeroInstance X`. -/
def zrR (X : SimplicialSchema.{0}) : REnc (zeroInstance X) :=
  ⟨fun _ a ↦ PEmpty.elim a, fun _ a _ _ ↦ PEmpty.elim a⟩

/-- Canonical fiber encoding for the terminal relational instance `terminalInstance X`. -/
def tmR (X : SimplicialSchema.{0}) : REnc (terminalInstance X) :=
  ⟨fun _ _ ↦ tag1 2 0, fun _ a₁ a₂ _ ↦ by
    change PUnit.{1} at a₁ a₂; cases a₁; cases a₂; rfl⟩

end Papers.arxiv_1406_6268.TypeTheory

end

public section

namespace Papers.arxiv_1406_6268.TypeTheory

open Papers.arxiv_1406_6268 CategoryTheory

private theorem reHInj {X : Sch} {J : RelCat X} (eJ : REnc J) {A₁ A₂ : X} (hA : A₁ = A₂)
    (h₁ : IsAttr X A₁) (h₂ : IsAttr X A₂) {v₁ : J.obj.obj A₁} {v₂ : J.obj.obj A₂}
    (hv : eJ.enc h₁ v₁ = eJ.enc h₂ v₂) : HEq v₁ v₂ := by subst hA; exact heq_of_eq (eJ.inj h₁ hv)
private theorem elEncEq {X : Sch} {J : RelCat X} (eX : SEnc X) (eJ : REnc J)
    {r₁ r₂ : El J} (h₁ : IsAttr _ r₁) (h₂ : IsAttr _ r₂) (hr : r₁ = r₂) :
    (eSE eX eJ).enc ⟨r₁, h₁⟩ = (eSE eX eJ).enc ⟨r₂, h₂⟩ := by subst hr; rfl
private theorem elIsoP {X : Sch} {J₁ J₂ : RelCat X} (eX : SEnc X) {e₁ : REnc J₁}
    {e₂ : REnc J₂} (e : J₁ ≅ J₂) (he : PresR e₁ e₂ e.hom) :
    PresS (eSE eX e₁) (eSE eX e₂) (elementsIso e).hom := fun a ha ↦ by
  have ha' : IsAttr X a.obj := ae.mp ha
  change tag2 1 (eX.enc ⟨a.obj, _⟩) (e₂.enc _ (e.hom.hom.app a.obj a.val)) =
    tag2 1 (eX.enc ⟨a.obj, ha'⟩) (e₁.enc ha' a.val); rw [he ha' a.val]
private theorem liftIsoP {X Y : Sch} {eX : SEnc X} {eY : SEnc Y} (e : X ≅ Y)
    (he : PresS eX eY e.hom) {J : RelCat Y} (eJ : REnc J) :
    PresS (eSE eX (subE e.hom eJ)) (eSE eY eJ) (liftIso e J).hom := fun a ha ↦ by
  have ha' : IsAttr X a.obj := ae.mp ha
  change tag2 1 (eY.enc ⟨e.hom a.obj, _⟩) (eJ.enc _ a.val) =
    tag2 1 (eX.enc ⟨a.obj, ha'⟩) (eJ.enc (e.hom.map_isAttr ha') a.val)
  rw [he a.obj ha']; rfl

/-- Induced `SC` equivalence between encoded schemas of elements `eSE eX₁ e₁` and `eSE eX₂ e₂`. -/
theorem elCoh {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (hS : SC eX eY)
    {J₁ : RelCat X} {J₂ : RelCat Y} {e₁ : REnc J₁} {e₂ : REnc J₂}
    (hJ : RO (sIso hS).hom e₁ e₂) : SC (eSE eX e₁) (eSE eY e₂) :=
  ⟨elementsIso (roIso hJ) ≪≫ liftIso (sIso hS) J₂,
    presSCmp (elIsoP eX (roIso hJ) (roPres hJ)) (liftIsoP (sIso hS) (sPres hS) e₂)⟩

/-- Equality-induced `elementsSchema` isomorphism preserves `eSE` attribute codes. -/
theorem presS_elEqToHom {X : SimplicialSchema.{0}} (eX : SEnc X) {J₁ J₂ : RelCat X}
    (e₁ : REnc J₁) (e₂ : REnc J₂) (hJ : J₁ = J₂)
    (henc : ∀ {A : X} (hA : IsAttr X A) (v₁ : J₁.obj.obj A) (v₂ : J₂.obj.obj A),
      HEq v₁ v₂ → e₂.enc hA v₂ = e₁.enc hA v₁) :
    PresS (eSE eX e₁) (eSE eX e₂) (eqToHom (congrArg elementsSchema hJ)) := by
  subst hJ; intro a ha; exact congrArg (tag2 1 _) (henc (ae.mp ha) a.val a.val HEq.rfl)

private theorem piREq {X : Sch} {J : RelCat X} {G : RelCat (El J)} (eJ : REnc J)
    (eG : REnc G) {A : X} (hA : IsAttr X A) (t : (piProd J G).obj.obj A) :
    (piR eJ eG).enc hA t = tag1 6 (entriesCode (((@Finset.univ _ FintypeCat.fintype).image
      fun a : J.obj.obj A ↦ (eJ.enc hA a, eG.enc (ak hA a) (piEv J G hA t a))).sort pairLe)) :=
  rfl
private theorem tupInvAttr {X : Sch} (K : RelCat X) {A : X} (hA : IsAttr X A)
    (u : (tuplify K).obj.obj A) :
    (tuplifyIso K).inv.hom.app A u = tuplifyCoord u ⟨A, hA, le_rfl⟩ := by
  have h1 := congrFun (tupleMap_tuplifyIso_inv K A u) ⟨A, hA, le_rfl⟩
  rw [tupleMap_def] at h1
  have hmap : K.obj.map (homOfLE (le_refl A)) ((tuplifyIso K).inv.hom.app A u) =
      (tuplifyIso K).inv.hom.app A u := by
    rw [Subsingleton.elim (homOfLE (le_refl A)) (𝟙 A), K.obj.map_id A]; rfl
  exact hmap.symm.trans h1
private theorem piSubAttr {X Y : Sch} {f : X ⟶ Y} (hf : IsDisplay f) (J : RelCat Y)
    (G : RelCat (El J)) {A : X} (hA : IsAttr X A) (t : (subI f (piProd J G)).obj.obj A)
    (a : (subI f J).obj.obj A) :
    piEv (subI f J) (subI (liftHom f J) G) hA ((piProdSubstIso hf J G).hom.hom.app A t) a =
      piEv J G (f.map_isAttr hA) t a := by
  let u₁ : (tuplify (xiProd (subI f J) (subI (liftHom f J) G))).obj.obj A :=
    (piProdSubstIso hf J G).hom.hom.app A t
  let u₂ : (tuplify (xiProd J G)).obj.obj (f A) := t
  have hl : piEv (subI f J) (subI (liftHom f J) G) hA
      ((piProdSubstIso hf J G).hom.hom.app A t) a =
      xiProdVal ((tuplifyIso _).inv.hom.app A u₁) ⟨A, le_rfl⟩ a :=
    piProdAttrEquiv_apply _ _ hA _ a
  have hr : piEv J G (f.map_isAttr hA) t a =
      xiProdVal ((tuplifyIso _).inv.hom.app (f A) u₂) ⟨f A, le_rfl⟩ (a : J.obj.obj (f A)) :=
    piProdAttrEquiv_apply J G (f.map_isAttr hA) t a
  rw [hl, hr, tupInvAttr (xiProd (subI f J) _) hA u₁,
    tupInvAttr (xiProd J G) (f.map_isAttr hA) u₂]
  let v₁ : (tuplify (subI f (xiProd J G))).obj.obj A :=
    (substTuplifyIso hf (xiProd J G)).hom.hom.app A t
  change xiProdVal (tuplifyCoord ((tuplifyCong (xiProdSubstIso hf J G)).hom.hom.app A v₁)
    ⟨A, hA, le_rfl⟩) ⟨A, le_rfl⟩ a = _
  rw [tuplifyCong_hom, tuplifyMap_app_apply_val (α := (xiProdSubstIso hf J G).hom) (t := v₁)]
  have h1 := substTuplifyIso_hom_app_apply_val hf (xiProd J G) A t
    ⟨A, mem_attrs.mpr ⟨hA, le_rfl⟩⟩
  change xiProdVal ((xiProdSubstIso hf J G).hom.hom.app A
    (tuplifyCoord v₁ ⟨A, mem_attrs.mpr ⟨hA, le_rfl⟩⟩)) ⟨A, le_rfl⟩ a = _
  rw [h1]; exact xiProdSubstIso_hom_app_apply hf J G A (tuplifyCoord t ⟨f A,
    mem_attrs.mpr ⟨f.map_isAttr hA, le_rfl⟩⟩ : (subI f (xiProd J G)).obj.obj A) ⟨A, le_rfl⟩ a

/-- Substitution isomorphism `piProdSubstIso hf J G` preserves fiber codes. -/
theorem piSubPres {X Y : SimplicialSchema.{0}} {f : X ⟶ Y} (hf : IsDisplay f) {J : RelCat Y}
    {G : RelCat (elementsSchema J)} (eJ : REnc J) (eG : REnc G) :
    PresR (subE f (piR eJ eG)) (piR (subE f eJ) (subE (liftHom f J) eG))
      (piProdSubstIso hf J G).hom := fun {A} hA t ↦ by
  let t' : (piProd J G).obj.obj (f A) := t
  change (piR (subE f eJ) (subE (liftHom f J) eG)).enc hA
    ((piProdSubstIso hf J G).hom.hom.app A t) = (piR eJ eG).enc (f.map_isAttr hA) t'
  rw [piREq, piREq]; apply congrArg (tag1 6); apply congrArg entriesCode
  apply congrArg (fun s : Finset _ ↦ s.sort pairLe); ext p; rw [Finset.mem_image, Finset.mem_image]
  refine ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, @Finset.mem_univ _ FintypeCat.fintype a, ?_⟩,
    fun ⟨a, _, ha⟩ ↦ ⟨a, @Finset.mem_univ _ FintypeCat.fintype a, ?_⟩⟩ <;>
    · rw [← ha, piSubAttr hf J G hA t a]; rfl

private theorem piCongPres {X : Sch} {J₁ J₂ : RelCat X} {G₁ : RelCat (El J₁)}
    {G₂ : RelCat (El J₂)} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {eG₁ : REnc G₁} {eG₂ : REnc G₂}
    (eJ : J₁ ≅ J₂) (heJ : PresR eJ₁ eJ₂ eJ.hom) (eG : G₁ ≅ subI (elementsIso eJ).hom G₂)
    (heG : PresR eG₁ (subE (elementsIso eJ).hom eG₂) eG.hom) :
    PresR (piR eJ₁ eG₁) (piR eJ₂ eG₂) (piProdCong eJ eG).hom := by
  intro A hA t₁; rw [piREq, piREq]; apply congrArg (tag1 6); apply congrArg entriesCode
  apply congrArg (fun s : Finset _ ↦ s.sort pairLe); ext p; rw [Finset.mem_image, Finset.mem_image]
  have heJ_inv : PresR eJ₂ eJ₁ eJ.inv := presRInv eJ (fun h v ↦ heJ h v)
  have hstep : ∀ a₂ : J₂.obj.obj A, eG₂.enc (ak hA a₂) (piEv J₂ G₂ hA
      ((piProdCong eJ eG).hom.hom.app A t₁) a₂) = eG₁.enc (ak hA (eJ.inv.hom.app A a₂))
      (piEv J₁ G₁ hA t₁ (eJ.inv.hom.app A a₂)) := by
    intro a₂; rw [piProdAttrEquiv_apply J₂ G₂]
    let u₂ : (tuplify (xiProd J₂ G₂)).obj.obj A := (piProdCong eJ eG).hom.hom.app A t₁
    change eG₂.enc (ak hA a₂)
      (xiProdVal ((tuplifyIso (xiProd J₂ G₂)).inv.hom.app A u₂) ⟨A, le_rfl⟩ a₂) = _
    rw [tupInvAttr (xiProd J₂ G₂) hA u₂]; let t₁' : (tuplify (xiProd J₁ G₁)).obj.obj A := t₁
    change eG₂.enc (ak hA a₂) (xiProdVal (tuplifyCoord
      ((tuplifyMap (xiProdCong eJ eG).hom).hom.app A t₁') ⟨A, hA, le_rfl⟩) ⟨A, le_rfl⟩ a₂) = _
    rw [tuplifyMap_app_apply_val (α := (xiProdCong eJ eG).hom) (t := t₁')]
    have hc : tuplifyCoord t₁' ⟨A, hA, le_rfl⟩ =
        (tuplifyIso (xiProd J₁ G₁)).inv.hom.app A t₁' := (tupInvAttr (xiProd J₁ G₁) hA t₁').symm
    rw [hc, xiProdCong_hom_app_apply, piProdAttrEquiv_apply J₁ G₁]
    have hinv_a := FintypeCat.inv_hom_id_apply (relIsoApp eJ A) a₂
    exact (reMEq eG₂ (congrArg (mk' A) hinv_a) (ak hA _) (ak hA a₂) _).trans
      (heG (ak hA (eJ.inv.hom.app A a₂)) _)
  constructor
  · rintro ⟨a₂, -, ha₂⟩; refine ⟨eJ.inv.hom.app A a₂, @Finset.mem_univ _ FintypeCat.fintype _, ?_⟩
    rw [← ha₂, hstep a₂, heJ_inv hA a₂]
  · rintro ⟨a₁, -, ha₁⟩; refine ⟨eJ.hom.hom.app A a₁, @Finset.mem_univ _ FintypeCat.fintype _, ?_⟩
    have ha : eJ.inv.hom.app A (eJ.hom.hom.app A a₁) = a₁ :=
      FintypeCat.hom_inv_id_apply (relIsoApp eJ A) a₁
    rw [← ha₁, hstep (eJ.hom.hom.app A a₁), ha, heJ hA a₁]

private theorem sigmaSubP {X Y : Sch} (f : X ⟶ Y) {J : RelCat Y} {G : RelCat (El J)}
    (eJ : REnc J) (eG : REnc G) :
    PresR (subE f (sgR eJ eG)) (sgR (subE f eJ) (subE (liftHom f J) eG))
      (eqToHom (sigmaProd_subst f J G)) :=
  presREq (sigmaProd_subst f J G) fun _ _ _ hp ↦ by cases hp; rfl
private theorem sigmaCongP {X : Sch} {J₁ J₂ : RelCat X} {G₁ : RelCat (El J₁)}
    {G₂ : RelCat (El J₂)} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {eG₁ : REnc G₁} {eG₂ : REnc G₂}
    (eJ : J₁ ≅ J₂) (heJ : PresR eJ₁ eJ₂ eJ.hom) (eG : G₁ ≅ subI (elementsIso eJ).hom G₂)
    (heG : PresR eG₁ (subE (elementsIso eJ).hom eG₂) eG.hom) :
    PresR (sgR eJ₁ eG₁) (sgR eJ₂ eG₂) (sigmaProdCong eJ eG).hom := fun hA p ↦
  congrArg₂ (tag2 3) (heJ hA (sigmaProdFst p))
    (heG (ak hA (sigmaProdFst p)) (sigmaProdSnd p))

private abbrev idDom {X : Sch} (K : RelCat X) := El (subI (proj K) K)

/-- Canonical attribute encoding on the ambient schema of `idInstance K`. -/
abbrev idSE {X : SimplicialSchema.{0}} {K : RelCat X} (eX : SEnc X) (eK : REnc K) :
    SEnc (elementsSchema (substInstance (elementsProj K) K)) :=
  eSE (eSE eX eK) (subE (elementsProj K) eK)

private theorem idAttrIff {X₁ X₂ : Sch} {J₁ : RelCat X₁} {J₂ : RelCat X₂} (eX₁ : SEnc X₁)
    (eX₂ : SEnc X₂) (eJ₁ : REnc J₁) (eJ₂ : REnc J₂) {e : idDom J₁ ⟶ idDom J₂}
    (he : PresS (idSE eX₁ eJ₁) (idSE eX₂ eJ₂) e) {a₁ : idDom J₁} (ha₁ : IsAttr _ a₁) :
    a₁.obj.val = a₁.val ↔ (e a₁).obj.val = (e a₁).val := by
  have hx₁ : IsAttr X₁ a₁.obj.obj := ae.mp (ae.mp ha₁)
  have hx₂ : IsAttr X₂ (e a₁).obj.obj := ae.mp (ae.mp (e.map_isAttr ha₁))
  have hp := tag2_inj (he a₁ ha₁)
  have hbase : eJ₂.enc hx₂ (e a₁).obj.val = eJ₁.enc hx₁ a₁.obj.val := (tag2_inj hp.1).2
  exact ⟨fun h ↦ eJ₂.inj hx₂ ((hbase.trans (congrArg (eJ₁.enc hx₁) h)).trans hp.2.symm),
    fun h ↦ eJ₁.inj hx₁ ((hbase.symm.trans (congrArg (eJ₂.enc hx₂) h)).trans hp.2)⟩
private theorem idFibIff {X₁ X₂ : Sch} {J₁ : RelCat X₁} {J₂ : RelCat X₂} (eX₁ : SEnc X₁)
    (eX₂ : SEnc X₂) (eJ₁ : REnc J₁) (eJ₂ : REnc J₂) (e : idDom J₁ ≅ idDom J₂)
    (he : PresS (idSE eX₁ eJ₁) (idSE eX₂ eJ₂) e.hom) (q : idDom J₁) :
    q.obj.val = q.val ↔ (e.hom q).obj.val = (e.hom q).val := by
  have hfwd : ∀ {Y₁ Y₂ : Sch} {K₁ : RelCat Y₁} {K₂ : RelCat Y₂} (eY₁ : SEnc Y₁) (eY₂ : SEnc Y₂)
      (eK₁ : REnc K₁) (eK₂ : REnc K₂) {f : idDom K₁ ⟶ idDom K₂}, PresS (idSE eY₁ eK₁)
      (idSE eY₂ eK₂) f → ∀ r : idDom K₁, r.obj.val = r.val → (f r).obj.val = (f r).val := by
    intro Y₁ Y₂ K₁ K₂ eY₁ eY₂ eK₁ eK₂ f hf r hr
    refine K₂.property (f r).obj.obj (f r).obj.val (f r).val fun x hx hrx ↦ ?_
    let b₂ : idDom K₂ := mk' (mk' x (K₂.obj.map (homOfLE hrx) (f r).obj.val))
      (K₂.obj.map (homOfLE hrx) (f r).val)
    have hb₂ : b₂ ∈ attrs _ (f r) := mem_attrs.mpr ⟨ae.mpr (ae.mpr hx), ⟨⟨hrx, rfl⟩, rfl⟩⟩
    rw [← SimplicialSchemaHom.hom_map_attrs] at hb₂; obtain ⟨b₁, hb₁, hfb⟩ := hb₂
    have hrb₁ : r ≤ b₁ := (mem_attrs.mp hb₁).2
    have hb₁_eq : b₁.obj.val = b₁.val := by
      have h1 : K₁.obj.map (homOfLE hrb₁.1.1) r.obj.val = b₁.obj.val := hrb₁.1.2
      have h2 : K₁.obj.map (homOfLE hrb₁.1.1) r.val = b₁.val := hrb₁.2; rw [← h1, ← h2, hr]
    have hfb_eq := (idAttrIff eY₁ eY₂ eK₁ eK₂ hf (mem_attrs.mp hb₁).1).mp hb₁_eq
    rwa [hfb] at hfb_eq
  refine ⟨hfwd eX₁ eX₂ eJ₁ eJ₂ he q, fun hq ↦ ?_⟩
  have h1 := hfwd eX₂ eX₁ eJ₂ eJ₁ (presSInv e he) (e.hom q) hq
  have hinv : e.inv (e.hom q) = q := DFunLike.congr_fun e.hom_inv_id q; rwa [hinv] at h1

/-- Induced `RO` equivalence between identity instances `idR J₁` and `idR J₂`. -/
theorem idREncCoh {X₁ X₂ : SimplicialSchema.{0}} {J₁ : RelCat X₁} {J₂ : RelCat X₂}
    (eX₁ : SEnc X₁) (eX₂ : SEnc X₂) (eJ₁ : REnc J₁) (eJ₂ : REnc J₂)
    (hS : SC (idSE eX₁ eJ₁) (idSE eX₂ eJ₂)) : RO (sIso hS).hom (idR J₁) (idR J₂) :=
  ⟨RelCat.isoMk <| NatIso.ofComponents (fun q ↦ FintypeCat.equivEquivIso
    { toFun := fun h ↦ ULift.up (PLift.up ((idFibIff eX₁ eX₂ eJ₁ eJ₂ (sIso hS)
        (sPres hS) q).mp h.down.down))
      invFun := fun h ↦ ULift.up (PLift.up ((idFibIff eX₁ eX₂ eJ₁ eJ₂ (sIso hS)
        (sPres hS) q).mpr h.down.down))
      left_inv := fun ⟨⟨_⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_⟩⟩ ↦ rfl })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl), fun _ _ ↦ rfl⟩

private theorem sumSubP {X Y : Sch} (f : X ⟶ Y) {I J : RelCat Y} (eI : REnc I) (eJ : REnc J) :
    PresR (subE f (smR eI eJ)) (smR (subE f eI) (subE f eJ))
      (eqToHom (sumInstance_subst f I J)) :=
  presREq (sumInstance_subst f I J) fun _ s₁ _ hs ↦ by cases hs; cases s₁ <;> rfl
private theorem sumCongP {X : Sch} {I₁ I₂ J₁ J₂ : RelCat X} {eI₁ : REnc I₁} {eI₂ : REnc I₂}
    {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} (eI : I₁ ≅ I₂) (heI : PresR eI₁ eI₂ eI.hom) (eJ : J₁ ≅ J₂)
    (heJ : PresR eJ₁ eJ₂ eJ.hom) :
    PresR (smR eI₁ eJ₁) (smR eI₂ eJ₂) (sumInstanceCong eI eJ).hom := fun hA s ↦ by
  cases s with
  | inl a => exact congrArg (tag1 4) (heI hA a)
  | inr b => exact congrArg (tag1 5) (heJ hA b)
private theorem zeroSubP {X Y : Sch} (f : X ⟶ Y) :
    PresR (subE f (zrR Y)) (zrR X) (eqToHom (zeroInstance_subst f)) := fun _ a ↦ PEmpty.elim a
private theorem termSubP {X Y : Sch} (f : X ⟶ Y) :
    PresR (subE f (tmR Y)) (tmR X) (eqToHom (terminalInstance_subst f)) := fun _ _ ↦ rfl

/-- Induced `RO` equivalence between dependent product encodings `piR eI₁ eG₁` and `piR eI₂ eG₂`. -/
theorem piRCoh {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₁ eX₂) {I₁ : RelCat X₁} {I₂ : RelCat X₂} {eI₁ : REnc I₁} {eI₂ : REnc I₂}
    (hI : RO (sIso hX).hom eI₁ eI₂) {G₁ : RelCat (elementsSchema I₁)}
    {G₂ : RelCat (elementsSchema I₂)} {eG₁ : REnc G₁} {eG₂ : REnc G₂}
    (hG : RO (sIso (elCoh hX hI)).hom eG₁ eG₂) :
    RO (sIso hX).hom (piR eI₁ eG₁) (piR eI₂ eG₂) := by
  have hc := sUniq (elCoh hX hI) (presSCmp (elIsoP _ (roIso hI) (roPres hI))
    (liftIsoP (sIso hX) (sPres hX) eI₂))
  rw [← hc] at hG; have hG' := rcTr hG (rcSC _ _ eG₂)
  have hf : IsDisplay (sIso hX).hom := .of_isIso _
  exact rcTr ⟨piProdCong (roIso hI) (rIso hG'), piCongPres (roIso hI) (roPres hI) (rIso hG')
    (rPres hG')⟩ (rcSy ⟨piProdSubstIso hf I₂ G₂, piSubPres hf eI₂ eG₂⟩)

/-- Induced `RO` equivalence between dependent sum encodings `sgR eI₁ eG₁` and `sgR eI₂ eG₂`. -/
theorem sgRCoh {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₁ eX₂) {I₁ : RelCat X₁} {I₂ : RelCat X₂} {eI₁ : REnc I₁} {eI₂ : REnc I₂}
    (hI : RO (sIso hX).hom eI₁ eI₂) {G₁ : RelCat (elementsSchema I₁)}
    {G₂ : RelCat (elementsSchema I₂)} {eG₁ : REnc G₁} {eG₂ : REnc G₂}
    (hG : RO (sIso (elCoh hX hI)).hom eG₁ eG₂) :
    RO (sIso hX).hom (sgR eI₁ eG₁) (sgR eI₂ eG₂) := by
  have hc := sUniq (elCoh hX hI) (presSCmp (elIsoP _ (roIso hI) (roPres hI))
    (liftIsoP (sIso hX) (sPres hX) eI₂))
  rw [← hc] at hG; have hG' := rcTr hG (rcSC _ _ eG₂)
  exact rcTr ⟨sigmaProdCong (roIso hI) (rIso hG'), sigmaCongP (roIso hI) (roPres hI) (rIso hG')
    (rPres hG')⟩ (rcSy ⟨eqToIso (sigmaProd_subst _ I₂ G₂), sigmaSubP _ eI₂ eG₂⟩)

/-- Induced `RO` equivalence between disjoint union encodings `smR eI₁ eK₁` and `smR eI₂ eK₂`. -/
theorem smRCoh {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₁ eX₂) {I₁ K₁ : RelCat X₁} {I₂ K₂ : RelCat X₂} {eI₁ : REnc I₁}
    {eI₂ : REnc I₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂} (hI : RO (sIso hX).hom eI₁ eI₂)
    (hK : RO (sIso hX).hom eK₁ eK₂) : RO (sIso hX).hom (smR eI₁ eK₁) (smR eI₂ eK₂) :=
  rcTr ⟨sumInstanceCong (roIso hI) (roIso hK), sumCongP (roIso hI) (roPres hI)
    (roIso hK) (roPres hK)⟩ (rcSy ⟨eqToIso (sumInstance_subst _ I₂ K₂), sumSubP _ eI₂ eK₂⟩)

/-- Induced `RO` equivalence between empty instance encodings `zrR X₁` and `zrR X₂`. -/
theorem zrRCoh {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₁ eX₂) : RO (sIso hX).hom (zrR X₁) (zrR X₂) :=
  rcSy ⟨eqToIso (zeroInstance_subst (sIso hX).hom), zeroSubP _⟩

/-- Induced `RO` equivalence between terminal instance encodings `tmR X₁` and `tmR X₂`. -/
theorem tmRCoh {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₁ eX₂) : RO (sIso hX).hom (tmR X₁) (tmR X₂) :=
  rcSy ⟨eqToIso (terminalInstance_subst (sIso hX).hom), termSubP _⟩

/-- Substitution of `sigmaProd` preserves fiber codes. -/
theorem sigmaSubPres {X Y : SimplicialSchema.{0}} (f : X ⟶ Y) {J : RelCat Y}
    {G : RelCat (elementsSchema J)} (eJ : REnc J) (eG : REnc G) :
    RO f (sgR (subE f eJ) (subE (liftHom f J) eG)) (sgR eJ eG) :=
  rcSy ⟨eqToIso (sigmaProd_subst f J G), sigmaSubP f eJ eG⟩

/-- Substitution of `sumInstance` preserves fiber codes. -/
theorem sumSubPres {X Y : SimplicialSchema.{0}} (f : X ⟶ Y) {I J : RelCat Y}
    (eI : REnc I) (eJ : REnc J) : RO f (smR (subE f eI) (subE f eJ)) (smR eI eJ) :=
  rcSy ⟨eqToIso (sumInstance_subst f I J), sumSubP f eI eJ⟩

/-- Substitution of `zeroInstance` preserves fiber codes. -/
theorem zeroSubPres {X Y : SimplicialSchema.{0}} (f : X ⟶ Y) : RO f (zrR X) (zrR Y) :=
  rcSy ⟨eqToIso (zeroInstance_subst f), zeroSubP f⟩

/-- Substitution of `terminalInstance` preserves fiber codes. -/
theorem termSubPres {X Y : SimplicialSchema.{0}} (f : X ⟶ Y) : RO f (tmR X) (tmR Y) :=
  rcSy ⟨eqToIso (terminalInstance_subst f), termSubP f⟩

/-! ### 3. Term coherence, lifts, and constructor coherence lemmas -/

/-- Coherence relation `TC hS hJ t₁ t₂` equating full tuples `t₁ : Trm J₁` and `t₂ : Trm J₂`
across `sIso hS` and `roIso hJ`. -/
@[expose] def TC {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (hS : SC eX eY)
    {J₁ : RelCat X} {J₂ : RelCat Y} {e₁ : REnc J₁} {e₂ : REnc J₂}
    (hJ : RO (sIso hS).hom e₁ e₂) (t₁ : Trm J₁) (t₂ : Trm J₂) : Prop :=
  t₁ ≫ (roIso hJ).hom = substTrm (sIso hS).hom t₂

/-- Attribute-wise encoding characterization of `TC`. -/
theorem tcIff {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (hS : SC eX eY)
    {J₁ : RelCat X} {J₂ : RelCat Y} {e₁ : REnc J₁} {e₂ : REnc J₂}
    (hJ : RO (sIso hS).hom e₁ e₂) (t₁ : Trm J₁) (t₂ : Trm J₂) :
    TC hS hJ t₁ t₂ ↔ ∀ (A : X) (hA : IsAttr X A),
      e₁.enc hA (t₁.app A) =
        e₂.enc ((sIso hS).hom.map_isAttr hA) (t₂.app ((sIso hS).hom A)) := by
  constructor
  · intro ht A hA
    have h1 : (roIso hJ).hom.hom.app A (t₁.app A) = t₂.app ((sIso hS).hom A) :=
      congrArg (fun u : Trm (subI (sIso hS).hom J₂) ↦ u.app A) ht
    have h3 := roPres hJ hA (t₁.app A); rw [h1] at h3; exact h3.symm
  · intro henc; refine Trm.ext_on_attr fun A hA ↦ (subE (sIso hS).hom e₂).inj hA ?_
    exact (roPres hJ hA (t₁.app A)).trans (henc A hA)

/-- Endomorphic term coherence over `SC eX eX` implies strict equality of full tuples. -/
theorem tcEqRefl {X : SimplicialSchema.{0}} {eX : SEnc X} {J : RelCat X} {eJ : REnc J}
    (hS : SC eX eX) (hJ : RO (sIso hS).hom eJ eJ) {t₁ t₂ : Trm J} (ht : TC hS hJ t₁ t₂) :
    t₁ = t₂ := by
  refine Trm.ext_on_attr fun A hA ↦ eJ.inj hA ?_; have hf := sUniq hS (presSId eX)
  exact ((tcIff hS hJ t₁ t₂).mp ht A hA).trans
    (reEq eJ _ hA (by rw [← hf, SimplicialSchemaHom.id_apply]) (by
      have hf' : (sIso hS).hom = 𝟙 X := hf.symm
      generalize (sIso hS).hom = f at hf'; subst hf'; rfl))

/-- Reflexivity of term coherence `TC`. -/
theorem tcRefl {X : SimplicialSchema.{0}} {eX : SEnc X} {J : RelCat X} {eJ : REnc J}
    (hS : SC eX eX) (hJ : RO (sIso hS).hom eJ eJ) (t : Trm J) : TC hS hJ t t := by
  rw [tcIff]; intro A hA; have hf := sUniq hS (presSId eX)
  exact reEq eJ hA _ (by rw [← hf, SimplicialSchemaHom.id_apply]) (by
    have hf' : (sIso hS).hom = 𝟙 X := hf.symm
    generalize (sIso hS).hom = f at hf'; subst hf'; rfl)

/-- Transitivity of term coherence `TC`. -/
theorem tcTr {X Y Z : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} {eZ : SEnc Z}
    {h₁ : SC eX eY} {h₂ : SC eY eZ} (h₃ : SC eX eZ) {JX : RelCat X} {JY : RelCat Y}
    {JZ : RelCat Z} {eJX : REnc JX} {eJY : REnc JY} {eJZ : REnc JZ}
    {hJ₁ : RO (sIso h₁).hom eJX eJY} {hJ₂ : RO (sIso h₂).hom eJY eJZ}
    (hJ₃ : RO (sIso h₃).hom eJX eJZ) {t₁ : Trm JX} {t₂ : Trm JY} {t₃ : Trm JZ}
    (ht₁ : TC h₁ hJ₁ t₁ t₂) (ht₂ : TC h₂ hJ₂ t₂ t₃) : TC h₃ hJ₃ t₁ t₃ := by
  rw [tcIff]; intro A hA
  have hS : (sIso h₃).hom = (sIso h₁).hom ≫ (sIso h₂).hom :=
    (sUniq h₃ (presSCmp (sPres h₁) (sPres h₂))).symm
  exact ((tcIff h₁ hJ₁ t₁ t₂).mp ht₁ A hA).trans
    (((tcIff h₂ hJ₂ t₂ t₃).mp ht₂ ((sIso h₁).hom A) ((sIso h₁).hom.map_isAttr hA)).trans
      (reEq eJZ _ _ (by rw [← SimplicialSchemaHom.comp_apply, ← hS]) (by
        generalize (sIso h₃).hom = f at hS; subst hS; rfl)))

/-- Symmetry of term coherence `TC`. -/
theorem tcSy {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} {h₁ : SC eX eY}
    (h₂ : SC eY eX) {JX : RelCat X} {JY : RelCat Y} {eJX : REnc JX} {eJY : REnc JY}
    {hJ₁ : RO (sIso h₁).hom eJX eJY} (hJ₂ : RO (sIso h₂).hom eJY eJX) {t₁ : Trm JX}
    {t₂ : Trm JY} (ht : TC h₁ hJ₁ t₁ t₂) : TC h₂ hJ₂ t₂ t₁ := by
  rw [tcIff]; intro B hB
  have hS' : (sIso h₂).hom ≫ (sIso h₁).hom = 𝟙 Y :=
    (sUniq (scRf eY) (presSCmp (sPres h₂) (sPres h₁))).trans (sUniq _ (presSId eY)).symm
  have happ : (sIso h₁).hom ((sIso h₂).hom B) = B := by
    rw [← SimplicialSchemaHom.comp_apply, hS', SimplicialSchemaHom.id_apply]
  exact (((tcIff h₁ hJ₁ t₁ t₂).mp ht ((sIso h₂).hom B) ((sIso h₂).hom.map_isAttr hB)).trans
    (reEq eJY _ hB happ (by rw [happ]))).symm

/-- Transport of a full tuple along a coherent schema/instance equivalence. -/
theorem tcEx {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₂ eX₁) {J₁ : RelCat X₁} {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂}
    (hJ : RO (sIso hX).hom eJ₂ eJ₁) (tm₁ : Trm J₁) : ∃ tm₂ : Trm J₂, TC hX hJ tm₂ tm₁ := by
  let s : terminalInstance X₂ ⟶ subI (sIso hX).hom J₁ := substTrm (sIso hX).hom tm₁
  refine ⟨s ≫ (roIso hJ).inv, ?_⟩; change (s ≫ (roIso hJ).inv) ≫ (roIso hJ).hom = s
  rw [Category.assoc, (roIso hJ).inv_hom_id, Category.comp_id]

/-- Schema-morphism lift relation `SL eX eY f eX₀ eY₀ f₀` up to code-preserving isomorphisms. -/
@[expose] def SL {X Y : SimplicialSchema.{0}} (eX : SEnc X) (eY : SEnc Y) (f : X ⟶ Y)
    {X₀ Y₀ : SimplicialSchema.{0}} (eX₀ : SEnc X₀) (eY₀ : SEnc Y₀) (f₀ : X₀ ⟶ Y₀) : Prop :=
  ∃ (hX : SC eX eX₀) (hY : SC eY₀ eY), f = (sIso hX).hom ≫ f₀ ≫ (sIso hY).hom

/-- Reflexivity of `SL`. -/
theorem slRf {X Y : SimplicialSchema.{0}} (eX : SEnc X) (eY : SEnc Y) (f : X ⟶ Y) :
    SL eX eY f eX eY f :=
  ⟨scRf eX, scRf eY, by rw [sIso_scRf, sIso_scRf, Category.id_comp, Category.comp_id]⟩

/-- Covariance of `SL` under code-preserving schema equivalences. -/
theorem slCv {X₀ Y₀ X Y X₁ Y₁ : SimplicialSchema.{0}} {eX₀ : SEnc X₀} {eY₀ : SEnc Y₀}
    {eX : SEnc X} {eY : SEnc Y} {eX₁ : SEnc X₁} {eY₁ : SEnc Y₁} {f₀ : X₀ ⟶ Y₀}
    {f₁ : X₁ ⟶ Y₁} (h : SL eX₀ eY₀ f₀ eX₁ eY₁ f₁) (hX : SC eX eX₀) (hY : SC eY₀ eY) :
    SL eX eY ((sIso hX).hom ≫ f₀ ≫ (sIso hY).hom) eX₁ eY₁ f₁ := by
  obtain ⟨hX₀, hY₀, rfl⟩ := h; refine ⟨scTr hX hX₀, scTr hY₀ hY, ?_⟩
  rw [sIso_scTr hX hX₀, sIso_scTr hY₀ hY]; simp only [Category.assoc]

/-- Uniqueness up to canonical isomorphism for `SL`. -/
theorem slU {X₁ Y₁ X₂ Y₂ X₀₁ Y₀₁ X₀₂ Y₀₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁}
    {eY₁ : SEnc Y₁} {eX₂ : SEnc X₂} {eY₂ : SEnc Y₂} {eX₀₁ : SEnc X₀₁} {eY₀₁ : SEnc Y₀₁}
    {eX₀₂ : SEnc X₀₂} {eY₀₂ : SEnc Y₀₂} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₀₁ : X₀₁ ⟶ Y₀₁}
    {f₀₂ : X₀₂ ⟶ Y₀₂} (hl₁ : SL eX₁ eY₁ f₁ eX₀₁ eY₀₁ f₀₁)
    (hl₂ : SL eX₂ eY₂ f₂ eX₀₂ eY₀₂ f₀₂) (hX₀ : SC eX₀₁ eX₀₂) (hY₀ : SC eY₀₁ eY₀₂)
    (hcomm : f₀₁ ≫ (sIso hY₀).hom = (sIso hX₀).hom ≫ f₀₂) :
    ∃ (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂), f₁ ≫ (sIso hY).hom = (sIso hX).hom ≫ f₂ := by
  obtain ⟨hX₁, hY₁, rfl⟩ := hl₁; obtain ⟨hX₂, hY₂, rfl⟩ := hl₂
  let hX := scTr hX₁ (scTr hX₀ (scSy hX₂)); let hY := scTr (scSy hY₁) (scTr hY₀ hY₂)
  refine ⟨hX, hY, ?_⟩
  have heX : (sIso hX).hom ≫ (sIso hX₂).hom = (sIso hX₁).hom ≫ (sIso hX₀).hom :=
    presSExt (presSCmp (sPres hX) (sPres hX₂)) (presSCmp (sPres hX₁) (sPres hX₀))
  have heY : (sIso hY₁).hom ≫ (sIso hY).hom = (sIso hY₀).hom ≫ (sIso hY₂).hom :=
    presSExt (presSCmp (sPres hY₁) (sPres hY)) (presSCmp (sPres hY₀) (sPres hY₂))
  rw [Category.assoc, Category.assoc, heY, ← Category.assoc f₀₁, hcomm, Category.assoc,
    ← Category.assoc, ← heX, Category.assoc]

/-- Full-tuple lift relation `TL eX eJ tm eX₀ eJ₀ tm₀` up to coherent isomorphisms. -/
@[expose] def TL {X : SimplicialSchema.{0}} (eX : SEnc X) {J : RelCat X} (eJ : REnc J) (tm : Trm J)
    {X₀ : SimplicialSchema.{0}} (eX₀ : SEnc X₀) {J₀ : RelCat X₀} (eJ₀ : REnc J₀)
    (tm₀ : Trm J₀) : Prop :=
  ∃ (hX : SC eX eX₀) (hJ : RO (sIso hX).hom eJ eJ₀), TC hX hJ tm tm₀

/-- Reflexivity of `TL`. -/
theorem tlRf {X : SimplicialSchema.{0}} (eX : SEnc X) {J : RelCat X} (eJ : REnc J)
    (tm : Trm J) : TL eX eJ tm eX eJ tm :=
  ⟨scRf eX, ro_refl eX eJ, tcRefl _ _ tm⟩

/-- Covariance of `TL` under coherent schema/instance equivalences. -/
theorem tlCv {X₀ X X₁ : SimplicialSchema.{0}} {eX₀ : SEnc X₀} {eX : SEnc X}
    {eX₁ : SEnc X₁} {J₀ : RelCat X₀} {J : RelCat X} {J₁ : RelCat X₁} {eJ₀ : REnc J₀}
    {eJ : REnc J} {eJ₁ : REnc J₁} {tm₀ : Trm J₀} {tm : Trm J} {tm₁ : Trm J₁}
    (h : TL eX₀ eJ₀ tm₀ eX₁ eJ₁ tm₁) (hX : SC eX eX₀) (hJ : RO (sIso hX).hom eJ eJ₀)
    (ht : TC hX hJ tm tm₀) : TL eX eJ tm eX₁ eJ₁ tm₁ := by
  obtain ⟨hX₀, hJ₀, ht₀⟩ := h; have hX' := scTr hX hX₀
  have hS : (sIso hX').hom = (sIso hX).hom ≫ (sIso hX₀).hom := sIso_scTr hX hX₀
  have hJ' : RO (sIso hX').hom eJ eJ₁ := by rw [hS]; exact rcOnC hJ hJ₀
  exact ⟨hX', hJ', tcTr hX' hJ' ht ht₀⟩

/-- Uniqueness up to coherent isomorphism for `TL`. -/
theorem tlU {X₁ X₂ X₀₁ X₀₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    {eX₀₁ : SEnc X₀₁} {eX₀₂ : SEnc X₀₂} {J₁ : RelCat X₁} {J₂ : RelCat X₂} {J₀₁ : RelCat X₀₁}
    {J₀₂ : RelCat X₀₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {eJ₀₁ : REnc J₀₁} {eJ₀₂ : REnc J₀₂}
    {tm₁ : Trm J₁} {tm₂ : Trm J₂} {tm₀₁ : Trm J₀₁} {tm₀₂ : Trm J₀₂}
    (hl₁ : TL eX₁ eJ₁ tm₁ eX₀₁ eJ₀₁ tm₀₁) (hl₂ : TL eX₂ eJ₂ tm₂ eX₀₂ eJ₀₂ tm₀₂)
    (hX₀ : SC eX₀₁ eX₀₂) (hJ₀ : RO (sIso hX₀).hom eJ₀₁ eJ₀₂) (ht₀ : TC hX₀ hJ₀ tm₀₁ tm₀₂) :
    ∀ (hX : SC eX₁ eX₂) (hJ : RO (sIso hX).hom eJ₁ eJ₂), TC hX hJ tm₁ tm₂ := by
  intro hX hJ; obtain ⟨hX₁, hR₁, ht₁⟩ := hl₁; obtain ⟨hX₂, hR₂, ht₂⟩ := hl₂
  have hX₁₀ := scTr hX₁ hX₀
  have hR₁₀ : RO (sIso hX₁₀).hom eJ₁ eJ₀₂ := ro_trans hX₁ hX₀ hR₁ hJ₀
  have ht₁₀ := tcTr hX₁₀ hR₁₀ ht₁ ht₀
  exact tcTr hX hJ ht₁₀ (tcSy (scSy hX₂) (ro_symm hX₂ hR₂) ht₂)

/-- Lifted double projection into `elementsSchema (sigmaProd J G)`. -/
abbrev sgL {X : SimplicialSchema.{0}} (J : RelCat X) (G : RelCat (elementsSchema J)) :
    elementsSchema (substInstance (elementsProj G)
      (substInstance (elementsProj J) (sigmaProd J G))) ⟶
      elementsSchema (sigmaProd J G) :=
  eqToHom (congrArg elementsSchema
    (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm) ≫
    liftHom (elementsProj G ≫ elementsProj J) (sigmaProd J G)

/-- Lifted generic variable section into `elementsSchema (idInstance J)`. -/
abbrev idL {X : SimplicialSchema.{0}} (J : RelCat X) :=
  liftHom (sectionHom (genericVar J)) (idInstance J)

/-- Lifted left projection into `elementsSchema (sumInstance I J)`. -/
abbrev slL {X : SimplicialSchema.{0}} (I J : RelCat X) :=
  liftHom (elementsProj I) (sumInstance I J)

/-- Lifted right projection into `elementsSchema (sumInstance I J)`. -/
abbrev slR {X : SimplicialSchema.{0}} (I J : RelCat X) :=
  liftHom (elementsProj J) (sumInstance I J)

/-- Dependent motive pulled back to the minor-premise context of `recSigma`. -/
abbrev SgC {X : SimplicialSchema.{0}} (K : RelCat X) (G : RelCat (elementsSchema K))
    (C : RelCat (elementsSchema (sigmaProd K G))) :=
  substInstance (sectionHom (pairTrm K G)) (substInstance (sgL K G) C)

/-- Fiber encoding for `SgC K G C`. -/
abbrev sgE {X : SimplicialSchema.{0}} {K : RelCat X} {G : RelCat (elementsSchema K)}
    {C : RelCat (elementsSchema (sigmaProd K G))} (eC : REnc C) : REnc (SgC K G C) :=
  subE (sectionHom (pairTrm K G)) (subE (sgL K G) eC)

/-- Dependent motive pulled back to the minor-premise context of `recId`. -/
abbrev IdC {X : SimplicialSchema.{0}} (K : RelCat X)
    (C : RelCat (elementsSchema (idInstance K))) :=
  substInstance (sectionHom (reflTrm K)) (substInstance (idL K) C)

/-- Fiber encoding for `IdC K C`. -/
abbrev idE {X : SimplicialSchema.{0}} {K : RelCat X}
    {C : RelCat (elementsSchema (idInstance K))} (eC : REnc C) : REnc (IdC K C) :=
  subE (sectionHom (reflTrm K)) (subE (idL K) eC)

/-- Dependent motive pulled back to the left minor-premise context of `recSum`. -/
abbrev IlC {X : SimplicialSchema.{0}} (I K : RelCat X)
    (C : RelCat (elementsSchema (sumInstance I K))) :=
  substInstance (sectionHom (inlTrm I K)) (substInstance (slL I K) C)

/-- Fiber encoding for `IlC I K C`. -/
abbrev ilE {X : SimplicialSchema.{0}} {I K : RelCat X}
    {C : RelCat (elementsSchema (sumInstance I K))} (eC : REnc C) : REnc (IlC I K C) :=
  subE (sectionHom (inlTrm I K)) (subE (slL I K) eC)

/-- Dependent motive pulled back to the right minor-premise context of `recSum`. -/
abbrev IrC {X : SimplicialSchema.{0}} (I K : RelCat X)
    (C : RelCat (elementsSchema (sumInstance I K))) :=
  substInstance (sectionHom (inrTrm I K)) (substInstance (slR I K) C)

/-- Fiber encoding for `IrC I K C`. -/
abbrev irE {X : SimplicialSchema.{0}} {I K : RelCat X}
    {C : RelCat (elementsSchema (sumInstance I K))} (eC : REnc C) : REnc (IrC I K C) :=
  subE (sectionHom (inrTrm I K)) (subE (slR I K) eC)

/-- Projection compatibility for `sIso (elCoh hS hJ)`. -/
theorem elProj {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hS : SC eX₁ eX₂) {J₁ : RelCat X₁} {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂}
    (hJ : RO (sIso hS).hom eJ₁ eJ₂) :
    (sIso (elCoh hS hJ)).hom ≫ elementsProj J₂ = elementsProj J₁ ≫ (sIso hS).hom := by
  rw [← sUniq (elCoh hS hJ) (presSCmp (elIsoP eX₁ (roIso hJ) (roPres hJ))
    (liftIsoP (sIso hS) (sPres hS) eJ₂))]
  rw [Category.assoc, liftIso_hom_comp_elementsProj, ← Category.assoc,
    elementsIso_hom_comp_elementsProj]

/-- Section compatibility for `TC hS hJ ta₁ ta₂`. -/
theorem secTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hS : SC eX₁ eX₂) {J₁ : RelCat X₁} {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂}
    (hJ : RO (sIso hS).hom eJ₁ eJ₂) {ta₁ : Trm J₁} {ta₂ : Trm J₂} (ht : TC hS hJ ta₁ ta₂) :
    sectionHom ta₁ ≫ (sIso (elCoh hS hJ)).hom = (sIso hS).hom ≫ sectionHom ta₂ := by
  refine extAttrEnc (eSE eX₂ eJ₂) fun A hA ↦ ?_
  have hL := sPres (elCoh hS hJ) (sec ta₁ A) ((sec ta₁).map_isAttr hA)
  change (eSE eX₂ eJ₂).enc ⟨(sIso (elCoh hS hJ)).hom (sec ta₁ A), _⟩ = tag2 1 (eX₂.enc
    ⟨(sIso hS).hom A, _⟩) (eJ₂.enc ((sIso hS).hom.map_isAttr hA) (ta₂.app ((sIso hS).hom A)))
  rw [sPres hS A hA, ← (tcIff hS hJ ta₁ ta₂).mp ht A hA]; exact hL

private theorem elObj {X₁ X₂ : Sch} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hX : SC eX₁ eX₂)
    {J₁ : RelCat X₁} {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂}
    (hJ : RO (sIso hX).hom eJ₁ eJ₂) (e : El J₁) (he : IsAttr _ e) :
    ((sIso (elCoh hX hJ)).hom e).obj = (sIso hX).hom e.obj :=
  sEncInj eX₂ _ _ ((tag2_inj (sPres (elCoh hX hJ) e he)).1.trans (sPres hX e.obj (ae.mp he)).symm)
private theorem elVal {X₁ X₂ : Sch} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hX : SC eX₁ eX₂)
    {J₁ : RelCat X₁} {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂}
    (hJ : RO (sIso hX).hom eJ₁ eJ₂) (e : El J₁) (he : IsAttr _ e) :
    eJ₂.enc (ae.mp ((sIso (elCoh hX hJ)).hom.map_isAttr he))
      ((sIso (elCoh hX hJ)).hom e).val = eJ₁.enc (ae.mp he) e.val :=
  (tag2_inj (sPres (elCoh hX hJ) e he)).2

/-- Lift compatibility across a commuting square of schema morphisms. -/
theorem liftComm {X₁ X₂ Y₁ Y₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    {eY₁ : SEnc Y₁} {eY₂ : SEnc Y₂} (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂) {J₁ : RelCat X₁}
    {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} (hJ : RO (sIso hX).hom eJ₁ eJ₂)
    {f₁ : Y₁ ⟶ X₁} {f₂ : Y₂ ⟶ X₂} (hcomm : f₁ ≫ (sIso hX).hom = (sIso hY).hom ≫ f₂)
    (hSub : RO (sIso hY).hom (subE f₁ eJ₁) (subE f₂ eJ₂)) :
    (sIso (elCoh hY hSub)).hom ≫ liftHom f₂ J₂ = liftHom f₁ J₁ ≫ (sIso (elCoh hX hJ)).hom := by
  refine extAttrEnc (eSE eX₂ eJ₂) fun e he ↦ ?_
  have hobj : f₂ ((sIso (elCoh hY hSub)).hom e).obj =
      ((sIso (elCoh hX hJ)).hom (liftHom f₁ J₁ e)).obj := by
    rw [elObj hY hSub e he, elObj hX hJ _ ((liftHom f₁ J₁).map_isAttr he),
      ← SimplicialSchemaHom.comp_apply, ← hcomm, SimplicialSchemaHom.comp_apply]; rfl
  exact elEncEq eX₂ eJ₂ _ _ (elExt hobj (reHInj eJ₂ hobj _ _
    ((elVal hY hSub e he).trans (elVal hX hJ _ ((liftHom f₁ J₁).map_isAttr he)).symm)))

private theorem piEvLam {X : Sch} {J : RelCat X} {G : RelCat (El J)} {A : X} (hA : IsAttr X A)
    (tb : Trm G) (a : J.obj.obj A) :
    piEv J G hA ((lambdaPi tb).app A) a = tb.app (mk' A a) := by
  rw [piProdAttrEquiv_apply]
  have h1 : (piProdIsoXiProd J G).hom.hom.app A ((lambdaPi tb).app A) = (lambdaXi tb).app A :=
    FintypeCat.inv_hom_id_apply (relIsoApp (piProdIsoXiProd J G) A) ((lambdaXi tb).app A)
  rw [h1]; rfl
private theorem heqMap {X : Sch} (K : RelCat X) {A₁ A₂ : X} (h : A₁ = A₂) (v : K.obj.obj A₁) :
    HEq v (K.obj.map (eqToHom h) v) := by subst h; simp

/-- Substitution coherence for full tuples `substTrm`. -/
theorem substTC {X₁ X₂ Y₁ Y₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    {eY₁ : SEnc Y₁} {eY₂ : SEnc Y₂} (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂) {K₁ : RelCat X₁}
    {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂} (hK : RO (sIso hX).hom eK₁ eK₂)
    {f₁ : Y₁ ⟶ X₁} {f₂ : Y₂ ⟶ X₂} (hcomm : f₁ ≫ (sIso hX).hom = (sIso hY).hom ≫ f₂)
    (hSub : RO (sIso hY).hom (subE f₁ eK₁) (subE f₂ eK₂)) {ta₁ : Trm K₁} {ta₂ : Trm K₂}
    (ht : TC hX hK ta₁ ta₂) : TC hY hSub (substTrm f₁ ta₁) (substTrm f₂ ta₂) := by
  rw [tcIff]; intro B hB
  have happ : (sIso hX).hom (f₁ B) = f₂ ((sIso hY).hom B) := by
    rw [← SimplicialSchemaHom.comp_apply, hcomm, SimplicialSchemaHom.comp_apply]
  exact ((tcIff hX hK ta₁ ta₂).mp ht (f₁ B) (f₁.map_isAttr hB)).trans
    (reEq eK₂ _ (f₂.map_isAttr ((sIso hY).hom.map_isAttr hB)) happ (by
      change HEq (ta₂.app ((sIso hX).hom (f₁ B))) (ta₂.app (f₂ ((sIso hY).hom B))); rw [happ]))

/-- Coherence of generic variable tuples `genericVar`. -/
theorem varTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hΓ : SC eX₁ eX₂)
    {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hΓ).hom eK₁ eK₂) :
    TC (elCoh hΓ hK) (rcComm hΓ (elCoh hΓ hK) hK (elProj hΓ hK).symm)
      (genericVar K₁) (genericVar K₂) := by
  rw [tcIff]; intro e he; exact (elVal hΓ hK e he).symm

/-- Coherence of `λ`-abstraction tuples `lambdaPi`. -/
theorem lamTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hX : SC eX₁ eX₂)
    {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hX).hom eK₁ eK₂) {G₁ : RelCat (elementsSchema K₁)}
    {G₂ : RelCat (elementsSchema K₂)} {eG₁ : REnc G₁} {eG₂ : REnc G₂}
    (hG : RO (sIso (elCoh hX hK)).hom eG₁ eG₂) {tb₁ : Trm G₁} {tb₂ : Trm G₂}
    (htb : TC (elCoh hX hK) hG tb₁ tb₂) (hPi : RO (sIso hX).hom (piR eK₁ eG₁) (piR eK₂ eG₂)) :
    TC hX hPi (lambdaPi tb₁) (lambdaPi tb₂) := by
  rw [tcIff]; intro A hA; rw [piREq, piREq]; apply congrArg (tag1 6); apply congrArg entriesCode
  apply congrArg (fun s : Finset _ ↦ s.sort pairLe); ext p; rw [Finset.mem_image, Finset.mem_image]
  have hEl := elCoh hX hK; have hinv := presSInv (sIso hEl) (sPres hEl); constructor
  · rintro ⟨a₁, -, rfl⟩; let e₁ : El K₁ := mk' A a₁; have he₁ : IsAttr _ e₁ := ak hA a₁
    have hobj := elObj hX hK e₁ he₁
    let a₂ : K₂.obj.obj ((sIso hX).hom A) :=
      K₂.obj.map (eqToHom hobj) ((sIso hEl).hom e₁).val
    refine ⟨a₂, @Finset.mem_univ _ FintypeCat.fintype a₂, Prod.ext
      ((reMEq eK₂ hobj _ ((sIso hX).hom.map_isAttr hA) _).trans (elVal hX hK e₁ he₁)) ?_⟩
    have heq : (sIso hEl).hom e₁ = mk' ((sIso hX).hom A) a₂ := elExt hobj (heqMap K₂ hobj _)
    rw [piEvLam, piEvLam]
    exact (reEq eG₂ (ak ((sIso hX).hom.map_isAttr hA) a₂) ((sIso hEl).hom.map_isAttr he₁)
      heq.symm (by change HEq (tb₂.app (mk' ((sIso hX).hom A) a₂)) (tb₂.app ((sIso hEl).hom e₁))
                   rw [heq])).trans ((tcIff hEl hG tb₁ tb₂).mp htb e₁ he₁).symm
  · rintro ⟨a₂, -, rfl⟩; let e₂ : El K₂ := mk' ((sIso hX).hom A) a₂
    have he₂ : IsAttr _ e₂ := ak ((sIso hX).hom.map_isAttr hA) a₂
    have hp := tag2_inj (hinv e₂ he₂)
    have hobj : ((sIso hEl).inv e₂).obj = A := sEncInj eX₁ _ _ (hp.1.trans (sPres hX A hA))
    let a₁ : K₁.obj.obj A := K₁.obj.map (eqToHom hobj) ((sIso hEl).inv e₂).val
    refine ⟨a₁, @Finset.mem_univ _ FintypeCat.fintype a₁, Prod.ext
      ((reMEq eK₁ hobj _ hA _).trans hp.2) ?_⟩
    have heq : (sIso hEl).inv e₂ = mk' A a₁ := elExt hobj (heqMap K₁ hobj _)
    have heq' : (sIso hEl).hom (mk' A a₁) = e₂ := by
      rw [← heq]; exact DFunLike.congr_fun (sIso hEl).inv_hom_id e₂
    rw [piEvLam, piEvLam]
    exact ((tcIff hEl hG tb₁ tb₂).mp htb (mk' A a₁) (ak hA a₁)).trans
      (reEq eG₂ ((sIso hEl).hom.map_isAttr (ak hA a₁)) he₂ heq' (by
        change HEq (tb₂.app ((sIso hEl).hom (mk' A a₁))) (tb₂.app e₂); rw [heq']))

/-- Coherence of `Π`-application tuples `appPi`. -/
theorem appTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hX : SC eX₁ eX₂)
    {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hX).hom eK₁ eK₂) {G₁ : RelCat (elementsSchema K₁)}
    {G₂ : RelCat (elementsSchema K₂)} {eG₁ : REnc G₁} {eG₂ : REnc G₂}
    (hG : RO (sIso (elCoh hX hK)).hom eG₁ eG₂)
    (hPi : RO (sIso hX).hom (piR eK₁ eG₁) (piR eK₂ eG₂)) {tf₁ : Trm (piProd K₁ G₁)}
    {tf₂ : Trm (piProd K₂ G₂)} (htf : TC hX hPi tf₁ tf₂) :
    TC (elCoh hX hK) hG (appPi tf₁) (appPi tf₂) := by
  rw [tcIff]; intro e he; have he' : IsAttr X₁ e.obj := ae.mp he
  have hpi := (tcIff hX hPi tf₁ tf₂).mp htf e.obj he'; rw [piREq, piREq] at hpi
  have hs := finSortEq (entriesCode_inj (tag1_inj hpi))
  have hmem : (eK₁.enc he' e.val,
      eG₁.enc (ak he' e.val) (piEv K₁ G₁ he' (tf₁.app e.obj) e.val)) ∈
      (@Finset.univ _ FintypeCat.fintype).image (fun a₂ : K₂.obj.obj ((sIso hX).hom e.obj) ↦
        (eK₂.enc ((sIso hX).hom.map_isAttr he') a₂, eG₂.enc (ak ((sIso hX).hom.map_isAttr he') a₂)
          (piEv K₂ G₂ ((sIso hX).hom.map_isAttr he') (tf₂.app ((sIso hX).hom e.obj)) a₂))) := by
    rw [← hs]; exact Finset.mem_image_of_mem _ (@Finset.mem_univ _ FintypeCat.fintype e.val)
  obtain ⟨a₂, -, ha₂⟩ := Finset.mem_image.mp hmem; have hobj := elObj hX hK e he
  have haeq : K₂.obj.map (eqToHom hobj) ((sIso (elCoh hX hK)).hom e).val = a₂ :=
    eK₂.inj ((sIso hX).hom.map_isAttr he') ((reMEq eK₂ hobj _ _ _).trans
      ((elVal hX hK e he).trans (congrArg Prod.fst ha₂).symm))
  have he₂ : (sIso (elCoh hX hK)).hom e = mk' ((sIso hX).hom e.obj) a₂ := elExt hobj (by
    have aux : ∀ {A₁ A₂ : X₂} (h : A₁ = A₂) (v : K₂.obj.obj A₁) (w : K₂.obj.obj A₂),
        K₂.obj.map (eqToHom h) v = w → HEq v w := by
      rintro _ _ rfl v w hv; rw [rel_map_eqToHom_self] at hv; subst hv; rfl
    exact aux hobj _ _ haeq)
  have h1 : eG₁.enc he ((appPi tf₁).app e) = eG₁.enc (ak he' e.val) (piEv K₁ G₁ he'
      (tf₁.app e.obj) e.val) := reEq eG₁ he _ (SchemaElem.mk'_obj_val e).symm (by
    change HEq ((appPi tf₁).app e) ((appPi tf₁).app (mk' e.obj e.val)); rfl)
  have h2 : eG₂.enc (ak ((sIso hX).hom.map_isAttr he') a₂) (piEv K₂ G₂ ((sIso hX).hom.map_isAttr
        he') (tf₂.app ((sIso hX).hom e.obj)) a₂) = eG₂.enc ((sIso (elCoh hX hK)).hom.map_isAttr he)
      ((appPi tf₂).app ((sIso (elCoh hX hK)).hom e)) := reEq eG₂ _ _ he₂.symm (by
    change HEq ((appPi tf₂).app (mk' ((sIso hX).hom e.obj) a₂))
      ((appPi tf₂).app ((sIso (elCoh hX hK)).hom e)); rw [he₂])
  exact h1.trans ((congrArg Prod.snd ha₂).symm.trans h2)

/-- Coherence of `Σ`-pairing tuples `pairTrm`. -/
theorem pairTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hΓ : SC eX₁ eX₂)
    {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hΓ).hom eK₁ eK₂) {G₁ : RelCat (elementsSchema K₁)}
    {G₂ : RelCat (elementsSchema K₂)} {eG₁ : REnc G₁} {eG₂ : REnc G₂}
    (hG : RO (sIso (elCoh hΓ hK)).hom eG₁ eG₂)
    (hSig : RO (sIso hΓ).hom (sgR eK₁ eG₁) (sgR eK₂ eG₂)) :
    TC (elCoh (elCoh hΓ hK) hG) (rcComm (elCoh hΓ hK) (elCoh (elCoh hΓ hK) hG)
      (rcComm hΓ (elCoh hΓ hK) hSig (elProj hΓ hK).symm) (elProj (elCoh hΓ hK) hG).symm)
      (pairTrm K₁ G₁) (pairTrm K₂ G₂) := by
  rw [tcIff]; intro e he
  have hobj := elObj (elCoh hΓ hK) hG e he; have hk := elVal hΓ hK e.obj (ae.mp he)
  exact congrArg₂ (tag2 3) (hk.symm.trans (reEq eK₂ _ _ (congrArg SchemaElem.obj hobj.symm)
    (by have aux : ∀ {r₁ r₂ : El K₂} (hr : r₁ = r₂), HEq r₁.val r₂.val := by rintro _ _ rfl; rfl
        exact aux hobj.symm))) (elVal (elCoh hΓ hK) hG e he).symm

/-- Commutativity of `sec (pairTrm K G) ≫ sgL K G` under `elCoh`. -/
theorem sigComm {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hΓ : SC eX₁ eX₂) {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hΓ).hom eK₁ eK₂) {G₁ : RelCat (elementsSchema K₁)}
    {G₂ : RelCat (elementsSchema K₂)} {eG₁ : REnc G₁} {eG₂ : REnc G₂}
    (hG : RO (sIso (elCoh hΓ hK)).hom eG₁ eG₂)
    (hSig : RO (sIso hΓ).hom (sgR eK₁ eG₁) (sgR eK₂ eG₂)) :
    (sectionHom (pairTrm K₁ G₁) ≫ sgL K₁ G₁) ≫ (sIso (elCoh hΓ hSig)).hom =
      (sIso (elCoh (elCoh hΓ hK) hG)).hom ≫ (sectionHom (pairTrm K₂ G₂) ≫ sgL K₂ G₂) := by
  refine extAttrEnc (eSE eX₂ (sgR eK₂ eG₂)) fun e he ↦ ?_
  have hp1 := tag2_inj (sPres (elCoh (elCoh hΓ hK) hG) e he); have hp2 := tag2_inj hp1.1
  have he' : IsAttr X₁ e.obj.obj := ae.mp (ae.mp he)
  have hL := (sPres (elCoh hΓ hSig) _ ((sgL K₁ G₁).map_isAttr
    ((sec _).map_isAttr he))).trans (elEncEq eX₁ (sgR eK₁ eG₁) _ (ak he' _)
    (sigmaPair_to_of K₁ G₁ e))
  have he₂' : IsAttr X₂ ((sIso (elCoh (elCoh hΓ hK) hG)).hom e).obj.obj :=
    ae.mp (ae.mp ((sIso _).hom.map_isAttr he))
  let hRa : IsAttr (El (sigmaProd K₂ G₂)) (((sIso (elCoh (elCoh hΓ hK) hG)).hom ≫
      sec (pairTrm K₂ G₂) ≫ sgL K₂ G₂) e) :=
    ((sIso (elCoh (elCoh hΓ hK) hG)).hom ≫ sec (pairTrm K₂ G₂) ≫ sgL K₂ G₂).map_isAttr he
  have hR := (elEncEq eX₂ (sgR eK₂ eG₂) hRa (ak he₂' _)
    (sigmaPair_to_of K₂ G₂ ((sIso (elCoh (elCoh hΓ hK) hG)).hom e))).trans
    (congrArg₂ (tag2 1) hp2.1 (congrArg₂ (tag2 3) hp2.2 hp1.2))
  exact hL.trans hR.symm

/-- Coherence of `Σ`-eliminator tuples `recSigma`. -/
theorem recSigTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₁ eX₂) {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hX).hom eK₁ eK₂) {G₁ : RelCat (elementsSchema K₁)}
    {G₂ : RelCat (elementsSchema K₂)} {eG₁ : REnc G₁} {eG₂ : REnc G₂}
    (hG : RO (sIso (elCoh hX hK)).hom eG₁ eG₂)
    (hSig : RO (sIso hX).hom (sgR eK₁ eG₁) (sgR eK₂ eG₂))
    {C₁ : RelCat (elementsSchema (sigmaProd K₁ G₁))}
    {C₂ : RelCat (elementsSchema (sigmaProd K₂ G₂))} {eC₁ : REnc C₁} {eC₂ : REnc C₂}
    (hC : RO (sIso (elCoh hX hSig)).hom eC₁ eC₂)
    (hC₀ : RO (sIso (elCoh (elCoh hX hK) hG)).hom (sgE eC₁) (sgE eC₂))
    {tc₀₁ : Trm (SgC K₁ G₁ C₁)} {tc₀₂ : Trm (SgC K₂ G₂ C₂)}
    (htc₀ : TC (elCoh (elCoh hX hK) hG) hC₀ tc₀₁ tc₀₂) :
    TC (elCoh hX hSig) hC (recSigma tc₀₁) (recSigma tc₀₂) := by
  rw [tcIff]; intro p hp; let p₂ := (sIso (elCoh hX hSig)).hom p
  have hp₂ : IsAttr _ p₂ := (sIso (elCoh hX hSig)).hom.map_isAttr hp
  let q₁ : El G₁ := mk' (mk' p.obj (sigmaProdFst p.val)) (sigmaProdSnd p.val)
  let q₂ : El G₂ := mk' (mk' p₂.obj (sigmaProdFst p₂.val)) (sigmaProdSnd p₂.val)
  have hq₁ : IsAttr _ q₁ := ak (ak (ae.mp hp) _) _
  have hq₂ : IsAttr _ q₂ := ak (ak (ae.mp hp₂) _) _
  have hq : (sIso (elCoh (elCoh hX hK) hG)).hom q₁ = q₂ := by
    refine sEncInj (eSE (eSE eX₂ eK₂) eG₂) ((sIso _).hom.map_isAttr hq₁) hq₂ ?_
    have hp_enc := tag2_inj (sPres (elCoh hX hSig) p hp); have hp_sig := tag2_inj hp_enc.2
    exact (sPres (elCoh (elCoh hX hK) hG) q₁ hq₁).trans
      (congrArg₂ (tag2 1) (congrArg₂ (tag2 1) hp_enc.1.symm hp_sig.1.symm) hp_sig.2.symm)
  exact (reMEq eC₁ _ _ hp (tc₀₁.app q₁)).trans
    (((tcIff (elCoh (elCoh hX hK) hG) hC₀ tc₀₁ tc₀₂).mp htc₀ q₁ hq₁).trans
      ((reEq (sgE eC₂) _ hq₂ hq (by rw [hq])).trans (reMEq eC₂ _ _ hp₂ (tc₀₂.app q₂)).symm))

/-- Commutativity of `sectionHom (genericVar K)` under `elCoh`. -/
theorem reflComm {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hΓ : SC eX₁ eX₂) {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hΓ).hom eK₁ eK₂) (hEl₂ : SC (idSE eX₁ eK₁) (idSE eX₂ eK₂)) :
    sectionHom (genericVar K₁) ≫ (sIso hEl₂).hom =
      (sIso (elCoh hΓ hK)).hom ≫ sectionHom (genericVar K₂) := by
  refine extAttrEnc (idSE eX₂ eK₂) fun e he ↦ ?_
  have h1 := tag2_inj (sPres (elCoh hΓ hK) e he)
  exact (sPres hEl₂ _ ((sec _).map_isAttr he)).trans
    (congrArg₂ (tag2 1) (congrArg₂ (tag2 1) h1.1.symm h1.2.symm) h1.2.symm)

/-- Coherence of reflexivity tuples `reflTrm`. -/
theorem reflTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hΓ : SC eX₁ eX₂) {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hΓ).hom eK₁ eK₂) (hEl₂ : SC (idSE eX₁ eK₁) (idSE eX₂ eK₂)) :
    TC (elCoh hΓ hK) (rcComm hEl₂ (elCoh hΓ hK) (idREncCoh _ _ eK₁ eK₂ hEl₂)
      (reflComm hΓ hK hEl₂)) (reflTrm K₁) (reflTrm K₂) := by
  rw [tcIff]; intro _ _; rfl

/-- Commutativity of `sectionHom (reflTrm K) ≫ idL K` under `elCoh`. -/
theorem idComm {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hΓ : SC eX₁ eX₂)
    {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hΓ).hom eK₁ eK₂) (hEl₂ : SC (idSE eX₁ eK₁) (idSE eX₂ eK₂))
    (hId : RO (sIso hEl₂).hom (idR K₁) (idR K₂)) :
    (sectionHom (reflTrm K₁) ≫ idL K₁) ≫ (sIso (elCoh hEl₂ hId)).hom =
      (sIso (elCoh hΓ hK)).hom ≫ (sectionHom (reflTrm K₂) ≫ idL K₂) := by
  refine extAttrEnc (eSE (idSE eX₂ eK₂) (idR K₂)) fun e he ↦ ?_
  have h1 := tag2_inj (sPres (elCoh hΓ hK) e he)
  exact (sPres (elCoh hEl₂ hId) _ ((idL K₁).map_isAttr ((sec _).map_isAttr he))).trans
    (congrArg₂ (tag2 1) (congrArg₂ (tag2 1) (congrArg₂ (tag2 1) h1.1.symm h1.2.symm) h1.2.symm) rfl)

/-- Coherence of identity-eliminator tuples `recId`. -/
theorem recIdTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₁ eX₂) {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hX).hom eK₁ eK₂) (hIdB : SC (idSE eX₁ eK₁) (idSE eX₂ eK₂))
    (hId : RO (sIso hIdB).hom (idR K₁) (idR K₂)) {C₁ : RelCat (elementsSchema (idInstance K₁))}
    {C₂ : RelCat (elementsSchema (idInstance K₂))} {eC₁ : REnc C₁} {eC₂ : REnc C₂}
    (hC : RO (sIso (elCoh hIdB hId)).hom eC₁ eC₂)
    (hC₀ : RO (sIso (elCoh hX hK)).hom (idE eC₁) (idE eC₂)) {tc₀₁ : Trm (IdC K₁ C₁)}
    {tc₀₂ : Trm (IdC K₂ C₂)} (htc₀ : TC (elCoh hX hK) hC₀ tc₀₁ tc₀₂) :
    TC (elCoh hIdB hId) hC (recId tc₀₁) (recId tc₀₂) := by
  rw [tcIff]; intro q hq; let q₂ := (sIso (elCoh hIdB hId)).hom q
  have hq₂ : IsAttr _ q₂ := (sIso (elCoh hIdB hId)).hom.map_isAttr hq
  have hq₁a : IsAttr (El K₁) q.obj.obj := ae.mp (ae.mp hq)
  have hq₂a : IsAttr (El K₂) q₂.obj.obj := ae.mp (ae.mp hq₂)
  have hqobj : (sIso (elCoh hX hK)).hom q.obj.obj = q₂.obj.obj := by
    refine sEncInj (eSE eX₂ eK₂) ((sIso _).hom.map_isAttr hq₁a) hq₂a ?_
    have he2 := tag2_inj (tag2_inj (tag2_inj (sPres (elCoh hIdB hId) q hq)).1).1
    exact (sPres (elCoh hX hK) q.obj.obj hq₁a).trans (congrArg₂ (tag2 1) he2.1.symm he2.2.symm)
  exact (reMEq eC₁ (idRefl_eq K₁ q) _ hq (tc₀₁.app _)).trans
    (((tcIff (elCoh hX hK) hC₀ tc₀₁ tc₀₂).mp htc₀ q.obj.obj hq₁a).trans
      ((reEq (idE eC₂) _ hq₂a hqobj (by rw [hqobj])).trans
        (reMEq eC₂ (idRefl_eq K₂ q₂) _ hq₂ (tc₀₂.app _)).symm))

/-- Coherence of left injection tuples `inlTrm`. -/
theorem inlTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hΓ : SC eX₁ eX₂)
    {I₁ I₂ K₁ K₂ : RelCat _} {eI₁ : REnc I₁} {eI₂ : REnc I₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hI : RO (sIso hΓ).hom eI₁ eI₂) (hSum : RO (sIso hΓ).hom (smR eI₁ eK₁) (smR eI₂ eK₂)) :
    TC (elCoh hΓ hI) (rcComm hΓ (elCoh hΓ hI) hSum (elProj hΓ hI).symm)
      (inlTrm I₁ K₁) (inlTrm I₂ K₂) := by
  rw [tcIff]; intro e he; exact congrArg (tag1 4) (elVal hΓ hI e he).symm

/-- Coherence of right injection tuples `inrTrm`. -/
theorem inrTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hΓ : SC eX₁ eX₂)
    {I₁ I₂ K₁ K₂ : RelCat _} {eI₁ : REnc I₁} {eI₂ : REnc I₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hΓ).hom eK₁ eK₂) (hSum : RO (sIso hΓ).hom (smR eI₁ eK₁) (smR eI₂ eK₂)) :
    TC (elCoh hΓ hK) (rcComm hΓ (elCoh hΓ hK) hSum (elProj hΓ hK).symm)
      (inrTrm I₁ K₁) (inrTrm I₂ K₂) := by
  rw [tcIff]; intro e he; exact congrArg (tag1 5) (elVal hΓ hK e he).symm

/-- Commutativity of `sectionHom (inlTrm I K) ≫ slL I K` under `elCoh`. -/
theorem inlComm {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hΓ : SC eX₁ eX₂)
    {I₁ I₂ K₁ K₂ : RelCat _} {eI₁ : REnc I₁} {eI₂ : REnc I₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hI : RO (sIso hΓ).hom eI₁ eI₂) (hSum : RO (sIso hΓ).hom (smR eI₁ eK₁) (smR eI₂ eK₂)) :
    (sectionHom (inlTrm I₁ K₁) ≫ slL I₁ K₁) ≫ (sIso (elCoh hΓ hSum)).hom =
      (sIso (elCoh hΓ hI)).hom ≫ (sectionHom (inlTrm I₂ K₂) ≫ slL I₂ K₂) := by
  refine extAttrEnc (eSE eX₂ (smR eI₂ eK₂)) fun e he ↦ ?_
  have h1 := tag2_inj (sPres (elCoh hΓ hI) e he)
  exact (sPres (elCoh hΓ hSum) _ ((slL I₁ K₁).map_isAttr ((sec _).map_isAttr he))).trans
    (congrArg₂ (tag2 1) h1.1.symm (congrArg (tag1 4) h1.2.symm))

/-- Commutativity of `sectionHom (inrTrm I K) ≫ slR I K` under `elCoh`. -/
theorem inrComm {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hΓ : SC eX₁ eX₂)
    {I₁ I₂ K₁ K₂ : RelCat _} {eI₁ : REnc I₁} {eI₂ : REnc I₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hK : RO (sIso hΓ).hom eK₁ eK₂) (hSum : RO (sIso hΓ).hom (smR eI₁ eK₁) (smR eI₂ eK₂)) :
    (sectionHom (inrTrm I₁ K₁) ≫ slR I₁ K₁) ≫ (sIso (elCoh hΓ hSum)).hom =
      (sIso (elCoh hΓ hK)).hom ≫ (sectionHom (inrTrm I₂ K₂) ≫ slR I₂ K₂) := by
  refine extAttrEnc (eSE eX₂ (smR eI₂ eK₂)) fun e he ↦ ?_
  have h1 := tag2_inj (sPres (elCoh hΓ hK) e he)
  exact (sPres (elCoh hΓ hSum) _ ((slR I₁ K₁).map_isAttr ((sec _).map_isAttr he))).trans
    (congrArg₂ (tag2 1) h1.1.symm (congrArg (tag1 5) h1.2.symm))

private theorem recSumBr {E₁ E₂ M₁ M₂ S₁ S₂ : Sch} {eE₁ : SEnc E₁} {eE₂ : SEnc E₂}
    (hEl : SC eE₁ eE₂) {C₁ : RelCat S₁} {C₂ : RelCat S₂} {eC₁ : REnc C₁} {eC₂ : REnc C₂}
    {s₁ : E₁ ⟶ M₁} {s₂ : E₂ ⟶ M₂} {l₁ : M₁ ⟶ S₁} {l₂ : M₂ ⟶ S₂}
    {hC₀ : RO (sIso hEl).hom (subE s₁ (subE l₁ eC₁)) (subE s₂ (subE l₂ eC₂))}
    {tc₁ : Trm (subI s₁ (subI l₁ C₁))} {tc₂ : Trm (subI s₂ (subI l₂ C₂))}
    (htc : TC hEl hC₀ tc₁ tc₂) {e : S₁} {e₂ : S₂} (he : IsAttr S₁ e) (he₂ : IsAttr S₂ e₂)
    {q₁ : E₁} {q₂ : E₂} (hq₁ : IsAttr E₁ q₁) (hq₂ : IsAttr E₂ q₂)
    (hq : (sIso hEl).hom q₁ = q₂) (heq₁ : l₁ (s₁ q₁) = e) (heq₂ : l₂ (s₂ q₂) = e₂)
    {f₁ : Trm C₁} {f₂ : Trm C₂} (hL : f₁.app (l₁ (s₁ q₁)) = tc₁.app q₁)
    (hR : f₂.app (l₂ (s₂ q₂)) = tc₂.app q₂) :
    eC₁.enc he (f₁.app e) = eC₂.enc he₂ (f₂.app e₂) :=
  (reEq eC₁ he _ heq₁.symm (by rw [heq₁])).trans ((congrArg (eC₁.enc _) hL).trans
    (((tcIff hEl hC₀ tc₁ tc₂).mp htc q₁ hq₁).trans ((reEq (subE s₂ (subE l₂ eC₂)) _ hq₂ hq
      (by rw [hq])).trans ((congrArg (eC₂.enc _) hR).symm.trans
        (reEq eC₂ _ he₂ heq₂ (by rw [heq₂]))))))

/-- Coherence of coproduct-eliminator tuples `recSum`. -/
theorem recSumTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₁ eX₂) {I₁ I₂ K₁ K₂ : RelCat _} {eI₁ : REnc I₁} {eI₂ : REnc I₂}
    {eK₁ : REnc K₁} {eK₂ : REnc K₂} (hI : RO (sIso hX).hom eI₁ eI₂)
    (hK : RO (sIso hX).hom eK₁ eK₂) (hSum : RO (sIso hX).hom (smR eI₁ eK₁) (smR eI₂ eK₂))
    {C₁ : RelCat (elementsSchema (sumInstance I₁ K₁))}
    {C₂ : RelCat (elementsSchema (sumInstance I₂ K₂))} {eC₁ : REnc C₁} {eC₂ : REnc C₂}
    (hC : RO (sIso (elCoh hX hSum)).hom eC₁ eC₂)
    (hC₀ : RO (sIso (elCoh hX hI)).hom (ilE eC₁) (ilE eC₂))
    (hC₁ : RO (sIso (elCoh hX hK)).hom (irE eC₁) (irE eC₂)) {tc₀₁ : Trm (IlC I₁ K₁ C₁)}
    {tc₀₂ : Trm (IlC I₂ K₂ C₂)} {tc₁₁ : Trm (IrC I₁ K₁ C₁)} {tc₁₂ : Trm (IrC I₂ K₂ C₂)}
    (htc₀ : TC (elCoh hX hI) hC₀ tc₀₁ tc₀₂) (htc₁ : TC (elCoh hX hK) hC₁ tc₁₁ tc₁₂) :
    TC (elCoh hX hSum) hC (recSum tc₀₁ tc₁₁) (recSum tc₀₂ tc₁₂) := by
  rw [tcIff]; intro e he; let e₂ := (sIso (elCoh hX hSum)).hom e
  have he₂ : IsAttr _ e₂ := (sIso (elCoh hX hSum)).hom.map_isAttr he
  have hpe := tag2_inj (sPres (elCoh hX hSum) e he)
  cases hs₁ : e.val with
  | inl a₁ => cases hs₂ : e₂.val with
    | inr _ => have hb := hpe.2; rw [hs₁, hs₂] at hb; exact False.elim (tag_ne (by decide) hb)
    | inl a₂ =>
      let q₁ : El I₁ := mk' e.obj a₁; let q₂ : El I₂ := mk' e₂.obj a₂
      have hq₁ : IsAttr _ q₁ := ak (ae.mp he) a₁; have hq₂ : IsAttr _ q₂ := ak (ae.mp he₂) a₂
      refine recSumBr (elCoh hX hI) htc₀ he he₂ hq₁ hq₂ ?_
        (elExt rfl (by change HEq (Sum.inl a₁ : I₁.obj.obj e.obj ⊕ _) e.val; rw [hs₁]; rfl))
        (elExt rfl (by change HEq (Sum.inl a₂ : I₂.obj.obj e₂.obj ⊕ _) e₂.val; rw [hs₂]; rfl))
        (congrArg (fun u : Trm _ ↦ u.app q₁) (recSum_inl tc₀₁ tc₁₁))
        (congrArg (fun u : Trm _ ↦ u.app q₂) (recSum_inl tc₀₂ tc₁₂))
      refine sEncInj (eSE eX₂ eI₂) ((sIso _).hom.map_isAttr hq₁) hq₂ ?_
      have hb := hpe.2; rw [hs₁, hs₂] at hb
      exact (sPres (elCoh hX hI) q₁ hq₁).trans (congrArg₂ (tag2 1) hpe.1.symm (tag1_inj hb).symm)
  | inr b₁ => cases hs₂ : e₂.val with
    | inl _ => have hb := hpe.2; rw [hs₁, hs₂] at hb; exact False.elim (tag_ne (by decide) hb)
    | inr b₂ =>
      let q₁ : El K₁ := mk' e.obj b₁; let q₂ : El K₂ := mk' e₂.obj b₂
      have hq₁ : IsAttr _ q₁ := ak (ae.mp he) b₁; have hq₂ : IsAttr _ q₂ := ak (ae.mp he₂) b₂
      refine recSumBr (elCoh hX hK) htc₁ he he₂ hq₁ hq₂ ?_
        (elExt rfl (by change HEq (Sum.inr b₁ : I₁.obj.obj e.obj ⊕ _) e.val; rw [hs₁]; rfl))
        (elExt rfl (by change HEq (Sum.inr b₂ : I₂.obj.obj e₂.obj ⊕ _) e₂.val; rw [hs₂]; rfl))
        (congrArg (fun u : Trm _ ↦ u.app q₁) (recSum_inr tc₀₁ tc₁₁))
        (congrArg (fun u : Trm _ ↦ u.app q₂) (recSum_inr tc₀₂ tc₁₂))
      refine sEncInj (eSE eX₂ eK₂) ((sIso _).hom.map_isAttr hq₁) hq₂ ?_
      have hb := hpe.2; rw [hs₁, hs₂] at hb
      exact (sPres (elCoh hX hK) q₁ hq₁).trans (congrArg₂ (tag2 1) hpe.1.symm (tag1_inj hb).symm)

/-- Coherence of empty-type eliminator tuples `recZero`. -/
theorem recZeroTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hΓ : SC eX₁ eX₂) (hZ : RO (sIso hΓ).hom (zrR X₁) (zrR X₂))
    {C₁ : RelCat (elementsSchema (zeroInstance X₁))}
    {C₂ : RelCat (elementsSchema (zeroInstance X₂))} {eC₁ : REnc C₁} {eC₂ : REnc C₂}
    (hC : RO (sIso (elCoh hΓ hZ)).hom eC₁ eC₂) :
    TC (elCoh hΓ hZ) hC (recZero C₁) (recZero C₂) := by
  rw [tcIff]; intro e _; exact PEmpty.elim e.val

/-- Coherence of unit-type constructor tuples `starTrm`. -/
theorem starTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} (hΓ : SC eX₁ eX₂) :
    TC hΓ (tmRCoh hΓ) (starTrm X₁) (starTrm X₂) := by
  rw [tcIff]; intro _ _; rfl

/-- Commutativity of `sectionHom (starTrm X)` under `elCoh`. -/
theorem starComm {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hΓ : SC eX₁ eX₂) (hOne : RO (sIso hΓ).hom (tmR X₁) (tmR X₂)) :
    sectionHom (starTrm X₁) ≫ (sIso (elCoh hΓ hOne)).hom =
      (sIso hΓ).hom ≫ sectionHom (starTrm X₂) := by
  refine extAttrEnc (eSE eX₂ (tmR X₂)) fun A hA ↦ ?_
  exact (sPres (elCoh hΓ hOne) _ ((sec _).map_isAttr hA)).trans
    (congrArg₂ (tag2 1) (sPres hΓ A hA).symm rfl)

/-- Coherence of unit-eliminator tuples `recOne`. -/
theorem recOneTC {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (hX : SC eX₁ eX₂) (hOne : RO (sIso hX).hom (tmR X₁) (tmR X₂))
    {C₁ : RelCat (elementsSchema (terminalInstance X₁))}
    {C₂ : RelCat (elementsSchema (terminalInstance X₂))} {eC₁ : REnc C₁} {eC₂ : REnc C₂}
    (hC : RO (sIso (elCoh hX hOne)).hom eC₁ eC₂)
    (hC₀ : RO (sIso hX).hom (subE (sectionHom (starTrm X₁)) eC₁)
      (subE (sectionHom (starTrm X₂)) eC₂))
    {tc₀₁ : Trm (substInstance (sectionHom (starTrm X₁)) C₁)}
    {tc₀₂ : Trm (substInstance (sectionHom (starTrm X₂)) C₂)}
    (htc₀ : TC hX hC₀ tc₀₁ tc₀₂) : TC (elCoh hX hOne) hC (recOne tc₀₁) (recOne tc₀₂) := by
  rw [tcIff]; intro e he; let e₂ := (sIso (elCoh hX hOne)).hom e
  have he₂ : IsAttr _ e₂ := (sIso (elCoh hX hOne)).hom.map_isAttr he
  have hobj := elObj hX hOne e he
  have heq₁ : sec (starTrm X₁) e.obj = e := elExt rfl HEq.rfl
  have heq₂ : sec (starTrm X₂) e₂.obj = e₂ := elExt rfl HEq.rfl
  have hL : (recOne tc₀₁).app (sec (starTrm X₁) e.obj) = tc₀₁.app e.obj :=
    congrArg (fun u : Trm _ ↦ u.app e.obj) (recOne_comp tc₀₁)
  have hR : (recOne tc₀₂).app (sec (starTrm X₂) e₂.obj) = tc₀₂.app e₂.obj :=
    congrArg (fun u : Trm _ ↦ u.app e₂.obj) (recOne_comp tc₀₂)
  exact (reEq eC₁ he _ heq₁.symm (by rw [heq₁])).trans ((congrArg (eC₁.enc _) hL).trans
    (((tcIff hX hC₀ tc₀₁ tc₀₂).mp htc₀ e.obj (ae.mp he)).trans
      ((reEq (subE (sec (starTrm X₂)) eC₂) _ (ae.mp he₂) hobj.symm (by rw [hobj])).trans
        ((congrArg (eC₂.enc _) hR).symm.trans (reEq eC₂ _ he₂ heq₂ (by rw [heq₂]))))))

/-- Coherence of lifting a relational instance `G` across `elCoh hX (rcRf _)`. -/
theorem liftElCoh {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y} (hX : SC eX eY)
    {I : RelCat Y} (eI : REnc I) {G : RelCat (elementsSchema I)} (eG : REnc G) :
    RO (sIso (elCoh hX (rcRf (subE (sIso hX).hom eI)))).hom
      (subE (liftHom (sIso hX).hom I) eG) eG := by
  let f := (sIso hX).hom; let hIc : RO f (subE f eI) eI := rcRf _
  have hl := sUniq (elCoh hX hIc) (presSCmp (elIsoP eX (roIso hIc) (roPres hIc))
    (liftIsoP (sIso hX) (sPres hX) eI))
  have hid : (roIso hIc).hom = 𝟙 (subI f I) := (rUniq hIc (presRId _)).symm
  have hc : (elementsIso (roIso hIc)).hom ≫ (liftIso (sIso hX) I).hom = liftHom f I := by
    ext e; simp [elementsIso_hom, hid, liftIso_hom]; rfl
  rw [← hl, hc]; exact rcRf (subE (liftHom (sIso hX).hom I) eG)

/-- Substitution of `piProd` along a display morphism preserves fiber codes. -/
theorem piSubPres_ro {X Y : SimplicialSchema.{0}} {f : X ⟶ Y} (hf : IsDisplay f) {J : RelCat Y}
    {G : RelCat (elementsSchema J)} (eJ : REnc J) (eG : REnc G) :
    RO f (piR (subE f eJ) (subE (liftHom f J) eG)) (piR eJ eG) :=
  rcSy ⟨piProdSubstIso hf J G, piSubPres hf eJ eG⟩

/-- Definition equation for `sgL`. -/
theorem sgL_def {X : SimplicialSchema.{0}} (J : RelCat X) (G : RelCat (elementsSchema J)) :
    sgL J G = eqToHom (congrArg elementsSchema
      (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm) ≫
      liftHom (elementsProj G ≫ elementsProj J) (sigmaProd J G) := rfl

/-- Definition equation for `SgC`. -/
theorem SgC_def {X : SimplicialSchema.{0}} (K : RelCat X) (G : RelCat (elementsSchema K))
    (C : RelCat (elementsSchema (sigmaProd K G))) :
    SgC K G C = substInstance (sectionHom (pairTrm K G)) (substInstance (sgL K G) C) := rfl

end Papers.arxiv_1406_6268.TypeTheory

end
