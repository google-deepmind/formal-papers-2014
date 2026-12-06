module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v1 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/


public import Papers.arxiv_1406_6268.Operations
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic

/-!
# Dependent Product of Simplicial Databases and Right Kan Extension

Formalization of the dependent product `Ξ_J G` and tuplified dependent product `Π_J G` from
Section 2.3 (Lemmas 4–5, lines 488–536) and Appendix Part 1 (Lemma 9, lines 1269–1296) of Forssell,
Gylterud, and Spivak, *Type theoretical databases* (`arXiv:1406.6268v1`, `database-model.tex`).

## Main declarations

* **Dependent product & right Kan extension (Lemma 4, line 498)**: `XiElem`, `xiProd`,
  `isRelational_xiProd`, `xiProdVal`, `xiProdCounit`, `isRightKanExtension_xiProd`, `lambdaXi`,
  `appXi`, `piProd`, `piProdIsoXiProd`, `lambdaPi`, `appPi`, `piProdAttrEquiv`.
* **Repaired Lemma 5 / Lemma 9 & congruence**: `xiProdSubstIso`, `piProdSubstIso`,
  `xiProdSubstIso_lambdaXi`, `piProdSubstIso_lambdaPi`, `xiProdCong`, `piProdCong`,
  `xiProdCong_lambdaXi`, `xiProdCong_appXi`, `piProdCong_lambdaPi`, `piProdCong_appPi`.

## Formalization Notes

Lemma 5 (Section 2.3, lines 509–536; restated in Appendix Part 1 as Lemma 9, lines 1269–1295)
holds up to canonical isomorphism `piProdSubstIso` (see `ErrataWitnesses.lean`). In the Appendix
Part 1 proof of Lemma 9, line 1286 prints `$\Pi_{J[f]}$` for `$\Xi_{J[f]}$` and `$y \le fz'$` for
`$y \le fz$`.
-/

public section

namespace Papers.arxiv_1406_6268

open CategoryTheory

universe u

private theorem trm_app_comp {X : SimplicialSchema.{u}} {K₁ K₂ : RelCat X} (s : Trm K₁)
    (α : K₁ ⟶ K₂) (x : X) : Trm.app (s ≫ α) x = α.hom.app x (s.app x) := rfl

/-! ### 1. Dependent product `Ξ_J G` & `Π_J G`, Lemma 4, and Repaired Lemma 5 -/

/-- Elements of the untuplified dependent product `(xiProd J G).obj.obj x`. -/
@[expose, reducible]
def XiElem {X : SimplicialSchema.{u}} (J : RelCat X) (G : RelCat (elementsSchema J))
    (x : X) : Type u :=
  {c : (y : {y : X // x ≤ y}) → (a : J.obj.obj y.1) → G.obj.obj (SchemaElem.mk' y.1 a) //
    ∀ {y z : X} (hxy : x ≤ y) (hyz : y ≤ z) (a : J.obj.obj y),
      G.obj.map (schemaElemHom J hyz a) (c ⟨y, hxy⟩ a) =
        c ⟨z, hxy.trans hyz⟩ (J.obj.map (homOfLE hyz) a)}

/-- Extensionality for `XiElem`. -/
@[ext] theorem xiElem_ext {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} {x : X} {c₁ c₂ : XiElem J G x}
    (h : ∀ (y : X) (hxy : x ≤ y) (a : J.obj.obj y), c₁.1 ⟨y, hxy⟩ a = c₂.1 ⟨y, hxy⟩ a) :
    c₁ = c₂ := Subtype.ext <| funext fun ⟨y, hxy⟩ ↦ funext fun a ↦ h y hxy a

private theorem xiElem_map_eqToHom {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} {x y : X} (hxy : x ≤ y) (c : XiElem J G x)
    {a b : J.obj.obj y} (hab : a = b) :
    G.obj.map (eqToHom (congrArg (SchemaElem.mk' y) hab)) (c.1 ⟨y, hxy⟩ a) = c.1 ⟨y, hxy⟩ b := by
  subst hab; simp

/-- **Lemma 4** (`database-model.tex`, Section 2.3, lines 498–500): the untuplified dependent
product instance `Ξ_J G : RelCat X`, constructed together with the proof that it is a relational
instance. -/
@[expose] def xiProd {X : SimplicialSchema.{u}} (J : RelCat X) (G : RelCat (elementsSchema J)) :
    RelCat X := RelCat.mk
    { obj := fun x ↦ FintypeCat.of (XiElem J G x)
      map := fun {x x'} f ↦ FintypeCat.homMk fun c ↦
        (⟨fun y a ↦ c.1 ⟨y.1, f.le.trans y.2⟩ a, fun hxy hyz a ↦ c.2 (f.le.trans hxy) hyz a⟩ :
          XiElem J G x')
      map_id := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
      map_comp := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }
    (fun x (c₁ c₂ : XiElem J G x) hab ↦ xiElem_ext fun y hxy a ↦ by
      refine G.property (SchemaElem.mk' y a) (c₁.1 ⟨y, hxy⟩ a) (c₂.1 ⟨y, hxy⟩ a) fun b hb heb ↦ ?_
      rw [isAttr_elementsSchema_iff] at hb; obtain ⟨hyb, hval⟩ := heb
      have hxb : x ≤ b.obj := hxy.trans hyb
      have hsub := congrArg (fun c : XiElem J G b.obj ↦ c.1 ⟨b.obj, le_rfl⟩ b.val)
        (hab b.obj hb hxb)
      have hmap : ∀ c : XiElem J G x,
          G.obj.map (homOfLE (⟨hyb, hval⟩ : SchemaElem.mk' y a ≤ b)) (c.1 ⟨y, hxy⟩ a) =
            G.obj.map (eqToHom (congrArg (SchemaElem.mk' b.obj) hval))
              (c.1 ⟨b.obj, hxb⟩ (J.obj.map (homOfLE hyb) a)) := fun c ↦
        (rel_map_comp_eq G.obj (Subsingleton.elim (schemaElemHom J hyb a ≫
          eqToHom (congrArg (SchemaElem.mk' b.obj) hval)) _) (c.1 ⟨y, hxy⟩ a)).symm.trans
          (congrArg (G.obj.map (eqToHom _)) (c.2 hxy hyb a))
      exact (hmap c₁).trans (((xiElem_map_eqToHom hxb c₁ hval).trans
        (hsub.trans (xiElem_map_eqToHom hxb c₂ hval).symm)).trans (hmap c₂).symm))

/-- **Lemma 4** (`database-model.tex`, Section 2.3, lines 498–500): `(xiProd J G).obj` is a
relational instance. -/
theorem isRelational_xiProd {X : SimplicialSchema.{u}} (J : RelCat X)
    (G : RelCat (elementsSchema J)) : IsRelationalInstance (xiProd J G).obj :=
  (xiProd J G).property

/-- View an element of `(xiProd J G).obj.obj x` as a `XiElem J G x` and evaluate it. -/
@[expose, reducible] def xiProdVal {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} {x : X} (c : (xiProd J G).obj.obj x) (y : {y : X // x ≤ y})
    (a : J.obj.obj y.1) : G.obj.obj (SchemaElem.mk' y.1 a) := (show XiElem J G x from c).1 y a
/-- Extensionality for elements of `(xiProd J G).obj.obj x`. -/
@[ext] theorem xiProd_ext {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} {x : X} {c₁ c₂ : (xiProd J G).obj.obj x}
    (h : ∀ (y : X) (hxy : x ≤ y) (a : J.obj.obj y),
      xiProdVal c₁ ⟨y, hxy⟩ a = xiProdVal c₂ ⟨y, hxy⟩ a) : c₁ = c₂ := @xiElem_ext _ J G x c₁ c₂ h
@[simp, grind =] theorem xiProd_obj_map_apply {X : SimplicialSchema.{u}} (J : RelCat X)
    (G : RelCat (elementsSchema J)) {x x' : X} (f : x ⟶ x') (c : (xiProd J G).obj.obj x)
    (y : {y : X // x' ≤ y}) (a : J.obj.obj y.1) :
    xiProdVal ((xiProd J G).obj.map f c) y a = xiProdVal c ⟨y.1, f.le.trans y.2⟩ a := rfl

/-- Counit natural transformation `p* (Ξ_J G) ⟶ G`. -/
@[expose]
def xiProdCounit {X : SimplicialSchema.{u}} (J : RelCat X) (G : RelCat (elementsSchema J)) :
    (elementsProj J).toFunctor ⋙ (xiProd J G).obj ⟶ G.obj where
  app e := FintypeCat.homMk fun c ↦ xiProdVal c ⟨e.obj, le_rfl⟩ e.val
  naturality {e₁ e₂} f := FintypeCat.hom_ext _ _ fun c ↦ by
    obtain ⟨hobj, hval⟩ := f.le; let c' : XiElem J G e₁.obj := c
    exact ((rel_map_comp_eq G.obj (Subsingleton.elim (schemaElemHom J hobj e₁.val ≫
      eqToHom (congrArg (SchemaElem.mk' e₂.obj) hval)) f) (c'.1 ⟨e₁.obj, le_rfl⟩ e₁.val)).symm.trans
      ((congrArg (G.obj.map (eqToHom _)) (c'.2 le_rfl hobj e₁.val)).trans
        (xiElem_map_eqToHom hobj c' hval))).symm
@[grind =] theorem xiProdCounit_app_apply {X : SimplicialSchema.{u}} (J : RelCat X)
    (G : RelCat (elementsSchema J)) (e : elementsSchema J) (c : (xiProd J G).obj.obj e.obj) :
    (xiProdCounit J G).app e c = xiProdVal c ⟨e.obj, le_rfl⟩ e.val := rfl

/-- Universal property of `xiProd`: `(xiProd J G).obj` with `xiProdCounit J G` is a right Kan
extension of `G.obj` along `(elementsProj J).toFunctor`. -/
theorem isRightKanExtension_xiProd {X : SimplicialSchema.{u}} (J : RelCat X)
    (G : RelCat (elementsSchema J)) :
    (xiProd J G).obj.IsRightKanExtension (xiProdCounit J G) := by
  refine ⟨⟨CategoryTheory.Limits.IsTerminal.ofUniqueHom (fun K ↦ ?_) (fun K m ↦ ?_)⟩⟩
  · refine CategoryTheory.CostructuredArrow.homMk
      { app := fun x ↦ FintypeCat.homMk fun k ↦
          (⟨fun y a ↦ K.hom.app (SchemaElem.mk' y.1 a) (K.left.map (homOfLE y.2) k),
            fun {y z} hxy hyz a ↦ by
              have hnat := FunctorToFintypeCat.naturality _ _ K.hom (schemaElemHom J hyz a)
                (K.left.map (homOfLE hxy) k)
              exact hnat.symm.trans (congrArg (K.hom.app (SchemaElem.mk' z _))
                (rel_map_comp_eq K.left (Subsingleton.elim (homOfLE hxy ≫ homOfLE hyz)
                  (homOfLE (hxy.trans hyz))) k))⟩ : XiElem J G x)
        naturality := fun {_ _} f ↦ FintypeCat.hom_ext _ _ fun k ↦ xiProd_ext fun y hy a ↦
          congrArg (K.hom.app (SchemaElem.mk' y a))
            (rel_map_comp_eq K.left (Subsingleton.elim (f ≫ homOfLE hy)
              (homOfLE (f.le.trans hy))) k) } ?_
    ext e k; exact congrArg (K.hom.app e) (ConcreteCategory.congr_hom (K.left.map_id e.obj) k)
  · refine CategoryTheory.CostructuredArrow.hom_ext _ _ (NatTrans.ext (funext fun x ↦
      FintypeCat.hom_ext _ _ fun k ↦ xiProd_ext fun y hxy a ↦ ?_))
    have hcomm := congrArg (fun η : (elementsProj J).toFunctor ⋙ K.left ⟶ G.obj ↦
        η.app (SchemaElem.mk' y a) (K.left.map (homOfLE hxy) k)) m.w
    have hnat : ((xiProd J G).obj.map (homOfLE hxy) (m.left.app x k)) =
        m.left.app y (K.left.map (homOfLE hxy) k) :=
      (FunctorToFintypeCat.naturality _ _ m.left (homOfLE hxy) k).symm
    change xiProdVal ((xiProd J G).obj.map (homOfLE hxy) (m.left.app x k)) ⟨y, le_rfl⟩ a = _
    rw [hnat]; exact hcomm

/-- Dependent product introduction (`λ t : Trm (xiProd J G)`) from `t : Trm G`. -/
@[expose] def lambdaXi {X : SimplicialSchema.{u}} {J : RelCat X} {G : RelCat (elementsSchema J)}
    (t : Trm G) : Trm (xiProd J G) :=
  Trm.mk (fun _ ↦ (⟨fun y a ↦ t.app (SchemaElem.mk' y.1 a),
    fun _ hyz a ↦ t.naturality (leOfHom (schemaElemHom J hyz a))⟩ : XiElem J G _)) fun _ ↦ rfl
@[simp, grind =] theorem lambdaXi_app_apply {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} (t : Trm G) (x : X) (y : {y : X // x ≤ y})
    (a : J.obj.obj y.1) : xiProdVal ((lambdaXi t).app x) y a = t.app (SchemaElem.mk' y.1 a) := rfl
/-- Dependent product elimination (`Ap_s : Trm G`) from `s : Trm (xiProd J G)`. -/
@[expose] def appXi {X : SimplicialSchema.{u}} {J : RelCat X} {G : RelCat (elementsSchema J)}
    (s : Trm (xiProd J G)) : Trm G :=
  Trm.mk (fun e ↦ xiProdVal (s.app e.obj) ⟨e.obj, le_rfl⟩ e.val) fun {e₁ e₂} h ↦ by
    obtain ⟨hobj, hval⟩ := h; let c₁ : XiElem J G e₁.obj := s.app e₁.obj
    have h1 := (rel_map_comp_eq G.obj (Subsingleton.elim (schemaElemHom J hobj e₁.val ≫
      eqToHom (congrArg (SchemaElem.mk' e₂.obj) hval)) (homOfLE (⟨hobj, hval⟩ : e₁ ≤ e₂)))
      (c₁.1 ⟨e₁.obj, le_rfl⟩ e₁.val)).symm.trans
      ((congrArg (G.obj.map (eqToHom _)) (c₁.2 le_rfl hobj e₁.val)).trans
        (xiElem_map_eqToHom hobj c₁ hval))
    exact h1.trans (congrArg (fun c : (xiProd J G).obj.obj e₂.obj ↦
      xiProdVal c ⟨e₂.obj, le_rfl⟩ e₂.val) (s.naturality hobj))
@[simp, grind =] theorem appXi_app {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} (s : Trm (xiProd J G)) (e : elementsSchema J) :
    (appXi s).app e = xiProdVal (s.app e.obj) ⟨e.obj, le_rfl⟩ e.val := rfl
@[simp] theorem appXi_lambdaXi {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} (t : Trm G) : appXi (lambdaXi t) = t := Trm.ext fun _ ↦ rfl

/-- The tuplified dependent product instance `Π_J G := tuplify (Ξ_J G)`. -/
@[expose]
def piProd {X : SimplicialSchema.{u}} (J : RelCat X) (G : RelCat (elementsSchema J)) : RelCat X :=
  tuplify (xiProd J G)
/-- Canonical isomorphism `piProd J G ≅ xiProd J G`. -/
@[expose] noncomputable def piProdIsoXiProd {X : SimplicialSchema.{u}} (J : RelCat X)
    (G : RelCat (elementsSchema J)) : piProd J G ≅ xiProd J G := (tuplifyIso (xiProd J G)).symm
/-- Dependent product introduction for `piProd J G`. -/
@[expose] noncomputable def lambdaPi {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} (t : Trm G) : Trm (piProd J G) :=
  lambdaXi t ≫ (piProdIsoXiProd J G).inv
/-- Dependent product elimination for `piProd J G`. -/
@[expose] noncomputable def appPi {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} (s : Trm (piProd J G)) : Trm G :=
  appXi (s ≫ (piProdIsoXiProd J G).hom)
/-- **Lemma 5(1)** (`database-model.tex`, Section 2.3, line 512;
restated in Appendix Part 1 as **Lemma 9(1)**, line 1272): `Ap_{λ t} = t` for `piProd`. -/
@[simp] theorem appPi_lambdaPi {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} (t : Trm G) : appPi (lambdaPi t) = t := by
  have hassoc : ((lambdaXi t : Trm (xiProd J G)) ≫ (piProdIsoXiProd J G).inv : Trm (piProd J G)) ≫
      (piProdIsoXiProd J G).hom =
      lambdaXi t ≫ (piProdIsoXiProd J G).inv ≫ (piProdIsoXiProd J G).hom := Category.assoc _ _ _
  change appXi (((lambdaXi t : Trm (xiProd J G)) ≫ (piProdIsoXiProd J G).inv : Trm (piProd J G)) ≫
    (piProdIsoXiProd J G).hom) = t
  rw [hassoc, (piProdIsoXiProd J G).inv_hom_id]; exact appXi_lambdaXi t

/-- **Repaired Lemma 5(2) (untuplified)** (`database-model.tex`, Section 2.3, lines 509–536;
restated in Appendix Part 1 as **Lemma 9(2)**, lines 1269–1295, Eq. (2) at line 1288):
canonical isomorphism for `xiProd` under display substitution. -/
@[expose]
noncomputable def xiProdSubstIso {Z X : SimplicialSchema.{u}} {f : Z ⟶ X} (hf : IsDisplay f)
    (J : RelCat X) (G : RelCat (elementsSchema J)) :
    substInstance f (xiProd J G) ≅ xiProd (substInstance f J) (substInstance (liftHom f J) G) :=
  RelCat.isoMk <| NatIso.ofComponents
    (fun z ↦
      let e := hf.upperOrderIso z
      have mk'_eq : ∀ {x₁ x₂ : X} (hx : x₁ = x₂) (a : J.obj.obj x₂),
          SchemaElem.mk' (F := J.obj) x₁ (J.obj.map (eqToHom hx.symm) a) = SchemaElem.mk' x₂ a := by
        rintro x₁ _ rfl a; simp
      FintypeCat.equivEquivIso
        { toFun := fun c ↦ (⟨fun z' a ↦ xiProdVal c ⟨f z'.1, f.monotone z'.2⟩ a,
            fun hzz₁ hz₁₂ a ↦ (show XiElem J G (f z) from c).2
              (f.monotone hzz₁) (f.monotone hz₁₂) a⟩ :
            XiElem (substInstance f J) (substInstance (liftHom f J) G) z)
          invFun := fun d ↦ (⟨fun y a ↦ let z' := e.symm y
              have hfy : f z'.1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
              G.obj.map (eqToHom (mk'_eq hfy a))
                ((show XiElem _ _ z from d).1 z' (J.obj.map (eqToHom hfy.symm) a)),
            fun {y₁ y₂} hxy hyz a ↦ by
              let p₁ : {y : X // f z ≤ y} := ⟨y₁, hxy⟩
              let p₂ : {y : X // f z ≤ y} := ⟨y₂, hxy.trans hyz⟩
              let z₁ := e.symm p₁; let z₂ := e.symm p₂
              have hz₁₂ : z₁.1 ≤ z₂.1 := e.symm.monotone (show p₁ ≤ p₂ from hyz)
              have hfy₁ : f z₁.1 = y₁ := congrArg Subtype.val (e.apply_symm_apply p₁)
              have hfy₂ : f z₂.1 = y₂ := congrArg Subtype.val (e.apply_symm_apply p₂)
              have hja := (rel_map_comp_eq J.obj (Subsingleton.elim (eqToHom hfy₁.symm ≫
                homOfLE (f.monotone hz₁₂)) (homOfLE hyz ≫ eqToHom hfy₂.symm)) a).trans
                (rel_map_comp_eq J.obj rfl a).symm
              let d' : XiElem (substInstance f J) (substInstance (liftHom f J) G) z := d
              let b₀ := J.obj.map (eqToHom hfy₁.symm) a; let v := d'.1 z₁ b₀
              let m₁ := schemaElemHom J (f.monotone hz₁₂) b₀ ≫
                eqToHom (congrArg (SchemaElem.mk' (f z₂.1)) hja)
              have hstep := (rel_map_comp_eq G.obj (Subsingleton.elim (eqToHom (mk'_eq hfy₁ a) ≫
                schemaElemHom J hyz a) (m₁ ≫ eqToHom (mk'_eq hfy₂ (J.obj.map (homOfLE hyz) a))))
                v).trans ((rel_map_comp_eq G.obj rfl v).symm.trans
                  (congrArg (G.obj.map (eqToHom _)) (rel_map_comp_eq G.obj rfl v).symm))
              have hsub : ∀ {b₁ b₂ : J.obj.obj (f z₂.1)} (hb : b₁ = b₂),
                  G.obj.map (eqToHom (congrArg (SchemaElem.mk' (f z₂.1)) hb)) (d'.1 z₂ b₁) =
                  d'.1 z₂ b₂ := by rintro b₁ _ rfl; simp; rfl
              exact hstep.trans (congrArg (G.obj.map (eqToHom _))
                ((congrArg (G.obj.map (eqToHom _)) (d'.2 z₁.2 hz₁₂ b₀)).trans (hsub hja)))⟩ :
            XiElem J G (f z))
          left_inv := fun c ↦ xiProd_ext fun y hxy a ↦ by
            let c' : XiElem J G (f z) := c; let z' := e.symm ⟨y, hxy⟩
            have hfy : f z'.1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hxy⟩)
            have ha := (rel_map_comp_eq J.obj (Subsingleton.elim (eqToHom hfy.symm ≫
              homOfLE (le_of_eq hfy)) (𝟙 y)) a).trans
              (ConcreteCategory.congr_hom (J.obj.map_id y) a)
            exact (rel_map_comp_eq G.obj (Subsingleton.elim (schemaElemHom J (le_of_eq hfy)
              (J.obj.map (eqToHom hfy.symm) a) ≫ eqToHom (congrArg (SchemaElem.mk' y) ha))
              (eqToHom (mk'_eq hfy a))) _).symm.trans
              ((congrArg (G.obj.map (eqToHom _)) (c'.2 (f.monotone z'.2) (le_of_eq hfy) _)).trans
                (xiElem_map_eqToHom hxy c' ha))
          right_inv := fun d ↦ xiProd_ext fun z' hzz' a ↦ by
            let d' : XiElem (substInstance f J) (substInstance (liftHom f J) G) z := d
            let a' : J.obj.obj (f z') := a
            have hsub : ∀ {z₁ z₂ : {z' : Z // z ≤ z'}} (hz : z₁ = z₂) (hfy : f z₁.1 = f z₂.1)
                (a₂ : J.obj.obj (f z₂.1)),
                G.obj.map (eqToHom (mk'_eq hfy a₂)) (d'.1 z₁ (J.obj.map (eqToHom hfy.symm) a₂)) =
                d'.1 z₂ a₂ := by
              rintro z₁ _ rfl _ a₂
              have hsub₂ : ∀ {v : J.obj.obj (f z₁.1)} (hv : v = a₂)
                  (hm : SchemaElem.mk' (F := J.obj) (f z₁.1) v = SchemaElem.mk' (f z₁.1) a₂),
                  G.obj.map (eqToHom hm) (d'.1 z₁ v) = d'.1 z₁ a₂ := by
                rintro v' rfl hm; exact rel_map_eqToHom_self G.obj hm (d'.1 z₁ v')
              exact hsub₂ (rel_map_eqToHom_self J.obj (rfl : f z₁.1 = f z₁.1) a₂) _
            exact hsub (e.symm_apply_apply ⟨z', hzz'⟩) (congrArg (fun u ↦ f u.1)
              (e.symm_apply_apply ⟨z', hzz'⟩)) a' })
    fun {_ _} _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ xiProd_ext fun _ _ _ ↦ rfl
@[grind =] theorem xiProdSubstIso_hom_app_apply {Z X : SimplicialSchema.{u}} {f : Z ⟶ X}
    (hf : IsDisplay f) (J : RelCat X) (G : RelCat (elementsSchema J)) (z : Z)
    (c : (substInstance f (xiProd J G)).obj.obj z) (z' : {z' : Z // z ≤ z'})
    (a : J.obj.obj (f z'.1)) :
    xiProdVal ((xiProdSubstIso hf J G).hom.hom.app z c) z' a =
      xiProdVal c ⟨f z'.1, f.monotone z'.2⟩ a := rfl
/-- **Repaired Lemma 5(2)** (`database-model.tex`, Section 2.3, lines 509–536;
restated in Appendix Part 1 as **Lemma 9(2)**, lines 1269–1295, Eq. (2) at line 1288):
canonical isomorphism for `piProd` under display substitution. -/
@[expose]
noncomputable def piProdSubstIso {Z X : SimplicialSchema.{u}} {f : Z ⟶ X} (hf : IsDisplay f)
    (J : RelCat X) (G : RelCat (elementsSchema J)) :
    substInstance f (piProd J G) ≅
      piProd (substInstance f J) (substInstance (liftHom f J) G) :=
  substTuplifyIso hf (xiProd J G) ≪≫ tuplifyCong (xiProdSubstIso hf J G)
/-- **Repaired Lemma 5(3) (untuplified)** (`database-model.tex`, lines 514, 1274, Eq. (2)):
`(λ t)[f] = λ(t[f̃])` along `xiProdSubstIso`. -/
theorem xiProdSubstIso_lambdaXi {Z X : SimplicialSchema.{u}} {f : Z ⟶ X} (hf : IsDisplay f)
    (J : RelCat X) (G : RelCat (elementsSchema J)) (t : Trm G) :
    substTrm f (lambdaXi t) ≫ (xiProdSubstIso hf J G).hom = lambdaXi (substTrm (liftHom f J) t) :=
  Trm.ext fun _ ↦ xiProd_ext fun _ _ _ ↦ rfl
/-- **Repaired Lemma 5(3)** (`database-model.tex`, Section 2.3, line 514;
restated in Appendix Part 1 as **Lemma 9(3)**, line 1274, Eq. (2) at line 1288):
`(λ t)[f] = λ(t[f̃])` along `piProdSubstIso`. -/
theorem piProdSubstIso_lambdaPi {Z X : SimplicialSchema.{u}} {f : Z ⟶ X} (hf : IsDisplay f)
    (J : RelCat X) (G : RelCat (elementsSchema J)) (t : Trm G) :
    substTrm f (lambdaPi t) ≫ (piProdSubstIso hf J G).hom = lambdaPi (substTrm (liftHom f J) t) :=
  Trm.ext fun _ ↦ tuplify_ext fun _ ↦ xiProd_ext fun _ _ _ ↦ rfl

/-- Equivalence between `(piProd J G).obj.obj A` at an attribute `A` and the dependent function
space `(a : J.obj.obj A) → G.obj.obj (SchemaElem.mk' A a)`. -/
@[expose] noncomputable def piProdAttrEquiv {X : SimplicialSchema.{u}} (J : RelCat X)
    (G : RelCat (elementsSchema J)) {A : X} (hA : IsAttr X A) :
    (piProd J G).obj.obj A ≃ ((a : J.obj.obj A) → G.obj.obj (SchemaElem.mk' A a)) :=
  let mk'_eq : ∀ {w : X} (hw : w = A) (b : J.obj.obj w),
      SchemaElem.mk' (F := J.obj) w b = SchemaElem.mk' A (J.obj.map (eqToHom hw) b) := by
    rintro _ rfl b; simp
  let eXi : (xiProd J G).obj.obj A ≃ ((a : J.obj.obj A) → G.obj.obj (SchemaElem.mk' A a)) :=
    { toFun := fun c a ↦ xiProdVal c ⟨A, le_rfl⟩ a
      invFun := fun φ ↦ (⟨fun y a ↦
          have h : y.1 = A := le_antisymm ((isAttr_iff_isMax.mp hA) y.2) y.2
          G.obj.map (eqToHom (mk'_eq h a).symm) (φ (J.obj.map (eqToHom h) a)),
        fun {y z} hAy hyz a ↦ by
          have hsub : ∀ {y' z' : X} (hy' : A = y') (hz' : A = z') (hle : y' ≤ z')
              (b : J.obj.obj y'),
              G.obj.map (schemaElemHom J hle b)
                (G.obj.map (eqToHom (mk'_eq hy'.symm b).symm)
                  (φ (J.obj.map (eqToHom hy'.symm) b))) =
              G.obj.map (eqToHom (mk'_eq hz'.symm (J.obj.map (homOfLE hle) b)).symm)
                (φ (J.obj.map (eqToHom hz'.symm) (J.obj.map (homOfLE hle) b))) := by
            rintro _ _ rfl rfl hle b
            have hjb : J.obj.map (homOfLE hle) b = b :=
              ConcreteCategory.congr_hom (J.obj.map_id A) b
            have hsub₂ : ∀ {b' : J.obj.obj A} (hb : b' = b)
                (k : (SchemaElem.mk' (F := J.obj) A b : elementsSchema J) ⟶ SchemaElem.mk' A b'),
                G.obj.map k (G.obj.map (eqToHom (mk'_eq rfl b).symm)
                  (φ (J.obj.map (eqToHom rfl) b))) =
                G.obj.map (eqToHom (mk'_eq rfl b').symm) (φ (J.obj.map (eqToHom rfl) b')) := by
              rintro _ rfl k; rw [Subsingleton.elim k (𝟙 _)]
              exact ConcreteCategory.congr_hom (G.obj.map_id _) _
            exact hsub₂ hjb _
          exact hsub (le_antisymm hAy ((isAttr_iff_isMax.mp hA) hAy))
            (le_antisymm (hAy.trans hyz) ((isAttr_iff_isMax.mp hA) (hAy.trans hyz))) hyz a⟩ :
        XiElem J G A)
      left_inv := fun c ↦ xiProd_ext fun y hAy a ↦ by
        let c' : XiElem J G A := c; have h : y = A := le_antisymm ((isAttr_iff_isMax.mp hA) hAy) hAy
        have hsub : ∀ (w : {w : X // A ≤ w}) (hw : w = ⟨A, le_rfl⟩) (h' : w.1 = A)
            (b : J.obj.obj w.1), G.obj.map (eqToHom (mk'_eq h' b).symm)
              (c'.1 ⟨A, le_rfl⟩ (J.obj.map (eqToHom h') b)) = c'.1 w b := by
          rintro _ rfl _ b
          have hsub₂ : ∀ {v : J.obj.obj A} (hv : v = b)
              (hm : SchemaElem.mk' (F := J.obj) A v = SchemaElem.mk' A b),
              G.obj.map (eqToHom hm) (c'.1 ⟨A, le_rfl⟩ v) = c'.1 ⟨A, le_rfl⟩ b := by
            rintro _ rfl hm; exact rel_map_eqToHom_self G.obj hm _
          exact hsub₂ (rel_map_eqToHom_self J.obj (rfl : A = A) b) _
        exact hsub ⟨y, hAy⟩ (Subtype.ext h) h a
      right_inv := fun φ ↦ funext fun a ↦ by
        have hsub : ∀ {v : J.obj.obj A} (hv : v = a)
            (hm : SchemaElem.mk' (F := J.obj) A v = SchemaElem.mk' A a),
            G.obj.map (eqToHom hm) (φ v) = φ a := by
          rintro _ rfl hm; exact rel_map_eqToHom_self G.obj hm _
        exact hsub (rel_map_eqToHom_self J.obj (rfl : A = A) a) _ }
  (FintypeCat.equivEquivIso.symm (relIsoApp (piProdIsoXiProd J G) A)).trans eXi
@[simp, grind =] theorem piProdAttrEquiv_apply {X : SimplicialSchema.{u}} (J : RelCat X)
    (G : RelCat (elementsSchema J)) {A : X} (hA : IsAttr X A) (t : (piProd J G).obj.obj A)
    (a : J.obj.obj A) :
    piProdAttrEquiv J G hA t a =
      xiProdVal ((piProdIsoXiProd J G).hom.hom.app A t) ⟨A, le_rfl⟩ a := rfl

/-- Congruence isomorphism `xiProd J₁ G₁ ≅ xiProd J₂ G₂`. -/
@[expose] noncomputable def xiProdCong {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    {G₁ : RelCat (elementsSchema J₁)} {G₂ : RelCat (elementsSchema J₂)}
    (eJ : J₁ ≅ J₂) (eG : G₁ ≅ substInstance (elementsIso eJ).hom G₂) :
    xiProd J₁ G₁ ≅ xiProd J₂ G₂ := RelCat.isoMk <| NatIso.ofComponents
    (fun x ↦ FintypeCat.equivEquivIso
      { toFun := fun c₁ ↦ (⟨fun y a₂ ↦ let a₁ := eJ.inv.hom.app y.1 a₂
            G₂.obj.map (eqToHom (congrArg (SchemaElem.mk' y.1)
              (FintypeCat.inv_hom_id_apply (relIsoApp eJ y.1) a₂)))
              (eG.hom.hom.app (SchemaElem.mk' y.1 a₁) (xiProdVal c₁ y a₁)),
          fun {y z} hxy hyz a₂ ↦ by
            let c₁' : XiElem J₁ G₁ x := c₁; let a₁ := eJ.inv.hom.app y a₂
            have hinv := (FunctorToFintypeCat.naturality _ _ eJ.inv.hom (homOfLE hyz) a₂).symm
            have hnat := FunctorToFintypeCat.naturality _ _ eG.hom.hom
              (schemaElemHom J₁ hyz a₁) (c₁'.1 ⟨y, hxy⟩ a₁)
            rw [c₁'.2 hxy hyz a₁] at hnat
            have hsub : ∀ {b : J₁.obj.obj z} (hb : J₁.obj.map (homOfLE hyz) a₁ = b)
                (hb' : eJ.hom.hom.app z b = J₂.obj.map (homOfLE hyz) a₂),
                G₂.obj.map (schemaElemHom J₂ hyz a₂) (G₂.obj.map (eqToHom (congrArg
                  (SchemaElem.mk' y) (FintypeCat.inv_hom_id_apply (relIsoApp eJ y) a₂)))
                  (eG.hom.hom.app (SchemaElem.mk' y a₁) (c₁'.1 ⟨y, hxy⟩ a₁))) =
                G₂.obj.map (eqToHom (congrArg (SchemaElem.mk' z) hb'))
                  (eG.hom.hom.app (SchemaElem.mk' z b) (c₁'.1 ⟨z, hxy.trans hyz⟩ b)) := by
              rintro b rfl hb'
              let m : SchemaElem.mk' (F := J₂.obj) y (eJ.hom.hom.app y a₁) ⟶
                  SchemaElem.mk' z (eJ.hom.hom.app z (J₁.obj.map (homOfLE hyz) a₁)) :=
                homOfLE ⟨hyz, (FunctorToFintypeCat.naturality _ _ eJ.hom.hom (homOfLE hyz) a₁).symm⟩
              have hstep := rel_map_comp_eq G₂.obj (Subsingleton.elim (eqToHom (congrArg
                (SchemaElem.mk' y) (FintypeCat.inv_hom_id_apply (relIsoApp eJ y) a₂)) ≫
                schemaElemHom J₂ hyz a₂) (m ≫ eqToHom (congrArg (SchemaElem.mk' z) hb')))
                (eG.hom.hom.app (SchemaElem.mk' y a₁) (c₁'.1 ⟨y, hxy⟩ a₁))
              exact hstep.trans ((ConcreteCategory.congr_hom (G₂.obj.map_comp m _) _).trans
                (congrArg (G₂.obj.map (eqToHom _)) hnat.symm))
            exact hsub hinv (FintypeCat.inv_hom_id_apply (relIsoApp eJ z) _)⟩ : XiElem J₂ G₂ x)
        invFun := fun c₂ ↦ (⟨fun y a₁ ↦ eG.inv.hom.app (SchemaElem.mk' y.1 a₁)
            (xiProdVal c₂ y (eJ.hom.hom.app y.1 a₁)),
          fun {y z} hxy hyz a₁ ↦ by
            let c₂' : XiElem J₂ G₂ x := c₂
            have hnat := FunctorToFintypeCat.naturality _ _ eG.inv.hom
              (schemaElemHom J₁ hyz a₁) (c₂'.1 ⟨y, hxy⟩ (eJ.hom.hom.app y a₁))
            have hnatJ := FunctorToFintypeCat.naturality J₁.obj J₂.obj eJ.hom.hom (homOfLE hyz) a₁
            let m : SchemaElem.mk' (F := J₂.obj) y (eJ.hom.hom.app y a₁) ⟶
                SchemaElem.mk' z (eJ.hom.hom.app z (J₁.obj.map (homOfLE hyz) a₁)) :=
              homOfLE ⟨hyz, hnatJ.symm⟩
            have hmap := (rel_map_comp_eq G₂.obj (Subsingleton.elim (schemaElemHom J₂ hyz
              (eJ.hom.hom.app y a₁) ≫ eqToHom (congrArg (SchemaElem.mk' z) hnatJ.symm)) m)
              (c₂'.1 ⟨y, hxy⟩ (eJ.hom.hom.app y a₁))).symm.trans
              ((congrArg (G₂.obj.map (eqToHom _)) (c₂'.2 hxy hyz _)).trans
                (xiElem_map_eqToHom (hxy.trans hyz) c₂' hnatJ.symm))
            exact hnat.symm.trans (congrArg (eG.inv.hom.app _) hmap)⟩ : XiElem J₁ G₁ x)
        left_inv := fun c₁ ↦ xiProd_ext fun y hxy a₁ ↦ by
          let c₁' : XiElem J₁ G₁ x := c₁
          have hsub : ∀ {b : J₁.obj.obj y} (hb : b = a₁)
              (he : eJ.hom.hom.app y b = eJ.hom.hom.app y a₁),
              eG.inv.hom.app (SchemaElem.mk' y a₁) (G₂.obj.map (eqToHom (congrArg
                (SchemaElem.mk' y) he)) (eG.hom.hom.app (SchemaElem.mk' y b)
                (c₁'.1 ⟨y, hxy⟩ b))) = c₁'.1 ⟨y, hxy⟩ a₁ := by
            rintro b rfl _
            exact (congrArg (eG.inv.hom.app (SchemaElem.mk' y b))
              (rel_map_eqToHom_self G₂.obj rfl _)).trans
              (FintypeCat.hom_inv_id_apply (relIsoApp eG (SchemaElem.mk' y b)) _)
          exact hsub (FintypeCat.hom_inv_id_apply (relIsoApp eJ y) a₁)
            (congrArg (eJ.hom.hom.app y) (FintypeCat.hom_inv_id_apply (relIsoApp eJ y) a₁))
        right_inv := fun c₂ ↦ xiProd_ext fun y hxy a₂ ↦ by
          let c₂' : XiElem J₂ G₂ x := c₂
          have he := FintypeCat.inv_hom_id_apply (relIsoApp eG (SchemaElem.mk' y
            (eJ.inv.hom.app y a₂))) (c₂'.1 ⟨y, hxy⟩ (eJ.hom.hom.app y (eJ.inv.hom.app y a₂)))
          exact (congrArg (G₂.obj.map (eqToHom _)) he).trans
            (xiElem_map_eqToHom hxy c₂' (FintypeCat.inv_hom_id_apply (relIsoApp eJ y) a₂)) })
    fun {_ _} _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ xiProd_ext fun _ _ _ ↦ rfl

@[simp, grind =] theorem xiProdCong_hom_app_apply {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    {G₁ : RelCat (elementsSchema J₁)} {G₂ : RelCat (elementsSchema J₂)}
    (eJ : J₁ ≅ J₂) (eG : G₁ ≅ substInstance (elementsIso eJ).hom G₂)
    (x : X) (c₁ : (xiProd J₁ G₁).obj.obj x) (y : {y : X // x ≤ y}) (a₂ : J₂.obj.obj y.1) :
    xiProdVal ((xiProdCong eJ eG).hom.hom.app x c₁) y a₂ =
      G₂.obj.map (eqToHom (congrArg (SchemaElem.mk' y.1)
        (FintypeCat.inv_hom_id_apply (relIsoApp eJ y.1) a₂)))
        (eG.hom.hom.app (SchemaElem.mk' y.1 (eJ.inv.hom.app y.1 a₂))
          (xiProdVal c₁ y (eJ.inv.hom.app y.1 a₂))) := rfl
/-- Congruence isomorphism `piProd J₁ G₁ ≅ piProd J₂ G₂`. -/
@[expose] noncomputable def piProdCong {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    {G₁ : RelCat (elementsSchema J₁)} {G₂ : RelCat (elementsSchema J₂)}
    (eJ : J₁ ≅ J₂) (eG : G₁ ≅ substInstance (elementsIso eJ).hom G₂) :
    piProd J₁ G₁ ≅ piProd J₂ G₂ := tuplifyCong (xiProdCong eJ eG)
/-- Compatibility of `xiProdCong` with `lambdaXi` (`lamCong`). -/
theorem xiProdCong_lambdaXi {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    {G₁ : RelCat (elementsSchema J₁)} {G₂ : RelCat (elementsSchema J₂)}
    (eJ : J₁ ≅ J₂) (eG : G₁ ≅ substInstance (elementsIso eJ).hom G₂)
    {t₁ : Trm G₁} {t₂ : Trm G₂} (ht : t₁ ≫ eG.hom = substTrm (elementsIso eJ).hom t₂) :
    lambdaXi t₁ ≫ (xiProdCong eJ eG).hom = lambdaXi t₂ := by
  refine Trm.ext fun x ↦ xiProd_ext fun y hxy a₂ ↦ ?_
  have h1 : eG.hom.hom.app (SchemaElem.mk' y (eJ.inv.hom.app y a₂))
      (t₁.app (SchemaElem.mk' y (eJ.inv.hom.app y a₂))) =
      t₂.app (SchemaElem.mk' y (eJ.hom.hom.app y (eJ.inv.hom.app y a₂))) :=
    congrArg (fun u : Trm (substInstance (elementsIso eJ).hom G₂) ↦
      u.app (SchemaElem.mk' y (eJ.inv.hom.app y a₂))) ht
  have hle : SchemaElem.mk' (F := J₂.obj) y (eJ.hom.hom.app y (eJ.inv.hom.app y a₂)) ≤
      SchemaElem.mk' y a₂ :=
    ⟨le_rfl, (ConcreteCategory.congr_hom (J₂.obj.map_id y) _).trans
      (FintypeCat.inv_hom_id_apply (relIsoApp eJ y) a₂)⟩
  exact (congrArg (G₂.obj.map (eqToHom _)) h1).trans (t₂.naturality hle)
/-- Compatibility of `xiProdCong` with `appXi` (`appCong`). -/
theorem xiProdCong_appXi {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    {G₁ : RelCat (elementsSchema J₁)} {G₂ : RelCat (elementsSchema J₂)}
    (eJ : J₁ ≅ J₂) (eG : G₁ ≅ substInstance (elementsIso eJ).hom G₂)
    {s₁ : Trm (xiProd J₁ G₁)} {s₂ : Trm (xiProd J₂ G₂)}
    (hs : s₁ ≫ (xiProdCong eJ eG).hom = s₂) :
    appXi s₁ ≫ eG.hom = substTrm (elementsIso eJ).hom (appXi s₂) := by
  refine Trm.ext fun e ↦ ?_
  have h1 := congrArg (fun u : Trm (xiProd J₂ G₂) ↦
    xiProdVal (u.app e.obj) ⟨e.obj, le_rfl⟩ (eJ.hom.hom.app e.obj e.val)) hs
  rw [trm_app_comp, xiProdCong_hom_app_apply] at h1
  have hsub : ∀ {b : J₁.obj.obj e.obj} (hb : b = e.val)
      (he : eJ.hom.hom.app e.obj b = eJ.hom.hom.app e.obj e.val),
      eG.hom.hom.app e (xiProdVal (s₁.app e.obj) ⟨e.obj, le_rfl⟩ e.val) =
        G₂.obj.map (eqToHom (congrArg (SchemaElem.mk' e.obj) he))
          (eG.hom.hom.app (SchemaElem.mk' e.obj b)
            (xiProdVal (s₁.app e.obj) ⟨e.obj, le_rfl⟩ b)) := by rintro b rfl _; simp; rfl
  exact (hsub (FintypeCat.hom_inv_id_apply (relIsoApp eJ e.obj) e.val)
    (FintypeCat.inv_hom_id_apply (relIsoApp eJ e.obj) (eJ.hom.hom.app e.obj e.val))).trans h1
/-- Compatibility of `piProdCong` with `lambdaPi` (`lamCong`). -/
theorem piProdCong_lambdaPi {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    {G₁ : RelCat (elementsSchema J₁)} {G₂ : RelCat (elementsSchema J₂)}
    (eJ : J₁ ≅ J₂) (eG : G₁ ≅ substInstance (elementsIso eJ).hom G₂)
    {t₁ : Trm G₁} {t₂ : Trm G₂} (ht : t₁ ≫ eG.hom = substTrm (elementsIso eJ).hom t₂) :
    lambdaPi t₁ ≫ (piProdCong eJ eG).hom = lambdaPi t₂ := by
  refine Trm.ext fun x ↦ tuplify_ext fun A ↦ ?_
  change Trm.app (lambdaXi t₁ ≫ (xiProdCong eJ eG).hom) A.1 = (lambdaXi t₂).app A.1
  exact congrArg (fun u : Trm (xiProd J₂ G₂) ↦ u.app A.1) (xiProdCong_lambdaXi eJ eG ht)
/-- Compatibility of `piProdCong` with `appPi` (`appCong`). -/
theorem piProdCong_appPi {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    {G₁ : RelCat (elementsSchema J₁)} {G₂ : RelCat (elementsSchema J₂)}
    (eJ : J₁ ≅ J₂) (eG : G₁ ≅ substInstance (elementsIso eJ).hom G₂)
    {s₁ : Trm (piProd J₁ G₁)} {s₂ : Trm (piProd J₂ G₂)}
    (hs : s₁ ≫ (piProdCong eJ eG).hom = s₂) :
    appPi s₁ ≫ eG.hom = substTrm (elementsIso eJ).hom (appPi s₂) := by
  refine xiProdCong_appXi eJ eG ?_; refine Trm.ext fun x ↦ xiProd_ext fun y hxy a₂ ↦ ?_
  have hnat := tuplifyIso_hom_naturality (xiProdCong eJ eG).hom
  have hcomm : (tuplifyIso (xiProd J₁ G₁)).inv ≫ (xiProdCong eJ eG).hom =
      tuplifyMap (xiProdCong eJ eG).hom ≫ (tuplifyIso (xiProd J₂ G₂)).inv := by
    rw [Iso.inv_comp_eq]
    calc (xiProdCong eJ eG).hom
      _ = ((xiProdCong eJ eG).hom ≫ (tuplifyIso (xiProd J₂ G₂)).hom) ≫
            (tuplifyIso (xiProd J₂ G₂)).inv := by simp
      _ = ((tuplifyIso (xiProd J₁ G₁)).hom ≫ tuplifyMap (xiProdCong eJ eG).hom) ≫
            (tuplifyIso (xiProd J₂ G₂)).inv := by rw [← hnat]
      _ = (tuplifyIso (xiProd J₁ G₁)).hom ≫ tuplifyMap (xiProdCong eJ eG).hom ≫
            (tuplifyIso (xiProd J₂ G₂)).inv := Category.assoc _ _ _
  have h1 := congrArg (fun f : tuplify (xiProd J₁ G₁) ⟶ xiProd J₂ G₂ ↦
    xiProdVal (f.hom.app x (s₁.app x)) ⟨y, hxy⟩ a₂) hcomm
  have h2 := congrArg (fun u : Trm (piProd J₂ G₂) ↦
    xiProdVal ((piProdIsoXiProd J₂ G₂).hom.hom.app x (u.app x)) ⟨y, hxy⟩ a₂) hs
  exact h1.trans h2


end Papers.arxiv_1406_6268
