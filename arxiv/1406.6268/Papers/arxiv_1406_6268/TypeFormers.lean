module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v1 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/


public import Papers.arxiv_1406_6268.PiOperations
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum

/-!
# Instance Operations `0`, `1`, `Σ`, `Id`, and `+` on Simplicial Databases

Formalization of the remaining relational-instance formers (`0`, `1`, `Σ`, `Id`, `+`), their
canonical introductions, eliminators, substitution stability, congruence isomorphisms, and a
non-vacuity sanity witness from Section 2.3 (lines 640–676) of Forssell, Gylterud, and Spivak,
*Type theoretical databases* (`arXiv:1406.6268v1`, `database-model.tex`).

## Main declarations

* **Empty and unit instances**: `zeroInstance`, `isEmpty_elementsSchema_zeroInstance`, `recZero`,
  `zeroInstance_subst`, `starTrm`, `terminalInstance_subst`, `recOne`, `recOne_comp`.
* **Dependent sum**: `sigmaProd`, `sigmaProdMk`, `sigmaProdFst`, `sigmaProdSnd`, `pairTrm`,
  `recSigma`, `recSigma_comp`, `sigmaProd_subst`, `sigmaProdCong`.
* **Identity instance**: `idInstance`, `reflTrm`, `recId`, `recId_comp`, `idInstance_subst`,
  `idBaseIso`, `idInstanceCong`.
* **Disjoint union**: `sumInstance`, `inlTrm`, `inrTrm`, `recSum`, `recSum_inl`, `recSum_inr`,
  `sumInstance_subst`, `sumInstanceCong`.
* **Helper & non-vacuity**: `rec_naturality_of_eq`, `nonempty_piProd_sigmaProd_id_sum_witness`.
-/

public section

namespace Papers.arxiv_1406_6268

open CategoryTheory

universe u

/-- Shared naturality step for eliminators defined via a section-projection equivalence. -/
theorem rec_naturality_of_eq {S₁ S₂ : SimplicialSchema.{u}} (φ : S₁ ⟶ S₂) (C : RelCat S₂)
    (c : Trm (substInstance φ C)) {a₁ a₂ : S₁} (ha : a₁ ≤ a₂) {e₁ e₂ : S₂} (he : e₁ ≤ e₂)
    (h₁ : φ a₁ = e₁) (h₂ : φ a₂ = e₂) :
    C.obj.map (homOfLE he) (C.obj.map (eqToHom h₁) (c.app a₁)) =
      C.obj.map (eqToHom h₂) (c.app a₂) := by
  let v : C.obj.obj (φ.toFunctor.obj a₁) := c.app a₁
  exact (rel_map_comp_eq C.obj (Subsingleton.elim (eqToHom h₁ ≫ homOfLE he)
    (φ.toFunctor.map (homOfLE ha) ≫ eqToHom h₂)) v).trans
    ((rel_map_comp_eq C.obj rfl v).symm.trans (congrArg (C.obj.map (eqToHom h₂)) (c.naturality ha)))
private theorem fintypeCat_of_ulift_plift_eq {P Q : Prop} (h : P ↔ Q) :
    FintypeCat.of (ULift.{u} (PLift P)) = FintypeCat.of (ULift.{u} (PLift Q)) := by
  obtain rfl : P = Q := propext h; rfl

/-! ### 1. Instance operations (`0`, `1`, `Σ`, `Id`, `+`) -/

/-- The initial (empty) relational instance `0_X`. -/
@[expose] def zeroInstance (X : SimplicialSchema.{u}) : RelCat X :=
  RelCat.mk { obj := fun _ ↦ FintypeCat.of PEmpty.{u + 1}, map := fun _ ↦ 𝟙 _ }
    (IsRelationalInstance.of_subsingleton_obj _ fun _ ↦ inferInstance)
/-- The induced schema `elementsSchema (zeroInstance X)` is empty. -/
theorem isEmpty_elementsSchema_zeroInstance (X : SimplicialSchema.{u}) :
    IsEmpty (elementsSchema (zeroInstance X)) := ⟨fun e ↦ PEmpty.elim e.val⟩
/-- Eliminator `rec_0` for `zeroInstance`. -/
@[expose]
def recZero {X : SimplicialSchema.{u}} (C : RelCat (elementsSchema (zeroInstance X))) : Trm C :=
  Trm.mk (fun e ↦ PEmpty.elim e.val) fun {e₁ _} _ ↦ PEmpty.elim e₁.val
@[simp] theorem zeroInstance_subst {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) :
    substInstance f (zeroInstance Y) = zeroInstance X := by
  ext1; exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    FintypeCat.hom_ext _ _ fun a ↦ PEmpty.elim a

/-- The canonical full tuple `* : Trm (terminalInstance X)`. -/
@[expose] def starTrm (X : SimplicialSchema.{u}) : Trm (terminalInstance X) :=
  Trm.mk (fun _ ↦ PUnit.unit) fun _ ↦ rfl
@[simp, grind =] theorem starTrm_app (X : SimplicialSchema.{u}) (x : X) :
    (starTrm X).app x = PUnit.unit := rfl
@[simp] theorem terminalInstance_subst {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) :
    substInstance f (terminalInstance Y) = terminalInstance X := by
  ext1; exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    FintypeCat.hom_ext _ _ fun _ ↦ rfl
/-- Eliminator `rec_1` for `terminalInstance`. -/
@[expose] def recOne {X : SimplicialSchema.{u}} {C : RelCat (elementsSchema (terminalInstance X))}
    (c₀ : Trm (substInstance (sectionHom (starTrm X)) C)) : Trm C :=
  Trm.mk (fun e ↦ C.obj.map (eqToHom (schemaElem_ext_of_heq rfl HEq.rfl :
    sectionHom (starTrm X) e.obj = e)) (c₀.app e.obj))
    fun h ↦ rec_naturality_of_eq (sectionHom (starTrm X)) C c₀ h.1 h _ _
@[simp] theorem recOne_comp {X : SimplicialSchema.{u}}
    {C : RelCat (elementsSchema (terminalInstance X))}
    (c₀ : Trm (substInstance (sectionHom (starTrm X)) C)) :
    substTrm (sectionHom (starTrm X)) (recOne c₀) = c₀ :=
  Trm.ext fun _ ↦ rel_map_eqToHom_self C.obj _ _

/-- Dependent sum `Σ_J G : RelCat X` (`database-model.tex`, Section 2.3,
lines 648–656). -/
@[expose] def sigmaProd {X : SimplicialSchema.{u}} (J : RelCat X) (G : RelCat (elementsSchema J)) :
    RelCat X := RelCat.mk
    { obj := fun x ↦ FintypeCat.of (Σ a : J.obj.obj x, G.obj.obj (SchemaElem.mk' x a))
      map := fun {_ _} f ↦ FintypeCat.homMk fun p ↦
        ⟨J.obj.map f p.1, G.obj.map (schemaElemHom J f.le p.1) p.2⟩
      map_id := fun x ↦ FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ by
        have ha : J.obj.map (𝟙 x) a = a := ConcreteCategory.congr_hom (J.obj.map_id x) a
        have hsub : ∀ {a' : J.obj.obj x} (ha' : a' = a)
            (h : (SchemaElem.mk' (F := J.obj) x a : elementsSchema J) ⟶ SchemaElem.mk' x a'),
            (⟨a', G.obj.map h b⟩ : Σ a : J.obj.obj x, G.obj.obj (SchemaElem.mk' x a)) = ⟨a, b⟩ := by
          rintro a' rfl h; rw [Subsingleton.elim h (𝟙 _)]
          exact congrArg (Sigma.mk a') (ConcreteCategory.congr_hom (G.obj.map_id _) b)
        exact hsub ha _
      map_comp := fun {x _ z} f g ↦ FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ by
        have ha := ConcreteCategory.congr_hom (J.obj.map_comp f g) a
        have h1 := ConcreteCategory.congr_hom (G.obj.map_comp (schemaElemHom J f.le a)
          (schemaElemHom J g.le (J.obj.map f a))) b
        have hsub : ∀ {a₁ a₂ : J.obj.obj z} (ha' : a₁ = a₂)
            (h₁ : (SchemaElem.mk' (F := J.obj) x a : elementsSchema J) ⟶ SchemaElem.mk' z a₁)
            (h₂ : (SchemaElem.mk' (F := J.obj) x a : elementsSchema J) ⟶ SchemaElem.mk' z a₂),
            HEq (G.obj.map h₁ b) (G.obj.map h₂ b) := by
          rintro a₁ _ rfl h₁ h₂; rw [Subsingleton.elim h₁ h₂]
        exact Sigma.ext ha ((hsub ha _ _).trans (heq_of_eq h1)) }
    (fun x (p₁ p₂ : Σ a : J.obj.obj x, G.obj.obj (SchemaElem.mk' x a)) hab ↦ by
      have ha : p₁.1 = p₂.1 := J.property x p₁.1 p₂.1 fun A hA hxA ↦
        congrArg Sigma.fst (hab A hA hxA)
      cases p₁ with | mk a₁ b₁ => cases p₂ with | mk a₂ b₂ =>
      obtain rfl : a₁ = a₂ := ha; congr 1
      refine G.property (SchemaElem.mk' x a₁) b₁ b₂ fun e he hpe ↦ ?_
      rw [isAttr_elementsSchema_iff] at he; obtain ⟨hxe, hval⟩ := hpe
      have hmap : (⟨J.obj.map (homOfLE hxe) a₁, G.obj.map (schemaElemHom J hxe a₁) b₁⟩ :
          Σ a, G.obj.obj (SchemaElem.mk' e.obj a)) =
          ⟨J.obj.map (homOfLE hxe) a₁, G.obj.map (schemaElemHom J hxe a₁) b₂⟩ := hab e.obj he hxe
      have hb' := eq_of_heq (Sigma.ext_iff.mp hmap).2
      have h1 : ∀ b, G.obj.map (homOfLE (⟨hxe, hval⟩ : SchemaElem.mk' x a₁ ≤ e)) b =
          G.obj.map (eqToHom (congrArg (SchemaElem.mk' e.obj) hval))
            (G.obj.map (schemaElemHom J hxe a₁) b) := fun b ↦
        (rel_map_comp_eq G.obj (Subsingleton.elim (schemaElemHom J hxe a₁ ≫
          eqToHom (congrArg (SchemaElem.mk' e.obj) hval)) _) b).symm
      exact (h1 b₁).trans ((congrArg (G.obj.map (eqToHom _)) hb').trans (h1 b₂).symm))

/-- Constructor for elements of `(sigmaProd J G).obj.obj x`. -/
@[expose, reducible] def sigmaProdMk {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} {x : X} (a : J.obj.obj x)
    (b : G.obj.obj (SchemaElem.mk' x a)) : (sigmaProd J G).obj.obj x :=
  (⟨a, b⟩ : Σ a : J.obj.obj x, G.obj.obj (SchemaElem.mk' x a))
/-- First projection of an element of `(sigmaProd J G).obj.obj x`. -/
@[expose, reducible] def sigmaProdFst {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} {x : X} (p : (sigmaProd J G).obj.obj x) : J.obj.obj x :=
  (show Σ a : J.obj.obj x, G.obj.obj (SchemaElem.mk' x a) from p).1
/-- Second projection of an element of `(sigmaProd J G).obj.obj x`. -/
@[expose, reducible] def sigmaProdSnd {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} {x : X} (p : (sigmaProd J G).obj.obj x) :
    G.obj.obj (SchemaElem.mk' x (sigmaProdFst p)) :=
  (show Σ a : J.obj.obj x, G.obj.obj (SchemaElem.mk' x a) from p).2
/-- Explicit lemma stating that `sigmaProd J G` is a relational instance. -/
theorem isRelational_sigmaProd {X : SimplicialSchema.{u}} (J : RelCat X)
    (G : RelCat (elementsSchema J)) : IsRelationalInstance (sigmaProd J G).obj :=
  (sigmaProd J G).property
@[simp] theorem sigmaProd_subst {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y)
    (G : RelCat (elementsSchema J)) :
    substInstance f (sigmaProd J G) =
      sigmaProd (substInstance f J) (substInstance (liftHom f J) G) := by
  ext1
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun p ↦ ?_
  change (sigmaProd J G).obj.map _ p = (sigmaProd _ _).obj.map _ p; rfl

/-- Canonical pairing full tuple for `sigmaProd`. -/
@[expose] def pairTrm {X : SimplicialSchema.{u}} (J : RelCat X) (G : RelCat (elementsSchema J)) :
    Trm (substInstance (elementsProj G) (substInstance (elementsProj J) (sigmaProd J G))) :=
  Trm.mk (fun e ↦ sigmaProdMk e.obj.val e.val) fun {e₁ e₂} h ↦ by
    obtain ⟨⟨hobj, hval₁⟩, hval₂⟩ := h
    have hsub : ∀ {a' : J.obj.obj e₂.obj.obj} (ha : a' = e₂.obj.val)
        (k : (SchemaElem.mk' (F := J.obj) e₁.obj.obj e₁.obj.val : elementsSchema J) ⟶
          SchemaElem.mk' e₂.obj.obj a')
        (k' : (SchemaElem.mk' (F := J.obj) e₁.obj.obj e₁.obj.val : elementsSchema J) ⟶
          SchemaElem.mk' e₂.obj.obj e₂.obj.val),
        (⟨a', G.obj.map k e₁.val⟩ : Σ a, G.obj.obj (SchemaElem.mk' e₂.obj.obj a)) =
          ⟨e₂.obj.val, G.obj.map k' e₁.val⟩ := by rintro a' rfl k k'; rw [Subsingleton.elim k k']
    exact (hsub hval₁ _ (homOfLE ⟨hobj, hval₁⟩)).trans (congrArg (Sigma.mk e₂.obj.val) hval₂)
/-- Monotonicity of decomposing an element of `elementsSchema (sigmaProd J G)`. -/
theorem sigmaPair_mono {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} {p₁ p₂ : elementsSchema (sigmaProd J G)} (h : p₁ ≤ p₂) :
    (SchemaElem.mk' (SchemaElem.mk' p₁.obj (sigmaProdFst p₁.val)) (sigmaProdSnd p₁.val) :
        elementsSchema G) ≤
      SchemaElem.mk' (SchemaElem.mk' p₂.obj (sigmaProdFst p₂.val)) (sigmaProdSnd p₂.val) := by
  obtain ⟨hobj, hval⟩ := h
  have hval' : (⟨J.obj.map (homOfLE hobj) (sigmaProdFst p₁.val),
      G.obj.map (schemaElemHom J hobj (sigmaProdFst p₁.val)) (sigmaProdSnd p₁.val)⟩ :
      Σ a, G.obj.obj (SchemaElem.mk' p₂.obj a)) =
      ⟨sigmaProdFst p₂.val, sigmaProdSnd p₂.val⟩ := hval
  have hfst : J.obj.map (homOfLE hobj) (sigmaProdFst p₁.val) = sigmaProdFst p₂.val :=
    congrArg Sigma.fst hval'
  have hle : SchemaElem.mk' (F := J.obj) p₁.obj (sigmaProdFst p₁.val) ≤
      SchemaElem.mk' p₂.obj (sigmaProdFst p₂.val) := ⟨hobj, hfst⟩
  refine ⟨hle, ?_⟩
  have hsnd := (Sigma.ext_iff.mp hval').2
  have hsub : ∀ {a₁ a₂ : J.obj.obj p₂.obj} (ha : a₁ = a₂)
      (k₁ : (SchemaElem.mk' (F := J.obj) p₁.obj (sigmaProdFst p₁.val) : elementsSchema J) ⟶
        SchemaElem.mk' p₂.obj a₁)
      (k₂ : (SchemaElem.mk' (F := J.obj) p₁.obj (sigmaProdFst p₁.val) : elementsSchema J) ⟶
        SchemaElem.mk' p₂.obj a₂),
      HEq (G.obj.map k₁ (sigmaProdSnd p₁.val)) (G.obj.map k₂ (sigmaProdSnd p₁.val)) := by
    rintro a₁ _ rfl k₁ k₂; rw [Subsingleton.elim k₁ k₂]
  exact eq_of_heq ((hsub hfst.symm (homOfLE hle)
    (schemaElemHom J hobj (sigmaProdFst p₁.val))).trans hsnd)
/-- Round-trip identity for `pairTrm` followed by the double projection lift. -/
theorem sigmaPair_to_of {X : SimplicialSchema.{u}} (J : RelCat X)
    (G : RelCat (elementsSchema J)) (e : elementsSchema G) :
    (eqToHom (congrArg elementsSchema
        (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm) ≫
      liftHom (elementsProj G ≫ elementsProj J) (sigmaProd J G))
        (sectionHom (pairTrm J G) e) = SchemaElem.mk' e.obj.obj (sigmaProdMk e.obj.val e.val) := by
  have h := (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm
  change SchemaElem.mk'
    (elementsProj J (elementsProj G (eqToHom (congrArg elementsSchema h)
      (sectionHom (pairTrm J G) e)).obj))
    (eqToHom (congrArg elementsSchema h) (sectionHom (pairTrm J G) e)).val =
    SchemaElem.mk' e.obj.obj (sigmaProdMk e.obj.val e.val)
  exact mk'_eq_of_heq (congrArg (fun u : elementsSchema G ↦ u.obj.obj)
    (schemaElem_eqToHom_obj h _)) (schemaElem_eqToHom_heq h _)
/-- Eliminator `rec_Σ` for `sigmaProd`. -/
@[expose] def recSigma {X : SimplicialSchema.{u}} {J : RelCat X} {G : RelCat (elementsSchema J)}
    {C : RelCat (elementsSchema (sigmaProd J G))}
    (c₀ : Trm (substInstance (sectionHom (pairTrm J G))
      (substInstance (eqToHom (congrArg elementsSchema
        (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm) ≫
        liftHom (elementsProj G ≫ elementsProj J) (sigmaProd J G)) C))) : Trm C :=
  Trm.mk
    (fun p ↦
      have hp : (eqToHom (congrArg elementsSchema
          (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm) ≫
          liftHom (elementsProj G ≫ elementsProj J) (sigmaProd J G))
          (sectionHom (pairTrm J G) (SchemaElem.mk' (SchemaElem.mk' p.obj
            (sigmaProdFst p.val)) (sigmaProdSnd p.val))) = p :=
        (sigmaPair_to_of J G _).trans (schemaElem_ext_of_heq rfl HEq.rfl)
      C.obj.map (eqToHom hp)
        (c₀.app (SchemaElem.mk' (SchemaElem.mk' p.obj (sigmaProdFst p.val)) (sigmaProdSnd p.val))))
    fun h ↦ rec_naturality_of_eq (sectionHom (pairTrm J G) ≫ eqToHom (congrArg elementsSchema
      (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm) ≫
      liftHom (elementsProj G ≫ elementsProj J) (sigmaProd J G)) C c₀ (sigmaPair_mono h) h _ _
@[simp] theorem recSigma_comp {X : SimplicialSchema.{u}} {J : RelCat X}
    {G : RelCat (elementsSchema J)} {C : RelCat (elementsSchema (sigmaProd J G))}
    (c₀ : Trm (substInstance (sectionHom (pairTrm J G))
      (substInstance (eqToHom (congrArg elementsSchema
        (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm) ≫
        liftHom (elementsProj G ≫ elementsProj J) (sigmaProd J G)) C))) :
    substTrm (sectionHom (pairTrm J G))
      (substTrm (eqToHom (congrArg elementsSchema
        (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm) ≫
        liftHom (elementsProj G ≫ elementsProj J) (sigmaProd J G)) (recSigma c₀)) = c₀ := by
  refine Trm.ext fun e ↦ ?_
  let φ := eqToHom (congrArg elementsSchema
    (substInstance_comp (elementsProj G) (elementsProj J) (sigmaProd J G)).symm) ≫
    liftHom (elementsProj G ≫ elementsProj J) (sigmaProd J G)
  have hsub : ∀ {q₁ q₂ : elementsSchema G} (hq' : q₁ = q₂)
      (hp' : φ (sectionHom (pairTrm J G) q₁) = φ (sectionHom (pairTrm J G) q₂)),
      C.obj.map (eqToHom hp') (c₀.app q₁) = c₀.app q₂ := by
    rintro q₁ _ rfl hp'; exact rel_map_eqToHom_self C.obj hp' (c₀.app q₁)
  have hq : SchemaElem.mk' (SchemaElem.mk' (φ (sectionHom (pairTrm J G) e)).obj
      (sigmaProdFst (φ (sectionHom (pairTrm J G) e)).val))
      (sigmaProdSnd (φ (sectionHom (pairTrm J G) e)).val) = e := by
    rw [sigmaPair_to_of J G e]; exact schemaElem_ext_of_heq (schemaElem_ext_of_heq rfl HEq.rfl)
      HEq.rfl
  exact hsub hq _
/-- Congruence isomorphism `sigmaProd J₁ G₁ ≅ sigmaProd J₂ G₂`. -/
@[expose] noncomputable def sigmaProdCong {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X}
    {G₁ : RelCat (elementsSchema J₁)} {G₂ : RelCat (elementsSchema J₂)}
    (eJ : J₁ ≅ J₂) (eG : G₁ ≅ substInstance (elementsIso eJ).hom G₂) :
    sigmaProd J₁ G₁ ≅ sigmaProd J₂ G₂ := RelCat.isoMk <| NatIso.ofComponents
    (fun x ↦ FintypeCat.equivEquivIso
      { toFun := fun p ↦ sigmaProdMk (eJ.hom.hom.app x (sigmaProdFst p))
          (eG.hom.hom.app (SchemaElem.mk' x (sigmaProdFst p)) (sigmaProdSnd p))
        invFun := fun q ↦ sigmaProdMk (eJ.inv.hom.app x (sigmaProdFst q))
          (eG.inv.hom.app (SchemaElem.mk' x (eJ.inv.hom.app x (sigmaProdFst q)))
            (G₂.obj.map (eqToHom (congrArg (SchemaElem.mk' x)
              (FintypeCat.inv_hom_id_apply (relIsoApp eJ x) (sigmaProdFst q))).symm)
              (sigmaProdSnd q)))
        left_inv := fun p ↦ by
          have ha := FintypeCat.hom_inv_id_apply (relIsoApp eJ x) (sigmaProdFst p)
          have hsub : ∀ {a₁' : J₁.obj.obj x} (ha' : a₁' = sigmaProdFst p)
              (he : eJ.hom.hom.app x a₁' = eJ.hom.hom.app x (sigmaProdFst p)),
              sigmaProdMk a₁' (eG.inv.hom.app (SchemaElem.mk' x a₁')
                (G₂.obj.map (eqToHom (congrArg (SchemaElem.mk' x) he).symm)
                  (eG.hom.hom.app (SchemaElem.mk' x (sigmaProdFst p)) (sigmaProdSnd p)))) = p := by
            rintro a₁' rfl _
            exact congrArg (sigmaProdMk (sigmaProdFst p))
              ((congrArg (eG.inv.hom.app (SchemaElem.mk' x (sigmaProdFst p)))
                (rel_map_eqToHom_self G₂.obj rfl _)).trans
                (FintypeCat.hom_inv_id_apply (relIsoApp eG (SchemaElem.mk' x (sigmaProdFst p))) _))
          exact hsub ha (congrArg (eJ.hom.hom.app x) ha)
        right_inv := fun q ↦ by
          have ha := FintypeCat.inv_hom_id_apply (relIsoApp eJ x) (sigmaProdFst q)
          have he := FintypeCat.inv_hom_id_apply (relIsoApp eG (SchemaElem.mk' x
            (eJ.inv.hom.app x (sigmaProdFst q)))) (G₂.obj.map (eqToHom (congrArg
            (SchemaElem.mk' x) ha).symm) (sigmaProdSnd q))
          have hsub : ∀ {a₂' : J₂.obj.obj x} (ha' : a₂' = sigmaProdFst q)
              (g : G₂.obj.obj (SchemaElem.mk' x a₂')) (hg : g =
                G₂.obj.map (eqToHom (congrArg (SchemaElem.mk' x) ha').symm) (sigmaProdSnd q)),
              sigmaProdMk a₂' g = q := by
            rintro a₂' rfl g rfl; exact congrArg (sigmaProdMk (sigmaProdFst q))
              (rel_map_eqToHom_self G₂.obj rfl (sigmaProdSnd q))
          exact hsub ha _ he })
    fun {x y} f ↦ FintypeCat.hom_ext _ _ fun p ↦ by
      let p' : Σ a : J₁.obj.obj x, G₁.obj.obj (SchemaElem.mk' x a) := p
      have hfa := FunctorToFintypeCat.naturality _ _ eJ.hom.hom f p'.1
      have hnat := FunctorToFintypeCat.naturality _ _ eG.hom.hom (schemaElemHom J₁ f.le p'.1) p'.2
      have hsub : ∀ {a' : J₂.obj.obj y} (ha : J₂.obj.map f (eJ.hom.hom.app x p'.1) = a')
          (k : (SchemaElem.mk' (F := J₂.obj) x (eJ.hom.hom.app x p'.1) : elementsSchema J₂) ⟶
            SchemaElem.mk' y a'),
          HEq (G₂.obj.map k (eG.hom.hom.app (SchemaElem.mk' x p'.1) p'.2))
            (G₂.obj.map (schemaElemHom J₂ f.le (eJ.hom.hom.app x p'.1))
              (eG.hom.hom.app (SchemaElem.mk' x p'.1) p'.2)) := by
        rintro a' rfl k; rw [Subsingleton.elim k (schemaElemHom J₂ f.le _)]; rfl
      exact Sigma.ext hfa ((heq_of_eq hnat).trans (hsub hfa.symm _))

/-- Identity instance `Id_J : RelCat (elementsSchema (substInstance (elementsProj J) J))`
(`database-model.tex`, Section 2.3, lines 663–667). -/
@[expose] def idInstance {X : SimplicialSchema.{u}} (J : RelCat X) :
    RelCat (elementsSchema (substInstance (elementsProj J) J)) := RelCat.mk
    { obj := fun e ↦ FintypeCat.of (ULift.{u} (PLift (e.obj.val = e.val)))
      map := fun f ↦ FintypeCat.homMk fun h ↦ ULift.up (PLift.up (f.le.1.2.symm.trans
        ((congrArg (J.obj.map (homOfLE f.le.1.1)) h.down.down).trans f.le.2)))
      map_id := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
      map_comp := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }
    (IsRelationalInstance.of_subsingleton_obj _ fun _ ↦ ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩)
/-- Reflexivity full tuple `refl` for `idInstance`. -/
@[expose] def reflTrm {X : SimplicialSchema.{u}} (J : RelCat X) :
    Trm (substInstance (sectionHom (genericVar J)) (idInstance J)) :=
  Trm.mk (fun _ ↦ ULift.up (PLift.up rfl)) fun _ ↦ rfl
/-- Canonical reflexivity section hits every diagonal element in `elementsSchema (idInstance J)`. -/
theorem idRefl_eq {X : SimplicialSchema.{u}} (J : RelCat X) (q : elementsSchema (idInstance J)) :
    liftHom (sectionHom (genericVar J)) (idInstance J) (sectionHom (reflTrm J) q.obj.obj) = q := by
  have hobj : (liftHom (sectionHom (genericVar J)) (idInstance J)
      (sectionHom (reflTrm J) q.obj.obj)).obj = q.obj :=
    schemaElem_ext_of_heq rfl (heq_of_eq (show q.obj.obj.val = q.obj.val from
      (show ULift.{u} (PLift (q.obj.obj.val = q.obj.val)) from q.val).down.down))
  exact schemaElem_ext_of_heq hobj (by
    have hsub : ∀ {u₁ u₂ : elementsSchema (substInstance (elementsProj J) J)} (hu : u₁ = u₂)
        (v₁ : (idInstance J).obj.obj u₁) (v₂ : (idInstance J).obj.obj u₂), HEq v₁ v₂ := by
      rintro u₁ _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩; rfl
    exact hsub hobj _ _)

/-- Eliminator `rec_Id` for `idInstance`. -/
@[expose]
def recId {X : SimplicialSchema.{u}} {J : RelCat X} {C : RelCat (elementsSchema (idInstance J))}
    (c₀ : Trm (substInstance (sectionHom (reflTrm J))
      (substInstance (liftHom (sectionHom (genericVar J)) (idInstance J)) C))) : Trm C :=
  Trm.mk (fun q ↦ C.obj.map (eqToHom (idRefl_eq J q)) (c₀.app q.obj.obj)) fun {q₁ q₂} h ↦
    rec_naturality_of_eq (sectionHom (reflTrm J) ≫ liftHom (sectionHom (genericVar J))
      (idInstance J)) C c₀ h.1.1 h (idRefl_eq J q₁) (idRefl_eq J q₂)
@[simp] theorem recId_comp {X : SimplicialSchema.{u}} {J : RelCat X}
    {C : RelCat (elementsSchema (idInstance J))}
    (c₀ : Trm (substInstance (sectionHom (reflTrm J))
      (substInstance (liftHom (sectionHom (genericVar J)) (idInstance J)) C))) :
    substTrm (sectionHom (reflTrm J))
      (substTrm (liftHom (sectionHom (genericVar J)) (idInstance J)) (recId c₀)) = c₀ :=
  Trm.ext fun _ ↦ rel_map_eqToHom_self C.obj _ _
/-- Pointwise strict substitution stability for `idInstance` on canonical elements. -/
theorem idInstance_subst_mk {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y)
    (x : X) (a b : J.obj.obj (f x)) :
    (idInstance J).obj.obj (liftHom (liftHom f J) (substInstance (elementsProj J) J)
      (SchemaElem.mk' (F := (substInstance (elementsProj (substInstance f J))
        (substInstance f J)).obj) (SchemaElem.mk' x a) b)) =
    (idInstance (substInstance f J)).obj.obj (SchemaElem.mk' (SchemaElem.mk' x a) b) := rfl
/-- Strict substitution stability for `idInstance` along the lifted domain morphism. -/
theorem idInstance_subst {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (J : RelCat Y) :
    substInstance
        (eqToHom (congrArg elementsSchema (by
          rw [← substInstance_comp, ← liftHom_comp_elementsProj, substInstance_comp])) ≫
          liftHom (liftHom f J) (substInstance (elementsProj J) J))
        (idInstance J) = idInstance (substInstance f J) := by
  have hId : substInstance (elementsProj (substInstance f J)) (substInstance f J) =
      substInstance (liftHom f J) (substInstance (elementsProj J) J) := by
    rw [← substInstance_comp, ← liftHom_comp_elementsProj, substInstance_comp]
  ext1
  refine CategoryTheory.Functor.ext (fun e ↦ ?_) fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
  refine fintypeCat_of_ulift_plift_eq ?_; let e' := eqToHom (congrArg elementsSchema hId) e
  have he_obj : e'.obj.obj = e.obj.obj := congrArg SchemaElem.obj (schemaElem_eqToHom_obj hId e)
  have he_oval : HEq e'.obj.val e.obj.val := by
    have hsub : ∀ {u₁ u₂ : elementsSchema (substInstance f J)} (hu : u₁ = u₂),
        HEq u₁.val u₂.val := by rintro u₁ _ rfl; rfl
    exact hsub (schemaElem_eqToHom_obj hId e)
  have hiff : ∀ {x₁ x₂ : X} (hx : x₁ = x₂) {a₁ : J.obj.obj (f x₁)} {a₂ : J.obj.obj (f x₂)}
      {b₁ : J.obj.obj (f x₁)} {b₂ : J.obj.obj (f x₂)} (ha : HEq a₁ a₂) (hb : HEq b₁ b₂),
      a₁ = b₁ ↔ a₂ = b₂ := by rintro x₁ _ rfl a₁ a₂ b₁ b₂ rfl rfl; exact Iff.rfl
  exact hiff he_obj he_oval (schemaElem_eqToHom_heq hId e)
/-- Base schema isomorphism `elementsSchema (A_1[↓]) ≅ elementsSchema (A_2[↓])`. -/
@[expose] def idBaseIso {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (eJ : J₁ ≅ J₂) :
    elementsSchema (substInstance (elementsProj J₁) J₁) ≅
      elementsSchema (substInstance (elementsProj J₂) J₂) :=
  elementsIso ((substInstanceFunctor (elementsProj J₁)).mapIso eJ) ≪≫
    eqToIso (congrArg elementsSchema (by
      change substInstance (elementsProj J₁) J₂ =
        substInstance (elementsIso eJ).hom (substInstance (elementsProj J₂) J₂)
      rw [← substInstance_comp, elementsIso_hom_comp_elementsProj])) ≪≫
    liftIso (elementsIso eJ) (substInstance (elementsProj J₂) J₂)
/-- Congruence isomorphism for `idInstance` induced by `eJ : J₁ ≅ J₂`. -/
@[expose] def idInstanceCong {X : SimplicialSchema.{u}} {J₁ J₂ : RelCat X} (eJ : J₁ ≅ J₂) :
    idInstance J₁ ≅ substInstance (idBaseIso eJ).hom (idInstance J₂) :=
  RelCat.isoMk <| NatIso.ofComponents
    (fun e ↦
      have hbase : substInstance (elementsProj J₁) J₂ =
          substInstance (elementsIso eJ).hom (substInstance (elementsProj J₂) J₂) := by
        rw [← substInstance_comp, elementsIso_hom_comp_elementsProj]
      let a : elementsSchema (substInstance (elementsProj J₁) J₂) :=
        SchemaElem.mk' e.obj (eJ.hom.hom.app e.obj.obj e.val)
      have hb_obj : ((idBaseIso eJ).hom e).obj = (elementsIso eJ).hom e.obj :=
        congrArg (elementsIso eJ).hom (schemaElem_eqToHom_obj hbase a)
      have hb_val : HEq ((idBaseIso eJ).hom e).val (eJ.hom.hom.app e.obj.obj e.val) :=
        schemaElem_eqToHom_heq hbase a
      have hiff : ((idBaseIso eJ).hom e).obj.val = ((idBaseIso eJ).hom e).val ↔
          e.obj.val = e.val := by
        have heq : ∀ {u : elementsSchema J₂} (hu : u = (elementsIso eJ).hom e.obj)
            {v : J₂.obj.obj u.obj} (hv : HEq v (eJ.hom.hom.app e.obj.obj e.val)),
            u.val = v ↔ eJ.hom.hom.app e.obj.obj e.obj.val = eJ.hom.hom.app e.obj.obj e.val := by
          rintro u rfl v rfl; exact Iff.rfl
        have hinj : eJ.hom.hom.app e.obj.obj e.obj.val = eJ.hom.hom.app e.obj.obj e.val ↔
            e.obj.val = e.val :=
          ⟨fun h ↦ ((FintypeCat.hom_inv_id_apply (relIsoApp eJ e.obj.obj) e.obj.val).symm.trans
            (congrArg (eJ.inv.hom.app e.obj.obj) h)).trans
            (FintypeCat.hom_inv_id_apply (relIsoApp eJ e.obj.obj) e.val),
            congrArg (eJ.hom.hom.app e.obj.obj)⟩
        exact (heq hb_obj hb_val).trans hinj
      FintypeCat.equivEquivIso
        { toFun := fun h ↦ ULift.up (PLift.up (hiff.mpr h.down.down))
          invFun := fun h ↦ ULift.up (PLift.up (hiff.mp h.down.down))
          left_inv := fun ⟨⟨_⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_⟩⟩ ↦ rfl })
    fun {_ _} _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl

/-- Disjoint union `I + J : RelCat X` (`database-model.tex`, Section 2.3,
lines 668–671). -/
@[expose] def sumInstance {X : SimplicialSchema.{u}} (I J : RelCat X) : RelCat X := RelCat.mk
    { obj := fun x ↦ FintypeCat.of (I.obj.obj x ⊕ J.obj.obj x)
      map := fun f ↦ FintypeCat.homMk (Sum.map (I.obj.map f) (J.obj.map f))
      map_id := fun _ ↦ FintypeCat.hom_ext _ _ fun s ↦ by cases s <;> simp <;> rfl
      map_comp := fun _ _ ↦ FintypeCat.hom_ext _ _ fun s ↦ by cases s <;> simp <;> rfl }
    (fun x s₁ s₂ hab ↦ by
      obtain ⟨A₀, hA₀, hxA₀⟩ := nonempty_attrs X x
      cases s₁ with
      | inl a₁ => cases s₂ with
        | inl a₂ => exact congrArg Sum.inl (I.property x a₁ a₂ fun A hA hxA ↦
            Sum.inl.inj (hab A hA hxA))
        | inr b₂ =>
          have h := hab A₀ hA₀ hxA₀
          change (Sum.inl _ : I.obj.obj A₀ ⊕ J.obj.obj A₀) = Sum.inr _ at h; cases h
      | inr b₁ => cases s₂ with
        | inl a₂ =>
          have h := hab A₀ hA₀ hxA₀
          change (Sum.inr _ : I.obj.obj A₀ ⊕ J.obj.obj A₀) = Sum.inl _ at h; cases h
        | inr b₂ => exact congrArg Sum.inr (J.property x b₁ b₂ fun A hA hxA ↦
            Sum.inr.inj (hab A hA hxA)))
/-- Explicit lemma stating that `sumInstance I J` is a relational instance. -/
theorem isRelational_sumInstance {X : SimplicialSchema.{u}} (I J : RelCat X) :
    IsRelationalInstance (sumInstance I J).obj := (sumInstance I J).property
@[simp] theorem sumInstance_subst {X Y : SimplicialSchema.{u}} (f : X ⟶ Y) (I J : RelCat Y) :
    substInstance f (sumInstance I J) = sumInstance (substInstance f I) (substInstance f J) := by
  ext1; exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    FintypeCat.hom_ext _ _ fun s ↦ by cases s <;> simp <;> rfl
/-- Left injection full tuple `left : Trm (substInstance (elementsProj I) (sumInstance I J))`. -/
@[expose] def inlTrm {X : SimplicialSchema.{u}} (I J : RelCat X) :
    Trm (substInstance (elementsProj I) (sumInstance I J)) :=
  Trm.mk (fun e ↦ Sum.inl e.val) fun h ↦ congrArg Sum.inl h.2
/-- Right injection full tuple `right : Trm (substInstance (elementsProj J) (sumInstance I J))`. -/
@[expose] def inrTrm {X : SimplicialSchema.{u}} (I J : RelCat X) :
    Trm (substInstance (elementsProj J) (sumInstance I J)) :=
  Trm.mk (fun e ↦ Sum.inr e.val) fun h ↦ congrArg Sum.inr h.2
/-- Branch-wise helper for the disjoint union eliminator `recSum`. -/
@[expose] def recSumVal {X : SimplicialSchema.{u}} {I J : RelCat X}
    {C : RelCat (elementsSchema (sumInstance I J))}
    (c₀ : Trm (substInstance (sectionHom (inlTrm I J))
      (substInstance (liftHom (elementsProj I) (sumInstance I J)) C)))
    (c₁ : Trm (substInstance (sectionHom (inrTrm I J))
      (substInstance (liftHom (elementsProj J) (sumInstance I J)) C)))
    (e : elementsSchema (sumInstance I J)) :
    ∀ s : I.obj.obj e.obj ⊕ J.obj.obj e.obj, s = e.val → C.obj.obj e
  | Sum.inl a, ha => C.obj.map (eqToHom (schemaElem_ext_of_heq rfl
      (by change HEq (Sum.inl a : I.obj.obj e.obj ⊕ J.obj.obj e.obj) e.val; rw [ha]; rfl) :
      liftHom (elementsProj I) (sumInstance I J)
        (sectionHom (inlTrm I J) (SchemaElem.mk' e.obj a)) = e))
      (c₀.app (SchemaElem.mk' e.obj a))
  | Sum.inr b, hb => C.obj.map (eqToHom (schemaElem_ext_of_heq rfl
      (by change HEq (Sum.inr b : I.obj.obj e.obj ⊕ J.obj.obj e.obj) e.val; rw [hb]; rfl) :
      liftHom (elementsProj J) (sumInstance I J)
        (sectionHom (inrTrm I J) (SchemaElem.mk' e.obj b)) = e))
      (c₁.app (SchemaElem.mk' e.obj b))
/-- Eliminator `rec_+` for `sumInstance`. -/
@[expose] def recSum {X : SimplicialSchema.{u}} {I J : RelCat X}
    {C : RelCat (elementsSchema (sumInstance I J))}
    (c₀ : Trm (substInstance (sectionHom (inlTrm I J))
      (substInstance (liftHom (elementsProj I) (sumInstance I J)) C)))
    (c₁ : Trm (substInstance (sectionHom (inrTrm I J))
      (substInstance (liftHom (elementsProj J) (sumInstance I J)) C))) : Trm C :=
  Trm.mk (fun e ↦ recSumVal c₀ c₁ e e.val rfl) fun {e₁ e₂} h ↦ by
    obtain ⟨hobj, hval⟩ := h
    have aux : ∀ (s₁ : I.obj.obj e₁.obj ⊕ J.obj.obj e₁.obj) (hs₁ : s₁ = e₁.val)
        (s₂ : I.obj.obj e₂.obj ⊕ J.obj.obj e₂.obj) (hs₂ : s₂ = e₂.val),
        Sum.map (I.obj.map (homOfLE hobj)) (J.obj.map (homOfLE hobj)) s₁ = s₂ →
        C.obj.map (homOfLE ⟨hobj, hval⟩) (recSumVal c₀ c₁ e₁ s₁ hs₁) =
          recSumVal c₀ c₁ e₂ s₂ hs₂ := by
      rintro (a₁ | b₁) hs₁ (a₂ | b₂) hs₂ hmap
      · exact rec_naturality_of_eq (sectionHom (inlTrm I J) ≫ liftHom (elementsProj I)
          (sumInstance I J)) C c₀ (⟨hobj, Sum.inl.inj hmap⟩ : SchemaElem.mk' e₁.obj a₁ ≤
          SchemaElem.mk' e₂.obj a₂) ⟨hobj, hval⟩ _ _
      · cases hmap
      · cases hmap
      · exact rec_naturality_of_eq (sectionHom (inrTrm I J) ≫ liftHom (elementsProj J)
          (sumInstance I J)) C c₁ (⟨hobj, Sum.inr.inj hmap⟩ : SchemaElem.mk' e₁.obj b₁ ≤
          SchemaElem.mk' e₂.obj b₂) ⟨hobj, hval⟩ _ _
    exact aux e₁.val rfl e₂.val rfl hval
@[simp] theorem recSum_inl {X : SimplicialSchema.{u}} {I J : RelCat X}
    {C : RelCat (elementsSchema (sumInstance I J))}
    (c₀ : Trm (substInstance (sectionHom (inlTrm I J))
      (substInstance (liftHom (elementsProj I) (sumInstance I J)) C)))
    (c₁ : Trm (substInstance (sectionHom (inrTrm I J))
      (substInstance (liftHom (elementsProj J) (sumInstance I J)) C))) :
    substTrm (sectionHom (inlTrm I J)) (substTrm (liftHom (elementsProj I)
      (sumInstance I J)) (recSum c₀ c₁)) = c₀ := Trm.ext fun _ ↦ rel_map_eqToHom_self C.obj _ _
@[simp] theorem recSum_inr {X : SimplicialSchema.{u}} {I J : RelCat X}
    {C : RelCat (elementsSchema (sumInstance I J))}
    (c₀ : Trm (substInstance (sectionHom (inlTrm I J))
      (substInstance (liftHom (elementsProj I) (sumInstance I J)) C)))
    (c₁ : Trm (substInstance (sectionHom (inrTrm I J))
      (substInstance (liftHom (elementsProj J) (sumInstance I J)) C))) :
    substTrm (sectionHom (inrTrm I J)) (substTrm (liftHom (elementsProj J)
      (sumInstance I J)) (recSum c₀ c₁)) = c₁ := Trm.ext fun _ ↦ rel_map_eqToHom_self C.obj _ _
/-- Congruence isomorphism `sumInstance I₁ J₁ ≅ sumInstance I₂ J₂`. -/
@[expose] noncomputable def sumInstanceCong {X : SimplicialSchema.{u}} {I₁ I₂ J₁ J₂ : RelCat X}
    (eI : I₁ ≅ I₂) (eJ : J₁ ≅ J₂) : sumInstance I₁ J₁ ≅ sumInstance I₂ J₂ :=
  RelCat.isoMk <| NatIso.ofComponents
    (fun x ↦ FintypeCat.equivEquivIso <| Equiv.sumCongr
      (FintypeCat.equivEquivIso.symm (relIsoApp eI x))
      (FintypeCat.equivEquivIso.symm (relIsoApp eJ x)))
    fun {_ _} f ↦ FintypeCat.hom_ext _ _ fun s ↦ by
      cases s with
      | inl a => exact congrArg Sum.inl (FunctorToFintypeCat.naturality _ _ eI.hom.hom f a)
      | inr b => exact congrArg Sum.inr (FunctorToFintypeCat.naturality _ _ eJ.hom.hom f b)


/-! ### 2. Non-vacuity witness -/

/-- Non-vacuity sanity check on `Δ_2` exercising `piProd`, `sigmaProd`, `idInstance`, and
`sumInstance`. -/
theorem nonempty_piProd_sigmaProd_id_sum_witness :
    ∃ (J : RelCat (simplexSchema 2)) (G : RelCat (elementsSchema J)) (s₁ s₂ : Trm (piProd J G))
      (p₁ p₂ : (sigmaProd J G).obj.obj ⟨Finset.univ, Finset.univ_nonempty⟩), s₁ ≠ s₂ ∧ p₁ ≠ p₂ ∧
      (∃ a b : J.obj.obj ⟨Finset.univ, Finset.univ_nonempty⟩, a ≠ b ∧
        Nonempty ((idInstance J).obj.obj (SchemaElem.mk' (SchemaElem.mk'
          ⟨Finset.univ, Finset.univ_nonempty⟩ a) a)) ∧
        IsEmpty ((idInstance J).obj.obj (SchemaElem.mk' (SchemaElem.mk'
          ⟨Finset.univ, Finset.univ_nonempty⟩ a) b))) ∧
      (∃ tL tR : Trm (substInstance (elementsProj J) (sumInstance J J)), tL ≠ tR) := by
  let FJ : simplexSchema 2 ⥤ FintypeCat.{0} :=
    { obj := fun s ↦ FintypeCat.of (s.1 → Bool)
      map := fun {_ _} f ↦ FintypeCat.homMk fun k i ↦ k ⟨i.1, f.le i.2⟩ }
  have hFJ : IsRelationalInstance FJ := by
    intro s a b hab; funext i; let A : simplexSchema 2 := ⟨{i.1}, Finset.singleton_nonempty i.1⟩
    exact congrFun (hab A (isAttr_simplexSchema_iff.mpr ⟨i.1, rfl⟩)
      ((simplexSchema_le_iff s A).mpr (Finset.singleton_subset_iff.mpr i.2)))
      ⟨i.1, Finset.mem_singleton_self i.1⟩
  let J : RelCat (simplexSchema 2) := RelCat.mk FJ hFJ
  let G : RelCat (elementsSchema J) :=
    RelCat.mk { obj := fun _ ↦ FintypeCat.of Bool, map := fun _ ↦ 𝟙 _ } (fun e _ _ hab ↦ by
      obtain ⟨A, hA, heA⟩ := nonempty_attrs (elementsSchema J) e; exact hab A hA heA)
  let t₁ : Trm G := Trm.mk (fun _ ↦ true) fun _ ↦ rfl
  let t₂ : Trm G := Trm.mk (fun _ ↦ false) fun _ ↦ rfl
  let u₀ : simplexSchema 2 := ⟨Finset.univ, Finset.univ_nonempty⟩
  let aT : J.obj.obj u₀ := fun _ ↦ true; let aF : J.obj.obj u₀ := fun _ ↦ false
  refine ⟨J, G, lambdaPi t₁, lambdaPi t₂, sigmaProdMk aT true, sigmaProdMk aF false, ?_, ?_, ?_, ?_⟩
  · exact fun hne ↦ Bool.noConfusion (congrArg (fun u : Trm G ↦ u.app (SchemaElem.mk' u₀ aT))
      (by simpa [appPi_lambdaPi] using congrArg appPi hne))
  · intro hp
    have hfst := congrFun (congrArg (fun p : (sigmaProd J G).obj.obj u₀ ↦ sigmaProdFst p) hp)
      ⟨0, Finset.mem_univ 0⟩
    dsimp only [sigmaProdFst, sigmaProdMk] at hfst; exact Bool.noConfusion hfst
  · exact ⟨aT, aF, fun h ↦ Bool.noConfusion (congrFun h ⟨0, Finset.mem_univ 0⟩),
      ⟨ULift.up (PLift.up rfl)⟩,
      ⟨fun h ↦ Bool.noConfusion (congrFun h.down.down ⟨0, Finset.mem_univ 0⟩)⟩⟩
  · refine ⟨inlTrm J J, inrTrm J J, fun h ↦ ?_⟩
    cases congrArg (fun u : Trm (substInstance (elementsProj J) (sumInstance J J)) ↦
      u.app (SchemaElem.mk' u₀ aT)) h


end Papers.arxiv_1406_6268
