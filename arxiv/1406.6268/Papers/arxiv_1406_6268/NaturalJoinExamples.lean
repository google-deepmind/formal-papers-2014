module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v3 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1406_6268.Examples
public import Papers.arxiv_1406_6268.PiOperations

/-!
# Worked Example: Natural Join as Dependent Product

Formalization of Section 2.3 (Example 1, lines 538–638) of
Forssell, Gylterud, and Spivak, *Type theoretical databases* (`arXiv:1406.6268v3`,
`database-model.tex`): presenting the 2-horn schema `S` as an
instance `hornAsDelta2Instance : RelCat (simplexSchema 2)` over `Δ_2`, transporting `hornInstance`
onto its category of elements `∫_{Δ_2} S`, and computing all seven tables of the dependent product
`Π_S I : RelCat (simplexSchema 2)` realizing the natural join `R ⋈ Q`.

## Main declarations

* `hornAsDelta2Instance`, `hornOrderIsoElements`, `hornSchemaIsoElements`,
  `hornSchemaIsoElements_comp_proj`, `hornFibredInstance`, `substHornFibredIso`.
* `naturalJoinInstance` (`Π_S I : RelCat (simplexSchema 2)`), `naturalJoinXiEquiv`.
* All seven fiber equivalences and table cardinalities: `naturalJoinTopEquiv`,
  `naturalJoin01Equiv`, `naturalJoin02Equiv`, `naturalJoin12Equiv`, `naturalJoin0Equiv`,
  `naturalJoin1Equiv`, `naturalJoin2Equiv`, `ncard_naturalJoin_012`, `ncard_naturalJoin_01`,
  `ncard_naturalJoin_02`, `ncard_naturalJoin_12`, `ncard_naturalJoin_0`,
  `ncard_naturalJoin_1`, `ncard_naturalJoin_2`.

## Source correspondence

* Example 1 (Section 2.3, lines 538–638): `hornAsDelta2Instance`,
  `hornSchemaIsoElements`, `hornFibredInstance`, `naturalJoinInstance`, `naturalJoinTopEquiv`,
  `ncard_naturalJoin_*`.
-/

public section

namespace Papers.arxiv_1406_6268.Examples

open Papers.arxiv_1406_6268 CategoryTheory

private theorem nat_card_bool_eq : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-! ### 4. Natural join as dependent product (Section 2.3, Example 1) -/

/-- Carrier family for `S : RelCat (simplexSchema 2)`: singleton on `{0}, {1}, {2}, {0, 1}, {1, 2}`
and empty on `{0, 2}` and `{0, 1, 2}`. -/
@[expose] def HornDelta2Carrier : Delta2Face → Type
  | .f0 | .f1 | .f2 | .f01 | .f12 => PUnit | .f02 | .f012 => PEmpty

instance (x : Delta2Face) : Fintype (HornDelta2Carrier x) := by
  cases x <;> dsimp [HornDelta2Carrier] <;> infer_instance

instance (x : Delta2Face) : DecidableEq (HornDelta2Carrier x) := by
  cases x <;> dsimp [HornDelta2Carrier] <;> infer_instance

instance (x : Delta2Face) : Subsingleton (HornDelta2Carrier x) := by
  cases x <;> dsimp [HornDelta2Carrier] <;> infer_instance

/-- Underlying projection map for `hornAsDelta2Instance` over `Delta2Face`. -/
@[expose] def hornDelta2MapOpt :
    (x y : Delta2Face) → HornDelta2Carrier x → Option (HornDelta2Carrier y)
  | .f02, _, v => PEmpty.elim v
  | .f012, _, v => PEmpty.elim v
  | _, .f0, _ | _, .f1, _ | _, .f2, _ | _, .f01, _ | _, .f12, _ => some PUnit.unit
  | _, _, _ => none

/-- Every comparability `x ≤ y` in `Delta2Face` yields `some` from `hornDelta2MapOpt` when `x`
belongs to the 2-horn. -/
theorem hornDelta2MapOpt_isSome {x y : Delta2Face} (h : x ≤ y)
    (v : HornDelta2Carrier x) : (hornDelta2MapOpt x y v).isSome = true := by
  cases x with
  | f02 => exact PEmpty.elim v
  | f012 => exact PEmpty.elim v
  | f0 | f1 | f2 | f01 | f12 =>
    cases y with
    | f0 | f1 | f2 | f01 | f12 => rfl
    | f02 | f012 => exact absurd h (by decide)

/-- Projection map of `hornAsDelta2Instance` indexed by `Delta2Face`. -/
@[expose] def hornDelta2Map {x y : Delta2Face} (h : x ≤ y)
    (v : HornDelta2Carrier x) : HornDelta2Carrier y :=
  (hornDelta2MapOpt x y v).get (hornDelta2MapOpt_isSome h v)

/-- The 2-horn schema `S` presented as a relational instance over `simplexSchema 2`
(Section 2.3, Example 1). -/
@[expose] def hornAsDelta2Instance : RelCat (simplexSchema 2) :=
  RelCat.mk
    { obj := fun s ↦ FintypeCat.of (HornDelta2Carrier (delta2OrderIso s))
      map := fun {s t} f ↦ FintypeCat.homMk (hornDelta2Map (delta2OrderIso.monotone f.le))
      map_id := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _ }
    (IsRelationalInstance.of_subsingleton_obj _ fun s ↦ by
      change Subsingleton (HornDelta2Carrier (delta2OrderIso s)); infer_instance)

@[simp, grind =] theorem hornAsDelta2Instance_obj_obj (s : simplexSchema 2) :
    hornAsDelta2Instance.obj.obj s = FintypeCat.of (HornDelta2Carrier (delta2OrderIso s)) := rfl

/-- Carrier of `hornAsDelta2Instance` at `s0`. -/
theorem hornDelta2Carrier_s0 : HornDelta2Carrier (delta2OrderIso s0) = PUnit := by
  rw [delta2OrderIso_s0]; rfl
/-- Carrier of `hornAsDelta2Instance` at `s1`. -/
theorem hornDelta2Carrier_s1 : HornDelta2Carrier (delta2OrderIso s1) = PUnit := by
  rw [delta2OrderIso_s1]; rfl
/-- Carrier of `hornAsDelta2Instance` at `s2`. -/
theorem hornDelta2Carrier_s2 : HornDelta2Carrier (delta2OrderIso s2) = PUnit := by
  rw [delta2OrderIso_s2]; rfl
/-- Carrier of `hornAsDelta2Instance` at `s01`. -/
theorem hornDelta2Carrier_s01 : HornDelta2Carrier (delta2OrderIso s01) = PUnit := by
  rw [delta2OrderIso_s01]; rfl
/-- Carrier of `hornAsDelta2Instance` at `s12`. -/
theorem hornDelta2Carrier_s12 : HornDelta2Carrier (delta2OrderIso s12) = PUnit := by
  rw [delta2OrderIso_s12]; rfl

/-- Every fiber of `hornAsDelta2Instance` is a subsingleton. -/
theorem hornAsDelta2_subsingleton (s : simplexSchema 2) :
    Subsingleton (hornAsDelta2Instance.obj.obj s) := by
  rw [hornAsDelta2Instance_obj_obj]; infer_instance

/-- Build a schema isomorphism from any order isomorphism of simplicial schemas. -/
@[expose] def schemaIsoOfOrderIso {X Y : SimplicialSchema.{0}} (e : X ≃o Y) : X ≅ Y :=
  let toHom {A B : SimplicialSchema.{0}} (f : A ≃o B) : A ⟶ B :=
    { toFun := f, monotone' := f.monotone
      map_attrs' := fun x ↦ by
        ext b; rw [Set.mem_image, mem_attrs, isAttr_iff_isMax]; constructor
        · rintro ⟨a, ha, rfl⟩
          rw [mem_attrs, isAttr_iff_isMax] at ha
          refine ⟨fun z hz ↦ ?_, f.monotone ha.2⟩
          obtain ⟨w, rfl⟩ := f.surjective z
          exact f.monotone (ha.1 (f.map_rel_iff.mp hz))
        · rintro ⟨hb, hxb⟩
          obtain ⟨a, rfl⟩ := f.surjective b
          refine ⟨a, mem_attrs.mpr ⟨(isAttr_iff_isMax).mpr fun w hw ↦ ?_,
            f.map_rel_iff.mp hxb⟩, rfl⟩
          exact f.map_rel_iff.mp (hb (f.monotone hw)) }
  { hom := toHom e, inv := toHom e.symm
    hom_inv_id := by ext x; exact e.symm_apply_apply x
    inv_hom_id := by ext y; exact e.apply_symm_apply y }

/-- Forward map of `hornOrderIsoElements`. -/
@[expose] def hornToElemFun (x : hornSchema) : elementsSchema hornAsDelta2Instance :=
  match hornOrderIsoHornObj x with
  | .attrA => SchemaElem.mk' (F := hornAsDelta2Instance.obj) s0 PUnit.unit
  | .attrB => SchemaElem.mk' (F := hornAsDelta2Instance.obj) s1 PUnit.unit
  | .attrC => SchemaElem.mk' (F := hornAsDelta2Instance.obj) s2 PUnit.unit
  | .relR => SchemaElem.mk' (F := hornAsDelta2Instance.obj) s01 PUnit.unit
  | .relQ => SchemaElem.mk' (F := hornAsDelta2Instance.obj) s12 PUnit.unit

/-- Inverse map of `hornOrderIsoElements`. -/
@[expose] def elemToHornFun (e : elementsSchema hornAsDelta2Instance) : hornSchema :=
  match delta2OrderIso e.obj with
  | .f0 => attrA | .f1 => attrB | .f2 => attrC | .f01 => relR | .f12 => relQ
  | .f02 | .f012 => attrA

/-- No element of `elementsSchema hornAsDelta2Instance` lies over `{0, 2}`. -/
theorem hornAsDelta2_not_f02 (e : elementsSchema hornAsDelta2Instance)
    (hx : delta2OrderIso e.obj = .f02) : False := by
  have h : HornDelta2Carrier (delta2OrderIso e.obj) = PEmpty := by rw [hx]; rfl
  exact PEmpty.elim (cast h e.val)

/-- No element of `elementsSchema hornAsDelta2Instance` lies over `{0, 1, 2}`. -/
theorem hornAsDelta2_not_f012 (e : elementsSchema hornAsDelta2Instance)
    (hx : delta2OrderIso e.obj = .f012) : False := by
  have h : HornDelta2Carrier (delta2OrderIso e.obj) = PEmpty := by rw [hx]; rfl
  exact PEmpty.elim (cast h e.val)

/-- Order isomorphism `hornSchema ≃o elementsSchema hornAsDelta2Instance`. -/
@[expose] def hornOrderIsoElements : hornSchema ≃o elementsSchema hornAsDelta2Instance where
  toFun := hornToElemFun
  invFun := elemToHornFun
  left_inv x := by
    rcases horn_cases x with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv e := by
    refine SchemaElem.ext' ?_ (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
    apply delta2OrderIso.injective
    cases hx : delta2OrderIso e.obj with
    | f0 => dsimp [elemToHornFun]; rw [hx]; rfl
    | f1 => dsimp [elemToHornFun]; rw [hx]; rfl
    | f2 => dsimp [elemToHornFun]; rw [hx]; rfl
    | f01 => dsimp [elemToHornFun]; rw [hx]; rfl
    | f12 => dsimp [elemToHornFun]; rw [hx]; rfl
    | f02 => exact False.elim (hornAsDelta2_not_f02 e hx)
    | f012 => exact False.elim (hornAsDelta2_not_f012 e hx)
  map_rel_iff' {x y} := by
    rw [SchemaElem.le_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _⟩⟩
    · have h' : (hornOrderIsoHornObj y).toFinset ⊆ (hornOrderIsoHornObj x).toFinset := by
        rcases horn_cases x with rfl | rfl | rfl | rfl | rfl <;>
          rcases horn_cases y with rfl | rfl | rfl | rfl | rfl <;>
          exact (simplexSchema_le_iff _ _).mp h.1
      exact (hornSchema_le_iff _ _).mpr h'
    · rcases horn_cases x with rfl | rfl | rfl | rfl | rfl <;>
        rcases horn_cases y with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd (hornOrderIsoHornObj.monotone h) (by
            simp only [hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_attrB,
              hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ]
            decide)
        | exact (simplexSchema_le_iff _ _).mpr (by decide)

/-- Canonical schema isomorphism `hornSchema ≅ elementsSchema hornAsDelta2Instance`
(`S ≅ ∫_{Δ_2} S`, Section 2.3 Example 1). -/
@[expose] def hornSchemaIsoElements : hornSchema ≅ elementsSchema hornAsDelta2Instance :=
  schemaIsoOfOrderIso hornOrderIsoElements

@[simp] theorem hornSchemaIsoElements_hom_attrA :
    hornSchemaIsoElements.hom attrA =
      SchemaElem.mk' (F := hornAsDelta2Instance.obj) s0 PUnit.unit := rfl
@[simp] theorem hornSchemaIsoElements_hom_attrB :
    hornSchemaIsoElements.hom attrB =
      SchemaElem.mk' (F := hornAsDelta2Instance.obj) s1 PUnit.unit := rfl
@[simp] theorem hornSchemaIsoElements_hom_attrC :
    hornSchemaIsoElements.hom attrC =
      SchemaElem.mk' (F := hornAsDelta2Instance.obj) s2 PUnit.unit := rfl
@[simp] theorem hornSchemaIsoElements_hom_relR :
    hornSchemaIsoElements.hom relR =
      SchemaElem.mk' (F := hornAsDelta2Instance.obj) s01 PUnit.unit := rfl
@[simp] theorem hornSchemaIsoElements_hom_relQ :
    hornSchemaIsoElements.hom relQ =
      SchemaElem.mk' (F := hornAsDelta2Instance.obj) s12 PUnit.unit := rfl

/-- Base object of `hornSchemaIsoElements.hom attrA`. -/
theorem hornSchemaIsoElements_hom_attrA_obj :
    (hornSchemaIsoElements.hom attrA).obj = s0 := rfl
/-- Base object of `hornSchemaIsoElements.hom attrB`. -/
theorem hornSchemaIsoElements_hom_attrB_obj :
    (hornSchemaIsoElements.hom attrB).obj = s1 := rfl
/-- Base object of `hornSchemaIsoElements.hom attrC`. -/
theorem hornSchemaIsoElements_hom_attrC_obj :
    (hornSchemaIsoElements.hom attrC).obj = s2 := rfl
/-- Base object of `hornSchemaIsoElements.hom relR`. -/
theorem hornSchemaIsoElements_hom_relR_obj :
    (hornSchemaIsoElements.hom relR).obj = s01 := rfl
/-- Base object of `hornSchemaIsoElements.hom relQ`. -/
theorem hornSchemaIsoElements_hom_relQ_obj :
    (hornSchemaIsoElements.hom relQ).obj = s12 := rfl

/-- Inverse evaluation of `hornSchemaIsoElements` on `SchemaElem.mk' s a`. -/
theorem hornSchemaIsoElements_inv_mk {x : hornSchema} {s : simplexSchema 2}
    (hs : s = hornToDelta2 x) (a : hornAsDelta2Instance.obj.obj s) :
    hornSchemaIsoElements.inv (SchemaElem.mk' s a) = x := by
  have he : SchemaElem.mk' (F := hornAsDelta2Instance.obj) s a = hornSchemaIsoElements.hom x := by
    refine SchemaElem.ext' ?_ (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
    subst hs
    rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
    · exact hornToDelta2_attrA
    · exact hornToDelta2_attrB
    · exact hornToDelta2_attrC
    · exact hornToDelta2_relR
    · exact hornToDelta2_relQ
  rw [he]; exact DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x

/-- Modulo `hornSchemaIsoElements`, `hornToDelta2` is `elementsProj hornAsDelta2Instance`. -/
theorem hornSchemaIsoElements_comp_proj :
    hornSchemaIsoElements.hom ≫ elementsProj hornAsDelta2Instance = hornToDelta2 := by
  ext x
  rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
  · exact hornToDelta2_attrA.symm
  · exact hornToDelta2_attrB.symm
  · exact hornToDelta2_attrC.symm
  · exact hornToDelta2_relR.symm
  · exact hornToDelta2_relQ.symm

/-- The instance `I` transported onto `elementsSchema hornAsDelta2Instance`. -/
@[expose] def hornFibredInstance : RelCat (elementsSchema hornAsDelta2Instance) :=
  substInstance hornSchemaIsoElements.inv hornInstance

@[simp] theorem hornFibredInstance_obj_obj (e : elementsSchema hornAsDelta2Instance) :
    hornFibredInstance.obj.obj e =
      FintypeCat.of (HornCarrier (hornOrderIsoHornObj (hornSchemaIsoElements.inv e))) := rfl

/-- Pulling back `hornFibredInstance` along `hornSchemaIsoElements.hom` recovers `hornInstance`. -/
@[expose] def substHornFibredIso :
    substInstance hornSchemaIsoElements.hom hornFibredInstance ≅ hornInstance :=
  eqToIso (by rw [hornFibredInstance, ← substInstance_comp, hornSchemaIsoElements.hom_inv_id,
    substInstance_id])

/-- Evaluation of `substHornFibredIso.hom` at `x : hornSchema`. -/
theorem substHornFibredIso_app_val {x : hornSchema}
    (v : hornFibredInstance.obj.obj (hornSchemaIsoElements.hom x)) :
    substHornFibredIso.hom.hom.app x v =
      cast (congrArg (fun u ↦ HornCarrier (hornOrderIsoHornObj u))
        (DFunLike.congr_fun hornSchemaIsoElements.hom_inv_id x)) v := by
  have aux : ∀ {J₁ J₂ : RelCat hornSchema} (h : J₁ = J₂) (u : J₁.obj.obj x),
      (eqToIso h).hom.hom.app x u =
        cast (congrArg (fun K : RelCat hornSchema ↦ (K.obj.obj x : Type)) h) u := by
    rintro _ _ rfl u; rfl
  have h : substInstance hornSchemaIsoElements.hom hornFibredInstance = hornInstance := by
    rw [hornFibredInstance, ← substInstance_comp, hornSchemaIsoElements.hom_inv_id,
      substInstance_id]
  change (eqToIso h).hom.hom.app x v = _
  rw [aux h v]
  rfl

/-- **Example 1** (`database-model.tex`, Section 2.3,
lines 538–638): the dependent product `Π_S I : RelCat (simplexSchema 2)` computing the natural join
`R ⋈ Q`. -/
@[expose] def naturalJoinInstance : RelCat (simplexSchema 2) :=
  piProd hornAsDelta2Instance hornFibredInstance

/-- Equivalence between `(naturalJoinInstance).obj.obj s` and `XiElem` at `s`. -/
@[expose] noncomputable def naturalJoinXiEquiv (s : simplexSchema 2) :
    (naturalJoinInstance).obj.obj s ≃
      XiElem hornAsDelta2Instance hornFibredInstance s :=
  FintypeCat.equivEquivIso.symm
    (relIsoApp (piProdIsoXiProd hornAsDelta2Instance hornFibredInstance) s)

/-- Transport `v : HornCarrier (hornOrderIsoHornObj x)` into `hornFibredInstance.obj.obj e`. -/
@[expose] def toFibred {e : elementsSchema hornAsDelta2Instance} {x : hornSchema}
    (h : hornSchemaIsoElements.inv e = x) (v : HornCarrier (hornOrderIsoHornObj x)) :
    hornFibredInstance.obj.obj e :=
  cast (congrArg (fun u ↦ HornCarrier (hornOrderIsoHornObj u)) h.symm) v

/-- Extract `HornCarrier (hornOrderIsoHornObj x)` from `v : hornFibredInstance.obj.obj e`. -/
@[expose] def fromFibred {e : elementsSchema hornAsDelta2Instance} {x : hornSchema}
    (h : hornSchemaIsoElements.inv e = x) (v : hornFibredInstance.obj.obj e) :
    HornCarrier (hornOrderIsoHornObj x) :=
  cast (congrArg (fun u ↦ HornCarrier (hornOrderIsoHornObj u)) h) v

/-- `fromFibred h` is injective. -/
theorem fromFibred_inj {e : elementsSchema hornAsDelta2Instance} {x : hornSchema}
    (h : hornSchemaIsoElements.inv e = x) : Function.Injective (fromFibred h) := by
  intro a b hab; subst h; exact hab

/-- Cancellation of `fromFibred` and `toFibred`. -/
theorem fromFibred_toFibred {e : elementsSchema hornAsDelta2Instance} {x y : hornSchema}
    (hx : hornSchemaIsoElements.inv e = x) (hy : hornSchemaIsoElements.inv e = y)
    (v : HornCarrier (hornOrderIsoHornObj x)) :
    fromFibred hy (toFibred hx v) =
      cast (congrArg (fun u ↦ HornCarrier (hornOrderIsoHornObj u)) (hx.symm.trans hy)) v := by
  subst hx; rfl

/-- Naturality of `fromFibred` along `e₁ ≤ e₂`. -/
theorem fromFibred_map {e₁ e₂ : elementsSchema hornAsDelta2Instance} (hle : e₁ ≤ e₂)
    {x₁ x₂ : hornSchema} (h₁ : hornSchemaIsoElements.inv e₁ = x₁)
    (h₂ : hornSchemaIsoElements.inv e₂ = x₂) (v : hornFibredInstance.obj.obj e₁) :
    fromFibred h₂ (hornFibredInstance.obj.map (homOfLE hle) v) =
      hornMap (hornOrderIsoHornObj.monotone
        (h₁ ▸ h₂ ▸ hornSchemaIsoElements.inv.monotone hle)) (fromFibred h₁ v) := by
  subst h₁ h₂; rfl

/-- Carrier of `hornAsDelta2Instance` at `hornToDelta2 x` equals `PUnit`. -/
theorem hornAsDelta2_unit_eq (x : hornSchema) :
    PUnit = (hornAsDelta2Instance.obj.obj (hornToDelta2 x) : Type) := by
  rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
  · change PUnit = HornDelta2Carrier (delta2OrderIso (hornToDelta2 attrA))
    rw [hornToDelta2_attrA, delta2OrderIso_s0]; rfl
  · change PUnit = HornDelta2Carrier (delta2OrderIso (hornToDelta2 attrB))
    rw [hornToDelta2_attrB, delta2OrderIso_s1]; rfl
  · change PUnit = HornDelta2Carrier (delta2OrderIso (hornToDelta2 attrC))
    rw [hornToDelta2_attrC, delta2OrderIso_s2]; rfl
  · change PUnit = HornDelta2Carrier (delta2OrderIso (hornToDelta2 relR))
    rw [hornToDelta2_relR, delta2OrderIso_s01]; rfl
  · change PUnit = HornDelta2Carrier (delta2OrderIso (hornToDelta2 relQ))
    rw [hornToDelta2_relQ, delta2OrderIso_s12]; rfl

/-- Extract the component at `x : hornSchema` from a `XiElem`. -/
@[expose] noncomputable def xiGet {s : simplexSchema 2}
    (c : XiElem hornAsDelta2Instance hornFibredInstance s)
    (x : hornSchema) (h : s ≤ hornToDelta2 x) : HornCarrier (hornOrderIsoHornObj x) :=
  let a : hornAsDelta2Instance.obj.obj (hornToDelta2 x) :=
    cast (hornAsDelta2_unit_eq x) PUnit.unit
  fromFibred (hornSchemaIsoElements_inv_mk rfl a) (c.1 ⟨hornToDelta2 x, h⟩ a)

/-- Naturality of `xiGet` along `x₁ ≤ x₂`. -/
theorem xiGet_nat {s : simplexSchema 2}
    (c : XiElem hornAsDelta2Instance hornFibredInstance s)
    {x₁ x₂ : hornSchema} (h₁₂ : x₁ ≤ x₂) (h₁ : s ≤ hornToDelta2 x₁) :
    hornMap (hornOrderIsoHornObj.monotone h₁₂) (xiGet c x₁ h₁) =
      xiGet c x₂ (h₁.trans (hornToDelta2.monotone h₁₂)) := by
  let a₁ : hornAsDelta2Instance.obj.obj (hornToDelta2 x₁) :=
    cast (hornAsDelta2_unit_eq x₁) PUnit.unit
  let a₂ : hornAsDelta2Instance.obj.obj (hornToDelta2 x₂) :=
    cast (hornAsDelta2_unit_eq x₂) PUnit.unit
  have ha : hornAsDelta2Instance.obj.map (homOfLE (hornToDelta2.monotone h₁₂)) a₁ = a₂ :=
    @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _
  have hnat := c.2 h₁ (hornToDelta2.monotone h₁₂) a₁
  have hle : SchemaElem.mk' (F := hornAsDelta2Instance.obj) (hornToDelta2 x₁) a₁ ≤
      SchemaElem.mk' (F := hornAsDelta2Instance.obj) (hornToDelta2 x₂) a₂ :=
    ⟨hornToDelta2.monotone h₁₂, ha⟩
  have hm := fromFibred_map hle (hornSchemaIsoElements_inv_mk rfl a₁)
    (hornSchemaIsoElements_inv_mk rfl a₂) (c.1 ⟨hornToDelta2 x₁, h₁⟩ a₁)
  have hc2 : hornFibredInstance.obj.map (homOfLE hle) (c.1 ⟨hornToDelta2 x₁, h₁⟩ a₁) =
      c.1 ⟨hornToDelta2 x₂, h₁.trans (hornToDelta2.monotone h₁₂)⟩ a₂ := by
    have aux : ∀ {b : hornAsDelta2Instance.obj.obj (hornToDelta2 x₂)} (hb : b = a₂)
        (k : (SchemaElem.mk' (F := hornAsDelta2Instance.obj) (hornToDelta2 x₁) a₁ :
          elementsSchema hornAsDelta2Instance) ⟶ SchemaElem.mk' (hornToDelta2 x₂) b),
        hornFibredInstance.obj.map k (c.1 ⟨hornToDelta2 x₁, h₁⟩ a₁) =
          c.1 ⟨hornToDelta2 x₂, h₁.trans (hornToDelta2.monotone h₁₂)⟩ b →
        hornFibredInstance.obj.map (homOfLE hle) (c.1 ⟨hornToDelta2 x₁, h₁⟩ a₁) =
          c.1 ⟨hornToDelta2 x₂, h₁.trans (hornToDelta2.monotone h₁₂)⟩ a₂ := by
      rintro b rfl k hk; rw [Subsingleton.elim (homOfLE hle) k]; exact hk
    exact aux ha (schemaElemHom hornAsDelta2Instance (hornToDelta2.monotone h₁₂) a₁) hnat
  exact hm.symm.trans (congrArg (fromFibred (hornSchemaIsoElements_inv_mk rfl a₂)) hc2)

/-- Helper building `hornElemVal` by matching on `HornObj`. -/
@[expose] def hornElemValOpt {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ)
    (x : hornSchema) (hx : s ≤ hornToDelta2 x) :
    (u : HornObj) → hornOrderIsoHornObj x = u → HornCarrier u
  | .attrA, hu => vA (by
      have h : x = attrA := hornOrderIsoHornObj.injective hu
      subst h; rw [← hornToDelta2_attrA]; exact hx)
  | .attrB, hu => vB (by
      have h : x = attrB := hornOrderIsoHornObj.injective hu
      subst h; rw [← hornToDelta2_attrB]; exact hx)
  | .attrC, hu => vC (by
      have h : x = attrC := hornOrderIsoHornObj.injective hu
      subst h; rw [← hornToDelta2_attrC]; exact hx)
  | .relR, hu => vR (by
      have h : x = relR := hornOrderIsoHornObj.injective hu
      subst h; rw [← hornToDelta2_relR]; exact hx)
  | .relQ, hu => vQ (by
      have h : x = relQ := hornOrderIsoHornObj.injective hu
      subst h; rw [← hornToDelta2_relQ]; exact hx)

/-- Casewise fiber value over `HornObj`. -/
@[expose] def hornElemVal {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ)
    (x : hornSchema) (hx : s ≤ hornToDelta2 x) : HornCarrier (hornOrderIsoHornObj x) :=
  hornElemValOpt vA vB vC vR vQ x hx (hornOrderIsoHornObj x) rfl

@[simp] theorem hornElemVal_attrA {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ) (hx : s ≤ hornToDelta2 attrA) :
    hornElemVal vA vB vC vR vQ attrA hx = vA (hornToDelta2_attrA ▸ hx) := rfl
@[simp] theorem hornElemVal_attrB {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ) (hx : s ≤ hornToDelta2 attrB) :
    hornElemVal vA vB vC vR vQ attrB hx = vB (hornToDelta2_attrB ▸ hx) := rfl
@[simp] theorem hornElemVal_attrC {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ) (hx : s ≤ hornToDelta2 attrC) :
    hornElemVal vA vB vC vR vQ attrC hx = vC (hornToDelta2_attrC ▸ hx) := rfl
@[simp] theorem hornElemVal_relR {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ) (hx : s ≤ hornToDelta2 relR) :
    hornElemVal vA vB vC vR vQ relR hx = vR (hornToDelta2_relR ▸ hx) := rfl
@[simp] theorem hornElemVal_relQ {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ) (hx : s ≤ hornToDelta2 relQ) :
    hornElemVal vA vB vC vR vQ relQ hx = vQ (hornToDelta2_relQ ▸ hx) := rfl

/-- `{0, 1} ≤ {0}` in `simplexSchema 2`. -/
theorem s01_le_s0 : s01 ≤ s0 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{0, 1} ≤ {1}` in `simplexSchema 2`. -/
theorem s01_le_s1 : s01 ≤ s1 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{1, 2} ≤ {1}` in `simplexSchema 2`. -/
theorem s12_le_s1 : s12 ≤ s1 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{1, 2} ≤ {2}` in `simplexSchema 2`. -/
theorem s12_le_s2 : s12 ≤ s2 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{0, 1, 2} ≤ {0}` in `simplexSchema 2`. -/
theorem s012_le_s0 : s012 ≤ s0 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{0, 1, 2} ≤ {1}` in `simplexSchema 2`. -/
theorem s012_le_s1 : s012 ≤ s1 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{0, 1, 2} ≤ {2}` in `simplexSchema 2`. -/
theorem s012_le_s2 : s012 ≤ s2 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{0, 1, 2} ≤ {0, 1}` in `simplexSchema 2`. -/
theorem s012_le_s01 : s012 ≤ s01 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{0, 1, 2} ≤ {1, 2}` in `simplexSchema 2`. -/
theorem s012_le_s12 : s012 ≤ s12 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{0, 2} ≤ {0}` in `simplexSchema 2`. -/
theorem s02_le_s0 : s02 ≤ s0 := (simplexSchema_le_iff _ _).mpr (by decide)
/-- `{0, 2} ≤ {2}` in `simplexSchema 2`. -/
theorem s02_le_s2 : s02 ≤ s2 := (simplexSchema_le_iff _ _).mpr (by decide)

/-- Naturality of `hornElemVal` under compatible component assignments. -/
theorem hornElemVal_nat {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ)
    (hRA : ∀ h : s ≤ s01, rowRToA (vR h) = vA (h.trans s01_le_s0))
    (hRB : ∀ h : s ≤ s01, rowRToB (vR h) = vB (h.trans s01_le_s1))
    (hQB : ∀ h : s ≤ s12, rowQToB (vQ h) = vB (h.trans s12_le_s1))
    (hQC : ∀ h : s ≤ s12, rowQToC (vQ h) = vC (h.trans s12_le_s2))
    {x₁ x₂ : hornSchema} (h₁₂ : x₁ ≤ x₂) (h₁ : s ≤ hornToDelta2 x₁) :
    hornMap (hornOrderIsoHornObj.monotone h₁₂) (hornElemVal vA vB vC vR vQ x₁ h₁) =
      hornElemVal vA vB vC vR vQ x₂ (h₁.trans (hornToDelta2.monotone h₁₂)) := by
  rcases horn_cases x₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases horn_cases x₂ with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd (hornOrderIsoHornObj.monotone h₁₂) (by
        simp only [hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_attrB,
          hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ]
        decide)
    | rfl
    | exact hRA (hornToDelta2_relR ▸ h₁)
    | exact hRB (hornToDelta2_relR ▸ h₁)
    | exact hQB (hornToDelta2_relQ ▸ h₁)
    | exact hQC (hornToDelta2_relQ ▸ h₁)

/-- `hornToDelta2 (hornSchemaIsoElements.inv e) = e.obj` for every `e`. -/
theorem proj_inv_eq (e : elementsSchema hornAsDelta2Instance) :
    hornToDelta2 (hornSchemaIsoElements.inv e) = e.obj := by
  rw [← hornSchemaIsoElements_comp_proj]
  change (hornSchemaIsoElements.hom (hornSchemaIsoElements.inv e)).obj = e.obj
  have hid := DFunLike.congr_fun hornSchemaIsoElements.inv_hom_id e
  exact congrArg SchemaElem.obj hid

/-- Build a `XiElem hornAsDelta2Instance hornFibredInstance s` from compatible components. -/
@[expose] noncomputable def mkXiHorn {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ)
    (hRA : ∀ h : s ≤ s01, rowRToA (vR h) = vA (h.trans s01_le_s0))
    (hRB : ∀ h : s ≤ s01, rowRToB (vR h) = vB (h.trans s01_le_s1))
    (hQB : ∀ h : s ≤ s12, rowQToB (vQ h) = vB (h.trans s12_le_s1))
    (hQC : ∀ h : s ≤ s12, rowQToC (vQ h) = vC (h.trans s12_le_s2)) :
    XiElem hornAsDelta2Instance hornFibredInstance s :=
  ⟨fun y a ↦
    let e := SchemaElem.mk' (F := hornAsDelta2Instance.obj) y.1 a
    toFibred rfl (hornElemVal vA vB vC vR vQ (hornSchemaIsoElements.inv e)
      (y.2.trans (le_of_eq (proj_inv_eq e).symm))),
  fun {y z} hxy hyz a ↦ by
    let e₁ := SchemaElem.mk' (F := hornAsDelta2Instance.obj) y a
    let e₂ := SchemaElem.mk' (F := hornAsDelta2Instance.obj) z
      (hornAsDelta2Instance.obj.map (homOfLE hyz) a)
    have hle : e₁ ≤ e₂ := ⟨hyz, rfl⟩
    have hx : hornSchemaIsoElements.inv e₁ ≤ hornSchemaIsoElements.inv e₂ :=
      hornSchemaIsoElements.inv.monotone hle
    apply fromFibred_inj (rfl : hornSchemaIsoElements.inv e₂ = hornSchemaIsoElements.inv e₂)
    have hstep : hornFibredInstance.obj.map (schemaElemHom hornAsDelta2Instance hyz a)
        (toFibred rfl (hornElemVal vA vB vC vR vQ (hornSchemaIsoElements.inv e₁)
          (hxy.trans (le_of_eq (proj_inv_eq e₁).symm)))) =
        hornFibredInstance.obj.map (homOfLE hle)
          (toFibred rfl (hornElemVal vA vB vC vR vQ (hornSchemaIsoElements.inv e₁)
            (hxy.trans (le_of_eq (proj_inv_eq e₁).symm)))) := by
      rw [Subsingleton.elim (schemaElemHom hornAsDelta2Instance hyz a) (homOfLE hle)]
    change fromFibred (rfl : hornSchemaIsoElements.inv e₂ = hornSchemaIsoElements.inv e₂)
        (hornFibredInstance.obj.map (schemaElemHom hornAsDelta2Instance hyz a) _) = _
    rw [hstep, fromFibred_map hle rfl rfl]
    have hval1 : fromFibred (rfl : hornSchemaIsoElements.inv e₁ = hornSchemaIsoElements.inv e₁)
        (toFibred rfl (hornElemVal vA vB vC vR vQ (hornSchemaIsoElements.inv e₁)
          (hxy.trans (le_of_eq (proj_inv_eq e₁).symm)))) =
        hornElemVal vA vB vC vR vQ (hornSchemaIsoElements.inv e₁)
          (hxy.trans (le_of_eq (proj_inv_eq e₁).symm)) := by
      rw [fromFibred_toFibred]; rfl
    have hval2 : fromFibred (rfl : hornSchemaIsoElements.inv e₂ = hornSchemaIsoElements.inv e₂)
        (toFibred rfl (hornElemVal vA vB vC vR vQ (hornSchemaIsoElements.inv e₂)
          (hxy.trans (hyz.trans (le_of_eq (proj_inv_eq e₂).symm))))) =
        hornElemVal vA vB vC vR vQ (hornSchemaIsoElements.inv e₂)
          (hxy.trans (hyz.trans (le_of_eq (proj_inv_eq e₂).symm))) := by
      rw [fromFibred_toFibred]; rfl
    rw [hval1, hval2]
    exact hornElemVal_nat vA vB vC vR vQ hRA hRB hQB hQC hx
      (hxy.trans (le_of_eq (proj_inv_eq e₁).symm))⟩

/-- Evaluation of `xiGet` on `mkXiHorn`. -/
@[simp] theorem mkXiHorn_xiGet {s : simplexSchema 2}
    (vA : s ≤ s0 → ValA) (vB : s ≤ s1 → ValB) (vC : s ≤ s2 → ValC)
    (vR : s ≤ s01 → RowR) (vQ : s ≤ s12 → RowQ) hRA hRB hQB hQC
    (x : hornSchema) (h : s ≤ hornToDelta2 x) :
    xiGet (mkXiHorn vA vB vC vR vQ hRA hRB hQB hQC) x h = hornElemVal vA vB vC vR vQ x h := by
  dsimp only [xiGet, mkXiHorn]
  set a : hornAsDelta2Instance.obj.obj (hornToDelta2 x) :=
    cast (hornAsDelta2_unit_eq x) PUnit.unit
  have hx := hornSchemaIsoElements_inv_mk (x := x) rfl a
  rw [fromFibred_toFibred rfl hx]
  have aux : ∀ {x₁ x₂ : hornSchema} (hEq : x₁ = x₂) (h₁ : s ≤ hornToDelta2 x₁)
      (h₂ : s ≤ hornToDelta2 x₂),
      cast (congrArg (fun u ↦ HornCarrier (hornOrderIsoHornObj u)) hEq)
        (hornElemVal vA vB vC vR vQ x₁ h₁) =
        hornElemVal vA vB vC vR vQ x₂ h₂ := by rintro x₁ _ rfl _ _; rfl
  exact aux hx _ h

/-- Extensionality for `XiElem hornAsDelta2Instance hornFibredInstance s` via `xiGet`. -/
theorem xiHorn_ext {s : simplexSchema 2}
    {c₁ c₂ : XiElem hornAsDelta2Instance hornFibredInstance s}
    (h : ∀ (x : hornSchema) (hx : s ≤ hornToDelta2 x), xiGet c₁ x hx = xiGet c₂ x hx) :
    c₁ = c₂ := by
  refine xiElem_ext fun y hsy a ↦ ?_
  let e := SchemaElem.mk' (F := hornAsDelta2Instance.obj) y a
  let x := hornSchemaIsoElements.inv e
  have hxy : y = hornToDelta2 x := (proj_inv_eq e).symm
  have aux : ∀ (c : XiElem hornAsDelta2Instance hornFibredInstance s) {y' : simplexSchema 2}
      (hy' : y' = y) (hsy' : s ≤ y') (a' : hornAsDelta2Instance.obj.obj y')
      (ha' : SchemaElem.mk' (F := hornAsDelta2Instance.obj) y' a' = e),
      c.1 ⟨y, hsy⟩ a = cast (congrArg (fun u ↦ (hornFibredInstance.obj.obj u : Type)) ha')
        (c.1 ⟨y', hsy'⟩ a') := by
    rintro c _ rfl _ a' _
    have ha'eq : a' = a := @Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _
    subst ha'eq; rfl
  have heq : SchemaElem.mk' (F := hornAsDelta2Instance.obj) (hornToDelta2 x)
      (cast (hornAsDelta2_unit_eq x) PUnit.unit) = e :=
    SchemaElem.ext' hxy.symm (@Subsingleton.elim _ (hornAsDelta2_subsingleton _) _ _)
  rw [aux c₁ hxy.symm (hsy.trans (le_of_eq hxy)) _ heq,
    aux c₂ hxy.symm (hsy.trans (le_of_eq hxy)) _ heq]
  congr 1
  exact fromFibred_inj (hornSchemaIsoElements_inv_mk rfl _)
    (h x (hsy.trans (le_of_eq hxy)))

/-- Natural join bijection at `{0, 1, 2}`: `(naturalJoinInstance).obj.obj s012` is equivalent to
the equijoin `{p : RowR × RowQ // rowRToB p.1 = rowQToB p.2}`. -/
@[expose] noncomputable def naturalJoinTopEquiv :
    (naturalJoinInstance).obj.obj s012 ≃ {p : RowR × RowQ // rowRToB p.1 = rowQToB p.2} :=
  (naturalJoinXiEquiv s012).trans
    { toFun := fun c ↦
        ⟨(xiGet c relR (hornToDelta2_relR.symm ▸ s012_le_s01),
          xiGet c relQ (hornToDelta2_relQ.symm ▸ s012_le_s12)),
          (xiGet_nat c relR_le_attrB (hornToDelta2_relR.symm ▸ s012_le_s01)).trans
            (xiGet_nat c relQ_le_attrB (hornToDelta2_relQ.symm ▸ s012_le_s12)).symm⟩
      invFun := fun p ↦
        mkXiHorn (fun _ ↦ rowRToA p.1.1) (fun _ ↦ rowRToB p.1.1) (fun _ ↦ rowQToC p.1.2)
          (fun _ ↦ p.1.1) (fun _ ↦ p.1.2)
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ p.2.symm) (fun _ ↦ rfl)
      left_inv := fun c ↦ xiHorn_ext fun x hx ↦ by
        rw [mkXiHorn_xiGet]
        rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
        · exact xiGet_nat c relR_le_attrA (hornToDelta2_relR.symm ▸ s012_le_s01)
        · exact xiGet_nat c relR_le_attrB (hornToDelta2_relR.symm ▸ s012_le_s01)
        · exact xiGet_nat c relQ_le_attrC (hornToDelta2_relQ.symm ▸ s012_le_s12)
        · rfl
        · rfl
      right_inv := fun p ↦ by ext <;> simp }

private def naturalJoinSetEquivBool :
    {p : RowR × RowQ // rowRToB p.1 = rowQToB p.2} ≃ Bool where
  toFun p := decide (p.1.1 = RowR.r1)
  invFun b := if b then ⟨(.r1, .q1), rfl⟩ else ⟨(.r2, .q1), rfl⟩
  left_inv p := by rcases p with ⟨⟨r, q⟩, hp⟩; cases r <;> cases q <;> first | rfl | cases hp
  right_inv b := by cases b <;> rfl

/-- Fiber equivalence at `{0, 1}`: `(naturalJoinInstance).obj.obj s01 ≃ RowR`. -/
@[expose] noncomputable def naturalJoin01Equiv : (naturalJoinInstance).obj.obj s01 ≃ RowR :=
  (naturalJoinXiEquiv s01).trans
    { toFun := fun c ↦ xiGet c relR (hornToDelta2_relR.symm ▸ le_rfl)
      invFun := fun r ↦
        mkXiHorn (fun _ ↦ rowRToA r) (fun _ ↦ rowRToB r)
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun _ ↦ r) (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
      left_inv := fun c ↦ xiHorn_ext fun x hx ↦ by
        rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
        · exact (mkXiHorn_xiGet ..).trans
            (xiGet_nat c relR_le_attrA (hornToDelta2_relR.symm ▸ le_rfl))
        · exact (mkXiHorn_xiGet ..).trans
            (xiGet_nat c relR_le_attrB (hornToDelta2_relR.symm ▸ le_rfl))
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_attrC ▸ hx)) (by decide)
        · exact mkXiHorn_xiGet ..
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relQ ▸ hx)) (by decide)
      right_inv := fun r ↦ by simp }

/-- Fiber equivalence at `{0, 2}`: `(naturalJoinInstance).obj.obj s02 ≃ ValA × ValC`. -/
@[expose] noncomputable def naturalJoin02Equiv : (naturalJoinInstance).obj.obj s02 ≃ ValA × ValC :=
  (naturalJoinXiEquiv s02).trans
    { toFun := fun c ↦
        (xiGet c attrA (hornToDelta2_attrA.symm ▸ s02_le_s0),
         xiGet c attrC (hornToDelta2_attrC.symm ▸ s02_le_s2))
      invFun := fun p ↦
        mkXiHorn (fun _ ↦ p.1)
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide)) (fun _ ↦ p.2)
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
      left_inv := fun c ↦ xiHorn_ext fun x hx ↦ by
        rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
        · exact mkXiHorn_xiGet ..
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_attrB ▸ hx)) (by decide)
        · exact mkXiHorn_xiGet ..
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relR ▸ hx)) (by decide)
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relQ ▸ hx)) (by decide)
      right_inv := fun p ↦ by ext <;> simp }

/-- Fiber equivalence at `{1, 2}`: `(naturalJoinInstance).obj.obj s12 ≃ RowQ`. -/
@[expose] noncomputable def naturalJoin12Equiv : (naturalJoinInstance).obj.obj s12 ≃ RowQ :=
  (naturalJoinXiEquiv s12).trans
    { toFun := fun c ↦ xiGet c relQ (hornToDelta2_relQ.symm ▸ le_rfl)
      invFun := fun q ↦
        mkXiHorn (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun _ ↦ rowQToB q) (fun _ ↦ rowQToC q)
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide)) (fun _ ↦ q)
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun _ ↦ rfl) (fun _ ↦ rfl)
      left_inv := fun c ↦ xiHorn_ext fun x hx ↦ by
        rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_attrA ▸ hx)) (by decide)
        · exact (mkXiHorn_xiGet ..).trans
            (xiGet_nat c relQ_le_attrB (hornToDelta2_relQ.symm ▸ le_rfl))
        · exact (mkXiHorn_xiGet ..).trans
            (xiGet_nat c relQ_le_attrC (hornToDelta2_relQ.symm ▸ le_rfl))
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relR ▸ hx)) (by decide)
        · exact mkXiHorn_xiGet ..
      right_inv := fun q ↦ by simp }

/-- Fiber equivalence at `{0}`: `(naturalJoinInstance).obj.obj s0 ≃ ValA`. -/
@[expose] noncomputable def naturalJoin0Equiv : (naturalJoinInstance).obj.obj s0 ≃ ValA :=
  (naturalJoinXiEquiv s0).trans
    { toFun := fun c ↦ xiGet c attrA (hornToDelta2_attrA.symm ▸ le_rfl)
      invFun := fun v ↦
        mkXiHorn (fun _ ↦ v)
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
      left_inv := fun c ↦ xiHorn_ext fun x hx ↦ by
        rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
        · exact mkXiHorn_xiGet ..
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_attrB ▸ hx)) (by decide)
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_attrC ▸ hx)) (by decide)
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relR ▸ hx)) (by decide)
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relQ ▸ hx)) (by decide)
      right_inv := fun v ↦ by simp }

/-- Fiber equivalence at `{1}`: `(naturalJoinInstance).obj.obj s1 ≃ ValB`. -/
@[expose] noncomputable def naturalJoin1Equiv : (naturalJoinInstance).obj.obj s1 ≃ ValB :=
  (naturalJoinXiEquiv s1).trans
    { toFun := fun c ↦ xiGet c attrB (hornToDelta2_attrB.symm ▸ le_rfl)
      invFun := fun v ↦
        mkXiHorn (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun _ ↦ v)
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
      left_inv := fun c ↦ xiHorn_ext fun x hx ↦ by
        rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_attrA ▸ hx)) (by decide)
        · exact mkXiHorn_xiGet ..
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_attrC ▸ hx)) (by decide)
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relR ▸ hx)) (by decide)
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relQ ▸ hx)) (by decide)
      right_inv := fun v ↦ by simp }

/-- Fiber equivalence at `{2}`: `(naturalJoinInstance).obj.obj s2 ≃ ValC`. -/
@[expose] noncomputable def naturalJoin2Equiv : (naturalJoinInstance).obj.obj s2 ≃ ValC :=
  (naturalJoinXiEquiv s2).trans
    { toFun := fun c ↦ xiGet c attrC (hornToDelta2_attrC.symm ▸ le_rfl)
      invFun := fun v ↦
        mkXiHorn (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun _ ↦ v)
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
          (fun h ↦ absurd ((simplexSchema_le_iff _ _).mp h) (by decide))
      left_inv := fun c ↦ xiHorn_ext fun x hx ↦ by
        rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_attrA ▸ hx)) (by decide)
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_attrB ▸ hx)) (by decide)
        · exact mkXiHorn_xiGet ..
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relR ▸ hx)) (by decide)
        · exact absurd ((simplexSchema_le_iff _ _).mp (hornToDelta2_relQ ▸ hx)) (by decide)
      right_inv := fun v ↦ by simp }

/-- Table cardinality at `{0, 1, 2}`: `Nat.card ((naturalJoinInstance).obj.obj s012) = 2`. -/
theorem ncard_naturalJoin_012 : Nat.card ((naturalJoinInstance).obj.obj s012) = 2 := by
  rw [Nat.card_congr (naturalJoinTopEquiv.trans naturalJoinSetEquivBool), nat_card_bool_eq]

/-- Table cardinality at `{0, 1}`: `Nat.card ((naturalJoinInstance).obj.obj s01) = 2`. -/
theorem ncard_naturalJoin_01 : Nat.card ((naturalJoinInstance).obj.obj s01) = 2 := by
  rw [Nat.card_congr (naturalJoin01Equiv.trans RowR.equivBool), nat_card_bool_eq]

/-- Table cardinality at `{0, 2}`: `Nat.card ((naturalJoinInstance).obj.obj s02) = 4`. -/
theorem ncard_naturalJoin_02 : Nat.card ((naturalJoinInstance).obj.obj s02) = 4 := by
  rw [Nat.card_congr naturalJoin02Equiv, Nat.card_prod, Nat.card_congr ValA.equivBool,
    Nat.card_congr ValC.equivBool, nat_card_bool_eq]

/-- Table cardinality at `{1, 2}`: `Nat.card ((naturalJoinInstance).obj.obj s12) = 2`. -/
theorem ncard_naturalJoin_12 : Nat.card ((naturalJoinInstance).obj.obj s12) = 2 := by
  rw [Nat.card_congr (naturalJoin12Equiv.trans RowQ.equivBool), nat_card_bool_eq]

/-- Table cardinality at `{0}`: `Nat.card ((naturalJoinInstance).obj.obj s0) = 2`. -/
theorem ncard_naturalJoin_0 : Nat.card ((naturalJoinInstance).obj.obj s0) = 2 := by
  rw [Nat.card_congr (naturalJoin0Equiv.trans ValA.equivBool), nat_card_bool_eq]

/-- Table cardinality at `{1}`: `Nat.card ((naturalJoinInstance).obj.obj s1) = 2`. -/
theorem ncard_naturalJoin_1 : Nat.card ((naturalJoinInstance).obj.obj s1) = 2 := by
  rw [Nat.card_congr (naturalJoin1Equiv.trans ValB.equivBool), nat_card_bool_eq]

/-- Table cardinality at `{2}`: `Nat.card ((naturalJoinInstance).obj.obj s2) = 2`. -/
theorem ncard_naturalJoin_2 : Nat.card ((naturalJoinInstance).obj.obj s2) = 2 := by
  rw [Nat.card_congr (naturalJoin2Equiv.trans ValC.equivBool), nat_card_bool_eq]

end Papers.arxiv_1406_6268.Examples
