module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v3 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1406_6268.Operations

/-!
# Worked Examples: The 2-Horn Schema and 2-Simplex Instance

Formalization of the concrete database examples from Section 2.2.1
(lines 281–419) of Forssell, Gylterud, and Spivak,
*Type theoretical databases* (`arXiv:1406.6268v3`,
`database-model.tex`). The Section 2.3 natural join example is
formalized in `Papers.«arxiv-1406.6268».NaturalJoinExamples`, and the Section 3.8 schema/instance
introduction and query examples are formalized in `Papers.«arxiv-1406.6268».QueryExamples`.

## Main declarations

* **Section 2.2.1 Item 1 (lines 281–419)**:
  - Value and row carriers `ValA`, `ValB`, `ValC`, `RowR`, `RowQ`.
  - `hornComplex`, `HornObj`, `hornSchema`, `hornInstance`, `hornFullTuple1`, `hornFullTuple2`,
    `hornFullTuple1_ne_hornFullTuple2`, `hornTrmEquiv`, `ncard_trm_hornInstance`.
  - Induced schema counts: `ncard_dimLevel_zero_elements_hornInstance`,
    `ncard_dimLevel_one_elements_hornInstance`, `dimLevel_ge_two_elements_hornInstance`.
* **Section 2.2.1 Items 2–3**:
  - `Row02`, `Row012`, `Delta2Face`, `delta2OrderIso`, `delta2ExampleInstance`, `delta2UniqueTrm`,
    `instUniqueTrmDelta2Example`, `ncard_trm_delta2Example`.
  - `hornToDelta2`, `isDisplay_hornToDelta2`, `substDelta2ExampleIsoHorn`.

## Source correspondence

* Section 2.2.1 (lines 281–419): `hornSchema`, `hornInstance`,
  `delta2ExampleInstance`, `hornToDelta2`, `substDelta2ExampleIsoHorn`.
-/

public section

namespace Papers.arxiv_1406_6268.Examples

open Papers.arxiv_1406_6268 CategoryTheory

private theorem nat_card_bool_eq : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-! ### 1. Value carriers and the 2-horn schema (Section 2.2.1, Item 1) -/

/-- Values for attribute `A` in Section 2.2.1: `{a, a'}`. -/
inductive ValA : Type | a | a' deriving DecidableEq
/-- Canonical equivalence `ValA ≃ Bool`. -/
@[expose] def ValA.equivBool : ValA ≃ Bool where
  toFun := fun | .a => true | .a' => false
  invFun := fun | true => .a | false => .a'
  left_inv := fun | .a => rfl | .a' => rfl
  right_inv := fun | true => rfl | false => rfl
instance : Fintype ValA := Fintype.ofEquiv Bool ValA.equivBool.symm

/-- Values for attribute `B` in Section 2.2.1: `{b, d}`. -/
inductive ValB : Type | b | d deriving DecidableEq
/-- Canonical equivalence `ValB ≃ Bool`. -/
@[expose] def ValB.equivBool : ValB ≃ Bool where
  toFun := fun | .b => true | .d => false
  invFun := fun | true => .b | false => .d
  left_inv := fun | .b => rfl | .d => rfl
  right_inv := fun | true => rfl | false => rfl
instance : Fintype ValB := Fintype.ofEquiv Bool ValB.equivBool.symm

/-- Values for attribute `C` in Section 2.2.1: `{c, e}`. -/
inductive ValC : Type | c | e deriving DecidableEq
/-- Canonical equivalence `ValC ≃ Bool`. -/
@[expose] def ValC.equivBool : ValC ≃ Bool where
  toFun := fun | .c => true | .e => false
  invFun := fun | true => .c | false => .e
  left_inv := fun | .c => rfl | .e => rfl
  right_inv := fun | true => rfl | false => rfl
instance : Fintype ValC := Fintype.ofEquiv Bool ValC.equivBool.symm

/-- Rows of relation `R : AB` in Section 2.2.1: `{1, 2}`. -/
inductive RowR : Type | r1 | r2 deriving DecidableEq
/-- Canonical equivalence `RowR ≃ Bool`. -/
@[expose] def RowR.equivBool : RowR ≃ Bool where
  toFun := fun | .r1 => true | .r2 => false
  invFun := fun | true => .r1 | false => .r2
  left_inv := fun | .r1 => rfl | .r2 => rfl
  right_inv := fun | true => rfl | false => rfl
instance : Fintype RowR := Fintype.ofEquiv Bool RowR.equivBool.symm

/-- Rows of relation `Q : BC` in Section 2.2.1: `{1, 2}`. -/
inductive RowQ : Type | q1 | q2 deriving DecidableEq
/-- Canonical equivalence `RowQ ≃ Bool`. -/
@[expose] def RowQ.equivBool : RowQ ≃ Bool where
  toFun := fun | .q1 => true | .q2 => false
  invFun := fun | true => .q1 | false => .q2
  left_inv := fun | .q1 => rfl | .q2 => rfl
  right_inv := fun | true => rfl | false => rfl
instance : Fintype RowQ := Fintype.ofEquiv Bool RowQ.equivBool.symm

/-- Abstract simplicial complex on `Fin 3` representing the 2-horn with faces `{0}`, `{1}`,
`{2}`, `{0, 1}`, and `{1, 2}`. -/
@[expose] def hornComplex : AbstractSimplicialComplex (Fin 3) where
  faces := {σ : Finset (Fin 3) | σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2})}
  isRelLowerSet_faces {σ} hσ :=
    ⟨hσ.1, fun _ hτσ hτne ↦ ⟨hτne, hσ.2.imp (fun h ↦ hτσ.trans h) (fun h ↦ hτσ.trans h)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by fin_cases v <;> simp⟩

/-- Underlying carrier of the 2-horn schema `S`: attributes `A`, `B`, `C` and binary relations
`R : AB`, `Q : BC`. -/
inductive HornObj : Type | attrA | attrB | attrC | relR | relQ deriving DecidableEq

instance : Fintype HornObj :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .attrA | ⟨1, _⟩ => .attrB | ⟨2, _⟩ => .attrC
        | ⟨3, _⟩ => .relR | ⟨4, _⟩ => .relQ
      invFun := fun | .attrA => 0 | .attrB => 1 | .attrC => 2 | .relR => 3 | .relQ => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun
        | .attrA => rfl | .attrB => rfl | .attrC => rfl | .relR => rfl | .relQ => rfl }

/-- Face of `Fin 3` associated to each object of `HornObj`. -/
@[expose] def HornObj.toFinset : HornObj → Finset (Fin 3)
  | .attrA => {0} | .attrB => {1} | .attrC => {2} | .relR => {0, 1} | .relQ => {1, 2}

/-- Decidable Boolean predicate encoding the schema partial order on `HornObj`. -/
@[expose] def HornObj.leBool : HornObj → HornObj → Bool
  | .attrA, .attrA | .attrB, .attrB | .attrC, .attrC | .relR, .relR | .relQ, .relQ => true
  | .relR, .attrA | .relR, .attrB | .relQ, .attrB | .relQ, .attrC => true
  | _, _ => false

theorem hornObj_leBool_iff (x y : HornObj) :
    x.leBool y = true ↔ y.toFinset ⊆ x.toFinset := by cases x <;> cases y <;> decide

/-- `HornObj.toFinset` is injective. -/
theorem hornObj_toFinset_inj : Function.Injective HornObj.toFinset
  | .attrA, .attrA, _ | .attrB, .attrB, _ | .attrC, .attrC, _
  | .relR, .relR, _ | .relQ, .relQ, _ => rfl

instance : PartialOrder HornObj where
  le x y := x.leBool y = true
  lt x y := x.leBool y = true ∧ ¬ y.leBool x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z h₁ h₂ := by rw [hornObj_leBool_iff] at h₁ h₂ ⊢; exact h₂.trans h₁
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y h₁ h₂ := by
    rw [hornObj_leBool_iff] at h₁ h₂; exact hornObj_toFinset_inj (h₂.antisymm h₁)

instance : DecidableRel (· ≤ · : HornObj → HornObj → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true))

/-- Membership of `x.toFinset` in `hornComplex`. -/
theorem hornObj_toFinset_mem (x : HornObj) : x.toFinset ∈ hornComplex := by
  cases x with
  | attrA => exact ⟨Finset.singleton_nonempty 0, Or.inl (by decide)⟩
  | attrB => exact ⟨Finset.singleton_nonempty 1, Or.inl (by decide)⟩
  | attrC => exact ⟨Finset.singleton_nonempty 2, Or.inr (by decide)⟩
  | relR => exact ⟨Finset.insert_nonempty 0 {1}, Or.inl (by decide)⟩
  | relQ => exact ⟨Finset.insert_nonempty 1 {2}, Or.inr (by decide)⟩

/-- Map a face in `hornComplex` back to `HornObj`. -/
@[expose] def hornComplexToObj (σ : {σ : Finset (Fin 3) // σ ∈ hornComplex}) : HornObj :=
  if σ.1 = {0} then .attrA
  else if σ.1 = {1} then .attrB
  else if σ.1 = {2} then .attrC
  else if σ.1 = {0, 1} then .relR
  else .relQ

/-- The finset of `hornComplexToObj σ` equals `σ.1`. -/
theorem hornComplexToObj_toFinset (σ : {σ : Finset (Fin 3) // σ ∈ hornComplex}) :
    (hornComplexToObj σ).toFinset = σ.1 := by
  have h1 : ∀ (s : Finset (Fin 3)) (hne : s.Nonempty) (hsub : s ⊆ {0, 1} ∨ s ⊆ {1, 2}),
      (hornComplexToObj ⟨s, ⟨hne, hsub⟩⟩).toFinset = s := by
    intro s hne hsub
    rcases hsub with h01 | h12
    · have hc : s = {0} ∨ s = {1} ∨ s = {0, 1} :=
        (by decide : ∀ t : Finset (Fin 3), t.Nonempty → t ⊆ {0, 1} →
          t = {0} ∨ t = {1} ∨ t = {0, 1}) s hne h01
      rcases hc with rfl | rfl | rfl <;> rfl
    · have hc : s = {1} ∨ s = {2} ∨ s = {1, 2} :=
        (by decide : ∀ t : Finset (Fin 3), t.Nonempty → t ⊆ {1, 2} →
          t = {1} ∨ t = {2} ∨ t = {1, 2}) s hne h12
      rcases hc with rfl | rfl | rfl <;> rfl
  exact h1 σ.1 σ.2.1 σ.2.2

/-- Order isomorphism `HornObjᵒᵈ ≃o {σ : Finset (Fin 3) // σ ∈ hornComplex}`. -/
@[expose] def hornDualOrderIso : HornObjᵒᵈ ≃o {σ : Finset (Fin 3) // σ ∈ hornComplex} where
  toFun x := ⟨(OrderDual.ofDual x).toFinset, hornObj_toFinset_mem _⟩
  invFun σ := OrderDual.toDual (hornComplexToObj σ)
  left_inv x := by
    obtain ⟨x, rfl⟩ := OrderDual.toDual.surjective x
    exact congrArg OrderDual.toDual (hornObj_toFinset_inj (hornComplexToObj_toFinset _))
  right_inv σ := Subtype.ext (hornComplexToObj_toFinset σ)
  map_rel_iff' {x y} := by
    obtain ⟨x, rfl⟩ := OrderDual.toDual.surjective x
    obtain ⟨y, rfl⟩ := OrderDual.toDual.surjective y
    change x.toFinset ⊆ y.toFinset ↔ y.leBool x = true
    exact (hornObj_leBool_iff y x).symm

/-- The 2-horn simplicial schema `S` of Section 2.2.1 with attributes `A, B, C` and binary
relation variables `R : AB`, `Q : BC`. -/
@[expose] def hornSchema : SimplicialSchema.{0} where
  carrier := HornObj
  partialOrder := inferInstance
  finite := inferInstance
  isSimplicialComplex_dual := IsSimplicialComplex.of_orderIso hornDualOrderIso

/-- Order isomorphism identifying `hornSchema` with `HornObj`. -/
@[expose] def hornOrderIsoHornObj : hornSchema ≃o HornObj :=
  { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_rel_iff' := Iff.rfl }

/-- Attribute `A` of `hornSchema`. -/
@[expose] def attrA : hornSchema := hornOrderIsoHornObj.symm HornObj.attrA
/-- Attribute `B` of `hornSchema`. -/
@[expose] def attrB : hornSchema := hornOrderIsoHornObj.symm HornObj.attrB
/-- Attribute `C` of `hornSchema`. -/
@[expose] def attrC : hornSchema := hornOrderIsoHornObj.symm HornObj.attrC
/-- Binary relation variable `R : AB` of `hornSchema`. -/
@[expose] def relR : hornSchema := hornOrderIsoHornObj.symm HornObj.relR
/-- Binary relation variable `Q : BC` of `hornSchema`. -/
@[expose] def relQ : hornSchema := hornOrderIsoHornObj.symm HornObj.relQ

@[simp] theorem hornOrderIsoHornObj_attrA : hornOrderIsoHornObj attrA = .attrA := rfl
@[simp] theorem hornOrderIsoHornObj_attrB : hornOrderIsoHornObj attrB = .attrB := rfl
@[simp] theorem hornOrderIsoHornObj_attrC : hornOrderIsoHornObj attrC = .attrC := rfl
@[simp] theorem hornOrderIsoHornObj_relR : hornOrderIsoHornObj relR = .relR := rfl
@[simp] theorem hornOrderIsoHornObj_relQ : hornOrderIsoHornObj relQ = .relQ := rfl

/-- Case split on the five objects of `hornSchema`. -/
theorem horn_cases (x : hornSchema) :
    x = attrA ∨ x = attrB ∨ x = attrC ∨ x = relR ∨ x = relQ := by
  cases hx : hornOrderIsoHornObj x with
  | attrA => exact Or.inl (hornOrderIsoHornObj.injective hx)
  | attrB => exact Or.inr (Or.inl (hornOrderIsoHornObj.injective hx))
  | attrC => exact Or.inr (Or.inr (Or.inl (hornOrderIsoHornObj.injective hx)))
  | relR => exact Or.inr (Or.inr (Or.inr (Or.inl (hornOrderIsoHornObj.injective hx))))
  | relQ => exact Or.inr (Or.inr (Or.inr (Or.inr (hornOrderIsoHornObj.injective hx))))

@[simp, grind =] theorem hornSchema_le_iff (x y : hornSchema) :
    x ≤ y ↔ (hornOrderIsoHornObj y).toFinset ⊆ (hornOrderIsoHornObj x).toFinset :=
  (hornOrderIsoHornObj.map_rel_iff).symm.trans (hornObj_leBool_iff _ _)

private theorem horn_le_iff_obj (x y : HornObj) :
    hornOrderIsoHornObj.symm x ≤ hornOrderIsoHornObj.symm y ↔ x ≤ y :=
  hornOrderIsoHornObj.symm.map_rel_iff

private theorem horn_ne_of_obj {x y : hornSchema}
    (h : hornOrderIsoHornObj x ≠ hornOrderIsoHornObj y) : x ≠ y :=
  fun hxy ↦ h (congrArg hornOrderIsoHornObj hxy)

/-- Projection arrow `relR ≤ attrA` in `hornSchema`. -/
theorem relR_le_attrA : relR ≤ attrA := (horn_le_iff_obj .relR .attrA).mpr (by decide)
/-- Projection arrow `relR ≤ attrB` in `hornSchema`. -/
theorem relR_le_attrB : relR ≤ attrB := (horn_le_iff_obj .relR .attrB).mpr (by decide)
/-- Projection arrow `relQ ≤ attrB` in `hornSchema`. -/
theorem relQ_le_attrB : relQ ≤ attrB := (horn_le_iff_obj .relQ .attrB).mpr (by decide)
/-- Projection arrow `relQ ≤ attrC` in `hornSchema`. -/
theorem relQ_le_attrC : relQ ≤ attrC := (horn_le_iff_obj .relQ .attrC).mpr (by decide)

@[simp, grind =] theorem isAttr_hornSchema_iff (x : hornSchema) :
    IsAttr hornSchema x ↔ x = attrA ∨ x = attrB ∨ x = attrC := by
  rw [isAttr_iff_isMax]
  rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ y hy ↦ ?_⟩
    rcases horn_cases y with rfl | rfl | rfl | rfl | rfl
    · exact le_rfl
    all_goals exact absurd (hornOrderIsoHornObj.monotone hy) (by
      simp only [hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_attrB, hornOrderIsoHornObj_attrC,
        hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ]; decide)
  · refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ y hy ↦ ?_⟩
    rcases horn_cases y with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hornOrderIsoHornObj.monotone hy) (by
        simp only [hornOrderIsoHornObj_attrB, hornOrderIsoHornObj_attrA]; decide)
    · exact le_rfl
    all_goals exact absurd (hornOrderIsoHornObj.monotone hy) (by
      simp only [hornOrderIsoHornObj_attrB, hornOrderIsoHornObj_attrC,
        hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ]; decide)
  · refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ y hy ↦ ?_⟩
    rcases horn_cases y with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hornOrderIsoHornObj.monotone hy) (by
        simp only [hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_attrA]; decide)
    · exact absurd (hornOrderIsoHornObj.monotone hy) (by
        simp only [hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_attrB]; decide)
    · exact le_rfl
    all_goals exact absurd (hornOrderIsoHornObj.monotone hy) (by
      simp only [hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_relR,
        hornOrderIsoHornObj_relQ]; decide)
  · refine ⟨fun h ↦ absurd (hornOrderIsoHornObj.monotone (h relR_le_attrA)) (by
      simp only [hornOrderIsoHornObj_relR, hornOrderIsoHornObj_attrA]; decide), fun h ↦ ?_⟩
    rcases h with h | h | h <;> exact absurd (congrArg hornOrderIsoHornObj h) (by simp)
  · refine ⟨fun h ↦ absurd (hornOrderIsoHornObj.monotone (h relQ_le_attrC)) (by
      simp only [hornOrderIsoHornObj_relQ, hornOrderIsoHornObj_attrC]; decide), fun h ↦ ?_⟩
    rcases h with h | h | h <;> exact absurd (congrArg hornOrderIsoHornObj h) (by simp)

private theorem hornObj_toFinset_card (x : HornObj) :
    x.toFinset.card = match x with | .attrA | .attrB | .attrC => 1 | .relR | .relQ => 2 := by
  cases x <;> decide

private theorem attrs_hornSchema_relR : attrs hornSchema relR = {attrA, attrB} := by
  ext y; rcases horn_cases y with rfl | rfl | rfl | rfl | rfl
  · simp [show HornObj.attrA.toFinset ⊆ HornObj.relR.toFinset by decide]
  · simp [show HornObj.attrB.toFinset ⊆ HornObj.relR.toFinset by decide]
  all_goals
    simp only [mem_attrs, isAttr_hornSchema_iff, hornSchema_le_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_relR,
      hornOrderIsoHornObj_relQ]
    constructor
    · intro ⟨h1, h2⟩
      rcases h1 with h | h | h <;> first | exact absurd h (horn_ne_of_obj (by decide)) |
        exact absurd h2 (by decide)
    · intro h
      rcases h with h | h <;> exact absurd h (horn_ne_of_obj (by decide))

private theorem attrs_hornSchema_relQ : attrs hornSchema relQ = {attrB, attrC} := by
  ext y; rcases horn_cases y with rfl | rfl | rfl | rfl | rfl
  · simp only [mem_attrs, isAttr_hornSchema_iff, hornSchema_le_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_relQ]
    exact ⟨fun ⟨_, h⟩ ↦ absurd h (by decide),
      fun h ↦ h.elim (fun h ↦ absurd h (horn_ne_of_obj (by decide)))
        (fun h ↦ absurd h (horn_ne_of_obj (by decide)))⟩
  · simp [show HornObj.attrB.toFinset ⊆ HornObj.relQ.toFinset by decide]
  · simp [show HornObj.attrC.toFinset ⊆ HornObj.relQ.toFinset by decide]
  all_goals
    simp only [mem_attrs, isAttr_hornSchema_iff, hornSchema_le_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro ⟨h1, _⟩
      rcases h1 with h | h | h <;> exact absurd h (horn_ne_of_obj (by decide))
    · intro h
      rcases h with h | h <;> exact absurd h (horn_ne_of_obj (by decide))

/-- Attribute cardinalities of elements of `hornSchema`. -/
theorem attrs_hornSchema_ncard (x : hornSchema) :
    (attrs hornSchema x).ncard = (hornOrderIsoHornObj x).toFinset.card := by
  rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
  · rw [attrs_singleton_of_isAttr (by simp), Set.ncard_singleton]; decide
  · rw [attrs_singleton_of_isAttr (by simp), Set.ncard_singleton]; decide
  · rw [attrs_singleton_of_isAttr (by simp), Set.ncard_singleton]; decide
  · rw [attrs_hornSchema_relR, Set.ncard_pair (horn_ne_of_obj (by decide))]; decide
  · rw [attrs_hornSchema_relQ, Set.ncard_pair (horn_ne_of_obj (by decide))]; decide

/-- Dimension level `0` of `hornSchema` consists of `attrA`, `attrB`, `attrC`. -/
theorem mem_dimLevel_zero_hornSchema (x : hornSchema) :
    x ∈ dimLevel hornSchema 0 ↔ x = attrA ∨ x = attrB ∨ x = attrC := by
  rw [mem_dimLevel_zero_iff, isAttr_hornSchema_iff]

/-- Dimension level `1` of `hornSchema` consists of `relR` and `relQ`. -/
theorem mem_dimLevel_one_hornSchema (x : hornSchema) :
    x ∈ dimLevel hornSchema 1 ↔ x = relR ∨ x = relQ := by
  rw [mem_dimLevel, attrs_hornSchema_ncard]
  rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
  · simp [hornObj_toFinset_card, show attrA ≠ relR from horn_ne_of_obj (by decide),
      show attrA ≠ relQ from horn_ne_of_obj (by decide)]
  · simp [hornObj_toFinset_card, show attrB ≠ relR from horn_ne_of_obj (by decide),
      show attrB ≠ relQ from horn_ne_of_obj (by decide)]
  · simp [hornObj_toFinset_card, show attrC ≠ relR from horn_ne_of_obj (by decide),
      show attrC ≠ relQ from horn_ne_of_obj (by decide)]
  · simp [hornObj_toFinset_card]
  · simp [hornObj_toFinset_card]

/-- `hornSchema` has no relations of dimension `≥ 2`. -/
theorem dimLevel_ge_two_hornSchema {n : ℕ} (hn : 2 ≤ n) : dimLevel hornSchema n = ∅ := by
  ext x; simp only [mem_dimLevel, attrs_hornSchema_ncard, Set.mem_empty_iff_false, iff_false]
  rcases horn_cases x with rfl | rfl | rfl | rfl | rfl <;>
    simp only [hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_attrB, hornOrderIsoHornObj_attrC,
      hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ, hornObj_toFinset_card] <;> omega

/-! ### 2. The example instance `hornInstance` and its induced schema (Section 2.2.1, Item 1) -/

/-- Carrier family for `hornInstance` over `hornSchema`. -/
@[expose] def HornCarrier : HornObj → Type
  | .attrA => ValA | .attrB => ValB | .attrC => ValC | .relR => RowR | .relQ => RowQ

instance (x : HornObj) : Fintype (HornCarrier x) := by
  cases x <;> dsimp [HornCarrier] <;> infer_instance

instance (x : HornObj) : DecidableEq (HornCarrier x) := by
  cases x <;> dsimp [HornCarrier] <;> infer_instance

/-- First projection of `RowR` onto `ValA`. -/
@[expose] def rowRToA : RowR → ValA | .r1 => .a | .r2 => .a'
/-- Second projection of `RowR` onto `ValB`. -/
@[expose] def rowRToB : RowR → ValB | .r1 => .b | .r2 => .b
/-- First projection of `RowQ` onto `ValB`. -/
@[expose] def rowQToB : RowQ → ValB | .q1 => .b | .q2 => .d
/-- Second projection of `RowQ` onto `ValC`. -/
@[expose] def rowQToC : RowQ → ValC | .q1 => .c | .q2 => .e

/-- Underlying raw projection map for `hornInstance` over `HornObj`. -/
@[expose] def hornMapRaw : (x y : HornObj) → HornCarrier x → HornCarrier y
  | .attrA, .attrA, v => v
  | .attrB, .attrB, v => v
  | .attrC, .attrC, v => v
  | .relR, .relR, v => v
  | .relQ, .relQ, v => v
  | .relR, .attrA, v => rowRToA v
  | .relR, .attrB, v => rowRToB v
  | .relQ, .attrB, v => rowQToB v
  | .relQ, .attrC, v => rowQToC v
  | _, .attrA, _ => .a
  | _, .attrB, _ => .b
  | _, .attrC, _ => .c
  | _, .relR, _ => .r1
  | _, .relQ, _ => .q1

/-- Projection map of `hornInstance` along `x ≤ y` in `HornObj`. -/
@[expose] def hornMap {x y : HornObj} (_ : x ≤ y) (v : HornCarrier x) : HornCarrier y :=
  hornMapRaw x y v

/-- Identity law for `hornMap`. -/
theorem hornMap_id (x : HornObj) (h : x ≤ x) (v : HornCarrier x) : hornMap h v = v := by
  cases x <;> rfl

/-- Composition law for `hornMap`. -/
theorem hornMap_comp {x y z : HornObj} (h₁ : x ≤ y) (h₂ : y ≤ z) (v : HornCarrier x) :
    hornMap (h₁.trans h₂) v = hornMap h₂ (hornMap h₁ v) := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)

/-- The concrete relational instance `I` over `hornSchema` from Section 2.2.1. -/
@[expose] def hornInstance : RelCat hornSchema :=
  RelCat.mk
    { obj := fun x ↦ FintypeCat.of (HornCarrier (hornOrderIsoHornObj x))
      map := fun {x y} f ↦ FintypeCat.homMk (hornMap (hornOrderIsoHornObj.monotone f.le))
      map_id := fun x ↦ FintypeCat.hom_ext _ _ (hornMap_id _ le_rfl)
      map_comp := fun {x y z} f g ↦ FintypeCat.hom_ext _ _
        (hornMap_comp (hornOrderIsoHornObj.monotone f.le) (hornOrderIsoHornObj.monotone g.le)) }
    (fun x a b hab ↦ by
      rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
      · exact hab attrA (by simp) le_rfl
      · exact hab attrB (by simp) le_rfl
      · exact hab attrC (by simp) le_rfl
      · have ha : hornMap (hornOrderIsoHornObj.monotone relR_le_attrA) a =
            hornMap (hornOrderIsoHornObj.monotone relR_le_attrA) b :=
          hab attrA (by simp) relR_le_attrA
        change rowRToA a = rowRToA b at ha
        cases (a : RowR) <;> cases (b : RowR) <;> first | rfl | cases ha
      · have hb : hornMap (hornOrderIsoHornObj.monotone relQ_le_attrB) a =
            hornMap (hornOrderIsoHornObj.monotone relQ_le_attrB) b :=
          hab attrB (by simp) relQ_le_attrB
        change rowQToB a = rowQToB b at hb
        cases (a : RowQ) <;> cases (b : RowQ) <;> first | rfl | cases hb)

@[simp, grind =] theorem hornInstance_obj_obj (x : hornSchema) :
    hornInstance.obj.obj x = FintypeCat.of (HornCarrier (hornOrderIsoHornObj x)) := rfl

@[grind =] theorem hornInstance_obj_map {x y : hornSchema} (f : x ⟶ y)
    (v : HornCarrier (hornOrderIsoHornObj x)) :
    hornInstance.obj.map f v = hornMap (hornOrderIsoHornObj.monotone f.le) v := rfl

/-- Component values of `hornFullTuple1` indexed by `HornObj`. -/
@[expose] def hornFull1Obj : (x : HornObj) → HornCarrier x
  | .attrA => ValA.a | .attrB => ValB.b | .attrC => ValC.c
  | .relR => RowR.r1 | .relQ => RowQ.q1

/-- Component values of `hornFullTuple2` indexed by `HornObj`. -/
@[expose] def hornFull2Obj : (x : HornObj) → HornCarrier x
  | .attrA => ValA.a' | .attrB => ValB.b | .attrC => ValC.c
  | .relR => RowR.r2 | .relQ => RowQ.q1

/-- First full tuple `⟨a, b, c⟩` of `hornInstance`. -/
@[expose] def hornFullTuple1 : Trm hornInstance :=
  Trm.mk (fun x ↦ hornFull1Obj (hornOrderIsoHornObj x)) fun {x y} h ↦ by
    rcases horn_cases x with rfl | rfl | rfl | rfl | rfl <;>
      rcases horn_cases y with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd (hornOrderIsoHornObj.monotone h) (by
          simp only [hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_attrB,
            hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ]
          decide)
      | rfl

/-- Second full tuple `⟨a', b, c⟩` of `hornInstance`. -/
@[expose] def hornFullTuple2 : Trm hornInstance :=
  Trm.mk (fun x ↦ hornFull2Obj (hornOrderIsoHornObj x)) fun {x y} h ↦ by
    rcases horn_cases x with rfl | rfl | rfl | rfl | rfl <;>
      rcases horn_cases y with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd (hornOrderIsoHornObj.monotone h) (by
          simp only [hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_attrB,
            hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ]
          decide)
      | rfl

@[simp] theorem hornFullTuple1_attrA : (hornFullTuple1.app attrA : ValA) = .a := rfl
@[simp] theorem hornFullTuple1_attrB : (hornFullTuple1.app attrB : ValB) = .b := rfl
@[simp] theorem hornFullTuple1_attrC : (hornFullTuple1.app attrC : ValC) = .c := rfl
@[simp] theorem hornFullTuple1_relR : (hornFullTuple1.app relR : RowR) = .r1 := rfl
@[simp] theorem hornFullTuple1_relQ : (hornFullTuple1.app relQ : RowQ) = .q1 := rfl

@[simp] theorem hornFullTuple2_attrA : (hornFullTuple2.app attrA : ValA) = .a' := rfl
@[simp] theorem hornFullTuple2_attrB : (hornFullTuple2.app attrB : ValB) = .b := rfl
@[simp] theorem hornFullTuple2_attrC : (hornFullTuple2.app attrC : ValC) = .c := rfl
@[simp] theorem hornFullTuple2_relR : (hornFullTuple2.app relR : RowR) = .r2 := rfl
@[simp] theorem hornFullTuple2_relQ : (hornFullTuple2.app relQ : RowQ) = .q1 := rfl

/-- The two full tuples `hornFullTuple1` and `hornFullTuple2` are distinct. -/
theorem hornFullTuple1_ne_hornFullTuple2 : hornFullTuple1 ≠ hornFullTuple2 := by
  intro h
  have ha : (hornFullTuple1.app attrA : ValA) = hornFullTuple2.app attrA :=
    congrArg (fun t : Trm hornInstance ↦ t.app attrA) h
  rw [hornFullTuple1_attrA, hornFullTuple2_attrA] at ha
  cases ha

/-- Every full tuple of `hornInstance` equals either `hornFullTuple1` or `hornFullTuple2`. -/
theorem hornInstance_trm_eq_iff (t : Trm hornInstance) :
    t = hornFullTuple1 ∨ t = hornFullTuple2 := by
  have hRB : rowRToB (t.app relR) = t.app attrB := t.naturality relR_le_attrB
  have hQB : rowQToB (t.app relQ) = t.app attrB := t.naturality relQ_le_attrB
  have hb_eq : (t.app attrB : ValB) = .b := by
    rw [← hRB]; cases (t.app relR : RowR) <;> rfl
  have hq_eq : (t.app relQ : RowQ) = .q1 := by
    cases hq : (t.app relQ : RowQ) with
    | q1 => rfl
    | q2 =>
      change rowQToB (t.app relQ) = t.app attrB at hQB
      rw [hq, hb_eq] at hQB; cases hQB
  have hc_eq : (t.app attrC : ValC) = .c := by
    have hQC : rowQToC (t.app relQ) = t.app attrC := t.naturality relQ_le_attrC
    rw [hq_eq] at hQC; exact hQC.symm
  cases hr : (t.app relR : RowR) with
  | r1 =>
    refine Or.inl (Trm.ext fun x ↦ ?_)
    have ha_eq : (t.app attrA : ValA) = .a := by
      have hRA : rowRToA (t.app relR) = t.app attrA := t.naturality relR_le_attrA
      rw [hr] at hRA; exact hRA.symm
    rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
    · exact ha_eq.trans hornFullTuple1_attrA.symm
    · exact hb_eq.trans hornFullTuple1_attrB.symm
    · exact hc_eq.trans hornFullTuple1_attrC.symm
    · exact hr.trans hornFullTuple1_relR.symm
    · exact hq_eq.trans hornFullTuple1_relQ.symm
  | r2 =>
    refine Or.inr (Trm.ext fun x ↦ ?_)
    have ha_eq : (t.app attrA : ValA) = .a' := by
      have hRA : rowRToA (t.app relR) = t.app attrA := t.naturality relR_le_attrA
      rw [hr] at hRA; exact hRA.symm
    rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
    · exact ha_eq.trans hornFullTuple2_attrA.symm
    · exact hb_eq.trans hornFullTuple2_attrB.symm
    · exact hc_eq.trans hornFullTuple2_attrC.symm
    · exact hr.trans hornFullTuple2_relR.symm
    · exact hq_eq.trans hornFullTuple2_relQ.symm

/-- `Trm hornInstance` is equivalent to `Bool`. -/
@[expose] def hornTrmEquiv : Trm hornInstance ≃ Bool where
  toFun t := match (t.app attrA : ValA) with | .a => true | .a' => false
  invFun b := if b then hornFullTuple1 else hornFullTuple2
  left_inv t := by
    rcases hornInstance_trm_eq_iff t with rfl | rfl
    · change (if (match (hornFullTuple1.app attrA : ValA) with | .a => true | .a' => false) = true
          then hornFullTuple1 else hornFullTuple2) = hornFullTuple1
      rw [hornFullTuple1_attrA]; rfl
    · change (if (match (hornFullTuple2.app attrA : ValA) with | .a => true | .a' => false) = true
          then hornFullTuple1 else hornFullTuple2) = hornFullTuple2
      rw [hornFullTuple2_attrA]; rfl
  right_inv
    | true => by
        change (match (hornFullTuple1.app attrA : ValA) with | .a => true | .a' => false) = true
        rw [hornFullTuple1_attrA]
    | false => by
        change (match (hornFullTuple2.app attrA : ValA) with | .a => true | .a' => false) = false
        rw [hornFullTuple2_attrA]

/-- `hornInstance` has precisely `2` full tuples. -/
theorem ncard_trm_hornInstance : Nat.card (Trm hornInstance) = 2 := by
  rw [Nat.card_congr hornTrmEquiv, nat_card_bool_eq]

private def elementsHornAttrToFun : (x : HornObj) → HornCarrier x → (ValA ⊕ ValB ⊕ ValC)
  | .attrA, v => Sum.inl v
  | .attrB, v => Sum.inr (Sum.inl v)
  | .attrC, v => Sum.inr (Sum.inr v)
  | .relR, _ | .relQ, _ => Sum.inl .a

private def elementsHornRelToFun : (x : HornObj) → HornCarrier x → (RowR ⊕ RowQ)
  | .relR, v => Sum.inl v
  | .relQ, v => Sum.inr v
  | .attrA, _ | .attrB, _ | .attrC, _ => Sum.inl .r1

private def elementsHornAttrFromFun :
    (ValA ⊕ ValB ⊕ ValC) → (dimLevel (elementsSchema hornInstance) 0 : Type)
  | Sum.inl v => ⟨SchemaElem.mk' (F := hornInstance.obj) attrA
      (show hornInstance.obj.obj attrA from v), by
      rw [dimLevel_elementsSchema, Set.mem_ofPred_eq, SchemaElem.mk'_obj,
        mem_dimLevel_zero_hornSchema]; exact Or.inl rfl⟩
  | Sum.inr (Sum.inl v) => ⟨SchemaElem.mk' (F := hornInstance.obj) attrB
      (show hornInstance.obj.obj attrB from v), by
      rw [dimLevel_elementsSchema, Set.mem_ofPred_eq, SchemaElem.mk'_obj,
        mem_dimLevel_zero_hornSchema]; exact Or.inr (Or.inl rfl)⟩
  | Sum.inr (Sum.inr v) => ⟨SchemaElem.mk' (F := hornInstance.obj) attrC
      (show hornInstance.obj.obj attrC from v), by
      rw [dimLevel_elementsSchema, Set.mem_ofPred_eq, SchemaElem.mk'_obj,
        mem_dimLevel_zero_hornSchema]; exact Or.inr (Or.inr rfl)⟩

private def elementsHornRelFromFun :
    (RowR ⊕ RowQ) → (dimLevel (elementsSchema hornInstance) 1 : Type)
  | Sum.inl v => ⟨SchemaElem.mk' (F := hornInstance.obj) relR
      (show hornInstance.obj.obj relR from v), by
      rw [dimLevel_elementsSchema, Set.mem_ofPred_eq, SchemaElem.mk'_obj,
        mem_dimLevel_one_hornSchema]; exact Or.inl rfl⟩
  | Sum.inr v => ⟨SchemaElem.mk' (F := hornInstance.obj) relQ
      (show hornInstance.obj.obj relQ from v), by
      rw [dimLevel_elementsSchema, Set.mem_ofPred_eq, SchemaElem.mk'_obj,
        mem_dimLevel_one_hornSchema]; exact Or.inr rfl⟩

private def elementsHornAttrEquiv :
    (dimLevel (elementsSchema hornInstance) 0 : Type) ≃ (ValA ⊕ ValB ⊕ ValC) where
  toFun e := elementsHornAttrToFun (hornOrderIsoHornObj e.1.obj) e.1.val
  invFun := elementsHornAttrFromFun
  left_inv e := by
    rcases e with ⟨e, he⟩
    have hx : e.obj ∈ dimLevel hornSchema 0 := by simpa [dimLevel_elementsSchema] using he
    rw [mem_dimLevel_zero_hornSchema] at hx
    have hstep : ∀ {x : hornSchema} (v : hornInstance.obj.obj x)
        (hx : x = attrA ∨ x = attrB ∨ x = attrC),
        (elementsHornAttrFromFun (elementsHornAttrToFun (hornOrderIsoHornObj x) v)).1 =
          SchemaElem.mk' x v := by
      rintro x v (rfl | rfl | rfl) <;> rfl
    exact Subtype.ext ((hstep e.val hx).trans (SchemaElem.mk'_obj_val e))
  right_inv | Sum.inl _ | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl

private def elementsHornRelEquiv :
    (dimLevel (elementsSchema hornInstance) 1 : Type) ≃ (RowR ⊕ RowQ) where
  toFun e := elementsHornRelToFun (hornOrderIsoHornObj e.1.obj) e.1.val
  invFun := elementsHornRelFromFun
  left_inv e := by
    rcases e with ⟨e, he⟩
    have hx : e.obj ∈ dimLevel hornSchema 1 := by simpa [dimLevel_elementsSchema] using he
    rw [mem_dimLevel_one_hornSchema] at hx
    have hstep : ∀ {x : hornSchema} (v : hornInstance.obj.obj x) (hx : x = relR ∨ x = relQ),
        (elementsHornRelFromFun (elementsHornRelToFun (hornOrderIsoHornObj x) v)).1 =
          SchemaElem.mk' x v := by
      rintro x v (rfl | rfl) <;> rfl
    exact Subtype.ext ((hstep e.val hx).trans (SchemaElem.mk'_obj_val e))
  right_inv | Sum.inl _ | Sum.inr _ => rfl

/-- The induced schema `elementsSchema hornInstance` has `6` attributes. -/
theorem ncard_dimLevel_zero_elements_hornInstance :
    (dimLevel (elementsSchema hornInstance) 0).ncard = 6 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr elementsHornAttrEquiv, Nat.card_sum, Nat.card_sum,
    Nat.card_congr ValA.equivBool, Nat.card_congr ValB.equivBool, Nat.card_congr ValC.equivBool,
    nat_card_bool_eq]

/-- The induced schema `elementsSchema hornInstance` has `4` binary relations. -/
theorem ncard_dimLevel_one_elements_hornInstance :
    (dimLevel (elementsSchema hornInstance) 1).ncard = 4 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr elementsHornRelEquiv, Nat.card_sum,
    Nat.card_congr RowR.equivBool, Nat.card_congr RowQ.equivBool, nat_card_bool_eq]

/-- The induced schema `elementsSchema hornInstance` has no relations of dimension `≥ 2`. -/
theorem dimLevel_ge_two_elements_hornInstance {n : ℕ} (hn : 2 ≤ n) :
    dimLevel (elementsSchema hornInstance) n = ∅ := by
  rw [dimLevel_elementsSchema, dimLevel_ge_two_hornSchema hn]; ext e; simp

/-! ### 3. The 2-simplex example `delta2ExampleInstance` and display inclusion (Items 2–3) -/

/-- Rows of `J({0, 2}) = {(a, c), (a', c)}` in Section 2.2.1 Item 2. -/
inductive Row02 : Type | ac | a'c deriving DecidableEq
/-- Canonical equivalence `Row02 ≃ Bool`. -/
@[expose] def Row02.equivBool : Row02 ≃ Bool where
  toFun := fun | .ac => true | .a'c => false
  invFun := fun | true => .ac | false => .a'c
  left_inv := fun | .ac => rfl | .a'c => rfl
  right_inv := fun | true => rfl | false => rfl
instance : Fintype Row02 := Fintype.ofEquiv Bool Row02.equivBool.symm

/-- Unique row of `J({0, 1, 2}) = {(a, b, c)}` in Section 2.2.1 Item 2. -/
inductive Row012 : Type | abc deriving DecidableEq
instance : Fintype Row012 :=
  Fintype.ofEquiv Unit
    { toFun := fun _ ↦ .abc, invFun := fun _ ↦ (),
      left_inv := fun _ ↦ rfl, right_inv := fun | .abc => rfl }

/-- Inductive enumeration of the seven nonempty faces of `simplexSchema 2`. -/
inductive Delta2Face : Type | f0 | f1 | f2 | f01 | f02 | f12 | f012 deriving DecidableEq

/-- Underlying finset of `Delta2Face`. -/
@[expose] def Delta2Face.toFinset : Delta2Face → Finset (Fin 3)
  | .f0 => {0} | .f1 => {1} | .f2 => {2}
  | .f01 => {0, 1} | .f02 => {0, 2} | .f12 => {1, 2} | .f012 => {0, 1, 2}

/-- Decidable Boolean relation encoding the partial order on `Delta2Face`. -/
@[expose] def Delta2Face.leBool : Delta2Face → Delta2Face → Bool
  | x, y =>
    x == y || match x, y with
      | .f01, .f0 | .f01, .f1 | .f02, .f0 | .f02, .f2 | .f12, .f1 | .f12, .f2 => true
      | .f012, _ => true | _, _ => false

theorem delta2Face_leBool_iff (x y : Delta2Face) :
    x.leBool y = true ↔ y.toFinset ⊆ x.toFinset := by cases x <;> cases y <;> decide

/-- `Delta2Face.toFinset` is injective. -/
theorem delta2Face_toFinset_inj : Function.Injective Delta2Face.toFinset
  | .f0, .f0, _ | .f1, .f1, _ | .f2, .f2, _ | .f01, .f01, _
  | .f02, .f02, _ | .f12, .f12, _ | .f012, .f012, _ => rfl

instance : PartialOrder Delta2Face where
  le x y := x.leBool y = true
  lt x y := x.leBool y = true ∧ ¬ y.leBool x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z h₁ h₂ := by rw [delta2Face_leBool_iff] at h₁ h₂ ⊢; exact h₂.trans h₁
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y h₁ h₂ := by
    rw [delta2Face_leBool_iff] at h₁ h₂; exact delta2Face_toFinset_inj (h₂.antisymm h₁)

instance : DecidableRel (· ≤ · : Delta2Face → Delta2Face → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true))

/-- Classify an element of `simplexSchema 2` into `Delta2Face`. -/
@[expose] def delta2FaceOf (s : simplexSchema 2) : Delta2Face :=
  match decide ((0 : Fin 3) ∈ s.1), decide ((1 : Fin 3) ∈ s.1),
      decide ((2 : Fin 3) ∈ s.1) with
  | true, false, false => .f0 | false, true, false => .f1 | false, false, true => .f2
  | true, true, false => .f01 | true, false, true => .f02 | false, true, true => .f12
  | true, true, true => .f012
  | false, false, false => .f0

/-- Underlying finset of `delta2FaceOf s` equals `s.1`. -/
theorem delta2FaceOf_toFinset (s : simplexSchema 2) :
    (delta2FaceOf s).toFinset = s.1 := by
  have hb : ∀ (b0 b1 b2 : Bool),
      decide ((0 : Fin 3) ∈ s.1) = b0 → decide ((1 : Fin 3) ∈ s.1) = b1 →
      decide ((2 : Fin 3) ∈ s.1) = b2 → (delta2FaceOf s).toFinset = s.1 := by
    intro b0 b1 b2 h0 h1 h2
    have hm0 : (0 : Fin 3) ∈ s.1 ↔ b0 = true := by rw [← h0]; simp
    have hm1 : (1 : Fin 3) ∈ s.1 ↔ b1 = true := by rw [← h1]; simp
    have hm2 : (2 : Fin 3) ∈ s.1 ↔ b2 = true := by rw [← h2]; simp
    cases b0 <;> cases b1 <;> cases b2
    · exfalso; obtain ⟨i, hi⟩ := s.2; fin_cases i
      · exact absurd (hm0.mp hi) (by decide)
      · exact absurd (hm1.mp hi) (by decide)
      · exact absurd (hm2.mp hi) (by decide)
    all_goals
      ext i; fin_cases i <;>
      simp [delta2FaceOf, Delta2Face.toFinset, hm0, hm1, hm2]
  exact hb _ _ _ rfl rfl rfl

/-- Order isomorphism between `simplexSchema 2` and `Delta2Face`. -/
@[expose] def delta2OrderIso : simplexSchema 2 ≃o Delta2Face where
  toFun := delta2FaceOf
  invFun x := ⟨x.toFinset, by cases x <;> decide⟩
  left_inv s := Subtype.ext (delta2FaceOf_toFinset s)
  right_inv x := by cases x <;> rfl
  map_rel_iff' {s t} := by
    change (delta2FaceOf s).leBool (delta2FaceOf t) = true ↔ t.1 ⊆ s.1
    rw [delta2Face_leBool_iff, delta2FaceOf_toFinset s, delta2FaceOf_toFinset t]

/-- Face `{0}` of `simplexSchema 2`. -/
@[expose] def s0 : simplexSchema 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
/-- Face `{1}` of `simplexSchema 2`. -/
@[expose] def s1 : simplexSchema 2 := ⟨{1}, Finset.singleton_nonempty 1⟩
/-- Face `{2}` of `simplexSchema 2`. -/
@[expose] def s2 : simplexSchema 2 := ⟨{2}, Finset.singleton_nonempty 2⟩
/-- Face `{0, 1}` of `simplexSchema 2`. -/
@[expose] def s01 : simplexSchema 2 := ⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩
/-- Face `{0, 2}` of `simplexSchema 2`. -/
@[expose] def s02 : simplexSchema 2 := ⟨{0, 2}, Finset.insert_nonempty 0 {2}⟩
/-- Face `{1, 2}` of `simplexSchema 2`. -/
@[expose] def s12 : simplexSchema 2 := ⟨{1, 2}, Finset.insert_nonempty 1 {2}⟩
/-- Face `{0, 1, 2}` of `simplexSchema 2`. -/
@[expose] def s012 : simplexSchema 2 := ⟨{0, 1, 2}, Finset.insert_nonempty 0 {1, 2}⟩

@[simp] theorem delta2OrderIso_s0 : delta2OrderIso s0 = .f0 := rfl
@[simp] theorem delta2OrderIso_s1 : delta2OrderIso s1 = .f1 := rfl
@[simp] theorem delta2OrderIso_s2 : delta2OrderIso s2 = .f2 := rfl
@[simp] theorem delta2OrderIso_s01 : delta2OrderIso s01 = .f01 := rfl
@[simp] theorem delta2OrderIso_s02 : delta2OrderIso s02 = .f02 := rfl
@[simp] theorem delta2OrderIso_s12 : delta2OrderIso s12 = .f12 := rfl
@[simp] theorem delta2OrderIso_s012 : delta2OrderIso s012 = .f012 := rfl

/-- Carrier family of `delta2ExampleInstance` indexed by `Delta2Face`. -/
@[expose] def Delta2Carrier : Delta2Face → Type
  | .f0 => ValA | .f1 => ValB | .f2 => ValC
  | .f01 => RowR | .f02 => Row02 | .f12 => RowQ | .f012 => Row012

instance (x : Delta2Face) : Fintype (Delta2Carrier x) := by
  cases x <;> dsimp [Delta2Carrier] <;> infer_instance

instance (x : Delta2Face) : DecidableEq (Delta2Carrier x) := by
  cases x <;> dsimp [Delta2Carrier] <;> infer_instance

/-- Underlying raw projection map for `delta2ExampleInstance` over `Delta2Face`. -/
@[expose] def delta2FaceMapRaw : (x y : Delta2Face) → Delta2Carrier x → Delta2Carrier y
  | .f0, .f0, v => v | .f1, .f1, v => v | .f2, .f2, v => v
  | .f01, .f01, v => v | .f02, .f02, v => v | .f12, .f12, v => v | .f012, .f012, v => v
  | .f01, .f0, v => rowRToA v | .f01, .f1, v => rowRToB v
  | .f02, .f0, .ac => .a | .f02, .f0, .a'c => .a'
  | .f02, .f2, _ => .c
  | .f12, .f1, v => rowQToB v | .f12, .f2, v => rowQToC v
  | .f012, .f01, .abc => .r1 | .f012, .f02, .abc => .ac
  | .f012, .f12, .abc => .q1 | .f012, .f0, .abc => .a
  | .f012, .f1, .abc => .b | .f012, .f2, .abc => .c
  | _, .f0, _ => .a | _, .f1, _ => .b | _, .f2, _ => .c
  | _, .f01, _ => .r1 | _, .f02, _ => .ac | _, .f12, _ => .q1 | _, .f012, _ => .abc

/-- Projection map of `delta2ExampleInstance` indexed by `Delta2Face`. -/
@[expose]
def delta2FaceMap {x y : Delta2Face} (_ : x ≤ y) (v : Delta2Carrier x) : Delta2Carrier y :=
  delta2FaceMapRaw x y v

/-- Identity law for `delta2FaceMap`. -/
theorem delta2FaceMap_id (x : Delta2Face) (h : x ≤ x) (v : Delta2Carrier x) :
    delta2FaceMap h v = v := by
  cases x <;> cases v <;> rfl

/-- Composition law for `delta2FaceMap`. -/
theorem delta2FaceMap_comp {x y z : Delta2Face} (h₁ : x ≤ y) (h₂ : y ≤ z)
    (v : Delta2Carrier x) :
    delta2FaceMap (h₁.trans h₂) v = delta2FaceMap h₂ (delta2FaceMap h₁ v) := by
  cases x <;> cases y <;> cases z <;>
    first | exact absurd h₁ (by decide) | exact absurd h₂ (by decide) | (cases v <;> rfl)

private def delta2VertexFace : Fin 3 → Delta2Face | 0 => .f0 | 1 => .f1 | 2 => .f2

private theorem delta2VertexFace_eq (i : Fin 3) :
    delta2VertexFace i = delta2OrderIso (⟨{i}, Finset.singleton_nonempty i⟩ : simplexSchema 2) := by
  fin_cases i <;> rfl

/-- Attribute-separation lemma for `delta2ExampleInstance`. -/
theorem delta2Face_sep (x : Delta2Face) (a b : Delta2Carrier x)
    (hab : ∀ i : Fin 3, ∀ hi : i ∈ x.toFinset,
      delta2FaceMap (show x ≤ delta2OrderIso (⟨{i}, Finset.singleton_nonempty i⟩ : simplexSchema 2)
        by
          change x.leBool (delta2OrderIso _) = true
          rw [delta2Face_leBool_iff, ← delta2VertexFace_eq]
          fin_cases i <;> simpa [delta2VertexFace, Delta2Face.toFinset] using hi) a =
      delta2FaceMap (show x ≤ delta2OrderIso (⟨{i}, Finset.singleton_nonempty i⟩ : simplexSchema 2)
        by
          change x.leBool (delta2OrderIso _) = true
          rw [delta2Face_leBool_iff, ← delta2VertexFace_eq]
          fin_cases i <;> simpa [delta2VertexFace, Delta2Face.toFinset] using hi) b) :
    a = b := by
  cases x with
  | f0 => exact hab 0 (by decide)
  | f1 => exact hab 1 (by decide)
  | f2 => exact hab 2 (by decide)
  | f01 =>
    have h0 := hab 0 (by decide)
    change delta2FaceMapRaw .f01 .f0 a = delta2FaceMapRaw .f01 .f0 b at h0
    cases a <;> cases b <;> first | rfl | cases h0
  | f02 =>
    have h0 := hab 0 (by decide)
    change delta2FaceMapRaw .f02 .f0 a = delta2FaceMapRaw .f02 .f0 b at h0
    cases a <;> cases b <;> first | rfl | cases h0
  | f12 =>
    have h1 := hab 1 (by decide)
    change delta2FaceMapRaw .f12 .f1 a = delta2FaceMapRaw .f12 .f1 b at h1
    cases a <;> cases b <;> first | rfl | cases h1
  | f012 => cases a; cases b; rfl

/-- The relational instance `J : RelCat (simplexSchema 2)` from Section 2.2.1 Item 2. -/
@[expose] def delta2ExampleInstance : RelCat (simplexSchema 2) :=
  RelCat.mk
    { obj := fun s ↦ FintypeCat.of (Delta2Carrier (delta2OrderIso s))
      map := fun {s t} f ↦ FintypeCat.homMk (delta2FaceMap (delta2OrderIso.monotone f.le))
      map_id := fun s ↦ FintypeCat.hom_ext _ _ (delta2FaceMap_id _ le_rfl)
      map_comp := fun {r s t} f g ↦ FintypeCat.hom_ext _ _
        (delta2FaceMap_comp (delta2OrderIso.monotone f.le) (delta2OrderIso.monotone g.le)) }
    (fun s a b hab ↦ delta2Face_sep (delta2OrderIso s) a b fun i hi ↦ by
      have his : i ∈ s.1 := by
        rw [← delta2FaceOf_toFinset s]
        exact hi
      exact hab ⟨{i}, Finset.singleton_nonempty i⟩ (isAttr_simplexSchema_iff.mpr ⟨i, rfl⟩)
        ((simplexSchema_le_iff _ _).mpr (Finset.singleton_subset_iff.mpr his)))

@[simp, grind =] theorem delta2ExampleInstance_obj_obj (s : simplexSchema 2) :
    delta2ExampleInstance.obj.obj s = FintypeCat.of (Delta2Carrier (delta2OrderIso s)) := rfl

/-- Component values of `delta2UniqueTrm` indexed by `Delta2Face`. -/
@[expose] def delta2UniqueVal : (x : Delta2Face) → Delta2Carrier x
  | .f0 => .a | .f1 => .b | .f2 => .c
  | .f01 => .r1 | .f02 => .ac | .f12 => .q1 | .f012 => .abc

/-- Naturality of `delta2UniqueVal` along `Delta2Face` inequalities. -/
theorem delta2UniqueVal_nat {x y : Delta2Face} (h : x ≤ y) :
    delta2FaceMap h (delta2UniqueVal x) = delta2UniqueVal y := by
  cases x <;> cases y <;> first | exact absurd h (by decide) | rfl

/-- The unique full tuple `⟨a, b, c⟩` of `delta2ExampleInstance`. -/
@[expose] def delta2UniqueTrm : Trm delta2ExampleInstance :=
  Trm.mk (fun s ↦ delta2UniqueVal (delta2OrderIso s))
    fun h ↦ delta2UniqueVal_nat (delta2OrderIso.monotone h)

/-- `delta2ExampleInstance` has precisely one full tuple. -/
instance instUniqueTrmDelta2Example : Unique (Trm delta2ExampleInstance) where
  default := delta2UniqueTrm
  uniq t := by
    refine Trm.ext fun s ↦ ?_
    have hs012 : s012 ≤ s := (simplexSchema_le_iff _ _).mpr (Finset.subset_univ s.1)
    have htop : t.app s012 = delta2UniqueTrm.app s012 := by
      change (t.app s012 : Row012) = Row012.abc; cases (t.app s012 : Row012); rfl
    exact ((t.naturality hs012).symm.trans
      (congrArg (delta2ExampleInstance.obj.map (homOfLE hs012)) htop)).trans
      (delta2UniqueTrm.naturality hs012)

/-- `delta2ExampleInstance` has `Nat.card (Trm delta2ExampleInstance) = 1`. -/
theorem ncard_trm_delta2Example : Nat.card (Trm delta2ExampleInstance) = 1 :=
  Nat.card_unique

/-- Underlying map of `hornToDelta2`. -/
@[expose] def hornToDelta2Fun (x : hornSchema) : simplexSchema 2 :=
  ⟨(hornOrderIsoHornObj x).toFinset, (hornObj_toFinset_mem (hornOrderIsoHornObj x)).1⟩

/-- Schema inclusion `f : hornSchema ⟶ simplexSchema 2` sending `A ↦ {0}`, `B ↦ {1}`, `C ↦ {2}`,
`R ↦ {0, 1}`, and `Q ↦ {1, 2}` (Section 2.2.1 Item 3). -/
@[expose] def hornToDelta2 : hornSchema ⟶ simplexSchema 2 where
  toFun := hornToDelta2Fun
  monotone' _ _ h := (hornSchema_le_iff _ _).mp h
  map_attrs' x := by
    ext s
    rw [show s ∈ hornToDelta2Fun '' attrs hornSchema x ↔
        ∃ a ∈ attrs hornSchema x, hornToDelta2Fun a = s from Set.mem_image _ _ _]
    have hs_iff : s ∈ attrs (simplexSchema 2) (hornToDelta2Fun x) ↔
        ∃ i ∈ (hornOrderIsoHornObj x).toFinset, s = ⟨{i}, Finset.singleton_nonempty i⟩ := by
      rw [attrs_simplexSchema, Set.mem_ofPred_eq]
      exact ⟨fun ⟨i, hi, hsi⟩ ↦ ⟨i, hi, Subtype.ext hsi⟩,
        fun ⟨i, hi, hsi⟩ ↦ ⟨i, hi, congrArg Subtype.val hsi⟩⟩
    rw [hs_iff]; constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_attrs, isAttr_hornSchema_iff, hornSchema_le_iff] at ha
      rcases ha.1 with rfl | rfl | rfl
      · exact ⟨0, ha.2 (by simp [HornObj.toFinset]), rfl⟩
      · exact ⟨1, ha.2 (by simp [HornObj.toFinset]), rfl⟩
      · exact ⟨2, ha.2 (by simp [HornObj.toFinset]), rfl⟩
    · rintro ⟨i, hi, hs⟩
      have bad : ∀ (o : HornObj) (k : Fin 3), k ∉ o.toFinset → k ∈ o.toFinset → False :=
        fun _ _ hnk hk ↦ hnk hk
      rcases horn_cases x with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
        first
        | exact False.elim (bad _ _ (by decide) hi)
        | exact ⟨attrA, mem_attrs.mpr ⟨(isAttr_hornSchema_iff attrA).mpr (Or.inl rfl),
            (hornSchema_le_iff _ _).mpr (by decide)⟩, hs.symm⟩
        | exact ⟨attrB, mem_attrs.mpr ⟨(isAttr_hornSchema_iff attrB).mpr (Or.inr (Or.inl rfl)),
            (hornSchema_le_iff _ _).mpr (by decide)⟩, hs.symm⟩
        | exact ⟨attrC, mem_attrs.mpr ⟨(isAttr_hornSchema_iff attrC).mpr (Or.inr (Or.inr rfl)),
            (hornSchema_le_iff _ _).mpr (by decide)⟩, hs.symm⟩

@[simp, grind =] theorem hornToDelta2_apply_val (x : hornSchema) :
    (hornToDelta2 x).1 = (hornOrderIsoHornObj x).toFinset := rfl
@[simp] theorem hornToDelta2_attrA : hornToDelta2 attrA = s0 := Subtype.ext (by decide)
@[simp] theorem hornToDelta2_attrB : hornToDelta2 attrB = s1 := Subtype.ext (by decide)
@[simp] theorem hornToDelta2_attrC : hornToDelta2 attrC = s2 := Subtype.ext (by decide)
@[simp] theorem hornToDelta2_relR : hornToDelta2 relR = s01 := Subtype.ext (by decide)
@[simp] theorem hornToDelta2_relQ : hornToDelta2 relQ = s12 := Subtype.ext (by decide)

/-- The inclusion `hornToDelta2 : hornSchema ⟶ simplexSchema 2` is a display morphism. -/
theorem isDisplay_hornToDelta2 : IsDisplay hornToDelta2 := by
  rw [isDisplay_iff]; intro x
  rw [ncard_attrs_simplexSchema, hornToDelta2_apply_val, attrs_hornSchema_ncard]

/-- Carrier equality identifying `Delta2Carrier (delta2OrderIso (hornToDelta2 x))` with
`HornCarrier (hornOrderIsoHornObj x)`. -/
theorem delta2_hornToDelta2_carrier_eq (x : hornSchema) :
    Delta2Carrier (delta2OrderIso (hornToDelta2 x)) = HornCarrier (hornOrderIsoHornObj x) := by
  rcases horn_cases x with rfl | rfl | rfl | rfl | rfl
  · change Delta2Carrier (delta2OrderIso (hornToDelta2 attrA)) = ValA
    rw [hornToDelta2_attrA, delta2OrderIso_s0]; rfl
  · change Delta2Carrier (delta2OrderIso (hornToDelta2 attrB)) = ValB
    rw [hornToDelta2_attrB, delta2OrderIso_s1]; rfl
  · change Delta2Carrier (delta2OrderIso (hornToDelta2 attrC)) = ValC
    rw [hornToDelta2_attrC, delta2OrderIso_s2]; rfl
  · change Delta2Carrier (delta2OrderIso (hornToDelta2 relR)) = RowR
    rw [hornToDelta2_relR, delta2OrderIso_s01]; rfl
  · change Delta2Carrier (delta2OrderIso (hornToDelta2 relQ)) = RowQ
    rw [hornToDelta2_relQ, delta2OrderIso_s12]; rfl

/-- Component equivalence between `(substInstance hornToDelta2 delta2ExampleInstance).obj.obj x`
and `hornInstance.obj.obj x`. -/
@[expose] def hornDelta2FaceEquiv (x : hornSchema) :
    ((substInstance hornToDelta2 delta2ExampleInstance).obj.obj x : Type) ≃
      (hornInstance.obj.obj x : Type) :=
  Equiv.cast (delta2_hornToDelta2_carrier_eq x)

private theorem delta2_hornToDelta2_attrA : delta2OrderIso (hornToDelta2 attrA) = .f0 :=
  (congrArg delta2OrderIso hornToDelta2_attrA).trans delta2OrderIso_s0
private theorem delta2_hornToDelta2_attrB : delta2OrderIso (hornToDelta2 attrB) = .f1 :=
  (congrArg delta2OrderIso hornToDelta2_attrB).trans delta2OrderIso_s1
private theorem delta2_hornToDelta2_attrC : delta2OrderIso (hornToDelta2 attrC) = .f2 :=
  (congrArg delta2OrderIso hornToDelta2_attrC).trans delta2OrderIso_s2
private theorem delta2_hornToDelta2_relR : delta2OrderIso (hornToDelta2 relR) = .f01 :=
  (congrArg delta2OrderIso hornToDelta2_relR).trans delta2OrderIso_s01
private theorem delta2_hornToDelta2_relQ : delta2OrderIso (hornToDelta2 relQ) = .f12 :=
  (congrArg delta2OrderIso hornToDelta2_relQ).trans delta2OrderIso_s12

/-- Restricting `delta2ExampleInstance` along `hornToDelta2` recovers `hornInstance` up to
canonical isomorphism (`I ≅ J[f]`, Section 2.2.1 Item 3). -/
@[expose] def substDelta2ExampleIsoHorn :
    substInstance hornToDelta2 delta2ExampleInstance ≅ hornInstance :=
  RelCat.isoMk <| NatIso.ofComponents
    (fun x ↦ FintypeCat.equivEquivIso (hornDelta2FaceEquiv x))
    fun {x y} f ↦ FintypeCat.hom_ext _ _ fun v ↦ by
      let delta2OfHorn : HornObj → Delta2Face
        | .attrA => .f0 | .attrB => .f1 | .attrC => .f2 | .relR => .f01 | .relQ => .f12
      have hdelta2 : ∀ z : hornSchema,
          delta2OrderIso (hornToDelta2 z) = delta2OfHorn (hornOrderIsoHornObj z) := by
        intro z; rcases horn_cases z with rfl | rfl | rfl | rfl | rfl
        · exact delta2_hornToDelta2_attrA
        · exact delta2_hornToDelta2_attrB
        · exact delta2_hornToDelta2_attrC
        · exact delta2_hornToDelta2_relR
        · exact delta2_hornToDelta2_relQ
      have hc : ∀ o : HornObj, Delta2Carrier (delta2OfHorn o) = HornCarrier o := by
        intro o; cases o <;> rfl
      have hmap : ∀ (o₁ o₂ : HornObj),
          (o₁ = .attrA ∧ o₂ = .attrA ∨ o₁ = .attrB ∧ o₂ = .attrB ∨
           o₁ = .attrC ∧ o₂ = .attrC ∨ o₁ = .relR ∧ o₂ = .relR ∨
           o₁ = .relR ∧ o₂ = .attrA ∨ o₁ = .relR ∧ o₂ = .attrB ∨
           o₁ = .relQ ∧ o₂ = .relQ ∨ o₁ = .relQ ∧ o₂ = .attrB ∨
           o₁ = .relQ ∧ o₂ = .attrC) →
          ∀ u : Delta2Carrier (delta2OfHorn o₁),
            cast (hc o₂) (delta2FaceMapRaw (delta2OfHorn o₁) (delta2OfHorn o₂) u) =
              hornMapRaw o₁ o₂ (cast (hc o₁) u) := by
        rintro o₁ o₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) u <;> cases u <;> rfl
      have hle : hornOrderIsoHornObj x = .attrA ∧ hornOrderIsoHornObj y = .attrA ∨
          hornOrderIsoHornObj x = .attrB ∧ hornOrderIsoHornObj y = .attrB ∨
          hornOrderIsoHornObj x = .attrC ∧ hornOrderIsoHornObj y = .attrC ∨
          hornOrderIsoHornObj x = .relR ∧ hornOrderIsoHornObj y = .relR ∨
          hornOrderIsoHornObj x = .relR ∧ hornOrderIsoHornObj y = .attrA ∨
          hornOrderIsoHornObj x = .relR ∧ hornOrderIsoHornObj y = .attrB ∨
          hornOrderIsoHornObj x = .relQ ∧ hornOrderIsoHornObj y = .relQ ∨
          hornOrderIsoHornObj x = .relQ ∧ hornOrderIsoHornObj y = .attrB ∨
          hornOrderIsoHornObj x = .relQ ∧ hornOrderIsoHornObj y = .attrC := by
        rcases horn_cases x with rfl | rfl | rfl | rfl | rfl <;>
          rcases horn_cases y with rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd (hornOrderIsoHornObj.monotone f.le) (by
              simp only [hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_attrB,
                hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ]
              decide)
          | simp only [hornOrderIsoHornObj_attrA, hornOrderIsoHornObj_attrB,
              hornOrderIsoHornObj_attrC, hornOrderIsoHornObj_relR, hornOrderIsoHornObj_relQ,
              true_and, and_self, true_or, or_true]
      have h1 : ∀ {d₁ d₂ : Delta2Face} (hd₁ : d₁ = delta2OfHorn (hornOrderIsoHornObj x))
          (hd₂ : d₂ = delta2OfHorn (hornOrderIsoHornObj y))
          (he₁ : Delta2Carrier d₁ = HornCarrier (hornOrderIsoHornObj x))
          (he₂ : Delta2Carrier d₂ = HornCarrier (hornOrderIsoHornObj y))
          (w : Delta2Carrier d₁),
          cast he₂ (delta2FaceMapRaw d₁ d₂ w) =
            hornMapRaw (hornOrderIsoHornObj x) (hornOrderIsoHornObj y) (cast he₁ w) := by
        rintro _ _ rfl rfl he₁ he₂ w; exact hmap _ _ hle w
      exact h1 (hdelta2 x) (hdelta2 y)
        (delta2_hornToDelta2_carrier_eq x) (delta2_hornToDelta2_carrier_eq y) v

end Papers.arxiv_1406_6268.Examples
