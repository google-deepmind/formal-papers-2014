module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.TypedFinSet

/-!
# Wiring Diagrams: Boxes, Components, and Composition

This module formalizes the category `WiringBox C` of `C`-typed boxes and wiring diagrams, the
decomposition of a wiring diagram into its component morphisms `(inMap, outMap)`, construction from
components, componentwise extensionality, identity and composition of wiring diagrams, and the
associativity diagram for composition.

## Main declarations

* `Papers.arxiv_1408_1598.WiringBox`: `C`-typed boxes `(X^in, X^out)` of input and output ports.
* `Papers.arxiv_1408_1598.WiringDiagram`,
  `Papers.arxiv_1408_1598.WiringDiagram.noPassingWires_iff_disjoint`,
  `Papers.arxiv_1408_1598.WiringDiagram.Wire`: wiring diagrams as typed bijections
  `X^in + Y^out ≅ X^out + Y^in` satisfying the no-passing-wires condition, together with wires.
* `Papers.arxiv_1408_1598.WiringDiagram.inMap`,
  `Papers.arxiv_1408_1598.WiringDiagram.outMapFun`,
  `Papers.arxiv_1408_1598.WiringDiagram.outMap`,
  `Papers.arxiv_1408_1598.WiringDiagram.mkOfComponents`,
  `Papers.arxiv_1408_1598.WiringDiagram.ext_components`: decomposition into `(φ^in, φ^out)`,
  construction from components, and componentwise extensionality.
* `Papers.arxiv_1408_1598.WiringDiagram.id`,
  `Papers.arxiv_1408_1598.WiringDiagram.compInMap`,
  `Papers.arxiv_1408_1598.WiringDiagram.compOutMap`,
  `Papers.arxiv_1408_1598.WiringDiagram.comp`,
  `Papers.arxiv_1408_1598.WiringDiagram.comp_inMap_assoc_diagram`,
  `Papers.arxiv_1408_1598.WiringDiagram.prop_comp_associativity`,
  `Papers.arxiv_1408_1598.WiringDiagram.instCategory`: identity and composition of wiring
  diagrams, associativity, and category structure.
* `Papers.arxiv_1408_1598.WiringDiagram.id_inMap`,
  `Papers.arxiv_1408_1598.WiringDiagram.id_outMap`,
  `Papers.arxiv_1408_1598.WiringDiagram.comp_inMap`,
  `Papers.arxiv_1408_1598.WiringDiagram.comp_outMap`: `@[simp]` component formulas for
  identities and composites.

## Source correspondence

Corresponds to Section 3.1 of `main.tex` (`arXiv:1408.1598`):

* Definition 3.1: `Papers.arxiv_1408_1598.WiringBox`,
  `Papers.arxiv_1408_1598.WiringDiagram`,
  `Papers.arxiv_1408_1598.WiringDiagram.inMap`,
  `Papers.arxiv_1408_1598.WiringDiagram.outMap`,
  `Papers.arxiv_1408_1598.WiringDiagram.Wire`,
  `Papers.arxiv_1408_1598.WiringDiagram.id`,
  `Papers.arxiv_1408_1598.WiringDiagram.comp`.
* Proposition 3.11, Eq. (6):
  `Papers.arxiv_1408_1598.WiringDiagram.comp_inMap_assoc_diagram`,
  `Papers.arxiv_1408_1598.WiringDiagram.prop_comp_associativity`,
  `Papers.arxiv_1408_1598.WiringDiagram.instCategory`.
-/

@[expose] public section

namespace Papers.arxiv_1408_1598

open CategoryTheory MonoidalCategory

universe u

/-! ### Section 3.1: Boxes, wiring diagrams, and composition -/

/-- A `C`-typed box `X = (X^in, X^out)` consisting of typed finite sets of input and output
ports. -/
@[ext]
structure WiringBox (C : Type u) : Type (max u 1) where
  /-- The typed finite set of input ports `X^in`. -/
  input : TypedFinSet C
  /-- The typed finite set of output ports `X^out`. -/
  output : TypedFinSet C

/-- A wiring diagram `X ⟶ Y` between `C`-typed boxes is a typed bijection
`X^in + Y^out ≅ X^out + Y^in` satisfying the no-passing-wires condition. -/
@[ext]
structure WiringDiagram {C : Type u} (X Y : WiringBox C) : Type where
  /-- The underlying typed bijection `X.input + Y.output ≅ X.output + Y.input`. -/
  toIso : X.input.sum Y.output ≅ X.output.sum Y.input
  /-- No-passing-wires condition: every output port of `Y` maps into `X.output`. -/
  noPassingWires :
    ∀ y : Y.output.carrier, ∃ x : X.output.carrier, toIso.hom.toFun (Sum.inr y) = Sum.inl x

namespace WiringDiagram

section Category

variable {C : Type u}

/-- The no-passing-wires condition is equivalent to the image of `Y.output` being disjoint from
`Y.input`. -/
theorem noPassingWires_iff_disjoint {X Y : WiringBox C}
    (f : X.input.sum Y.output ⟶ X.output.sum Y.input) :
    (∀ y : Y.output.carrier, ∃ x : X.output.carrier, f.toFun (Sum.inr y) = Sum.inl x) ↔
      (∀ (y : Y.output.carrier) (y' : Y.input.carrier), f.toFun (Sum.inr y) ≠ Sum.inr y') := by
  constructor
  · intro h y y' hy
    obtain ⟨x, hx⟩ := h y
    rw [hx] at hy
    cases hy
  · intro h y
    cases hval : f.toFun (Sum.inr y) with
    | inl x => exact ⟨x, rfl⟩
    | inr y' => exact False.elim (h y y' hval)

/-- No output port of `Y` maps into an input port of `Y`. -/
lemma noPassingWires_ne_inr {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    (y : Y.output.carrier) (y' : Y.input.carrier) :
    Φ.toIso.hom.toFun (Sum.inr y) ≠ Sum.inr y' :=
  (noPassingWires_iff_disjoint Φ.toIso.hom).1 Φ.noPassingWires y y'

/-- A wire in `Φ : WiringDiagram X Y` is a pair `(a, b)` connected by `Φ.toIso.hom`. -/
def Wire {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    (a : (X.input.sum Y.output).carrier) (b : (X.output.sum Y.input).carrier) : Prop :=
  Φ.toIso.hom.toFun a = b

/-- The input component `φ^in : X.input ⟶ X.output + Y.input` of a wiring diagram. -/
def inMap {X Y : WiringBox C} (Φ : WiringDiagram X Y) :
    X.input ⟶ X.output.sum Y.input :=
  TypedFinSet.inl X.input Y.output ≫ Φ.toIso.hom

/-- Definitional formula for `inMap`. -/
theorem inMap_def {X Y : WiringBox C} (Φ : WiringDiagram X Y) :
    Φ.inMap = TypedFinSet.inl X.input Y.output ≫ Φ.toIso.hom := rfl

@[simp]
lemma inMap_toFun {X Y : WiringBox C} (Φ : WiringDiagram X Y) :
    Φ.inMap.toFun = fun a ↦ Φ.toIso.hom.toFun (Sum.inl a) := rfl

/-- Underlying computable function of the output component `φ^out : Y.output ⟶ X.output`. -/
def outMapFun {X Y : WiringBox C} (Φ : WiringDiagram X Y) (y : Y.output.carrier) :
    X.output.carrier :=
  match h : Φ.toIso.hom.toFun (Sum.inr y) with
  | .inl x => x
  | .inr y' => False.elim (Φ.noPassingWires_ne_inr y y' h)

/-- Embedding `Φ.outMapFun y` back into `X.output + Y.input` recovers `Φ.toIso.hom (inr y)`. -/
lemma inl_outMapFun {X Y : WiringBox C} (Φ : WiringDiagram X Y) (y : Y.output.carrier) :
    Sum.inl (Φ.outMapFun y) = Φ.toIso.hom.toFun (Sum.inr y) := by
  dsimp only [outMapFun]
  split
  · rename_i x hx; exact hx.symm
  · rename_i y' hy'; exact False.elim (Φ.noPassingWires_ne_inr y y' hy')

/-- Characterization of `Φ.outMapFun y` from an explicit `Sum.inl` witness. -/
lemma outMapFun_eq_of_eq_inl {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    {y : Y.output.carrier} {x : X.output.carrier}
    (h : Φ.toIso.hom.toFun (Sum.inr y) = Sum.inl x) :
    Φ.outMapFun y = x :=
  Sum.inl.inj ((Φ.inl_outMapFun y).trans h)

/-- Typing compatibility of `Φ.outMapFun`. -/
lemma outMap_typing_comp {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    (y : Y.output.carrier) :
    X.output.typing (Φ.outMapFun y) = Y.output.typing y := by
  have h := Φ.toIso.hom.typing_comp (Sum.inr y)
  rw [← Φ.inl_outMapFun y] at h
  exact h

/-- The output component `φ^out : Y.output ⟶ X.output` of a wiring diagram. -/
def outMap {X Y : WiringBox C} (Φ : WiringDiagram X Y) : Y.output ⟶ X.output :=
  ⟨Φ.outMapFun, Φ.outMap_typing_comp⟩

@[simp]
lemma outMap_toFun {X Y : WiringBox C} (Φ : WiringDiagram X Y) :
    Φ.outMap.toFun = Φ.outMapFun := rfl

/-- Characterization of `Φ.outMap.toFun y` from an explicit `Sum.inl` witness. -/
lemma outMap_toFun_eq_of_eq_inl {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    {y : Y.output.carrier} {x : X.output.carrier}
    (h : Φ.toIso.hom.toFun (Sum.inr y) = Sum.inl x) : Φ.outMap.toFun y = x :=
  Φ.outMapFun_eq_of_eq_inl h

/-- Composing `Φ.outMap` with `inl` recovers the restriction of `Φ.toIso.hom` to `Y.output`. -/
@[reassoc]
theorem outMap_comp_inl {X Y : WiringBox C} (Φ : WiringDiagram X Y) :
    Φ.outMap ≫ TypedFinSet.inl X.output Y.input =
      TypedFinSet.inr X.input Y.output ≫ Φ.toIso.hom := by
  ext y; exact Φ.inl_outMapFun y

/-- A wiring diagram's underlying typed bijection is the copairing of `inMap` and `outMap`. -/
@[simp]
theorem sumDesc_inMap_outMap {X Y : WiringBox C} (Φ : WiringDiagram X Y) :
    TypedFinSet.sumDesc Φ.inMap (Φ.outMap ≫ TypedFinSet.inl X.output Y.input) =
      Φ.toIso.hom := by
  ext (a | y) <;> [rfl; exact Φ.inl_outMapFun y]

/-- Construct a wiring diagram from components `(inMap, outMap)` whose copairing is a typed
bijection. -/
noncomputable def mkOfComponents {X Y : WiringBox C}
    (inMap : X.input ⟶ X.output.sum Y.input) (outMap : Y.output ⟶ X.output)
    (hbij : TypedFinSet.IsTypedBijection
      (TypedFinSet.sumDesc inMap (outMap ≫ TypedFinSet.inl X.output Y.input))) :
    WiringDiagram X Y where
  toIso :=
    let _ : IsIso (TypedFinSet.sumDesc inMap (outMap ≫ TypedFinSet.inl X.output Y.input)) :=
      (TypedFinSet.isIso_iff_isTypedBijection _).2 hbij
    asIso (TypedFinSet.sumDesc inMap (outMap ≫ TypedFinSet.inl X.output Y.input))
  noPassingWires y := ⟨outMap.toFun y, rfl⟩

@[simp]
lemma mkOfComponents_toIso_hom {X Y : WiringBox C}
    (inMap : X.input ⟶ X.output.sum Y.input) (outMap : Y.output ⟶ X.output)
    (hbij : TypedFinSet.IsTypedBijection
      (TypedFinSet.sumDesc inMap (outMap ≫ TypedFinSet.inl X.output Y.input))) :
    (mkOfComponents inMap outMap hbij).toIso.hom =
      TypedFinSet.sumDesc inMap (outMap ≫ TypedFinSet.inl X.output Y.input) := rfl

@[simp]
lemma mkOfComponents_inMap {X Y : WiringBox C}
    (inMap : X.input ⟶ X.output.sum Y.input) (outMap : Y.output ⟶ X.output)
    (hbij : TypedFinSet.IsTypedBijection
      (TypedFinSet.sumDesc inMap (outMap ≫ TypedFinSet.inl X.output Y.input))) :
    (mkOfComponents inMap outMap hbij).inMap = inMap := by ext a; rfl

@[simp]
lemma mkOfComponents_outMap {X Y : WiringBox C}
    (inMap : X.input ⟶ X.output.sum Y.input) (outMap : Y.output ⟶ X.output)
    (hbij : TypedFinSet.IsTypedBijection
      (TypedFinSet.sumDesc inMap (outMap ≫ TypedFinSet.inl X.output Y.input))) :
    (mkOfComponents inMap outMap hbij).outMap = outMap := by
  ext y; exact outMap_toFun_eq_of_eq_inl _ (x := outMap.toFun y) rfl

/-- Two wiring diagrams with the same input and output components are equal. -/
theorem ext_components {X Y : WiringBox C} {Φ Ψ : WiringDiagram X Y}
    (hin : Φ.inMap = Ψ.inMap) (hout : Φ.outMap = Ψ.outMap) : Φ = Ψ := by
  apply WiringDiagram.ext; apply Iso.ext
  rw [← Φ.sumDesc_inMap_outMap, ← Ψ.sumDesc_inMap_outMap, hin, hout]

/-- Two wiring diagrams are equal if and only if their component maps `(inMap, outMap)` agree. -/
theorem ext_components_iff {X Y : WiringBox C} (Φ Ψ : WiringDiagram X Y) :
    Φ = Ψ ↔ Φ.inMap = Ψ.inMap ∧ Φ.outMap = Ψ.outMap :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hin, hout⟩ ↦ ext_components hin hout⟩

lemma toIso_hom_inv_apply {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    (p : (X.input.sum Y.output).carrier) : Φ.toIso.inv.toFun (Φ.toIso.hom.toFun p) = p :=
  congrFun (congrArg TypedFinSet.Hom.toFun Φ.toIso.hom_inv_id) p

lemma toIso_inv_hom_apply {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    (q : (X.output.sum Y.input).carrier) : Φ.toIso.hom.toFun (Φ.toIso.inv.toFun q) = q :=
  congrFun (congrArg TypedFinSet.Hom.toFun Φ.toIso.inv_hom_id) q

/-- Applying `Φ.toIso.inv` to `Sum.inl (Φ.outMap.toFun y)` returns `Sum.inr y`. -/
lemma toIso_inv_inl_outMap {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    (y : Y.output.carrier) : Φ.toIso.inv.toFun (Sum.inl (Φ.outMap.toFun y)) = Sum.inr y := by
  rw [outMap_toFun, Φ.inl_outMapFun y, Φ.toIso_hom_inv_apply]

/-- No input port of `Y` has preimage in `Y.output` under `Φ.toIso.hom`. -/
lemma toIso_inv_inr_ne_inr {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    (y' : Y.input.carrier) (y : Y.output.carrier) :
    Φ.toIso.inv.toFun (Sum.inr y') ≠ Sum.inr y := by
  intro h; have h' := congrArg Φ.toIso.hom.toFun h
  rw [Φ.toIso_inv_hom_apply] at h'; exact Φ.noPassingWires_ne_inr y y' h'.symm

/-- Preimage of an input port `y' : Y.input.carrier` under `Φ.toIso.hom`, guaranteed to lie in
`X.input.carrier` by the no-passing-wires condition. -/
def invInrFun {X Y : WiringBox C} (Φ : WiringDiagram X Y) (y' : Y.input.carrier) :
    X.input.carrier :=
  match h : Φ.toIso.inv.toFun (Sum.inr y') with
  | .inl a => a
  | .inr y => False.elim (Φ.toIso_inv_inr_ne_inr y' y h)

/-- Embedding `Φ.invInrFun y'` back into `X.input + Y.output` recovers `Φ.toIso.inv (inr y')`. -/
lemma inl_invInrFun {X Y : WiringBox C} (Φ : WiringDiagram X Y) (y' : Y.input.carrier) :
    Sum.inl (Φ.invInrFun y') = Φ.toIso.inv.toFun (Sum.inr y') := by
  dsimp only [invInrFun]; split
  · rename_i a ha; exact ha.symm
  · rename_i y hy; exact False.elim (Φ.toIso_inv_inr_ne_inr y' y hy)

/-- `Φ.inMap` sends `Φ.invInrFun y'` to `Sum.inr y'`. -/
lemma inMap_invInrFun {X Y : WiringBox C} (Φ : WiringDiagram X Y) (y' : Y.input.carrier) :
    Φ.inMap.toFun (Φ.invInrFun y') = Sum.inr y' := by
  change Φ.toIso.hom.toFun (Sum.inl (Φ.invInrFun y')) = Sum.inr y'
  rw [Φ.inl_invInrFun y', Φ.toIso_inv_hom_apply]

/-- Recovering `Φ.invInrFun y' = a` from `Φ.inMap.toFun a = Sum.inr y'`. -/
lemma invInrFun_eq_of_inMap {X Y : WiringBox C} (Φ : WiringDiagram X Y)
    {a : X.input.carrier} {y' : Y.input.carrier} (h : Φ.inMap.toFun a = Sum.inr y') :
    Φ.invInrFun y' = a := by
  apply Sum.inl.inj; rw [Φ.inl_invInrFun y']
  change Φ.toIso.hom.toFun (Sum.inl a) = Sum.inr y' at h; rw [← h, Φ.toIso_hom_inv_apply]

/-- Typing compatibility of `Φ.invInrFun`. -/
lemma invInrFun_typing {X Y : WiringBox C} (Φ : WiringDiagram X Y) (y' : Y.input.carrier) :
    X.input.typing (Φ.invInrFun y') = Y.input.typing y' := by
  have h := Φ.toIso.inv.typing_comp (Sum.inr y'); rw [← Φ.inl_invInrFun y'] at h; exact h

/-- The identity wiring diagram on a box `X`. -/
def id (X : WiringBox C) : WiringDiagram X X where
  toIso := TypedFinSet.isoOfEquiv (Equiv.sumComm X.input.carrier X.output.carrier) fun p ↦ by
    rcases p with (a | x) <;> rfl
  noPassingWires x := ⟨x, rfl⟩

/-- The input component of the composite wiring diagram `Φ ≫ Ψ`. -/
def compInMap {X Y Z : WiringBox C} (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    X.input ⟶ X.output.sum Z.input :=
  Φ.inMap ≫ TypedFinSet.sumMap (𝟙 X.output) Ψ.inMap ≫
    (α_ X.output Y.output Z.input).inv ≫
    TypedFinSet.sumMap (TypedFinSet.sumMap (𝟙 X.output) Φ.outMap) (𝟙 Z.input) ≫
    TypedFinSet.sumMap (TypedFinSet.codiag X.output) (𝟙 Z.input)

/-- Definitional formula for `compInMap`. -/
theorem compInMap_def {X Y Z : WiringBox C} (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    compInMap Φ Ψ =
      Φ.inMap ≫ TypedFinSet.sumMap (𝟙 X.output) Ψ.inMap ≫
        (α_ X.output Y.output Z.input).inv ≫
        TypedFinSet.sumMap (TypedFinSet.sumMap (𝟙 X.output) Φ.outMap) (𝟙 Z.input) ≫
        TypedFinSet.sumMap (TypedFinSet.codiag X.output) (𝟙 Z.input) := rfl

/-- The output component of the composite wiring diagram `Φ ≫ Ψ`. -/
def compOutMap {X Y Z : WiringBox C} (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    Z.output ⟶ X.output :=
  Ψ.outMap ≫ Φ.outMap

/-- Definitional formula for `compOutMap`. -/
theorem compOutMap_def {X Y Z : WiringBox C} (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    compOutMap Φ Ψ = Ψ.outMap ≫ Φ.outMap := rfl

@[simp]
lemma compInMap_toFun {X Y Z : WiringBox C} (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z)
    (a : X.input.carrier) :
    (compInMap Φ Ψ).toFun a =
      match Φ.inMap.toFun a with
      | .inl x => .inl x
      | .inr y' =>
        match Ψ.inMap.toFun y' with
        | .inl y => .inl (Φ.outMap.toFun y)
        | .inr z => .inr z := by
  dsimp only [compInMap, TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumMap_toFun,
    TypedFinSet.id_toFun, TypedFinSet.associator_inv_toFun, TypedFinSet.codiag_toFun]
  cases Φ.inMap.toFun a with
  | inl x => rfl
  | inr y' =>
    dsimp only [Sum.map_inr]
    cases Ψ.inMap.toFun y' with
    | inl y => rfl
    | inr z => rfl

/-- Underlying inverse function on carriers for the composition of two wiring diagrams. -/
def compInvFun {X Y Z : WiringBox C}
    (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    (X.output.sum Z.input).carrier → (X.input.sum Z.output).carrier
  | .inl x =>
    match Φ.toIso.inv.toFun (Sum.inl x) with
    | .inl a => .inl a
    | .inr y =>
      match Ψ.toIso.inv.toFun (Sum.inl y) with
      | .inl y' => .inl (Φ.invInrFun y')
      | .inr z => .inr z
  | .inr z => .inl (Φ.invInrFun (Ψ.invInrFun z))

/-- Typing compatibility of `compInvFun`. -/
lemma compInv_typing {X Y Z : WiringBox C}
    (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z)
    (q : (X.output.sum Z.input).carrier) :
    (X.input.sum Z.output).typing (compInvFun Φ Ψ q) = (X.output.sum Z.input).typing q := by
  rcases q with (x | z)
  · dsimp only [compInvFun]
    cases hφ : Φ.toIso.inv.toFun (Sum.inl x) with
    | inl a =>
      have ht := Φ.toIso.inv.typing_comp (Sum.inl x)
      rw [hφ] at ht; exact ht
    | inr y =>
      have htφ := Φ.toIso.inv.typing_comp (Sum.inl x)
      rw [hφ] at htφ
      dsimp only
      cases hψ : Ψ.toIso.inv.toFun (Sum.inl y) with
      | inl y' =>
        have htψ := Ψ.toIso.inv.typing_comp (Sum.inl y)
        rw [hψ] at htψ
        exact (Φ.invInrFun_typing y').trans (htψ.trans htφ)
      | inr z =>
        have htψ := Ψ.toIso.inv.typing_comp (Sum.inl y)
        rw [hψ] at htψ
        exact htψ.trans htφ
  · exact (Φ.invInrFun_typing (Ψ.invInrFun z)).trans (Ψ.invInrFun_typing z)

/-- Composition of wiring diagrams `Φ : X ⟶ Y` and `Ψ : Y ⟶ Z`. -/
def comp {X Y Z : WiringBox C} (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    WiringDiagram X Z where
  toIso :=
    { hom := TypedFinSet.sumDesc (compInMap Φ Ψ)
        (compOutMap Φ Ψ ≫ TypedFinSet.inl X.output Z.input)
      inv := ⟨compInvFun Φ Ψ, compInv_typing Φ Ψ⟩
      hom_inv_id := by
        ext u
        rcases u with (a | z)
        · dsimp only [TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumDesc_toFun,
            Sum.elim_inl, TypedFinSet.id_toFun, id_eq]
          rw [compInMap_toFun]
          cases hφ : Φ.inMap.toFun a with
          | inl x =>
            change Φ.toIso.hom.toFun (Sum.inl a) = Sum.inl x at hφ
            dsimp only [compInvFun]
            rw [show Φ.toIso.inv.toFun (Sum.inl x) = Sum.inl a from
              by rw [← hφ, Φ.toIso_hom_inv_apply]]
          | inr y' =>
            have ha := Φ.invInrFun_eq_of_inMap hφ
            cases hψ : Ψ.inMap.toFun y' with
            | inl y =>
              have hψ' : Ψ.toIso.hom.toFun (Sum.inl y') = Sum.inl y := hψ
              dsimp only [compInvFun]
              rw [hψ]
              dsimp only
              rw [Φ.toIso_inv_inl_outMap y]
              dsimp only
              rw [show Ψ.toIso.inv.toFun (Sum.inl y) = Sum.inl y' from
                by rw [← hψ', Ψ.toIso_hom_inv_apply]]
              dsimp only
              rw [ha]
            | inr z =>
              dsimp only [compInvFun]
              rw [hψ]
              dsimp only
              rw [Ψ.invInrFun_eq_of_inMap hψ, ha]
        · dsimp only [TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.sumDesc_toFun,
            Sum.elim_inr, compOutMap, TypedFinSet.inl_toFun, compInvFun, TypedFinSet.id_toFun,
            id_eq]
          rw [Φ.toIso_inv_inl_outMap (Ψ.outMap.toFun z)]
          dsimp only
          rw [Ψ.toIso_inv_inl_outMap z]
      inv_hom_id := by
        ext v
        rcases v with (x | z)
        · dsimp only [TypedFinSet.comp_toFun, Function.comp_apply, compInvFun,
            TypedFinSet.id_toFun, id_eq]
          cases hφ : Φ.toIso.inv.toFun (Sum.inl x) with
          | inl a =>
            have hin : Φ.inMap.toFun a = Sum.inl x := by
              change Φ.toIso.hom.toFun (Sum.inl a) = Sum.inl x
              rw [← hφ, Φ.toIso_inv_hom_apply]
            dsimp only [TypedFinSet.sumDesc_toFun, Sum.elim_inl]
            rw [compInMap_toFun, hin]
          | inr y =>
            have houtφ := Φ.outMap_toFun_eq_of_eq_inl (by rw [← hφ, Φ.toIso_inv_hom_apply])
            dsimp only
            cases hψ : Ψ.toIso.inv.toFun (Sum.inl y) with
            | inl y' =>
              have hinψ : Ψ.inMap.toFun y' = Sum.inl y := by
                change Ψ.toIso.hom.toFun (Sum.inl y') = Sum.inl y
                rw [← hψ, Ψ.toIso_inv_hom_apply]
              dsimp only [TypedFinSet.sumDesc_toFun, Sum.elim_inl]
              rw [compInMap_toFun, Φ.inMap_invInrFun y']
              dsimp only
              rw [hinψ]
              dsimp only
              rw [houtφ]
            | inr z =>
              have houtψ := Ψ.outMap_toFun_eq_of_eq_inl (by rw [← hψ, Ψ.toIso_inv_hom_apply])
              dsimp only [TypedFinSet.sumDesc_toFun, Sum.elim_inr, TypedFinSet.comp_toFun,
                Function.comp_apply, compOutMap, TypedFinSet.inl_toFun]
              rw [houtψ, houtφ]
        · dsimp only [TypedFinSet.comp_toFun, Function.comp_apply, compInvFun,
            TypedFinSet.sumDesc_toFun, Sum.elim_inl, TypedFinSet.id_toFun, id_eq]
          rw [compInMap_toFun, Φ.inMap_invInrFun (Ψ.invInrFun z)]
          dsimp only
          rw [Ψ.inMap_invInrFun z] }
  noPassingWires z := ⟨(compOutMap Φ Ψ).toFun z, rfl⟩

private lemma id_inMap_def (X : WiringBox C) :
    (WiringDiagram.id X).inMap = TypedFinSet.inr X.output X.input := by
  ext a; rfl

private lemma id_outMap_def (X : WiringBox C) :
    (WiringDiagram.id X).outMap = 𝟙 X.output := by
  ext x; exact outMap_toFun_eq_of_eq_inl _ (x := x) rfl

private lemma comp_inMap_def {X Y Z : WiringBox C}
    (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    (Φ.comp Ψ).inMap = compInMap Φ Ψ := by
  ext a; rfl

private lemma comp_outMap_def {X Y Z : WiringBox C}
    (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    (Φ.comp Ψ).outMap = Ψ.outMap ≫ Φ.outMap := by
  ext z; exact outMap_toFun_eq_of_eq_inl _ (x := (compOutMap Φ Ψ).toFun z) rfl

/-- Categorical associativity diagram for the input component of three composable wiring
diagrams. -/
theorem comp_inMap_assoc_diagram {V X Y Z : WiringBox C}
    (Θ : WiringDiagram V X) (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    (α_ V.output X.output Y.input).inv ≫
      TypedFinSet.sumMap (TypedFinSet.sumMap (𝟙 V.output) Θ.outMap) (𝟙 Y.input) ≫
      TypedFinSet.sumMap (TypedFinSet.codiag V.output) (𝟙 Y.input) ≫
      TypedFinSet.sumMap (𝟙 V.output) Ψ.inMap ≫
      (α_ V.output Y.output Z.input).inv ≫
      TypedFinSet.sumMap (TypedFinSet.sumMap (𝟙 V.output) Φ.outMap) (𝟙 Z.input) ≫
      TypedFinSet.sumMap (TypedFinSet.sumMap (𝟙 V.output) Θ.outMap) (𝟙 Z.input) ≫
      TypedFinSet.sumMap (TypedFinSet.codiag V.output) (𝟙 Z.input) =
    TypedFinSet.sumMap (𝟙 V.output) (TypedFinSet.sumMap (𝟙 X.output) Ψ.inMap) ≫
      TypedFinSet.sumMap (𝟙 V.output) (α_ X.output Y.output Z.input).inv ≫
      TypedFinSet.sumMap (𝟙 V.output)
        (TypedFinSet.sumMap (TypedFinSet.sumMap (𝟙 X.output) Φ.outMap) (𝟙 Z.input)) ≫
      TypedFinSet.sumMap (𝟙 V.output)
        (TypedFinSet.sumMap (TypedFinSet.codiag X.output) (𝟙 Z.input)) ≫
      (α_ V.output X.output Z.input).inv ≫
      TypedFinSet.sumMap (TypedFinSet.sumMap (𝟙 V.output) Θ.outMap) (𝟙 Z.input) ≫
      TypedFinSet.sumMap (TypedFinSet.codiag V.output) (𝟙 Z.input) := by
  ext p
  rcases p with (v | (x | y'))
  · rfl
  · rfl
  · simp only [TypedFinSet.comp_toFun, Function.comp_apply, TypedFinSet.associator_inv_toFun,
      TypedFinSet.sumMap_toFun, TypedFinSet.id_toFun, TypedFinSet.codiag_toFun, Sum.map_inr,
      Equiv.sumAssoc, Equiv.coe_fn_symm_mk, Sum.elim_inr, id_eq]
    cases Ψ.inMap.toFun y' <;> simp

/-- Associativity of wiring diagram composition. -/
theorem prop_comp_associativity {V X Y Z : WiringBox C}
    (Θ : WiringDiagram V X) (Φ : WiringDiagram X Y) (Ψ : WiringDiagram Y Z) :
    (Θ.comp Φ).comp Ψ = Θ.comp (Φ.comp Ψ) := by
  apply ext_components
  · ext v
    simp only [comp_inMap_def, compInMap_toFun, comp_outMap_def, TypedFinSet.comp_toFun,
      Function.comp_apply]
    cases Θ.inMap.toFun v with
    | inl a => rfl
    | inr x' =>
      dsimp only
      cases Φ.inMap.toFun x' with
      | inl x => rfl
      | inr y' =>
        dsimp only
        cases Ψ.inMap.toFun y' <;> rfl
  · rw [comp_outMap_def, comp_outMap_def, comp_outMap_def, comp_outMap_def, Category.assoc]

/-- Category structure on `WiringBox C` with wiring diagrams as morphisms. -/
instance instCategory : Category.{0, max u 1} (WiringBox C) where
  Hom X Y := WiringDiagram X Y
  id := WiringDiagram.id
  comp := WiringDiagram.comp
  id_comp Φ := by
    apply ext_components
    · ext a
      simp only [comp_inMap_def, compInMap_toFun, id_inMap_def, TypedFinSet.inr_toFun]
      cases Φ.inMap.toFun a with
      | inl x =>
        exact congrArg Sum.inl (congrFun (congrArg TypedFinSet.Hom.toFun (id_outMap_def _)) x)
      | inr y => rfl
    · rw [comp_outMap_def, id_outMap_def, Category.comp_id]
  comp_id Φ := by
    apply ext_components
    · ext a
      simp only [comp_inMap_def, compInMap_toFun, id_inMap_def, TypedFinSet.inr_toFun]
      cases Φ.inMap.toFun a <;> rfl
    · rw [comp_outMap_def, id_outMap_def, Category.id_comp]
  assoc Θ Φ Ψ := prop_comp_associativity Θ Φ Ψ

/-- The input component of the identity wiring diagram on `X` is `inr X.output X.input`. -/
@[simp]
theorem id_inMap (X : WiringBox C) :
    (𝟙 X : X ⟶ X).inMap = TypedFinSet.inr X.output X.input :=
  id_inMap_def X

/-- The output component of the identity wiring diagram on `X` is `𝟙 X.output`. -/
@[simp]
theorem id_outMap (X : WiringBox C) :
    (𝟙 X : X ⟶ X).outMap = 𝟙 X.output :=
  id_outMap_def X

/-- The input component of `Φ ≫ Ψ` is `compInMap Φ Ψ`. -/
@[simp]
theorem comp_inMap {X Y Z : WiringBox C} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    (Φ ≫ Ψ).inMap = compInMap Φ Ψ :=
  comp_inMap_def Φ Ψ

/-- The output component of `Φ ≫ Ψ` is `Ψ.outMap ≫ Φ.outMap`. -/
@[simp]
theorem comp_outMap {X Y Z : WiringBox C} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    (Φ ≫ Ψ).outMap = Ψ.outMap ≫ Φ.outMap :=
  comp_outMap_def Φ Ψ

end Category

end WiringDiagram

end Papers.arxiv_1408_1598

end
