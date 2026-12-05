module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.Operads
public import Papers.arxiv_1408_1598.OpenSystems
public import Papers.arxiv_1408_1598.WiringDiagramsDepProd

/-!
# The General Algebra of Open Dynamical Systems on Wiring Diagrams

Formalizes Section 4 of `arXiv:1408.1598` (Definition 4.2, Eq. (10), Proposition 4.5, Eq. (11))
under standard Lean axioms: `RawOpenSystem`, `openDynSysTransport`, `rawMap` (`rawMap_id`,
`rawMap_comp`, `rawMap_comp_diagram`, `rawMap_comp_eval`), `(rawEps, rawMu)`, `StateIso`
(`rawSetoid`, respect, naturality, coherence, and the braiding counterexample `rawMu_braiding_ne`),
and the quotiented symmetric lax monoidal `W`-algebra `generalFunctor` / `generalAlgebra`
(`generalEval_list`, `generalEval_list_stateVars`).

## Formalization notes

In Proposition 4.5 of `arXiv:1408.1598`, coherence for the lax monoidal structure on raw pairs
`(S, f)` holds only up to canonical state-variable isomorphism (`StateIso`), not as literal
equality (`rawMu_braiding_ne` exhibits a concrete counterexample on a one-output real box with
identical `S + S`). Quotienting by `StateIso` yields `generalFunctor`.
-/

public section
noncomputable section

namespace Papers.arxiv_1408_1598

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite

/-! ### Raw open dynamical systems on a wiring box and transport -/

/-- A raw open dynamical system `(S, f)` on a `SmoothMan`-typed wiring box `X`. -/
structure RawOpenSystem (X : WiringBox SmoothMan) : Type 1 where
  /-- The typed finite set `S` of state variables. -/
  stateVars : TypedFinSet SmoothMan
  /-- The differential equation `f^in : S̄ × X̄^in ⟶ T(S̄)`. -/
  dyn : stateVars.depProdObj.prod X.input.depProdObj ⟶ stateVars.depProdObj.tangentObj
  /-- Fiber condition `p ∘ f^in = π_{S̄}`. -/
  dyn_proj :
    dyn ≫ SmoothMan.tangentProj stateVars.depProdObj =
      SmoothMan.prodFst stateVars.depProdObj X.input.depProdObj
  /-- The readout map `f^out : S̄ ⟶ X̄^out`. -/
  readout : stateVars.depProdObj ⟶ X.output.depProdObj

namespace RawOpenSystem

/-- The state space manifold `S̄ = depProdObj S` of a raw open system. -/
abbrev stateSpace {X : WiringBox SmoothMan} (sys : RawOpenSystem X) : SmoothMan :=
  sys.stateVars.depProdObj

/-- View a raw open system on `X` as an object of `OpenDynSys`. -/
@[expose] def toOpenDynSys {X : WiringBox SmoothMan} (sys : RawOpenSystem X) : OpenDynSys :=
  ⟨sys.stateVars.depProdObj, X.input.depProdObj, X.output.depProdObj,
    sys.dyn, sys.dyn_proj, sys.readout⟩

@[simp] lemma toOpenDynSys_state {X : WiringBox SmoothMan} (s : RawOpenSystem X) :
    s.toOpenDynSys.state = s.stateVars.depProdObj := rfl
@[simp] lemma toOpenDynSys_input {X : WiringBox SmoothMan} (s : RawOpenSystem X) :
    s.toOpenDynSys.input = X.input.depProdObj := rfl
@[simp] lemma toOpenDynSys_output {X : WiringBox SmoothMan} (s : RawOpenSystem X) :
    s.toOpenDynSys.output = X.output.depProdObj := rfl
@[simp] lemma toOpenDynSys_dyn {X : WiringBox SmoothMan} (s : RawOpenSystem X) :
    s.toOpenDynSys.dyn = s.dyn := rfl
@[simp] lemma toOpenDynSys_readout {X : WiringBox SmoothMan} (s : RawOpenSystem X) :
    s.toOpenDynSys.readout = s.readout := rfl

/-- Equivalence identifying `RawOpenSystem X` with pairs `(S, f)` where `S : TypedFinSet SmoothMan`
and `f : OpenDynSys` has manifolds `(S̄, X̄^in, X̄^out)`. -/
@[expose] def equivSigmaOpenDynSys (X : WiringBox SmoothMan) :
    RawOpenSystem X ≃ { P : (_ : TypedFinSet SmoothMan) × OpenDynSys //
      P.2.state = P.1.depProdObj ∧ P.2.input = X.input.depProdObj ∧
      P.2.output = X.output.depProdObj } where
  toFun sys := ⟨⟨sys.stateVars, sys.toOpenDynSys⟩, rfl, rfl, rfl⟩
  invFun := fun ⟨⟨S, ⟨_, _, _, d, dp, r⟩⟩, hs, hi, ho⟩ ↦ by
    dsimp only at hs hi ho; subst hs; subst hi; subst ho; exact ⟨S, d, dp, r⟩
  left_inv sys := by rcases sys with ⟨S, d, dp, r⟩; rfl
  right_inv := by
    rintro ⟨⟨S, ⟨_, _, _, d, dp, r⟩⟩, hs, hi, ho⟩
    dsimp only at hs hi ho; subst hs; subst hi; subst ho; rfl

private lemma ext_same_state {X : WiringBox SmoothMan} {S : TypedFinSet SmoothMan}
    {d₁ d₂ : S.depProdObj.prod X.input.depProdObj ⟶ S.depProdObj.tangentObj}
    {dp₁ dp₂} {r₁ r₂ : S.depProdObj ⟶ X.output.depProdObj} (hd : d₁ = d₂) (hr : r₁ = r₂) :
    (⟨S, d₁, dp₁, r₁⟩ : RawOpenSystem X) = ⟨S, d₂, dp₂, r₂⟩ := by subst hd; subst hr; rfl

end RawOpenSystem

/-- Transport an open dynamical system `S` along manifold isomorphisms on state, input, output. -/
@[expose] def openDynSysTransport (S : OpenDynSys) {M₂ U₂in U₂out : SmoothMan}
    (eM : S.state ≅ M₂) (eIn : S.input ≅ U₂in) (eOut : S.output ≅ U₂out) : OpenDynSys where
  state := M₂; input := U₂in; output := U₂out
  dyn := SmoothMan.prodMap eM.inv eIn.inv ≫ S.dyn ≫ SmoothMan.tangentMap eM.hom
  dyn_proj := by
    rw [Category.assoc, Category.assoc, SmoothMan.tangentMap_comp_proj, ← Category.assoc S.dyn,
      S.dyn_proj, SmoothMan.prodMap_fst_assoc, Iso.inv_hom_id, Category.comp_id]
  readout := eM.inv ≫ S.readout ≫ eOut.hom

/-- Canonical isomorphism `S ≅ openDynSysTransport S eM eIn eOut` in `OpenDynSys`. -/
@[expose] def openDynSysTransportIso (S : OpenDynSys) {M₂ U₂in U₂out : SmoothMan}
    (eM : S.state ≅ M₂) (eIn : S.input ≅ U₂in) (eOut : S.output ≅ U₂out) :
    S ≅ openDynSysTransport S eM eIn eOut where
  hom := ⟨eM.hom, eIn.hom, eOut.hom, by
    dsimp only [openDynSysTransport]
    rw [← Category.assoc, SmoothMan.prodMap_comp, eM.hom_inv_id, eIn.hom_inv_id,
      SmoothMan.prodMap_id, Category.id_comp], by
    dsimp only [openDynSysTransport]; rw [eM.hom_inv_id_assoc]⟩
  inv := ⟨eM.inv, eIn.inv, eOut.inv, by
    dsimp only [openDynSysTransport]
    rw [Category.assoc, Category.assoc, ← SmoothMan.tangentMap_comp, eM.hom_inv_id,
      SmoothMan.tangentMap_id, Category.comp_id], by
    dsimp only [openDynSysTransport]; rw [Category.assoc, Category.assoc, eOut.hom_inv_id,
      Category.comp_id]⟩
  hom_inv_id := OpenDynSys.hom_ext eM.hom_inv_id eIn.hom_inv_id eOut.hom_inv_id
  inv_hom_id := OpenDynSys.hom_ext eM.inv_hom_id eIn.inv_hom_id eOut.inv_hom_id

/-! ### Wiring-diagram action `rawMap` and composition diagrams -/

/-- Action of a wiring diagram `Φ : X ⟶ Y` on raw open systems (Eq. (10)). -/
@[expose] def rawMap {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y) (sys : RawOpenSystem X) :
    RawOpenSystem Y where
  stateVars := sys.stateVars
  dyn :=
    SmoothMan.prodLift (SmoothMan.prodFst sys.stateSpace Y.input.depProdObj)
      (SmoothMan.prodLift (SmoothMan.prodFst sys.stateSpace Y.input.depProdObj ≫ sys.readout)
        (SmoothMan.prodSnd sys.stateSpace Y.input.depProdObj) ≫ Φ.depProdIn) ≫ sys.dyn
  dyn_proj := by rw [Category.assoc, sys.dyn_proj, SmoothMan.prodLift_fst]
  readout := sys.readout ≫ Φ.depProdOut

@[simp] lemma rawMap_stateVars {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y) (sys : RawOpenSystem X) :
    (rawMap Φ sys).stateVars = sys.stateVars := rfl
@[simp] lemma rawMap_readout {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y) (sys : RawOpenSystem X) :
    (rawMap Φ sys).readout = sys.readout ≫ Φ.depProdOut := rfl

/-- Definitional formula for `(rawMap Φ sys).dyn`. -/
lemma rawMap_dyn_def {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y) (sys : RawOpenSystem X) :
    (rawMap Φ sys).dyn =
      SmoothMan.prodLift (SmoothMan.prodFst sys.stateSpace Y.input.depProdObj)
        (SmoothMan.prodLift (SmoothMan.prodFst sys.stateSpace Y.input.depProdObj ≫ sys.readout)
          (SmoothMan.prodSnd sys.stateSpace Y.input.depProdObj) ≫ Φ.depProdIn) ≫ sys.dyn := rfl

/-- The dynamics `(rawMap Φ sys).dyn` equals the 3-step commutative diagram of Eq. (10). -/
theorem rawMap_dyn_eq_diagram {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y) (sys : RawOpenSystem X) :
    (rawMap Φ sys).dyn =
      (SmoothMan.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Y.input.depProdObj) ≫
        (α_ sys.stateSpace sys.stateSpace Y.input.depProdObj).hom ≫
        (sys.stateSpace ◁ (sys.readout ⊗ₘ 𝟙 Y.input.depProdObj)) ≫
        (sys.stateSpace ◁ Φ.depProdIn) ≫ sys.dyn := SmoothMan.Hom.ext rfl

/-- Left six-morphism composite `S̄ × Z̄^in ⟶ S̄ × X̄^out × Ȳ^in` in Eq. (11). -/
def rawMapCompLeft {X Y Z : WiringBox SmoothMan} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z)
    (sys : RawOpenSystem X) :
    sys.stateSpace.prod Z.input.depProdObj ⟶
      sys.stateSpace.prod (X.output.depProdObj.prod Y.input.depProdObj) :=
  (SmoothMan.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Z.input.depProdObj) ≫
    (α_ sys.stateSpace sys.stateSpace Z.input.depProdObj).hom ≫
    (sys.stateSpace ◁ (sys.readout ⊗ₘ 𝟙 Z.input.depProdObj)) ≫
    (sys.stateSpace ◁ (Φ.depProdOut ⊗ₘ 𝟙 Z.input.depProdObj)) ≫ (sys.stateSpace ◁ Ψ.depProdIn) ≫
    (SmoothMan.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Y.input.depProdObj) ≫
    (α_ sys.stateSpace sys.stateSpace Y.input.depProdObj).hom ≫
    (sys.stateSpace ◁ (sys.readout ⊗ₘ 𝟙 Y.input.depProdObj))

/-- Right composite `S̄ × Z̄^in ⟶ S̄ × X̄^out × Ȳ^in` in Eq. (11). -/
def rawMapCompRight {X Y Z : WiringBox SmoothMan} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z)
    (sys : RawOpenSystem X) :
    sys.stateSpace.prod Z.input.depProdObj ⟶
      sys.stateSpace.prod (X.output.depProdObj.prod Y.input.depProdObj) :=
  (SmoothMan.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Z.input.depProdObj) ≫
    (α_ sys.stateSpace sys.stateSpace Z.input.depProdObj).hom ≫
    (sys.stateSpace ◁ (sys.readout ⊗ₘ 𝟙 Z.input.depProdObj)) ≫
    (sys.stateSpace ◁ (SmoothMan.prodLift (𝟙 _) (𝟙 _) ⊗ₘ 𝟙 Z.input.depProdObj)) ≫
    (sys.stateSpace ◁ ((X.output.depProdObj ◁ Φ.depProdOut) ⊗ₘ 𝟙 Z.input.depProdObj)) ≫
    (sys.stateSpace ◁ (α_ X.output.depProdObj Y.output.depProdObj Z.input.depProdObj).hom) ≫
    (sys.stateSpace ◁ (X.output.depProdObj ◁ Ψ.depProdIn))

/-- Pointwise evaluation of both paths in Eq. (11) (`main.tex` L1494–1496). -/
theorem rawMap_comp_eval {X Y Z : WiringBox SmoothMan} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z)
    (sys : RawOpenSystem X) (s : sys.stateSpace.carrier) (z : Z.input.depProdObj.carrier) :
    (rawMapCompLeft Φ Ψ sys).toFun (s, z) =
        (s, (sys.readout.toFun s,
          Ψ.depProdIn.toFun (Φ.depProdOut.toFun (sys.readout.toFun s), z))) ∧
      (rawMapCompRight Φ Ψ sys).toFun (s, z) =
        (s, (sys.readout.toFun s,
          Ψ.depProdIn.toFun (Φ.depProdOut.toFun (sys.readout.toFun s), z))) := ⟨rfl, rfl⟩

/-- Commutativity of Eq. (11) and identification with `(rawMap (Φ ≫ Ψ) sys).dyn` and
`(rawMap Ψ (rawMap Φ sys)).dyn`. -/
theorem rawMap_comp_diagram {X Y Z : WiringBox SmoothMan} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z)
    (sys : RawOpenSystem X) :
    rawMapCompLeft Φ Ψ sys = rawMapCompRight Φ Ψ sys ∧
      (rawMap (Φ ≫ Ψ) sys).dyn =
        rawMapCompRight Φ Ψ sys ≫ (sys.stateSpace ◁ Φ.depProdIn) ≫ sys.dyn ∧
      (rawMap Ψ (rawMap Φ sys)).dyn =
        rawMapCompLeft Φ Ψ sys ≫ (sys.stateSpace ◁ Φ.depProdIn) ≫ sys.dyn := by
  refine ⟨SmoothMan.Hom.ext (funext fun ⟨s, z⟩ ↦
      (rawMap_comp_eval Φ Ψ sys s z).1.trans (rawMap_comp_eval Φ Ψ sys s z).2.symm), ?_, ?_⟩
  · rw [rawMap_dyn_eq_diagram (Φ ≫ Ψ) sys, WiringDiagram.depProdIn_comp_diag Φ Ψ]
    simp only [rawMapCompRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]; rfl
  · rw [rawMap_dyn_eq_diagram Ψ (rawMap Φ sys), rawMap_dyn_eq_diagram Φ sys]
    exact SmoothMan.Hom.ext rfl

/-- Functorial identity law `rawMap (𝟙 X) sys = sys`. -/
@[simp] theorem rawMap_id {X : WiringBox SmoothMan} (sys : RawOpenSystem X) :
    rawMap (𝟙 X) sys = sys := by
  refine RawOpenSystem.ext_same_state ?_ ?_
  · rw [WiringDiagram.depProdIn_id]; exact SmoothMan.Hom.ext rfl
  · rw [WiringDiagram.depProdOut_id, Category.comp_id]

/-- Functorial composition law `rawMap (Φ ≫ Ψ) sys = rawMap Ψ (rawMap Φ sys)`. -/
@[simp] theorem rawMap_comp {X Y Z : WiringBox SmoothMan} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z)
    (sys : RawOpenSystem X) : rawMap (Φ ≫ Ψ) sys = rawMap Ψ (rawMap Φ sys) := by
  obtain ⟨hmid, hcomp, hiter⟩ := rawMap_comp_diagram Φ Ψ sys
  refine RawOpenSystem.ext_same_state
    ((hcomp.trans (congrArg (· ≫ (sys.stateSpace ◁ Φ.depProdIn) ≫ sys.dyn) hmid.symm)).trans
      hiter.symm) ?_
  dsimp only [rawMap]; rw [WiringDiagram.depProdOut_comp, Category.assoc]

/-! ### Raw lax monoidal structure `(rawEps, rawMu)` -/

/-- The unit raw open system on the closed empty box `𝟙_ (WiringBox SmoothMan)`. -/
@[expose] def rawEps : PUnit.{2} → RawOpenSystem (𝟙_ (WiringBox SmoothMan)) := fun _ ↦
  let S₀ := openDynSysTransport OpenDynSys.punit
    TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso
  ⟨TypedFinSet.empty, S₀.dyn, S₀.dyn_proj, S₀.readout⟩

/-- Binary monoidal product `rawMu` on raw open systems (Definition 4.2). -/
@[expose] def rawMu (X Y : WiringBox SmoothMan) :
    RawOpenSystem X × RawOpenSystem Y → RawOpenSystem (X ⊗ Y) := fun p ↦
  let S₁₂ := openDynSysTransport (OpenDynSys.prod p.1.toOpenDynSys p.2.toOpenDynSys)
    (TypedFinSet.depProdSumIso p.1.stateVars p.2.stateVars)
    (TypedFinSet.depProdSumIso X.input Y.input) (TypedFinSet.depProdSumIso X.output Y.output)
  ⟨p.1.stateVars.sum p.2.stateVars, S₁₂.dyn, S₁₂.dyn_proj, S₁₂.readout⟩

@[simp] lemma rawEps_stateVars (u : PUnit.{2}) : (rawEps u).stateVars = TypedFinSet.empty := rfl
@[simp] lemma rawMu_stateVars (X Y : WiringBox SmoothMan) (x : RawOpenSystem X)
    (y : RawOpenSystem Y) : (rawMu X Y (x, y)).stateVars = x.stateVars.sum y.stateVars := rfl
/-- Definitional formula for `(rawMu X Y (x, y)).readout`. -/
lemma rawMu_readout_def (X Y : WiringBox SmoothMan) (x : RawOpenSystem X) (y : RawOpenSystem Y) :
    (rawMu X Y (x, y)).readout = (TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv ≫
      SmoothMan.prodMap x.readout y.readout ≫ (TypedFinSet.depProdSumIso X.output Y.output).hom :=
  rfl
/-- Definitional formula for `(rawMu X Y (x, y)).dyn`. -/
lemma rawMu_dyn_def (X Y : WiringBox SmoothMan) (x : RawOpenSystem X) (y : RawOpenSystem Y) :
    (rawMu X Y (x, y)).dyn =
      SmoothMan.prodMap (TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv
        (TypedFinSet.depProdSumIso X.input Y.input).inv ≫
      (OpenDynSys.prod x.toOpenDynSys y.toOpenDynSys).dyn ≫
      SmoothMan.tangentMap (TypedFinSet.depProdSumIso x.stateVars y.stateVars).hom := rfl

private def rawEpsInv : (rawEps PUnit.unit).toOpenDynSys ⟶ OpenDynSys.punit :=
  (openDynSysTransportIso OpenDynSys.punit
    TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso).inv
private def rawMuIso {X Y : WiringBox SmoothMan} (x : RawOpenSystem X) (y : RawOpenSystem Y) :
    OpenDynSys.prod x.toOpenDynSys y.toOpenDynSys ≅ (rawMu X Y (x, y)).toOpenDynSys :=
  openDynSysTransportIso (OpenDynSys.prod x.toOpenDynSys y.toOpenDynSys)
    (TypedFinSet.depProdSumIso x.stateVars y.stateVars)
    (TypedFinSet.depProdSumIso X.input Y.input) (TypedFinSet.depProdSumIso X.output Y.output)
private def openDynSysProdMap {S₁ S₂ T₁ T₂ : OpenDynSys} (f : S₁ ⟶ T₁) (g : S₂ ⟶ T₂) :
    OpenDynSys.prod S₁ S₂ ⟶ OpenDynSys.prod T₁ T₂ :=
  OpenDynSys.prodLift (OpenDynSys.prodFst S₁ S₂ ≫ f) (OpenDynSys.prodSnd S₁ S₂ ≫ g)
private def openDynSysAssoc (S₁ S₂ S₃ : OpenDynSys) :
    OpenDynSys.prod (OpenDynSys.prod S₁ S₂) S₃ ⟶ OpenDynSys.prod S₁ (OpenDynSys.prod S₂ S₃) :=
  OpenDynSys.prodLift (OpenDynSys.prodFst _ _ ≫ OpenDynSys.prodFst _ _)
    (OpenDynSys.prodLift (OpenDynSys.prodFst _ _ ≫ OpenDynSys.prodSnd _ _) (OpenDynSys.prodSnd _ _))
private def openDynSysBraid (S₁ S₂ : OpenDynSys) : OpenDynSys.prod S₁ S₂ ⟶ OpenDynSys.prod S₂ S₁ :=
  OpenDynSys.prodLift (OpenDynSys.prodSnd S₁ S₂) (OpenDynSys.prodFst S₁ S₂)
private lemma smoothMan_fst_eq (M N : SmoothMan) :
    CartesianMonoidalCategory.fst M N = SmoothMan.prodFst M N := SmoothMan.Hom.ext rfl
private lemma smoothMan_snd_eq (M N : SmoothMan) :
    CartesianMonoidalCategory.snd M N = SmoothMan.prodSnd M N := SmoothMan.Hom.ext rfl
private lemma smoothMan_lift_eq {T M N : SmoothMan} (f : T ⟶ M) (g : T ⟶ N) :
    CartesianMonoidalCategory.lift f g = SmoothMan.prodLift f g := SmoothMan.Hom.ext rfl

/-! ### State-variable isomorphism `StateIso` and strict naturality of `rawMu` -/

/-- State-variable isomorphism between two raw open systems on the same box `X`. -/
@[expose] def StateIso {X : WiringBox SmoothMan} (x y : RawOpenSystem X) : Prop :=
  ∃ e : x.stateVars ≅ y.stateVars,
    x.dyn ≫ SmoothMan.tangentMap (TypedFinSet.depProdMap e.inv) =
      SmoothMan.prodMap (TypedFinSet.depProdMap e.inv) (𝟙 X.input.depProdObj) ≫ y.dyn ∧
    x.readout = TypedFinSet.depProdMap e.inv ≫ y.readout

/-- Unfolding characterization of `StateIso`. -/
lemma stateIso_iff {X : WiringBox SmoothMan} (x y : RawOpenSystem X) :
    StateIso x y ↔
      ∃ e : x.stateVars ≅ y.stateVars,
        x.dyn ≫ SmoothMan.tangentMap (TypedFinSet.depProdMap e.inv) =
          SmoothMan.prodMap (TypedFinSet.depProdMap e.inv) (𝟙 X.input.depProdObj) ≫ y.dyn ∧
        x.readout = TypedFinSet.depProdMap e.inv ≫ y.readout := Iff.rfl

private lemma stateIso_of_openDynSysHom {X : WiringBox SmoothMan} {x y : RawOpenSystem X}
    (e : x.stateVars ≅ y.stateVars) (φ : x.toOpenDynSys ⟶ y.toOpenDynSys)
    (hstate : φ.stateHom = TypedFinSet.depProdMap e.inv)
    (hin : φ.inHom = 𝟙 X.input.depProdObj) (hout : φ.outHom = 𝟙 X.output.depProdObj) :
    StateIso x y :=
  ⟨e, by simpa [hstate, hin] using φ.dyn_comm, by simpa [hstate, hout] using φ.readout_comm⟩

/-- Reflexivity of `StateIso`. -/
theorem stateIso_refl {X : WiringBox SmoothMan} (x : RawOpenSystem X) : StateIso x x :=
  ⟨Iso.refl x.stateVars, by simp, by simp⟩

/-- Symmetry of `StateIso`. -/
theorem stateIso_symm {X : WiringBox SmoothMan} {x y : RawOpenSystem X} (h : StateIso x y) :
    StateIso y x := by
  rcases h with ⟨e, hd, hr⟩
  refine ⟨e.symm, ?_, ?_⟩
  · have h1 := congrArg (fun f ↦ SmoothMan.prodMap (TypedFinSet.depProdMap e.hom)
      (𝟙 X.input.depProdObj) ≫ f ≫ SmoothMan.tangentMap (TypedFinSet.depProdMap e.hom)) hd
    rw [Category.assoc, ← SmoothMan.tangentMap_comp, ← TypedFinSet.depProdMap_comp, e.hom_inv_id,
      TypedFinSet.depProdMap_id, SmoothMan.tangentMap_id, Category.comp_id, ← Category.assoc,
      ← Category.assoc, SmoothMan.prodMap_comp, ← TypedFinSet.depProdMap_comp, e.inv_hom_id,
      TypedFinSet.depProdMap_id, Category.id_comp, SmoothMan.prodMap_id, Category.id_comp] at h1
    exact h1.symm
  · have h2 := congrArg (TypedFinSet.depProdMap e.hom ≫ ·) hr
    rw [← Category.assoc, ← TypedFinSet.depProdMap_comp, e.inv_hom_id, TypedFinSet.depProdMap_id,
      Category.id_comp] at h2; exact h2.symm

/-- Transitivity of `StateIso`. -/
theorem stateIso_trans {X : WiringBox SmoothMan} {x y z : RawOpenSystem X}
    (hxy : StateIso x y) (hyz : StateIso y z) : StateIso x z := by
  rcases hxy with ⟨e₁, hd₁, hr₁⟩; rcases hyz with ⟨e₂, hd₂, hr₂⟩
  refine ⟨e₁ ≪≫ e₂, ?_, ?_⟩
  · simp only [Iso.trans_inv, TypedFinSet.depProdMap_comp, SmoothMan.tangentMap_comp,
      ← Category.assoc]
    rw [hd₁, Category.assoc, hd₂, ← Category.assoc, SmoothMan.prodMap_comp, Category.id_comp]
  · simp only [Iso.trans_inv, TypedFinSet.depProdMap_comp, Category.assoc]; rw [← hr₂, ← hr₁]

/-- Setoid of raw open systems on `X` modulo state-variable isomorphism `StateIso`. -/
@[expose] def rawSetoid (X : WiringBox SmoothMan) : Setoid (RawOpenSystem X) :=
  ⟨StateIso, ⟨stateIso_refl, stateIso_symm, stateIso_trans⟩⟩

/-- `rawMap Φ` preserves state-variable isomorphism `StateIso`. -/
theorem rawMap_respects_stateIso {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y)
    {x y : RawOpenSystem X} (h : StateIso x y) : StateIso (rawMap Φ x) (rawMap Φ y) := by
  rcases h with ⟨e, hd, hr⟩
  refine ⟨e, ?_, by dsimp only [rawMap]; rw [hr, Category.assoc]⟩
  dsimp only [rawMap]; rw [Category.assoc, hd, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ y.dyn) ?_; ext ⟨s, u⟩
  change ((TypedFinSet.depProdMap e.inv).toFun s, Φ.depProdIn.toFun (x.readout.toFun s, u)) =
    ((TypedFinSet.depProdMap e.inv).toFun s,
      Φ.depProdIn.toFun (y.readout.toFun ((TypedFinSet.depProdMap e.inv).toFun s), u))
  rw [hr]; rfl

private lemma depProdMap_sumMap {A₁ A₂ B₁ B₂ : TypedFinSet SmoothMan} (f : A₁ ⟶ B₁)
    (g : A₂ ⟶ B₂) :
    TypedFinSet.depProdMap (TypedFinSet.sumMap f g) =
      (TypedFinSet.depProdSumIso B₁ B₂).inv ≫
        (TypedFinSet.depProdMap f ⊗ₘ TypedFinSet.depProdMap g) ≫
        (TypedFinSet.depProdSumIso A₁ A₂).hom := by
  have h := (Functor.LaxMonoidal.μ_natural (TypedFinSet.depProdFunctor (C := SmoothMan))
    f.op g.op).symm
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, TypedFinSet.tensorObj_eq,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, Quiver.Hom.unop_op, unop_op,
    unop_tensorHom, TypedFinSet.tensorHom_eq_sumMap] at h
  rw [Iso.eq_inv_comp, h]

/-- `rawMu X Y` respects state-variable isomorphism in both arguments. -/
theorem rawMu_respects_stateIso (X Y : WiringBox SmoothMan)
    {x₁ y₁ : RawOpenSystem X} {x₂ y₂ : RawOpenSystem Y}
    (h₁ : StateIso x₁ y₁) (h₂ : StateIso x₂ y₂) :
    StateIso (rawMu X Y (x₁, x₂)) (rawMu X Y (y₁, y₂)) := by
  rcases h₁ with ⟨e₁, hd₁, hr₁⟩; rcases h₂ with ⟨e₂, hd₂, hr₂⟩
  let φ₁ : x₁.toOpenDynSys ⟶ y₁.toOpenDynSys :=
    ⟨TypedFinSet.depProdMap e₁.inv, 𝟙 _, 𝟙 _, hd₁, by simpa using hr₁⟩
  let φ₂ : x₂.toOpenDynSys ⟶ y₂.toOpenDynSys :=
    ⟨TypedFinSet.depProdMap e₂.inv, 𝟙 _, 𝟙 _, hd₂, by simpa using hr₂⟩
  exact stateIso_of_openDynSysHom (e₁ ⊗ᵢ e₂)
    ((rawMuIso x₁ x₂).inv ≫ openDynSysProdMap φ₁ φ₂ ≫ (rawMuIso y₁ y₂).hom)
    (depProdMap_sumMap e₁.inv e₂.inv).symm
    (TypedFinSet.depProdSumIso X.input Y.input).inv_hom_id
    (TypedFinSet.depProdSumIso X.output Y.output).inv_hom_id

private lemma rawMu_natural_input {X₁ X₂ Y₁ Y₂ : WiringBox SmoothMan}
    (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) (x₁ : RawOpenSystem X₁) (x₂ : RawOpenSystem X₂) :
    SmoothMan.prodLift
        (SmoothMan.prodFst (x₁.stateVars.sum x₂.stateVars).depProdObj
          (Y₁.input.sum Y₂.input).depProdObj ≫ (rawMu X₁ X₂ (x₁, x₂)).readout)
        (SmoothMan.prodSnd _ _) ≫ (Φ₁ ⊗ₘ Φ₂).depProdIn ≫
      (TypedFinSet.depProdSumIso X₁.input X₂.input).inv =
    SmoothMan.prodLift
      (SmoothMan.prodLift (SmoothMan.prodFst _ _ ≫ (TypedFinSet.depProdSumIso _ _).inv ≫
          SmoothMan.prodFst _ _ ≫ x₁.readout)
        (SmoothMan.prodSnd _ _ ≫ (TypedFinSet.depProdSumIso _ _).inv ≫ SmoothMan.prodFst _ _) ≫
        Φ₁.depProdIn)
      (SmoothMan.prodLift (SmoothMan.prodFst _ _ ≫ (TypedFinSet.depProdSumIso _ _).inv ≫
          SmoothMan.prodSnd _ _ ≫ x₂.readout)
        (SmoothMan.prodSnd _ _ ≫ (TypedFinSet.depProdSumIso _ _).inv ≫ SmoothMan.prodSnd _ _) ≫
        Φ₂.depProdIn) := by
  rw [WiringDiagram.depProdIn_tensorHom, rawMu_readout_def]
  apply SmoothMan.prod_hom_ext <;>
    (simp only [smoothMan_fst_eq, smoothMan_snd_eq, smoothMan_lift_eq,
      SmoothMan.tensorHom_eq_prodMap, Category.assoc, Iso.hom_inv_id_assoc, SmoothMan.prodMap_fst,
      SmoothMan.prodMap_snd, SmoothMan.prodLift_fst_assoc, SmoothMan.prodLift_fst,
      SmoothMan.prodLift_snd_assoc, SmoothMan.prodLift_snd]
     simp only [← Category.assoc]; refine congrArg (· ≫ _) ?_
     apply SmoothMan.prod_hom_ext <;>
       simp [SmoothMan.prodMap_fst_assoc, SmoothMan.prodMap_snd_assoc, Iso.hom_inv_id_assoc])

private lemma rawMu_dyn_comp_fst {X Y : WiringBox SmoothMan} (x : RawOpenSystem X)
    (y : RawOpenSystem Y) :
    (((rawMu X Y (x, y)).dyn ≫ SmoothMan.tangentMap (TypedFinSet.depProdSumIso _ _).inv) ≫
      (SmoothMan.tangentProdIso x.stateSpace y.stateSpace).hom) ≫ SmoothMan.prodFst _ _ =
    SmoothMan.prodMap ((TypedFinSet.depProdSumIso _ _).inv ≫ SmoothMan.prodFst _ _)
      ((TypedFinSet.depProdSumIso X.input Y.input).inv ≫ SmoothMan.prodFst _ _) ≫ x.dyn := by
  have h := ((rawMuIso x y).inv ≫ OpenDynSys.prodFst x.toOpenDynSys y.toOpenDynSys).dyn_comm
  rw [Category.assoc, Category.assoc, SmoothMan.tangentProdIso_hom_comp_fst]
  exact (congrArg ((rawMu X Y (x, y)).dyn ≫ ·) (SmoothMan.tangentMap_comp _ _).symm).trans h

private lemma rawMu_dyn_comp_snd {X Y : WiringBox SmoothMan} (x : RawOpenSystem X)
    (y : RawOpenSystem Y) :
    (((rawMu X Y (x, y)).dyn ≫ SmoothMan.tangentMap (TypedFinSet.depProdSumIso _ _).inv) ≫
      (SmoothMan.tangentProdIso x.stateSpace y.stateSpace).hom) ≫ SmoothMan.prodSnd _ _ =
    SmoothMan.prodMap ((TypedFinSet.depProdSumIso _ _).inv ≫ SmoothMan.prodSnd _ _)
      ((TypedFinSet.depProdSumIso X.input Y.input).inv ≫ SmoothMan.prodSnd _ _) ≫ y.dyn := by
  have h := ((rawMuIso x y).inv ≫ OpenDynSys.prodSnd x.toOpenDynSys y.toOpenDynSys).dyn_comm
  rw [Category.assoc, Category.assoc, SmoothMan.tangentProdIso_hom_comp_snd]
  exact (congrArg ((rawMu X Y (x, y)).dyn ≫ ·) (SmoothMan.tangentMap_comp _ _).symm).trans h

/-- Strict naturality of `rawMu` in both arguments simultaneously. -/
theorem rawMu_natural {X₁ X₂ Y₁ Y₂ : WiringBox SmoothMan} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂)
    (x₁ : RawOpenSystem X₁) (x₂ : RawOpenSystem X₂) :
    rawMu Y₁ Y₂ (rawMap Φ₁ x₁, rawMap Φ₂ x₂) = rawMap (Φ₁ ⊗ₘ Φ₂) (rawMu X₁ X₂ (x₁, x₂)) := by
  refine RawOpenSystem.ext_same_state ?_ ?_
  · let t := SmoothMan.tangentMap (TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv
    have : IsIso t :=
      ⟨SmoothMan.tangentMap (TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).hom,
        by rw [← SmoothMan.tangentMap_comp, Iso.inv_hom_id, SmoothMan.tangentMap_id],
        by rw [← SmoothMan.tangentMap_comp, Iso.hom_inv_id, SmoothMan.tangentMap_id]⟩
    refine (cancel_mono t).1 ((cancel_mono (SmoothMan.tangentProdIso _ _).hom).1 ?_)
    apply SmoothMan.prod_hom_ext
    · have hIn := congrArg (· ≫ SmoothMan.prodFst _ _) (rawMu_natural_input Φ₁ Φ₂ x₁ x₂)
      simp only [Category.assoc, SmoothMan.prodLift_fst] at hIn
      refine (rawMu_dyn_comp_fst (rawMap Φ₁ x₁) (rawMap Φ₂ x₂)).trans ?_
      simp only [RawOpenSystem.stateSpace, rawMap_stateVars]; rw [rawMap_dyn_def, ← Category.assoc]
      refine Eq.trans ?_ (congrArg (SmoothMan.prodLift _ _ ≫ ·) (rawMu_dyn_comp_fst x₁ x₂)).symm
      refine (congrArg (· ≫ x₁.dyn) ?_).trans (Category.assoc _ _ _)
      exact SmoothMan.prod_hom_ext (SmoothMan.Hom.ext rfl) hIn.symm
    · have hIn := congrArg (· ≫ SmoothMan.prodSnd _ _) (rawMu_natural_input Φ₁ Φ₂ x₁ x₂)
      simp only [Category.assoc, SmoothMan.prodLift_snd] at hIn
      refine (rawMu_dyn_comp_snd (rawMap Φ₁ x₁) (rawMap Φ₂ x₂)).trans ?_
      simp only [RawOpenSystem.stateSpace, rawMap_stateVars]; rw [rawMap_dyn_def, ← Category.assoc]
      refine Eq.trans ?_ (congrArg (SmoothMan.prodLift _ _ ≫ ·) (rawMu_dyn_comp_snd x₁ x₂)).symm
      refine (congrArg (· ≫ x₂.dyn) ?_).trans (Category.assoc _ _ _)
      exact SmoothMan.prod_hom_ext (SmoothMan.Hom.ext rfl) hIn.symm
  · refine (rawMu_readout_def Y₁ Y₂ (rawMap Φ₁ x₁) (rawMap Φ₂ x₂)).trans
      (Eq.trans ?_ (rawMap_readout (Φ₁ ⊗ₘ Φ₂) (rawMu X₁ X₂ (x₁, x₂))).symm)
    rw [rawMap_readout, rawMap_readout, rawMu_readout_def, WiringDiagram.depProdOut_tensorHom]
    simp only [rawMap_stateVars, rawMu_stateVars, Category.assoc, Iso.hom_inv_id_assoc,
      SmoothMan.tensorHom_eq_prodMap, ← SmoothMan.prodMap_comp_assoc]

/-- Strict left naturality of `rawMu`. -/
theorem rawMu_natural_left {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y) (Z : WiringBox SmoothMan)
    (x : RawOpenSystem X) (z : RawOpenSystem Z) :
    rawMu Y Z (rawMap Φ x, z) = rawMap (Φ ▷ Z) (rawMu X Z (x, z)) := by
  have h := rawMu_natural Φ (𝟙 Z) x z; rw [rawMap_id, MonoidalCategory.tensorHom_id] at h; exact h

/-- Strict right naturality of `rawMu`. -/
theorem rawMu_natural_right (X : WiringBox SmoothMan) {Y Z : WiringBox SmoothMan} (Ψ : Y ⟶ Z)
    (x : RawOpenSystem X) (y : RawOpenSystem Y) :
    rawMu X Z (x, rawMap Ψ y) = rawMap (X ◁ Ψ) (rawMu X Y (x, y)) := by
  have h := rawMu_natural (𝟙 X) Ψ x y; rw [rawMap_id, MonoidalCategory.id_tensorHom] at h; exact h

/-! ### Monoidal and braided coherence up to `StateIso` -/

private def rawMapOfTypedIsoInv (X Y : WiringBox SmoothMan) (eIn : X.input ≅ Y.input)
    (eOut : Y.output ≅ X.output) (sys : RawOpenSystem X) :
    (rawMap (WiringDiagram.ofTypedIso eIn eOut) sys).toOpenDynSys ⟶ sys.toOpenDynSys :=
  ⟨𝟙 sys.stateSpace, TypedFinSet.depProdMap eIn.hom, TypedFinSet.depProdMap eOut.inv,
    by dsimp only [RawOpenSystem.toOpenDynSys, rawMap]
       rw [WiringDiagram.depProdIn_ofTypedIso, SmoothMan.tangentMap_id, Category.comp_id]
       exact SmoothMan.Hom.ext rfl,
    by dsimp only [RawOpenSystem.toOpenDynSys, rawMap]
       rw [Category.assoc, WiringDiagram.depProdOut_ofTypedIso, ← TypedFinSet.depProdMap_comp,
         eOut.inv_hom_id, TypedFinSet.depProdMap_id, Category.comp_id, Category.id_comp]⟩
private lemma depProdMap_iso_cancel {A B : TypedFinSet SmoothMan} (e : A ≅ B)
    {g : A.depProdObj ⟶ B.depProdObj} (h : TypedFinSet.depProdMap e.inv = g) :
    TypedFinSet.depProdMap e.hom ≫ g = 𝟙 B.depProdObj := by
  rw [← h, ← TypedFinSet.depProdMap_comp, Iso.inv_hom_id, TypedFinSet.depProdMap_id]
private lemma depProdMap_associator_inv (A B C : TypedFinSet SmoothMan) :
    TypedFinSet.depProdMap (α_ A B C).inv =
      (TypedFinSet.depProdSumIso (A.sum B) C).inv ≫
        ((TypedFinSet.depProdSumIso A B).inv ▷ C.depProdObj) ≫
        (α_ A.depProdObj B.depProdObj C.depProdObj).hom ≫
        (A.depProdObj ◁ (TypedFinSet.depProdSumIso B C).hom) ≫
        (TypedFinSet.depProdSumIso A (B.sum C)).hom := by
  have h := Functor.LaxMonoidal.associativity (TypedFinSet.depProdFunctor (C := SmoothMan))
    (op A) (op B) (op C)
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, TypedFinSet.tensorObj_eq,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, unop_op,
    unop_hom_associator] at h
  rw [Iso.eq_inv_comp, ← h, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp]
private lemma depProdMap_leftUnitor_inv (A : TypedFinSet SmoothMan) :
    TypedFinSet.depProdMap (λ_ A).inv =
      (TypedFinSet.depProdSumIso TypedFinSet.empty A).inv ≫
        (TypedFinSet.depProdEmptyIso.inv ▷ A.depProdObj) ≫ (λ_ A.depProdObj).hom := by
  have h := Functor.LaxMonoidal.left_unitality (TypedFinSet.depProdFunctor (C := SmoothMan)) (op A)
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, unop_tensorUnit,
    TypedFinSet.tensorObj_eq, TypedFinSet.tensorUnit_eq, TypedFinSet.depProdFunctor_ε,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, unop_op,
    unop_hom_leftUnitor] at h
  rw [Iso.eq_inv_comp, h, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp]
private lemma depProdMap_rightUnitor_inv (A : TypedFinSet SmoothMan) :
    TypedFinSet.depProdMap (ρ_ A).inv =
      (TypedFinSet.depProdSumIso A TypedFinSet.empty).inv ≫
        (A.depProdObj ◁ TypedFinSet.depProdEmptyIso.inv) ≫ (ρ_ A.depProdObj).hom := by
  have h := Functor.LaxMonoidal.right_unitality (TypedFinSet.depProdFunctor (C := SmoothMan)) (op A)
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, unop_tensorUnit,
    TypedFinSet.tensorObj_eq, TypedFinSet.tensorUnit_eq, TypedFinSet.depProdFunctor_ε,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, unop_op,
    unop_hom_rightUnitor] at h
  rw [Iso.eq_inv_comp, h, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
private lemma depProdMap_braiding_inv (A B : TypedFinSet SmoothMan) :
    TypedFinSet.depProdMap (β_ A B).inv =
      (TypedFinSet.depProdSumIso A B).inv ≫
        (β_ A.depProdObj B.depProdObj).hom ≫ (TypedFinSet.depProdSumIso B A).hom := by
  have h := Functor.LaxBraided.braided (F := TypedFinSet.depProdFunctor (C := SmoothMan))
    (op A) (op B)
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, TypedFinSet.tensorObj_eq,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, unop_op, unop_hom_braiding] at h
  rw [Iso.eq_inv_comp, ← h, SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- Associativity coherence for `rawMu` up to `StateIso`. -/
theorem raw_associativity_stateIso (X Y Z : WiringBox SmoothMan)
    (x : RawOpenSystem X) (y : RawOpenSystem Y) (z : RawOpenSystem Z) :
    StateIso (rawMap (α_ X Y Z).hom (rawMu (X ⊗ Y) Z (rawMu X Y (x, y), z)))
      (rawMu X (Y ⊗ Z) (x, rawMu Y Z (y, z))) :=
  stateIso_of_openDynSysHom (α_ x.stateVars y.stateVars z.stateVars)
    (rawMapOfTypedIsoInv ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z))
      (α_ X.input Y.input Z.input) (α_ X.output Y.output Z.output).symm _ ≫
    (rawMuIso (rawMu X Y (x, y)) z).inv ≫ openDynSysProdMap (rawMuIso x y).inv (𝟙 _) ≫
    openDynSysAssoc x.toOpenDynSys y.toOpenDynSys z.toOpenDynSys ≫
    openDynSysProdMap (𝟙 _) (rawMuIso y z).hom ≫ (rawMuIso x (rawMu Y Z (y, z))).hom)
    (depProdMap_associator_inv x.stateVars y.stateVars z.stateVars).symm
    (depProdMap_iso_cancel (α_ X.input Y.input Z.input) (depProdMap_associator_inv ..))
    (depProdMap_iso_cancel (α_ X.output Y.output Z.output) (depProdMap_associator_inv ..))

/-- Left unitality coherence for `(rawEps, rawMu)` up to `StateIso`. -/
theorem raw_left_unitality_stateIso (X : WiringBox SmoothMan) (x : RawOpenSystem X) :
    StateIso (rawMap (λ_ X).hom (rawMu (𝟙_ (WiringBox SmoothMan)) X (rawEps PUnit.unit, x))) x :=
  stateIso_of_openDynSysHom (λ_ x.stateVars)
    (rawMapOfTypedIsoInv (𝟙_ (WiringBox SmoothMan) ⊗ X) X (λ_ X.input) (λ_ X.output).symm _ ≫
    (rawMuIso (rawEps PUnit.unit) x).inv ≫ openDynSysProdMap rawEpsInv (𝟙 _) ≫
    OpenDynSys.prodSnd OpenDynSys.punit x.toOpenDynSys)
    (depProdMap_leftUnitor_inv x.stateVars).symm
    (depProdMap_iso_cancel (λ_ X.input) (depProdMap_leftUnitor_inv X.input))
    (depProdMap_iso_cancel (λ_ X.output) (depProdMap_leftUnitor_inv X.output))

/-- Right unitality coherence for `(rawEps, rawMu)` up to `StateIso`. -/
theorem raw_right_unitality_stateIso (X : WiringBox SmoothMan) (x : RawOpenSystem X) :
    StateIso (rawMap (ρ_ X).hom (rawMu X (𝟙_ (WiringBox SmoothMan)) (x, rawEps PUnit.unit))) x :=
  stateIso_of_openDynSysHom (ρ_ x.stateVars)
    (rawMapOfTypedIsoInv (X ⊗ 𝟙_ (WiringBox SmoothMan)) X (ρ_ X.input) (ρ_ X.output).symm _ ≫
    (rawMuIso x (rawEps PUnit.unit)).inv ≫ openDynSysProdMap (𝟙 _) rawEpsInv ≫
    OpenDynSys.prodFst x.toOpenDynSys OpenDynSys.punit)
    (depProdMap_rightUnitor_inv x.stateVars).symm
    (depProdMap_iso_cancel (ρ_ X.input) (depProdMap_rightUnitor_inv X.input))
    (depProdMap_iso_cancel (ρ_ X.output) (depProdMap_rightUnitor_inv X.output))

/-- Braided symmetry coherence for `rawMu` up to `StateIso`. -/
theorem raw_braided_stateIso (X Y : WiringBox SmoothMan)
    (x : RawOpenSystem X) (y : RawOpenSystem Y) :
    StateIso (rawMap (β_ X Y).hom (rawMu X Y (x, y))) (rawMu Y X (y, x)) :=
  stateIso_of_openDynSysHom (β_ x.stateVars y.stateVars)
    (rawMapOfTypedIsoInv (X ⊗ Y) (Y ⊗ X) (β_ X.input Y.input) (β_ X.output Y.output).symm _ ≫
    (rawMuIso x y).inv ≫ openDynSysBraid x.toOpenDynSys y.toOpenDynSys ≫ (rawMuIso y x).hom)
    (depProdMap_braiding_inv x.stateVars y.stateVars).symm
    (depProdMap_iso_cancel (β_ X.input Y.input) (depProdMap_braiding_inv ..))
    (depProdMap_iso_cancel (β_ X.output Y.output) (depProdMap_braiding_inv ..))

/-! ### Concrete counterexample: failure of strict braiding before quotienting -/

private abbrev realPort : TypedFinSet SmoothMan := ⟨PUnit, fun _ ↦ SmoothMan.real⟩
private def realPortDepProdIso : realPort.depProdObj ≅ SmoothMan.real where
  hom := Pi.π realPort.typing PUnit.unit
  inv := Pi.lift fun (_ : realPort.carrier) ↦ 𝟙 SmoothMan.real
  hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by
    rw [Category.assoc, Pi.lift_comp_π, Category.comp_id, Category.id_comp]
  inv_hom_id := Pi.lift_comp_π _ PUnit.unit
private def scaleTwoReal : SmoothMan.real ⟶ SmoothMan.real :=
  ⟨(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ, ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff⟩
private def realPortZeroDyn (X : WiringBox SmoothMan) :
    realPort.depProdObj.prod X.input.depProdObj ⟶ realPort.depProdObj.tangentObj :=
  let e := realPortDepProdIso ≪≫ SmoothMan.realIsoOfEuclidOne
  SmoothMan.prodFst _ _ ≫ e.hom ≫ SmoothMan.prodLift (𝟙 (SmoothMan.ofEuclid 1))
    ⟨fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)), contMDiff_const⟩ ≫
    (SmoothMan.tangentEuclidIso 1).inv ≫ SmoothMan.tangentMap e.inv
private lemma realPortZeroDyn_proj (X : WiringBox SmoothMan) :
    realPortZeroDyn X ≫ SmoothMan.tangentProj realPort.depProdObj =
      SmoothMan.prodFst realPort.depProdObj X.input.depProdObj := by
  dsimp only [realPortZeroDyn]
  simp only [Category.assoc, SmoothMan.tangentMap_comp_proj,
    ← SmoothMan.tangentEuclidIso_hom_comp_fst 1, Iso.inv_hom_id_assoc,
    SmoothMan.prodLift_fst_assoc, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- Explicit counterexample proving unquotiented `(S, f)` fails literal symmetric monoidal
coherence even when both systems share the same 1-element state-variable set `S`: on `X` with no
inputs and one `ℝ`-typed output, `x₁` with readout `s ↦ s` and `x₂` with readout `s ↦ 2 s` give
`rawMap (β_ X X).hom (rawMu X X (x₂, x₁)) ≠ rawMu X X (x₁, x₂)`. -/
theorem rawMu_braiding_ne :
    ∃ (X : WiringBox SmoothMan) (x₁ x₂ : RawOpenSystem X),
      rawMap (β_ X X).hom (rawMu X X (x₂, x₁)) ≠ rawMu X X (x₁, x₂) := by
  let X : WiringBox SmoothMan := ⟨TypedFinSet.empty, realPort⟩
  let x₁ : RawOpenSystem X := ⟨realPort, realPortZeroDyn X, realPortZeroDyn_proj X, 𝟙 _⟩
  let x₂ : RawOpenSystem X := ⟨realPort, realPortZeroDyn X, realPortZeroDyn_proj X,
    realPortDepProdIso.hom ≫ scaleTwoReal ≫ realPortDepProdIso.inv⟩
  refine ⟨X, x₁, x₂, fun h ↦ ?_⟩
  let enc : SmoothMan.real.prod SmoothMan.real ⟶ (realPort.sum realPort).depProdObj :=
    (realPortDepProdIso.inv ⊗ₘ realPortDepProdIso.inv) ≫ (TypedFinSet.depProdSumIso _ _).hom
  let dec : (realPort.sum realPort).depProdObj ⟶ SmoothMan.real :=
    (TypedFinSet.depProdSumIso _ _).inv ≫ (realPortDepProdIso.hom ⊗ₘ realPortDepProdIso.hom) ≫
      SmoothMan.prodFst SmoothMan.real SmoothMan.real
  have heq : enc ≫ (rawMap (β_ X X).hom (rawMu X X (x₂, x₁))).readout ≫ dec =
      enc ≫ (rawMu X X (x₁, x₂)).readout ≫ dec :=
    (show ∀ {a b : RawOpenSystem (X ⊗ X)} (ha : a.stateVars = realPort.sum realPort)
        (hb : b.stateVars = realPort.sum realPort), a = b →
        enc ≫ eqToHom (congrArg TypedFinSet.depProdObj ha.symm) ≫ a.readout ≫ dec =
          enc ≫ eqToHom (congrArg TypedFinSet.depProdObj hb.symm) ≫ b.readout ≫ dec by
      rintro a _ ha hb rfl; rfl) rfl rfl h
  have hlhs : enc ≫ (rawMap (β_ X X).hom (rawMu X X (x₂, x₁))).readout ≫ dec =
      SmoothMan.prodSnd SmoothMan.real SmoothMan.real := by
    change enc ≫ (((TypedFinSet.depProdSumIso realPort realPort).inv ≫
      (x₂.readout ⊗ₘ x₁.readout) ≫ (TypedFinSet.depProdSumIso realPort realPort).hom) ≫
      (β_ X X).hom.depProdOut) ≫ dec = _
    rw [WiringDiagram.depProdOut_braiding_hom]; dsimp only [enc, dec, x₁, x₂, X]
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← Category.assoc ((_ ⊗ₘ _) : _), BraidedCategory.braiding_naturality
      (scaleTwoReal ≫ realPortDepProdIso.inv) realPortDepProdIso.inv, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]; exact SmoothMan.Hom.ext rfl
  have hrhs : enc ≫ (rawMu X X (x₁, x₂)).readout ≫ dec =
      SmoothMan.prodFst SmoothMan.real SmoothMan.real := by
    rw [rawMu_readout_def]; dsimp only [enc, dec, x₁, x₂, X]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← SmoothMan.tensorHom_eq_prodMap,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id,
      Iso.inv_hom_id_assoc]; exact SmoothMan.Hom.ext rfl
  rw [hlhs, hrhs] at heq
  exact zero_ne_one
    (show (0 : ℝ) = 1 from congrFun (congrArg SmoothMan.Hom.toFun heq) ((1 : ℝ), (0 : ℝ)))

/-! ### Quotiented `W`-algebra `generalFunctor` and operadic evaluation -/

/-- The type of open dynamical systems on a box `X` modulo state-variable isomorphism `StateIso`. -/
@[expose] def OpenSystemsQuot (X : WiringBox SmoothMan) : Type 1 := Quotient (rawSetoid X)

/-- The general algebra functor `G : WiringBox SmoothMan ⥤ Type 1`. -/
@[expose] def generalFunctor : WiringBox SmoothMan ⥤ Type 1 where
  obj X := OpenSystemsQuot X
  map {X Y} Φ :=
    TypeCat.ofHom (Quotient.map (rawMap Φ) fun _ _ h ↦ rawMap_respects_stateIso Φ h)
  map_id X := by
    ext q; exact Quotient.inductionOn q fun x ↦ congrArg (Quotient.mk (rawSetoid X)) (rawMap_id x)
  map_comp {X Y Z} Φ Ψ := by
    ext q; exact Quotient.inductionOn q fun x ↦ congrArg (Quotient.mk _) (rawMap_comp Φ Ψ x)

@[simp] lemma generalFunctor_map_mk {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y)
    (x : RawOpenSystem X) :
    generalFunctor.map Φ (Quotient.mk (rawSetoid X) x) =
      Quotient.mk (rawSetoid Y) (rawMap Φ x) := rfl

/-- Lax monoidal structure on `generalFunctor : WiringBox SmoothMan ⥤ Type 1`. -/
instance instLaxMonoidalGeneralFunctor : generalFunctor.LaxMonoidal where
  ε := TypeCat.ofHom fun u ↦ Quotient.mk (rawSetoid _) (rawEps u)
  μ X Y := TypeCat.ofHom fun p ↦
    Quotient.lift₂ (fun x y ↦ Quotient.mk (rawSetoid (X ⊗ Y)) (rawMu X Y (x, y)))
      (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (rawMu_respects_stateIso X Y h₁ h₂)) p.1 p.2
  μ_natural_left {X Y} Φ Z := by
    ext ⟨q₁, q₂⟩; exact Quotient.inductionOn₂ q₁ q₂ fun x z ↦
      congrArg (Quotient.mk _) (rawMu_natural_left Φ Z x z)
  μ_natural_right {Y Z} X Ψ := by
    ext ⟨q₁, q₂⟩; exact Quotient.inductionOn₂ q₁ q₂ fun x y ↦
      congrArg (Quotient.mk _) (rawMu_natural_right X Ψ x y)
  associativity X Y Z := by
    ext ⟨⟨q₁, q₂⟩, q₃⟩; exact Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
      Quotient.sound (raw_associativity_stateIso X Y Z x y z)
  left_unitality X := by
    ext ⟨⟨⟩, q⟩
    exact Quotient.inductionOn q fun x ↦ (Quotient.sound (raw_left_unitality_stateIso X x)).symm
  right_unitality X := by
    ext ⟨q, ⟨⟩⟩
    exact Quotient.inductionOn q fun x ↦ (Quotient.sound (raw_right_unitality_stateIso X x)).symm

/-- Evaluation of `generalFunctor`'s monoidal unit `ε`. -/
theorem generalFunctor_ε_apply (u : 𝟙_ (Type 1)) :
    Functor.LaxMonoidal.ε generalFunctor u =
      Quotient.mk (rawSetoid (𝟙_ (WiringBox SmoothMan))) (rawEps u) := rfl
/-- Evaluation of `generalFunctor`'s binary laxator `μ` on quotient classes. -/
theorem generalFunctor_μ_mk (X Y : WiringBox SmoothMan) (x : RawOpenSystem X)
    (y : RawOpenSystem Y) :
    Functor.LaxMonoidal.μ generalFunctor X Y
      (Quotient.mk (rawSetoid X) x, Quotient.mk (rawSetoid Y) y) =
      Quotient.mk (rawSetoid (X ⊗ Y)) (rawMu X Y (x, y)) := rfl

/-- Lax braided (symmetric) monoidal structure on `generalFunctor`. -/
instance instLaxBraidedGeneralFunctor : generalFunctor.LaxBraided where
  braided X Y := by
    ext ⟨q₁, q₂⟩
    exact Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Quotient.sound (raw_braided_stateIso X Y x y)

/-- The general `W`-algebra of open dynamical systems, packaged as an `SMCAlgebra`. -/
@[expose] def generalAlgebra : SMCAlgebra.{1, 0, 1} (WiringBox SmoothMan) :=
  LaxMonoidalFunctor.of generalFunctor

@[simp] lemma generalAlgebra_toFunctor : generalAlgebra.toFunctor = generalFunctor := rfl

/-- Iterated product of a right-associated list of raw open systems. -/
@[expose] def rawMuList : (L : List (WiringBox SmoothMan)) → tensorList (L.map RawOpenSystem) →
    RawOpenSystem (tensorList L)
  | [], u => rawEps u
  | X :: Xs, (x, xs) => rawMu X (tensorList Xs) (x, rawMuList Xs xs)

/-- Map a right-associated list of raw open systems to their quotient classes. -/
@[expose] def quotList : (L : List (WiringBox SmoothMan)) → tensorList (L.map RawOpenSystem) →
    tensorList (L.map generalFunctor.obj)
  | [], u => u
  | X :: Xs, (x, xs) => (Quotient.mk (rawSetoid X) x, quotList Xs xs)

/-- Right-associated disjoint union of the state-variable sets of a list of raw open systems. -/
@[expose] def stateVarsList : (L : List (WiringBox SmoothMan)) →
    tensorList (L.map RawOpenSystem) → TypedFinSet SmoothMan
  | [], _ => TypedFinSet.empty
  | _ :: Xs, (x, xs) => x.stateVars.sum (stateVarsList Xs xs)

/-- Indexed lookup of the `i`-th state-variable set in a list of raw open systems. -/
@[expose] def stateVarsAt : (L : List (WiringBox SmoothMan)) → tensorList (L.map RawOpenSystem) →
    Fin L.length → TypedFinSet SmoothMan
  | [], _, i => Fin.elim0 i
  | _ :: Xs, (x, xs), i => Fin.cases x.stateVars (stateVarsAt Xs xs) i

@[simp] lemma rawMuList_stateVars :
    ∀ (L : List (WiringBox SmoothMan)) (xs : tensorList (L.map RawOpenSystem)),
      (rawMuList L xs).stateVars = stateVarsList L xs
  | [], _ => rfl
  | _ :: Xs, (_, xs) => congrArg (TypedFinSet.sum _) (rawMuList_stateVars Xs xs)

/-- Canonical typed bijection identifying `stateVarsList L xs` with `TypedFinSet.sigma`
(`∐_{i=1}^n S_i`). -/
def stateVarsListIsoSigma :
    (L : List (WiringBox SmoothMan)) → (xs : tensorList (L.map RawOpenSystem)) →
      stateVarsList L xs ≅ TypedFinSet.sigma (stateVarsAt L xs)
  | [], _ => TypedFinSet.isoOfEquiv
      ⟨fun e ↦ e.elim, fun p ↦ Fin.elim0 p.1, fun e ↦ e.elim, fun p ↦ Fin.elim0 p.1⟩
      fun e ↦ e.elim
  | _ :: Xs, (x, xs) =>
      (Iso.refl x.stateVars ⊗ᵢ stateVarsListIsoSigma Xs xs) ≪≫
      TypedFinSet.isoOfEquiv
        { toFun := fun | .inl a => ⟨0, a⟩ | .inr ⟨j, b⟩ => ⟨j.succ, b⟩
          invFun := fun ⟨i, c⟩ ↦
            Fin.cases (motive := fun i ↦ (stateVarsAt (_ :: Xs) (x, xs) i).carrier →
              x.stateVars.carrier ⊕ (Σ j : Fin Xs.length, (stateVarsAt Xs xs j).carrier))
              Sum.inl (fun j b ↦ Sum.inr ⟨j, b⟩) i c
          left_inv := fun s ↦ by rcases s with a | ⟨j, b⟩ <;> rfl
          right_inv := fun ⟨i, c⟩ ↦ by revert c; exact Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i }
        fun s ↦ by rcases s with a | ⟨j, b⟩ <;> rfl

private lemma μList_generalFunctor_quotList :
    ∀ (L : List (WiringBox SmoothMan)) (xs : tensorList (L.map RawOpenSystem)),
      MonoidalOperad.μList generalFunctor L (quotList L xs) =
        Quotient.mk (rawSetoid (tensorList L)) (rawMuList L xs)
  | [], _ => rfl
  | X :: Xs, (x, xs) => by
      change Functor.LaxMonoidal.μ generalFunctor X (tensorList Xs)
        (Quotient.mk (rawSetoid X) x, MonoidalOperad.μList generalFunctor Xs (quotList Xs xs)) = _
      rw [μList_generalFunctor_quotList Xs xs]; rfl

/-- Operadic evaluation of `generalAlgebra` on a list `[X₁, ..., Xₙ]` of boxes acts on quotient
classes by forming the iterated product `rawMuList L xs` and applying `rawMap Φ`. -/
theorem generalEval_list {L : List (WiringBox SmoothMan)} {Y : WiringBox SmoothMan}
    (Φ : MonoidalOperad.Hom L Y) (xs : tensorList (L.map RawOpenSystem)) :
    SMCAlgebra.eval generalAlgebra Φ (quotList L xs) =
      Quotient.mk (rawSetoid Y) (rawMap Φ (rawMuList L xs)) := by
  rw [SMCAlgebra.eval_def, MonoidalOperad.mapFunctor_def]
  change generalFunctor.map Φ (MonoidalOperad.μList generalFunctor L (quotList L xs)) = _
  rw [μList_generalFunctor_quotList L xs]; rfl

/-- Every representative of `SMCAlgebra.eval generalAlgebra Φ (quotList L xs)` has state-variable
set canonically isomorphic to `TypedFinSet.sigma (stateVarsAt L xs)` (`∐_{i=1}^n S_i`,
`main.tex` L1500). -/
theorem generalEval_list_stateVars {L : List (WiringBox SmoothMan)} {Y : WiringBox SmoothMan}
    (Φ : MonoidalOperad.Hom L Y) (xs : tensorList (L.map RawOpenSystem))
    (y : RawOpenSystem Y)
    (hy : Quotient.mk (rawSetoid Y) y = SMCAlgebra.eval generalAlgebra Φ (quotList L xs)) :
    Nonempty (y.stateVars ≅ TypedFinSet.sigma (stateVarsAt L xs)) := by
  rw [generalEval_list] at hy; obtain ⟨e, _, _⟩ := Quotient.exact hy
  exact ⟨e ≪≫ eqToIso (rawMuList_stateVars L xs) ≪≫ stateVarsListIsoSigma L xs⟩

end Papers.arxiv_1408_1598

end
