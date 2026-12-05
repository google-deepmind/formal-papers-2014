module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.LinearWiringBlocks

/-!
# The Linear Algebra of Open Dynamical Systems on Wiring Diagrams

Formalizes the linear `W_L`-algebra of open dynamical systems from Section 5 of `arXiv:1408.1598`
(Definition 5.4, Eq. (13), Proposition 5.5, Eq. (15)):
`RawLinOpenSystem`, `linOpenDynSysTransport`, the matrix wiring action `rawLinMap`
(`rawLinMap_toProdHom`, `rawLinMap_dyn_eq_diagram`, `rawLinMap_id`, `rawLinMap_comp`),
`(rawLinEps, rawLinMu)`, `LinStateIso` (`rawLinSetoid`, respect, naturality, coherence, and the
braiding counterexample `rawLinMu_braiding_ne`), and the quotiented symmetric lax monoidal
`W_L`-algebra `linearFunctor` / `linearAlgebra` (`linearEval_list`, `linearEval_list_stateVars`).

## Source correspondence

* Definition 5.4, Eq. (13): `RawLinOpenSystem`, `rawLinMap`,
  `rawLinMap_toProdHom`, `rawLinMap_toProdHom_blockHom`, `rawLinMap_dyn_eq_diagram`,
  `rawLinEps`, `rawLinMu`.
* Proposition 5.5, Eq. (15): `rawLinMap_id`, `rawLinMap_comp`, `LinStateIso`,
  `rawLinMu_braiding_ne`, `LinOpenSystemsQuot`, `linearFunctor`, `instLaxMonoidalLinearFunctor`,
  `instLaxBraidedLinearFunctor`, `linearAlgebra`, `linearEval_list`, `linearEval_list_stateVars`.

## Formalization notes

In Proposition 5.5 of `arXiv:1408.1598`, coherence for the lax monoidal structure on raw pairs
`(S, f)` holds only up to canonical state-variable isomorphism (`LinStateIso`), not as literal
equality (`rawLinMu_braiding_ne` exhibits a concrete counterexample on a one-output real box
with identical `S + S`). Quotienting by `LinStateIso` yields `linearFunctor`.
-/

public section
noncomputable section

namespace Papers.arxiv_1408_1598

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite

private lemma linEuc_fst_eq (E F : LinEuc) :
    CartesianMonoidalCategory.fst E F = LinEuc.prodFst E F := rfl
private lemma linEuc_snd_eq (E F : LinEuc) :
    CartesianMonoidalCategory.snd E F = LinEuc.prodSnd E F := rfl
private lemma linEuc_lift_eq {T E F : LinEuc} (f : T ⟶ E) (g : T ⟶ F) :
    CartesianMonoidalCategory.lift f g = LinEuc.prodLift f g := rfl
private lemma linEuc_tensorHom_eq {E₁ E₂ F₁ F₂ : LinEuc} (f : E₁ ⟶ E₂) (g : F₁ ⟶ F₂) :
    f ⊗ₘ g = LinEuc.prodMap f g := by
  apply LinEuc.prod_hom_ext
  · rw [LinEuc.prodMap_fst, ← linEuc_fst_eq, ← linEuc_fst_eq,
      CartesianMonoidalCategory.tensorHom_fst]
  · rw [LinEuc.prodMap_snd, ← linEuc_snd_eq, ← linEuc_snd_eq,
      CartesianMonoidalCategory.tensorHom_snd]


/-! ### Raw linear open systems on a wiring box, transport, and matrix action -/

/-- A raw linear open dynamical system `(S, f)` on a `LinEuc`-typed wiring box `X`. -/
structure RawLinOpenSystem (X : WiringBox LinEuc) : Type 1 where
  /-- The typed finite set `S` of state variables. -/
  stateVars : TypedFinSet LinEuc
  /-- The linear differential equation `f^in : S̄ × X̄^in ⟶ S̄`. -/
  dyn : stateVars.depProdObj.prod X.input.depProdObj ⟶ stateVars.depProdObj
  /-- The linear readout map `f^out : S̄ ⟶ X̄^out`. -/
  readout : stateVars.depProdObj ⟶ X.output.depProdObj

namespace RawLinOpenSystem

/-- The Euclidean state space `S̄ = depProdObj S` of a raw linear open system. -/
abbrev stateSpace {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) : LinEuc :=
  sys.stateVars.depProdObj

/-- View a raw linear open system on `X` as an object of `LinOpenDynSys`. -/
@[expose] def toLinOpenDynSys {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) : LinOpenDynSys :=
  ⟨sys.stateVars.depProdObj, X.input.depProdObj, X.output.depProdObj, sys.dyn, sys.readout⟩

@[simp] lemma toLinOpenDynSys_state {X : WiringBox LinEuc} (s : RawLinOpenSystem X) :
    s.toLinOpenDynSys.state = s.stateVars.depProdObj := rfl
@[simp] lemma toLinOpenDynSys_input {X : WiringBox LinEuc} (s : RawLinOpenSystem X) :
    s.toLinOpenDynSys.input = X.input.depProdObj := rfl
@[simp] lemma toLinOpenDynSys_output {X : WiringBox LinEuc} (s : RawLinOpenSystem X) :
    s.toLinOpenDynSys.output = X.output.depProdObj := rfl
@[simp] lemma toLinOpenDynSys_dyn {X : WiringBox LinEuc} (s : RawLinOpenSystem X) :
    s.toLinOpenDynSys.dyn = s.dyn := rfl
@[simp] lemma toLinOpenDynSys_readout {X : WiringBox LinEuc} (s : RawLinOpenSystem X) :
    s.toLinOpenDynSys.readout = s.readout := rfl

/-- The state-to-state block `f^{S,S} : S̄ ⟶ S̄` of a raw linear open system. -/
def dynMM {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    sys.stateSpace ⟶ sys.stateSpace :=
  sys.toLinOpenDynSys.dynMM

/-- Definitional formula for `RawLinOpenSystem.dynMM`. -/
lemma dynMM_def {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    sys.dynMM = LinEuc.prodInl sys.stateSpace X.input.depProdObj ≫ sys.dyn := by
  exact sys.toLinOpenDynSys.dynMM_def

/-- The input-to-state block `f^{S,X} : X̄^in ⟶ S̄` of a raw linear open system. -/
def dynMU {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    X.input.depProdObj ⟶ sys.stateSpace :=
  sys.toLinOpenDynSys.dynMU

/-- Definitional formula for `RawLinOpenSystem.dynMU`. -/
lemma dynMU_def {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    sys.dynMU = LinEuc.prodInr sys.stateSpace X.input.depProdObj ≫ sys.dyn := by
  exact sys.toLinOpenDynSys.dynMU_def

/-- Additive block decomposition of `sys.dyn`. -/
theorem dyn_eq_add {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    sys.dyn =
      LinEuc.prodFst sys.stateSpace X.input.depProdObj ≫ sys.dynMM +
        LinEuc.prodSnd sys.stateSpace X.input.depProdObj ≫ sys.dynMU :=
  sys.toLinOpenDynSys.dyn_eq_add

/-- Combined linear map `S̄ × X̄^in ⟶ S̄ × X̄^out` of a raw linear open system. -/
@[expose] def toProdHom {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    sys.stateSpace.prod X.input.depProdObj ⟶ sys.stateSpace.prod X.output.depProdObj :=
  sys.toLinOpenDynSys.toProdHom

@[reassoc (attr := simp)] theorem toProdHom_fst {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    sys.toProdHom ≫ LinEuc.prodFst sys.stateSpace X.output.depProdObj = sys.dyn :=
  sys.toLinOpenDynSys.toProdHom_fst

@[reassoc (attr := simp)] theorem toProdHom_snd {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    sys.toProdHom ≫ LinEuc.prodSnd sys.stateSpace X.output.depProdObj =
      LinEuc.prodFst sys.stateSpace X.input.depProdObj ≫ sys.readout :=
  sys.toLinOpenDynSys.toProdHom_snd

/-- Block-matrix presentation of `sys.toProdHom`. -/
theorem toProdHom_eq_blockHom {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    sys.toProdHom = LinEuc.blockHom sys.dynMM sys.dynMU sys.readout 0 :=
  sys.toLinOpenDynSys.toProdHom_eq_blockHom

/-- Equivalence identifying `RawLinOpenSystem X` with pairs `(S, f)` where
`S : TypedFinSet LinEuc` and `f : LinOpenDynSys` has spaces `(S̄, X̄^in, X̄^out)`. -/
@[expose] def equivSigmaLinOpenDynSys (X : WiringBox LinEuc) :
    RawLinOpenSystem X ≃ { P : (_ : TypedFinSet LinEuc) × LinOpenDynSys //
      P.2.state = P.1.depProdObj ∧ P.2.input = X.input.depProdObj ∧
      P.2.output = X.output.depProdObj } where
  toFun sys := ⟨⟨sys.stateVars, sys.toLinOpenDynSys⟩, rfl, rfl, rfl⟩
  invFun := fun ⟨⟨S, ⟨_, _, _, d, r⟩⟩, hs, hi, ho⟩ ↦ by
    dsimp only at hs hi ho; subst hs; subst hi; subst ho; exact ⟨S, d, r⟩
  left_inv sys := by rcases sys with ⟨S, d, r⟩; rfl
  right_inv := by
    rintro ⟨⟨S, ⟨_, _, _, d, r⟩⟩, hs, hi, ho⟩
    dsimp only at hs hi ho; subst hs; subst hi; subst ho; rfl

private lemma ext_same_state {X : WiringBox LinEuc} {S : TypedFinSet LinEuc}
    {d₁ d₂ : S.depProdObj.prod X.input.depProdObj ⟶ S.depProdObj}
    {r₁ r₂ : S.depProdObj ⟶ X.output.depProdObj} (hd : d₁ = d₂) (hr : r₁ = r₂) :
    (⟨S, d₁, r₁⟩ : RawLinOpenSystem X) = ⟨S, d₂, r₂⟩ := by subst hd; subst hr; rfl

end RawLinOpenSystem

/-- Transport a linear open dynamical system `L` along linear isomorphisms on state, input, and
output spaces. -/
@[expose] def linOpenDynSysTransport (L : LinOpenDynSys) {M₂ U₂in U₂out : LinEuc}
    (eM : L.state ≅ M₂) (eIn : L.input ≅ U₂in) (eOut : L.output ≅ U₂out) : LinOpenDynSys :=
  L.transport eM eIn eOut

/-- Canonical isomorphism `L ≅ linOpenDynSysTransport L eM eIn eOut` in `LinOpenDynSys`. -/
@[expose] def linOpenDynSysTransportIso (L : LinOpenDynSys) {M₂ U₂in U₂out : LinEuc}
    (eM : L.state ≅ M₂) (eIn : L.input ≅ U₂in) (eOut : L.output ≅ U₂out) :
    L ≅ linOpenDynSysTransport L eM eIn eOut :=
  L.isoTransport eM eIn eOut

/-- Action of a linear wiring diagram `Φ : X ⟶ Y` on raw linear open systems
(Definition 5.4, Eq. (13)). -/
@[expose] def rawLinMap {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) (sys : RawLinOpenSystem X) :
    RawLinOpenSystem Y where
  stateVars := sys.stateVars
  dyn :=
    LinEuc.prodFst sys.stateSpace Y.input.depProdObj ≫
        (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM) +
      LinEuc.prodSnd sys.stateSpace Y.input.depProdObj ≫
        (linPhiXY Φ ≫ sys.dynMU)
  readout := sys.readout ≫ linPhiYX Φ

@[simp] lemma rawLinMap_stateVars {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) (sys : RawLinOpenSystem X) :
    (rawLinMap Φ sys).stateVars = sys.stateVars := rfl

@[simp] lemma rawLinMap_readout {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) (sys : RawLinOpenSystem X) :
    (rawLinMap Φ sys).readout = sys.readout ≫ linPhiYX Φ := rfl

/-- Definitional formula for `(rawLinMap Φ sys).dyn`. -/
lemma rawLinMap_dyn_def {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) (sys : RawLinOpenSystem X) :
    (rawLinMap Φ sys).dyn =
      LinEuc.prodFst sys.stateSpace Y.input.depProdObj ≫
          (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM) +
        LinEuc.prodSnd sys.stateSpace Y.input.depProdObj ≫
          (linPhiXY Φ ≫ sys.dynMU) := rfl

@[simp] theorem rawLinMap_dynMM {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) (sys : RawLinOpenSystem X) :
    (rawLinMap Φ sys).dynMM = sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM := by
  refine (RawLinOpenSystem.dynMM_def (rawLinMap Φ sys)).trans ?_
  change LinEuc.prodInl sys.stateSpace Y.input.depProdObj ≫
    (LinEuc.prodFst sys.stateSpace Y.input.depProdObj ≫
        (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM) +
      LinEuc.prodSnd sys.stateSpace Y.input.depProdObj ≫ (linPhiXY Φ ≫ sys.dynMU)) = _
  rw [Preadditive.comp_add, LinEuc.prodInl_fst_assoc, LinEuc.prodInl_snd_assoc, zero_comp,
    add_zero]

@[simp] theorem rawLinMap_dynMU {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) (sys : RawLinOpenSystem X) :
    (rawLinMap Φ sys).dynMU = linPhiXY Φ ≫ sys.dynMU := by
  refine (RawLinOpenSystem.dynMU_def (rawLinMap Φ sys)).trans ?_
  change LinEuc.prodInr sys.stateSpace Y.input.depProdObj ≫
    (LinEuc.prodFst sys.stateSpace Y.input.depProdObj ≫
        (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM) +
      LinEuc.prodSnd sys.stateSpace Y.input.depProdObj ≫ (linPhiXY Φ ≫ sys.dynMU)) = _
  rw [Preadditive.comp_add, LinEuc.prodInr_fst_assoc, LinEuc.prodInr_snd_assoc, zero_comp,
    zero_add]

/-- Explicit `2 × 2` block-matrix expansion of `(rawLinMap Φ sys).toProdHom`
(Eq. (13)). -/
theorem rawLinMap_toProdHom_blockHom {X Y : WiringBox LinEuc} (Φ : X ⟶ Y)
    (sys : RawLinOpenSystem X) :
    (rawLinMap Φ sys).toProdHom =
      LinEuc.blockHom (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM)
        (linPhiXY Φ ≫ sys.dynMU) (sys.readout ≫ linPhiYX Φ) 0 := by
  rw [RawLinOpenSystem.toProdHom_eq_blockHom, rawLinMap_dynMM, rawLinMap_dynMU, rawLinMap_readout]
  rfl

/-- Matrix equation for the wiring-diagram action on linear open systems (Eq. (13)). -/
theorem rawLinMap_toProdHom {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) (sys : RawLinOpenSystem X) :
    (rawLinMap Φ sys).toProdHom =
      LinEuc.blockHom sys.readout 0 0 (𝟙 Y.input.depProdObj) ≫
        Φ.depProdIso.hom ≫
        LinEuc.blockHom sys.dynMU 0 0 (𝟙 Y.output.depProdObj) +
      LinEuc.blockHom sys.dynMM 0 0 0 := by
  refine (rawLinMap_toProdHom_blockHom Φ sys).trans ?_
  change LinEuc.blockHom (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM)
      (linPhiXY Φ ≫ sys.dynMU) (sys.readout ≫ linPhiYX Φ) 0 =
    LinEuc.blockHom sys.readout 0 0 (𝟙 Y.input.depProdObj) ≫ Φ.depProdIso.hom ≫
      LinEuc.blockHom sys.dynMU 0 0 (𝟙 Y.output.depProdObj) +
    LinEuc.blockHom sys.dynMM 0 0 0
  rw [depProdIso_hom_eq_blockHom]
  simp only [LinEuc.blockHom_comp, comp_zero, zero_comp, add_zero, zero_add,
    Category.id_comp, Category.comp_id]
  rw [LinEuc.blockHom_add, add_zero, add_zero, add_zero]

/-- The dynamics `(rawLinMap Φ sys).dyn` equals the `prodLift` feedback formula in `LinEuc`. -/
theorem rawLinMap_dyn_eq_prodLift {X Y : WiringBox LinEuc} (Φ : X ⟶ Y)
    (sys : RawLinOpenSystem X) :
    (rawLinMap Φ sys).dyn =
      LinEuc.prodLift (LinEuc.prodFst sys.stateSpace Y.input.depProdObj)
        (LinEuc.prodLift (LinEuc.prodFst sys.stateSpace Y.input.depProdObj ≫ sys.readout)
          (LinEuc.prodSnd sys.stateSpace Y.input.depProdObj) ≫ Φ.depProdIn) ≫ sys.dyn := by
  conv_rhs => rw [sys.dyn_eq_add, depProdIn_eq_add Φ]
  simp only [Preadditive.comp_add, Preadditive.add_comp, LinEuc.prodLift_fst_assoc,
    LinEuc.prodLift_snd_assoc, Category.assoc]
  rw [add_comm (LinEuc.prodFst _ _ ≫ sys.dynMM), rawLinMap_dyn_def, Preadditive.comp_add]
  abel

/-- The dynamics `(rawLinMap Φ sys).dyn` equals the 3-step commutative diagram of
Eq. (10) evaluated in `LinEuc`. -/
theorem rawLinMap_dyn_eq_diagram {X Y : WiringBox LinEuc} (Φ : X ⟶ Y)
    (sys : RawLinOpenSystem X) :
    (rawLinMap Φ sys).dyn =
      (LinEuc.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Y.input.depProdObj) ≫
        (α_ sys.stateSpace sys.stateSpace Y.input.depProdObj).hom ≫
        (sys.stateSpace ◁ (sys.readout ⊗ₘ 𝟙 Y.input.depProdObj)) ≫
        (sys.stateSpace ◁ Φ.depProdIn) ≫ sys.dyn := by
  rw [rawLinMap_dyn_eq_prodLift]
  simp only [← Category.assoc]
  refine congrArg (· ≫ sys.dyn) ?_
  apply LinEuc.prod_hom_ext
  · simp only [LinEuc.prodLift_fst, Category.assoc, ← MonoidalCategory.id_tensorHom,
      linEuc_tensorHom_eq, LinEuc.prodMap_fst, Category.comp_id]
    change LinEuc.prodFst sys.stateSpace Y.input.depProdObj =
      (LinEuc.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Y.input.depProdObj) ≫
        (α_ sys.stateSpace sys.stateSpace Y.input.depProdObj).hom ≫
        CartesianMonoidalCategory.fst sys.stateSpace (sys.stateSpace ⊗ Y.input.depProdObj)
    rw [CartesianMonoidalCategory.associator_hom_fst, linEuc_tensorHom_eq, linEuc_fst_eq,
      linEuc_fst_eq]
    change _ = LinEuc.prodMap (LinEuc.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace))
      (𝟙 Y.input.depProdObj) ≫ LinEuc.prodFst (sys.stateSpace.prod sys.stateSpace) _ ≫ _
    rw [LinEuc.prodMap_fst_assoc, LinEuc.prodLift_fst, Category.comp_id]
  · simp only [Category.assoc, ← MonoidalCategory.id_tensorHom, linEuc_tensorHom_eq,
      LinEuc.prodMap_snd, LinEuc.prodLift_snd]
    simp only [← Category.assoc]
    refine congrArg (· ≫ Φ.depProdIn) ?_
    apply LinEuc.prod_hom_ext
    · simp only [LinEuc.prodLift_fst, Category.assoc]
      change LinEuc.prodFst sys.stateSpace Y.input.depProdObj ≫ sys.readout =
        (LinEuc.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Y.input.depProdObj) ≫
          (α_ sys.stateSpace sys.stateSpace Y.input.depProdObj).hom ≫
          LinEuc.prodMap (𝟙 sys.stateSpace) (LinEuc.prodMap sys.readout (𝟙 Y.input.depProdObj)) ≫
          LinEuc.prodSnd sys.stateSpace (X.output.depProdObj.prod Y.input.depProdObj) ≫
          LinEuc.prodFst X.output.depProdObj Y.input.depProdObj
      rw [LinEuc.prodMap_snd_assoc, LinEuc.prodMap_fst]
      change _ = (LinEuc.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Y.input.depProdObj) ≫
          (α_ sys.stateSpace sys.stateSpace Y.input.depProdObj).hom ≫
          CartesianMonoidalCategory.snd sys.stateSpace (sys.stateSpace ⊗ Y.input.depProdObj) ≫
          CartesianMonoidalCategory.fst sys.stateSpace Y.input.depProdObj ≫ sys.readout
      rw [CartesianMonoidalCategory.associator_hom_snd_fst_assoc, linEuc_tensorHom_eq,
        linEuc_fst_eq, linEuc_snd_eq]
      change _ = LinEuc.prodMap (LinEuc.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace))
        (𝟙 Y.input.depProdObj) ≫ LinEuc.prodFst (sys.stateSpace.prod sys.stateSpace) _ ≫ _
      rw [LinEuc.prodMap_fst_assoc, LinEuc.prodLift_snd_assoc, Category.id_comp]
    · simp only [LinEuc.prodLift_snd, Category.assoc]
      change LinEuc.prodSnd sys.stateSpace Y.input.depProdObj =
        (LinEuc.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Y.input.depProdObj) ≫
          (α_ sys.stateSpace sys.stateSpace Y.input.depProdObj).hom ≫
          LinEuc.prodMap (𝟙 sys.stateSpace) (LinEuc.prodMap sys.readout (𝟙 Y.input.depProdObj)) ≫
          LinEuc.prodSnd sys.stateSpace (X.output.depProdObj.prod Y.input.depProdObj) ≫
          LinEuc.prodSnd X.output.depProdObj Y.input.depProdObj
      rw [LinEuc.prodMap_snd_assoc, LinEuc.prodMap_snd, Category.comp_id]
      change _ = (LinEuc.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace) ⊗ₘ 𝟙 Y.input.depProdObj) ≫
          (α_ sys.stateSpace sys.stateSpace Y.input.depProdObj).hom ≫
          CartesianMonoidalCategory.snd sys.stateSpace (sys.stateSpace ⊗ Y.input.depProdObj) ≫
          CartesianMonoidalCategory.snd sys.stateSpace Y.input.depProdObj
      rw [CartesianMonoidalCategory.associator_hom_snd_snd, linEuc_tensorHom_eq, linEuc_snd_eq]
      change _ = LinEuc.prodMap (LinEuc.prodLift (𝟙 sys.stateSpace) (𝟙 sys.stateSpace))
        (𝟙 Y.input.depProdObj) ≫ LinEuc.prodSnd (sys.stateSpace.prod sys.stateSpace) _
      rw [LinEuc.prodMap_snd, Category.comp_id]

/-- Functorial identity law `rawLinMap (𝟙 X) sys = sys`. -/
@[simp] theorem rawLinMap_id {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    rawLinMap (𝟙 X) sys = sys := by
  refine RawLinOpenSystem.ext_same_state ?_ ?_
  · rw [linPhiXX_id, linPhiXY_id]
    simp only [zero_comp, comp_zero, zero_add, Category.id_comp, ← sys.dyn_eq_add]
  · rw [linPhiYX_id, Category.comp_id]

/-- Functorial composition law `rawLinMap (Φ ≫ Ψ) sys = rawLinMap Ψ (rawLinMap Φ sys)` proved via
the `2 × 2` block-matrix calculation Eq. (15). -/
@[simp] theorem rawLinMap_comp {X Y Z : WiringBox LinEuc} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z)
    (sys : RawLinOpenSystem X) :
    rawLinMap (Φ ≫ Ψ) sys = rawLinMap Ψ (rawLinMap Φ sys) := by
  have h1 : (rawLinMap Ψ (rawLinMap Φ sys)).toProdHom =
      LinEuc.blockHom (sys.readout ≫ linPhiYX Φ) 0 0 (𝟙 Z.input.depProdObj) ≫
        Ψ.depProdIso.hom ≫
        LinEuc.blockHom (linPhiXY Φ ≫ sys.dynMU) 0 0 (𝟙 Z.output.depProdObj) +
      LinEuc.blockHom (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM) 0 0 0 := by
    refine (rawLinMap_toProdHom Ψ (rawLinMap Φ sys)).trans ?_
    exact congrArg₂ (· + ·)
      (congrArg₂ (· ≫ Ψ.depProdIso.hom ≫ ·)
        (congrArg (fun f ↦ LinEuc.blockHom f 0 0 (𝟙 Z.input.depProdObj)) (rawLinMap_readout Φ sys))
        (congrArg (fun f ↦ LinEuc.blockHom f 0 0 (𝟙 Z.output.depProdObj)) (rawLinMap_dynMU Φ sys)))
      (congrArg (fun f ↦ LinEuc.blockHom f 0 0 0) (rawLinMap_dynMM Φ sys))
  have hmid :
      LinEuc.blockHom (sys.readout ≫ linPhiYX Φ) 0 0 (𝟙 Z.input.depProdObj) ≫
        Ψ.depProdIso.hom ≫
        LinEuc.blockHom (linPhiXY Φ ≫ sys.dynMU) 0 0 (𝟙 Z.output.depProdObj) +
      LinEuc.blockHom (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM) 0 0 0 =
      LinEuc.blockHom sys.readout 0 0 (𝟙 Z.input.depProdObj) ≫
        (Φ ≫ Ψ).depProdIso.hom ≫
        LinEuc.blockHom sys.dynMU 0 0 (𝟙 Z.output.depProdObj) +
      LinEuc.blockHom sys.dynMM 0 0 0 := by
    rw [depProdIso_comp_blockHom Φ Ψ, depProdIso_hom_eq_blockHom Ψ]
    simp only [Preadditive.comp_add, Preadditive.add_comp, LinEuc.blockHom_comp,
      comp_zero, zero_comp, add_zero, zero_add, Category.id_comp, Category.comp_id,
      Category.assoc]
    rw [LinEuc.blockHom_add, LinEuc.blockHom_add, LinEuc.blockHom_add]
    simp only [add_zero, add_assoc]
  have hprod : (rawLinMap (Φ ≫ Ψ) sys).toProdHom = (rawLinMap Ψ (rawLinMap Φ sys)).toProdHom :=
    (rawLinMap_toProdHom (Φ ≫ Ψ) sys).trans (hmid.symm.trans h1.symm)
  refine RawLinOpenSystem.ext_same_state ?_ ?_
  · have hf := congrArg (· ≫ LinEuc.prodFst sys.stateSpace Z.output.depProdObj) hprod
    exact ((rawLinMap (Φ ≫ Ψ) sys).toProdHom_fst).symm.trans
      (hf.trans (rawLinMap Ψ (rawLinMap Φ sys)).toProdHom_fst)
  · have hr := congrArg (fun k ↦ LinEuc.prodInl sys.stateSpace Z.input.depProdObj ≫ k ≫
      LinEuc.prodSnd sys.stateSpace Z.output.depProdObj) hprod
    have hL : LinEuc.prodInl sys.stateSpace Z.input.depProdObj ≫
        (rawLinMap (Φ ≫ Ψ) sys).toProdHom ≫ LinEuc.prodSnd sys.stateSpace Z.output.depProdObj =
        (rawLinMap (Φ ≫ Ψ) sys).readout := by
      change LinEuc.prodInl _ _ ≫ (rawLinMap (Φ ≫ Ψ) sys).toProdHom ≫
        LinEuc.prodSnd (rawLinMap (Φ ≫ Ψ) sys).stateSpace Z.output.depProdObj = _
      rw [RawLinOpenSystem.toProdHom_snd, LinEuc.prodInl_fst_assoc]
    have hR : LinEuc.prodInl sys.stateSpace Z.input.depProdObj ≫
        (rawLinMap Ψ (rawLinMap Φ sys)).toProdHom ≫
          LinEuc.prodSnd sys.stateSpace Z.output.depProdObj =
        (rawLinMap Ψ (rawLinMap Φ sys)).readout := by
      change LinEuc.prodInl _ _ ≫ (rawLinMap Ψ (rawLinMap Φ sys)).toProdHom ≫
        LinEuc.prodSnd (rawLinMap Ψ (rawLinMap Φ sys)).stateSpace Z.output.depProdObj = _
      rw [RawLinOpenSystem.toProdHom_snd, LinEuc.prodInl_fst_assoc]
    exact hL.symm.trans (hr.trans hR)

/-! ### Raw lax monoidal structure `(rawLinEps, rawLinMu)` -/

/-- The unit raw linear open system on the closed empty box `𝟙_ (WiringBox LinEuc)`. -/
@[expose] def rawLinEps : PUnit.{2} → RawLinOpenSystem (𝟙_ (WiringBox LinEuc)) := fun _ ↦
  let L₀ := linOpenDynSysTransport LinOpenDynSys.zero
    TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso
  ⟨TypedFinSet.empty, L₀.dyn, L₀.readout⟩

/-- Binary monoidal product `rawLinMu` on raw linear open systems (Definition 5.4). -/
@[expose] def rawLinMu (X Y : WiringBox LinEuc) :
    RawLinOpenSystem X × RawLinOpenSystem Y → RawLinOpenSystem (X ⊗ Y) := fun p ↦
  let L₁₂ := linOpenDynSysTransport (LinOpenDynSys.prod p.1.toLinOpenDynSys p.2.toLinOpenDynSys)
    (TypedFinSet.depProdSumIso p.1.stateVars p.2.stateVars)
    (TypedFinSet.depProdSumIso X.input Y.input) (TypedFinSet.depProdSumIso X.output Y.output)
  ⟨p.1.stateVars.sum p.2.stateVars, L₁₂.dyn, L₁₂.readout⟩

@[simp] lemma rawLinEps_stateVars (u : PUnit.{2}) :
    (rawLinEps u).stateVars = TypedFinSet.empty := rfl
@[simp] lemma rawLinMu_stateVars (X Y : WiringBox LinEuc) (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMu X Y (x, y)).stateVars = x.stateVars.sum y.stateVars := rfl

/-- Definitional formula for `(rawLinMu X Y (x, y)).readout`. -/
lemma rawLinMu_readout_def (X Y : WiringBox LinEuc) (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMu X Y (x, y)).readout = (TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv ≫
      LinEuc.prodMap x.readout y.readout ≫ (TypedFinSet.depProdSumIso X.output Y.output).hom := rfl

/-- Definitional formula for `(rawLinMu X Y (x, y)).dyn`. -/
lemma rawLinMu_dyn_def (X Y : WiringBox LinEuc) (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMu X Y (x, y)).dyn =
      LinEuc.prodMap (TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv
        (TypedFinSet.depProdSumIso X.input Y.input).inv ≫
      (LinOpenDynSys.prod x.toLinOpenDynSys y.toLinOpenDynSys).dyn ≫
      (TypedFinSet.depProdSumIso x.stateVars y.stateVars).hom := rfl

private def rawLinEpsInv : (rawLinEps PUnit.unit).toLinOpenDynSys ⟶ LinOpenDynSys.zero :=
  (linOpenDynSysTransportIso LinOpenDynSys.zero
    TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso).inv
private def rawLinMuIso {X Y : WiringBox LinEuc} (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    LinOpenDynSys.prod x.toLinOpenDynSys y.toLinOpenDynSys ≅
      (rawLinMu X Y (x, y)).toLinOpenDynSys :=
  linOpenDynSysTransportIso (LinOpenDynSys.prod x.toLinOpenDynSys y.toLinOpenDynSys)
    (TypedFinSet.depProdSumIso x.stateVars y.stateVars)
    (TypedFinSet.depProdSumIso X.input Y.input) (TypedFinSet.depProdSumIso X.output Y.output)
private def linOpenDynSysProdMap {L₁ L₂ M₁ M₂ : LinOpenDynSys} (f : L₁ ⟶ M₁) (g : L₂ ⟶ M₂) :
    LinOpenDynSys.prod L₁ L₂ ⟶ LinOpenDynSys.prod M₁ M₂ :=
  LinOpenDynSys.prodLift (LinOpenDynSys.prodFst L₁ L₂ ≫ f) (LinOpenDynSys.prodSnd L₁ L₂ ≫ g)
private def linOpenDynSysAssoc (L₁ L₂ L₃ : LinOpenDynSys) :
    LinOpenDynSys.prod (LinOpenDynSys.prod L₁ L₂) L₃ ⟶
      LinOpenDynSys.prod L₁ (LinOpenDynSys.prod L₂ L₃) :=
  LinOpenDynSys.prodLift (LinOpenDynSys.prodFst _ _ ≫ LinOpenDynSys.prodFst _ _)
    (LinOpenDynSys.prodLift (LinOpenDynSys.prodFst _ _ ≫ LinOpenDynSys.prodSnd _ _)
      (LinOpenDynSys.prodSnd _ _))
private def linOpenDynSysBraid (L₁ L₂ : LinOpenDynSys) :
    LinOpenDynSys.prod L₁ L₂ ⟶ LinOpenDynSys.prod L₂ L₁ :=
  LinOpenDynSys.prodLift (LinOpenDynSys.prodSnd L₁ L₂) (LinOpenDynSys.prodFst L₁ L₂)

private lemma rawLinEpsInv_stateHom : rawLinEpsInv.stateHom = TypedFinSet.depProdEmptyIso.inv :=
  LinOpenDynSys.isoTransport_inv_stateHom ..
private lemma rawLinEpsInv_inHom : rawLinEpsInv.inHom = TypedFinSet.depProdEmptyIso.inv :=
  LinOpenDynSys.isoTransport_inv_inHom ..
private lemma rawLinEpsInv_outHom : rawLinEpsInv.outHom = TypedFinSet.depProdEmptyIso.inv :=
  LinOpenDynSys.isoTransport_inv_outHom ..
private lemma rawLinMuIso_hom_stateHom {X Y : WiringBox LinEuc} (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMuIso x y).hom.stateHom = (TypedFinSet.depProdSumIso x.stateVars y.stateVars).hom :=
  LinOpenDynSys.isoTransport_hom_stateHom ..
private lemma rawLinMuIso_hom_inHom {X Y : WiringBox LinEuc} (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMuIso x y).hom.inHom = (TypedFinSet.depProdSumIso X.input Y.input).hom :=
  LinOpenDynSys.isoTransport_hom_inHom ..
private lemma rawLinMuIso_hom_outHom {X Y : WiringBox LinEuc} (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMuIso x y).hom.outHom = (TypedFinSet.depProdSumIso X.output Y.output).hom :=
  LinOpenDynSys.isoTransport_hom_outHom ..
private lemma rawLinMuIso_inv_stateHom {X Y : WiringBox LinEuc} (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMuIso x y).inv.stateHom = (TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv :=
  LinOpenDynSys.isoTransport_inv_stateHom ..
private lemma rawLinMuIso_inv_inHom {X Y : WiringBox LinEuc} (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMuIso x y).inv.inHom = (TypedFinSet.depProdSumIso X.input Y.input).inv :=
  LinOpenDynSys.isoTransport_inv_inHom ..
private lemma rawLinMuIso_inv_outHom {X Y : WiringBox LinEuc} (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMuIso x y).inv.outHom = (TypedFinSet.depProdSumIso X.output Y.output).inv :=
  LinOpenDynSys.isoTransport_inv_outHom ..
private lemma linOpenDynSysProdMap_stateHom {L₁ L₂ M₁ M₂ : LinOpenDynSys} (f : L₁ ⟶ M₁)
    (g : L₂ ⟶ M₂) : (linOpenDynSysProdMap f g).stateHom = LinEuc.prodMap f.stateHom g.stateHom :=
  rfl
private lemma linOpenDynSysProdMap_inHom {L₁ L₂ M₁ M₂ : LinOpenDynSys} (f : L₁ ⟶ M₁)
    (g : L₂ ⟶ M₂) : (linOpenDynSysProdMap f g).inHom = LinEuc.prodMap f.inHom g.inHom := rfl
private lemma linOpenDynSysProdMap_outHom {L₁ L₂ M₁ M₂ : LinOpenDynSys} (f : L₁ ⟶ M₁)
    (g : L₂ ⟶ M₂) : (linOpenDynSysProdMap f g).outHom = LinEuc.prodMap f.outHom g.outHom := rfl
private lemma linOpenDynSysAssoc_stateHom (L₁ L₂ L₃ : LinOpenDynSys) :
    (linOpenDynSysAssoc L₁ L₂ L₃).stateHom = (α_ L₁.state L₂.state L₃.state).hom := rfl
private lemma linOpenDynSysAssoc_inHom (L₁ L₂ L₃ : LinOpenDynSys) :
    (linOpenDynSysAssoc L₁ L₂ L₃).inHom = (α_ L₁.input L₂.input L₃.input).hom := rfl
private lemma linOpenDynSysAssoc_outHom (L₁ L₂ L₃ : LinOpenDynSys) :
    (linOpenDynSysAssoc L₁ L₂ L₃).outHom = (α_ L₁.output L₂.output L₃.output).hom := rfl
private lemma linOpenDynSysBraid_stateHom (L₁ L₂ : LinOpenDynSys) :
    (linOpenDynSysBraid L₁ L₂).stateHom = (β_ L₁.state L₂.state).hom := rfl
private lemma linOpenDynSysBraid_inHom (L₁ L₂ : LinOpenDynSys) :
    (linOpenDynSysBraid L₁ L₂).inHom = (β_ L₁.input L₂.input).hom := rfl
private lemma linOpenDynSysBraid_outHom (L₁ L₂ : LinOpenDynSys) :
    (linOpenDynSysBraid L₁ L₂).outHom = (β_ L₁.output L₂.output).hom := rfl

/-! ### State-variable isomorphism `LinStateIso` and strict naturality of `rawLinMu` -/

/-- State-variable isomorphism between two raw linear open systems on the same box `X`. -/
@[expose] def LinStateIso {X : WiringBox LinEuc} (x y : RawLinOpenSystem X) : Prop :=
  ∃ e : x.stateVars ≅ y.stateVars,
    x.dyn ≫ TypedFinSet.depProdMap e.inv =
      LinEuc.prodMap (TypedFinSet.depProdMap e.inv) (𝟙 X.input.depProdObj) ≫ y.dyn ∧
    x.readout = TypedFinSet.depProdMap e.inv ≫ y.readout

/-- Unfolding characterization of `LinStateIso`. -/
lemma linStateIso_iff {X : WiringBox LinEuc} (x y : RawLinOpenSystem X) :
    LinStateIso x y ↔
      ∃ e : x.stateVars ≅ y.stateVars,
        x.dyn ≫ TypedFinSet.depProdMap e.inv =
          LinEuc.prodMap (TypedFinSet.depProdMap e.inv) (𝟙 X.input.depProdObj) ≫ y.dyn ∧
        x.readout = TypedFinSet.depProdMap e.inv ≫ y.readout := Iff.rfl

private lemma linStateIso_of_linOpenDynSysHom {X : WiringBox LinEuc} {x y : RawLinOpenSystem X}
    (e : x.stateVars ≅ y.stateVars) (φ : x.toLinOpenDynSys ⟶ y.toLinOpenDynSys)
    (hstate : φ.stateHom = TypedFinSet.depProdMap e.inv)
    (hin : φ.inHom = 𝟙 X.input.depProdObj) (hout : φ.outHom = 𝟙 X.output.depProdObj) :
    LinStateIso x y :=
  ⟨e, by simpa [hstate, hin] using φ.dyn_comm, by simpa [hstate, hout] using φ.readout_comm⟩

/-- Reflexivity of `LinStateIso`. -/
theorem linStateIso_refl {X : WiringBox LinEuc} (x : RawLinOpenSystem X) : LinStateIso x x :=
  ⟨Iso.refl x.stateVars, by simp, by simp⟩

/-- Symmetry of `LinStateIso`. -/
theorem linStateIso_symm {X : WiringBox LinEuc} {x y : RawLinOpenSystem X} (h : LinStateIso x y) :
    LinStateIso y x := by
  rcases h with ⟨e, hd, hr⟩
  refine ⟨e.symm, ?_, ?_⟩
  · have h1 := congrArg (fun f ↦ LinEuc.prodMap (TypedFinSet.depProdMap e.hom)
      (𝟙 X.input.depProdObj) ≫ f ≫ TypedFinSet.depProdMap e.hom) hd
    rw [Category.assoc, ← TypedFinSet.depProdMap_comp, e.hom_inv_id, TypedFinSet.depProdMap_id,
      Category.comp_id, ← Category.assoc, ← Category.assoc, LinEuc.prodMap_comp,
      ← TypedFinSet.depProdMap_comp, e.inv_hom_id, TypedFinSet.depProdMap_id, Category.id_comp,
      LinEuc.prodMap_id, Category.id_comp] at h1
    exact h1.symm
  · have h2 := congrArg (TypedFinSet.depProdMap e.hom ≫ ·) hr
    rw [← Category.assoc, ← TypedFinSet.depProdMap_comp, e.inv_hom_id, TypedFinSet.depProdMap_id,
      Category.id_comp] at h2; exact h2.symm

/-- Transitivity of `LinStateIso`. -/
theorem linStateIso_trans {X : WiringBox LinEuc} {x y z : RawLinOpenSystem X}
    (hxy : LinStateIso x y) (hyz : LinStateIso y z) : LinStateIso x z := by
  rcases hxy with ⟨e₁, hd₁, hr₁⟩; rcases hyz with ⟨e₂, hd₂, hr₂⟩
  refine ⟨e₁ ≪≫ e₂, ?_, ?_⟩
  · simp only [Iso.trans_inv, TypedFinSet.depProdMap_comp, ← Category.assoc]
    rw [hd₁, Category.assoc, hd₂, ← Category.assoc, LinEuc.prodMap_comp, Category.id_comp]
  · simp only [Iso.trans_inv, TypedFinSet.depProdMap_comp, Category.assoc]; rw [← hr₂, ← hr₁]

/-- Setoid of raw linear open systems on `X` modulo state-variable isomorphism `LinStateIso`. -/
@[expose] def rawLinSetoid (X : WiringBox LinEuc) : Setoid (RawLinOpenSystem X) :=
  ⟨LinStateIso, ⟨linStateIso_refl, linStateIso_symm, linStateIso_trans⟩⟩

/-- `rawLinMap Φ` preserves state-variable isomorphism `LinStateIso`. -/
theorem rawLinMap_respects_stateIso {X Y : WiringBox LinEuc} (Φ : X ⟶ Y)
    {x y : RawLinOpenSystem X} (h : LinStateIso x y) :
    LinStateIso (rawLinMap Φ x) (rawLinMap Φ y) := by
  rcases h with ⟨e, hd, hr⟩
  let s := TypedFinSet.depProdMap e.inv
  have hMM : x.dynMM ≫ s = s ≫ y.dynMM := by
    rw [RawLinOpenSystem.dynMM_def, Category.assoc, hd, ← Category.assoc]
    have hinl : LinEuc.prodInl x.stateSpace X.input.depProdObj ≫
        LinEuc.prodMap s (𝟙 X.input.depProdObj) =
        s ≫ LinEuc.prodInl y.stateSpace X.input.depProdObj := by
      apply LinEuc.prod_hom_ext <;> simp
    rw [hinl, Category.assoc, ← RawLinOpenSystem.dynMM_def]
  have hMU : x.dynMU ≫ s = y.dynMU := by
    rw [RawLinOpenSystem.dynMU_def, Category.assoc, hd, ← Category.assoc]
    have hinr : LinEuc.prodInr x.stateSpace X.input.depProdObj ≫
        LinEuc.prodMap s (𝟙 X.input.depProdObj) =
        LinEuc.prodInr y.stateSpace X.input.depProdObj := by
      apply LinEuc.prod_hom_ext <;> simp
    rw [hinr, ← RawLinOpenSystem.dynMU_def]
  refine ⟨e, ?_, ?_⟩
  · change (LinEuc.prodFst x.stateSpace Y.input.depProdObj ≫
        (x.readout ≫ linPhiXX Φ ≫ x.dynMU + x.dynMM) +
      LinEuc.prodSnd x.stateSpace Y.input.depProdObj ≫ (linPhiXY Φ ≫ x.dynMU)) ≫ s =
      LinEuc.prodMap s (𝟙 Y.input.depProdObj) ≫
        (LinEuc.prodFst y.stateSpace Y.input.depProdObj ≫
          (y.readout ≫ linPhiXX Φ ≫ y.dynMU + y.dynMM) +
        LinEuc.prodSnd y.stateSpace Y.input.depProdObj ≫ (linPhiXY Φ ≫ y.dynMU))
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      LinEuc.prodMap_fst_assoc, LinEuc.prodMap_snd_assoc, Category.id_comp]
    rw [hr, hMM, hMU]; simp only [Category.assoc]; rfl
  · change x.readout ≫ linPhiYX Φ = s ≫ y.readout ≫ linPhiYX Φ
    rw [hr, Category.assoc]

private lemma linDepProdMap_sumMap {A₁ A₂ B₁ B₂ : TypedFinSet LinEuc} (f : A₁ ⟶ B₁)
    (g : A₂ ⟶ B₂) :
    TypedFinSet.depProdMap (TypedFinSet.sumMap f g) =
      (TypedFinSet.depProdSumIso B₁ B₂).inv ≫
        LinEuc.prodMap (TypedFinSet.depProdMap f) (TypedFinSet.depProdMap g) ≫
        (TypedFinSet.depProdSumIso A₁ A₂).hom := by
  have h := (Functor.LaxMonoidal.μ_natural (TypedFinSet.depProdFunctor (C := LinEuc))
    f.op g.op).symm
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, TypedFinSet.tensorObj_eq,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, Quiver.Hom.unop_op, unop_op,
    unop_tensorHom, TypedFinSet.tensorHom_eq_sumMap, linEuc_tensorHom_eq] at h
  rw [Iso.eq_inv_comp, h]

/-- `rawLinMu X Y` respects state-variable isomorphism in both arguments. -/
theorem rawLinMu_respects_stateIso (X Y : WiringBox LinEuc)
    {x₁ y₁ : RawLinOpenSystem X} {x₂ y₂ : RawLinOpenSystem Y}
    (h₁ : LinStateIso x₁ y₁) (h₂ : LinStateIso x₂ y₂) :
    LinStateIso (rawLinMu X Y (x₁, x₂)) (rawLinMu X Y (y₁, y₂)) := by
  rcases h₁ with ⟨e₁, hd₁, hr₁⟩; rcases h₂ with ⟨e₂, hd₂, hr₂⟩
  let φ₁ : x₁.toLinOpenDynSys ⟶ y₁.toLinOpenDynSys :=
    ⟨TypedFinSet.depProdMap e₁.inv, 𝟙 _, 𝟙 _, hd₁, by simpa using hr₁⟩
  let φ₂ : x₂.toLinOpenDynSys ⟶ y₂.toLinOpenDynSys :=
    ⟨TypedFinSet.depProdMap e₂.inv, 𝟙 _, 𝟙 _, hd₂, by simpa using hr₂⟩
  refine linStateIso_of_linOpenDynSysHom (e₁ ⊗ᵢ e₂)
    ((rawLinMuIso x₁ x₂).inv ≫ linOpenDynSysProdMap φ₁ φ₂ ≫ (rawLinMuIso y₁ y₂).hom) ?_ ?_ ?_
  · rw [LinOpenDynSys.comp_stateHom, LinOpenDynSys.comp_stateHom, rawLinMuIso_inv_stateHom,
      linOpenDynSysProdMap_stateHom, rawLinMuIso_hom_stateHom]
    exact (linDepProdMap_sumMap e₁.inv e₂.inv).symm
  · rw [LinOpenDynSys.comp_inHom, LinOpenDynSys.comp_inHom, rawLinMuIso_inv_inHom,
      linOpenDynSysProdMap_inHom, rawLinMuIso_hom_inHom]
    change (TypedFinSet.depProdSumIso X.input Y.input).inv ≫
        LinEuc.prodMap (𝟙 X.input.depProdObj) (𝟙 Y.input.depProdObj) ≫
        (TypedFinSet.depProdSumIso X.input Y.input).hom = 𝟙 _
    rw [LinEuc.prodMap_id]
    exact (congrArg ((TypedFinSet.depProdSumIso X.input Y.input).inv ≫ ·)
      (Category.id_comp _)).trans (TypedFinSet.depProdSumIso X.input Y.input).inv_hom_id
  · rw [LinOpenDynSys.comp_outHom, LinOpenDynSys.comp_outHom, rawLinMuIso_inv_outHom,
      linOpenDynSysProdMap_outHom, rawLinMuIso_hom_outHom]
    change (TypedFinSet.depProdSumIso X.output Y.output).inv ≫
        LinEuc.prodMap (𝟙 X.output.depProdObj) (𝟙 Y.output.depProdObj) ≫
        (TypedFinSet.depProdSumIso X.output Y.output).hom = 𝟙 _
    rw [LinEuc.prodMap_id]
    exact (congrArg ((TypedFinSet.depProdSumIso X.output Y.output).inv ≫ ·)
      (Category.id_comp _)).trans (TypedFinSet.depProdSumIso X.output Y.output).inv_hom_id

private lemma rawLinMu_natural_input {X₁ X₂ Y₁ Y₂ : WiringBox LinEuc}
    (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂) (x₁ : RawLinOpenSystem X₁) (x₂ : RawLinOpenSystem X₂) :
    LinEuc.prodLift
        (LinEuc.prodFst (x₁.stateVars.sum x₂.stateVars).depProdObj
          (Y₁.input.sum Y₂.input).depProdObj ≫ (rawLinMu X₁ X₂ (x₁, x₂)).readout)
        (LinEuc.prodSnd _ _) ≫ (Φ₁ ⊗ₘ Φ₂).depProdIn ≫
      (TypedFinSet.depProdSumIso X₁.input X₂.input).inv =
    LinEuc.prodLift
      (LinEuc.prodLift (LinEuc.prodFst _ _ ≫ (TypedFinSet.depProdSumIso _ _).inv ≫
          LinEuc.prodFst _ _ ≫ x₁.readout)
        (LinEuc.prodSnd _ _ ≫ (TypedFinSet.depProdSumIso _ _).inv ≫ LinEuc.prodFst _ _) ≫
        Φ₁.depProdIn)
      (LinEuc.prodLift (LinEuc.prodFst _ _ ≫ (TypedFinSet.depProdSumIso _ _).inv ≫
          LinEuc.prodSnd _ _ ≫ x₂.readout)
        (LinEuc.prodSnd _ _ ≫ (TypedFinSet.depProdSumIso _ _).inv ≫ LinEuc.prodSnd _ _) ≫
        Φ₂.depProdIn) := by
  rw [WiringDiagram.depProdIn_tensorHom, rawLinMu_readout_def]
  apply LinEuc.prod_hom_ext <;>
    (simp only [linEuc_fst_eq, linEuc_snd_eq, linEuc_lift_eq, linEuc_tensorHom_eq,
      Category.assoc, Iso.hom_inv_id_assoc, LinEuc.prodMap_fst, LinEuc.prodMap_snd,
      LinEuc.prodLift_fst_assoc, LinEuc.prodLift_fst, LinEuc.prodLift_snd_assoc,
      LinEuc.prodLift_snd]
     simp only [← Category.assoc]; refine congrArg (· ≫ _) ?_
     apply LinEuc.prod_hom_ext <;>
       simp [LinEuc.prodMap_fst_assoc, LinEuc.prodMap_snd_assoc, Iso.hom_inv_id_assoc])

private lemma rawLinMu_dyn_comp_fst {X Y : WiringBox LinEuc} (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMu X Y (x, y)).dyn ≫ (TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv ≫
        LinEuc.prodFst x.stateSpace y.stateSpace =
      LinEuc.prodMap ((TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv ≫
          LinEuc.prodFst x.stateSpace y.stateSpace)
        ((TypedFinSet.depProdSumIso X.input Y.input).inv ≫
          LinEuc.prodFst X.input.depProdObj Y.input.depProdObj) ≫ x.dyn := by
  have h :=
    ((rawLinMuIso x y).inv ≫ LinOpenDynSys.prodFst x.toLinOpenDynSys y.toLinOpenDynSys).dyn_comm
  rw [LinOpenDynSys.comp_stateHom, LinOpenDynSys.comp_inHom, rawLinMuIso_inv_stateHom,
    rawLinMuIso_inv_inHom] at h
  exact h

private lemma rawLinMu_dyn_comp_snd {X Y : WiringBox LinEuc} (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    (rawLinMu X Y (x, y)).dyn ≫ (TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv ≫
        LinEuc.prodSnd x.stateSpace y.stateSpace =
      LinEuc.prodMap ((TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv ≫
          LinEuc.prodSnd x.stateSpace y.stateSpace)
        ((TypedFinSet.depProdSumIso X.input Y.input).inv ≫
          LinEuc.prodSnd X.input.depProdObj Y.input.depProdObj) ≫ y.dyn := by
  have h :=
    ((rawLinMuIso x y).inv ≫ LinOpenDynSys.prodSnd x.toLinOpenDynSys y.toLinOpenDynSys).dyn_comm
  rw [LinOpenDynSys.comp_stateHom, LinOpenDynSys.comp_inHom, rawLinMuIso_inv_stateHom,
    rawLinMuIso_inv_inHom] at h
  exact h

/-- Strict naturality of `rawLinMu` in both arguments simultaneously. -/
theorem rawLinMu_natural {X₁ X₂ Y₁ Y₂ : WiringBox LinEuc} (Φ₁ : X₁ ⟶ Y₁) (Φ₂ : X₂ ⟶ Y₂)
    (x₁ : RawLinOpenSystem X₁) (x₂ : RawLinOpenSystem X₂) :
    rawLinMu Y₁ Y₂ (rawLinMap Φ₁ x₁, rawLinMap Φ₂ x₂) =
      rawLinMap (Φ₁ ⊗ₘ Φ₂) (rawLinMu X₁ X₂ (x₁, x₂)) := by
  refine RawLinOpenSystem.ext_same_state ?_ ?_
  · refine (cancel_mono (TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv).1 ?_
    apply LinEuc.prod_hom_ext
    · have hIn := congrArg (· ≫ LinEuc.prodFst _ _) (rawLinMu_natural_input Φ₁ Φ₂ x₁ x₂)
      simp only [Category.assoc, LinEuc.prodLift_fst] at hIn
      have hL : (rawLinMu Y₁ Y₂ (rawLinMap Φ₁ x₁, rawLinMap Φ₂ x₂)).dyn ≫
            (TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
            LinEuc.prodFst x₁.stateSpace x₂.stateSpace =
          LinEuc.prodMap
            ((TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
              LinEuc.prodFst x₁.stateSpace x₂.stateSpace)
            ((TypedFinSet.depProdSumIso Y₁.input Y₂.input).inv ≫
              LinEuc.prodFst Y₁.input.depProdObj Y₂.input.depProdObj) ≫
            (LinEuc.prodLift (LinEuc.prodFst x₁.stateSpace Y₁.input.depProdObj)
              (LinEuc.prodLift (LinEuc.prodFst x₁.stateSpace Y₁.input.depProdObj ≫ x₁.readout)
                (LinEuc.prodSnd x₁.stateSpace Y₁.input.depProdObj) ≫ Φ₁.depProdIn) ≫ x₁.dyn) :=
        (rawLinMu_dyn_comp_fst (rawLinMap Φ₁ x₁) (rawLinMap Φ₂ x₂)).trans
          (congrArg (_ ≫ ·) (rawLinMap_dyn_eq_prodLift Φ₁ x₁))
      have hR : (rawLinMap (Φ₁ ⊗ₘ Φ₂) (rawLinMu X₁ X₂ (x₁, x₂))).dyn ≫
            (TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
            LinEuc.prodFst x₁.stateSpace x₂.stateSpace =
          (LinEuc.prodLift (LinEuc.prodFst (x₁.stateVars.sum x₂.stateVars).depProdObj
              (Y₁.input.sum Y₂.input).depProdObj)
            (LinEuc.prodLift (LinEuc.prodFst _ _ ≫ (rawLinMu X₁ X₂ (x₁, x₂)).readout)
              (LinEuc.prodSnd _ _) ≫ (Φ₁ ⊗ₘ Φ₂).depProdIn) ≫
            LinEuc.prodMap ((TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
                LinEuc.prodFst x₁.stateSpace x₂.stateSpace)
              ((TypedFinSet.depProdSumIso X₁.input X₂.input).inv ≫
                LinEuc.prodFst X₁.input.depProdObj X₂.input.depProdObj)) ≫ x₁.dyn := by
        refine (congrArg (· ≫ (TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
          LinEuc.prodFst x₁.stateSpace x₂.stateSpace)
          (rawLinMap_dyn_eq_prodLift (Φ₁ ⊗ₘ Φ₂) (rawLinMu X₁ X₂ (x₁, x₂)))).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (rawLinMu_dyn_comp_fst x₁ x₂)).trans
            (Category.assoc _ _ _).symm))
      refine (Category.assoc _ _ _).trans
        (hL.trans (Eq.trans ?_ (hR.symm.trans (Category.assoc _ _ _).symm)))
      rw [← Category.assoc (LinEuc.prodMap _ _)]
      refine congrArg (· ≫ x₁.dyn) ?_
      apply LinEuc.prod_hom_ext
      · simp [Category.assoc]
      · simp only [Category.assoc, LinEuc.prodMap_snd, LinEuc.prodLift_snd,
          LinEuc.prodLift_snd_assoc]
        refine Eq.trans ?_ hIn.symm
        rw [← Category.assoc]
        refine congrArg (· ≫ Φ₁.depProdIn) ?_
        apply LinEuc.prod_hom_ext <;> simp [Category.assoc]
    · have hIn := congrArg (· ≫ LinEuc.prodSnd _ _) (rawLinMu_natural_input Φ₁ Φ₂ x₁ x₂)
      simp only [Category.assoc, LinEuc.prodLift_snd] at hIn
      have hL : (rawLinMu Y₁ Y₂ (rawLinMap Φ₁ x₁, rawLinMap Φ₂ x₂)).dyn ≫
            (TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
            LinEuc.prodSnd x₁.stateSpace x₂.stateSpace =
          LinEuc.prodMap
            ((TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
              LinEuc.prodSnd x₁.stateSpace x₂.stateSpace)
            ((TypedFinSet.depProdSumIso Y₁.input Y₂.input).inv ≫
              LinEuc.prodSnd Y₁.input.depProdObj Y₂.input.depProdObj) ≫
            (LinEuc.prodLift (LinEuc.prodFst x₂.stateSpace Y₂.input.depProdObj)
              (LinEuc.prodLift (LinEuc.prodFst x₂.stateSpace Y₂.input.depProdObj ≫ x₂.readout)
                (LinEuc.prodSnd x₂.stateSpace Y₂.input.depProdObj) ≫ Φ₂.depProdIn) ≫ x₂.dyn) :=
        (rawLinMu_dyn_comp_snd (rawLinMap Φ₁ x₁) (rawLinMap Φ₂ x₂)).trans
          (congrArg (_ ≫ ·) (rawLinMap_dyn_eq_prodLift Φ₂ x₂))
      have hR : (rawLinMap (Φ₁ ⊗ₘ Φ₂) (rawLinMu X₁ X₂ (x₁, x₂))).dyn ≫
            (TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
            LinEuc.prodSnd x₁.stateSpace x₂.stateSpace =
          (LinEuc.prodLift (LinEuc.prodFst (x₁.stateVars.sum x₂.stateVars).depProdObj
              (Y₁.input.sum Y₂.input).depProdObj)
            (LinEuc.prodLift (LinEuc.prodFst _ _ ≫ (rawLinMu X₁ X₂ (x₁, x₂)).readout)
              (LinEuc.prodSnd _ _) ≫ (Φ₁ ⊗ₘ Φ₂).depProdIn) ≫
            LinEuc.prodMap ((TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
                LinEuc.prodSnd x₁.stateSpace x₂.stateSpace)
              ((TypedFinSet.depProdSumIso X₁.input X₂.input).inv ≫
                LinEuc.prodSnd X₁.input.depProdObj X₂.input.depProdObj)) ≫ x₂.dyn :=
        (congrArg (· ≫ (TypedFinSet.depProdSumIso x₁.stateVars x₂.stateVars).inv ≫
          LinEuc.prodSnd x₁.stateSpace x₂.stateSpace)
          (rawLinMap_dyn_eq_prodLift (Φ₁ ⊗ₘ Φ₂) (rawLinMu X₁ X₂ (x₁, x₂)))).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (rawLinMu_dyn_comp_snd x₁ x₂)).trans
            (Category.assoc _ _ _).symm))
      refine (Category.assoc _ _ _).trans
        (hL.trans (Eq.trans ?_ (hR.symm.trans (Category.assoc _ _ _).symm)))
      rw [← Category.assoc (LinEuc.prodMap _ _)]
      refine congrArg (· ≫ x₂.dyn) ?_
      apply LinEuc.prod_hom_ext
      · simp [Category.assoc]
      · simp only [Category.assoc, LinEuc.prodMap_snd, LinEuc.prodLift_snd,
          LinEuc.prodLift_snd_assoc]
        refine Eq.trans ?_ hIn.symm
        rw [← Category.assoc]
        refine congrArg (· ≫ Φ₂.depProdIn) ?_
        apply LinEuc.prod_hom_ext <;> simp [Category.assoc]
  · refine (rawLinMu_readout_def Y₁ Y₂ (rawLinMap Φ₁ x₁) (rawLinMap Φ₂ x₂)).trans
      (Eq.trans ?_ (rawLinMap_readout (Φ₁ ⊗ₘ Φ₂) (rawLinMu X₁ X₂ (x₁, x₂))).symm)
    rw [rawLinMap_readout, rawLinMap_readout, rawLinMu_readout_def, linPhiYX_def, linPhiYX_def,
      linPhiYX_def, WiringDiagram.depProdOut_tensorHom]
    simp only [rawLinMap_stateVars, rawLinMu_stateVars, Category.assoc, Iso.hom_inv_id_assoc,
      linEuc_tensorHom_eq, ← LinEuc.prodMap_comp_assoc]

/-- Strict left naturality of `rawLinMu`. -/
theorem rawLinMu_natural_left {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) (Z : WiringBox LinEuc)
    (x : RawLinOpenSystem X) (z : RawLinOpenSystem Z) :
    rawLinMu Y Z (rawLinMap Φ x, z) = rawLinMap (Φ ▷ Z) (rawLinMu X Z (x, z)) := by
  have h := rawLinMu_natural Φ (𝟙 Z) x z
  rw [rawLinMap_id, MonoidalCategory.tensorHom_id] at h; exact h

/-- Strict right naturality of `rawLinMu`. -/
theorem rawLinMu_natural_right (X : WiringBox LinEuc) {Y Z : WiringBox LinEuc} (Ψ : Y ⟶ Z)
    (x : RawLinOpenSystem X) (y : RawLinOpenSystem Y) :
    rawLinMu X Z (x, rawLinMap Ψ y) = rawLinMap (X ◁ Ψ) (rawLinMu X Y (x, y)) := by
  have h := rawLinMu_natural (𝟙 X) Ψ x y
  rw [rawLinMap_id, MonoidalCategory.id_tensorHom] at h; exact h

/-! ### Monoidal and braided coherence up to `LinStateIso` -/

private def rawLinMapOfTypedIsoInv (X Y : WiringBox LinEuc) (eIn : X.input ≅ Y.input)
    (eOut : Y.output ≅ X.output) (sys : RawLinOpenSystem X) :
    (rawLinMap (WiringDiagram.ofTypedIso eIn eOut) sys).toLinOpenDynSys ⟶ sys.toLinOpenDynSys :=
  ⟨𝟙 sys.stateSpace, TypedFinSet.depProdMap eIn.hom, TypedFinSet.depProdMap eOut.inv,
    by refine (congrArg (· ≫ 𝟙 sys.stateSpace)
         (rawLinMap_dyn_eq_prodLift (WiringDiagram.ofTypedIso eIn eOut) sys)).trans ?_
       change (LinEuc.prodLift (LinEuc.prodFst sys.stateSpace Y.input.depProdObj)
           (LinEuc.prodLift (LinEuc.prodFst sys.stateSpace Y.input.depProdObj ≫ sys.readout)
             (LinEuc.prodSnd sys.stateSpace Y.input.depProdObj) ≫
             (WiringDiagram.ofTypedIso eIn eOut).depProdIn) ≫ sys.dyn) ≫ 𝟙 sys.stateSpace = _
       rw [Category.comp_id, WiringDiagram.depProdIn_ofTypedIso, linEuc_snd_eq]
       refine congrArg (· ≫ sys.dyn) ?_
       apply LinEuc.prod_hom_ext <;> simp,
    by change (sys.readout ≫ linPhiYX (WiringDiagram.ofTypedIso eIn eOut)) ≫
         TypedFinSet.depProdMap eOut.inv = 𝟙 sys.stateSpace ≫ sys.readout
       rw [linPhiYX_def, Category.assoc, WiringDiagram.depProdOut_ofTypedIso,
         ← TypedFinSet.depProdMap_comp, eOut.inv_hom_id, TypedFinSet.depProdMap_id,
         Category.comp_id, Category.id_comp]⟩

private lemma linDepProdMap_iso_cancel {A B : TypedFinSet LinEuc} (e : A ≅ B)
    {g : A.depProdObj ⟶ B.depProdObj} (h : TypedFinSet.depProdMap e.inv = g) :
    TypedFinSet.depProdMap e.hom ≫ g = 𝟙 B.depProdObj := by
  rw [← h, ← TypedFinSet.depProdMap_comp, Iso.inv_hom_id, TypedFinSet.depProdMap_id]

private lemma linDepProdMap_associator_inv (A B C : TypedFinSet LinEuc) :
    TypedFinSet.depProdMap (α_ A B C).inv =
      (TypedFinSet.depProdSumIso (A.sum B) C).inv ≫
        LinEuc.prodMap (TypedFinSet.depProdSumIso A B).inv (𝟙 C.depProdObj) ≫
        (α_ A.depProdObj B.depProdObj C.depProdObj).hom ≫
        LinEuc.prodMap (𝟙 A.depProdObj) (TypedFinSet.depProdSumIso B C).hom ≫
        (TypedFinSet.depProdSumIso A (B.sum C)).hom := by
  have h := Functor.LaxMonoidal.associativity (TypedFinSet.depProdFunctor (C := LinEuc))
    (op A) (op B) (op C)
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, TypedFinSet.tensorObj_eq,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, unop_op,
    unop_hom_associator] at h
  rw [← linEuc_tensorHom_eq, ← linEuc_tensorHom_eq, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom, Iso.eq_inv_comp, ← h, ← MonoidalCategory.comp_whiskerRight_assoc,
    Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

private lemma linDepProdMap_leftUnitor_inv (A : TypedFinSet LinEuc) :
    TypedFinSet.depProdMap (λ_ A).inv =
      (TypedFinSet.depProdSumIso TypedFinSet.empty A).inv ≫
        LinEuc.prodMap TypedFinSet.depProdEmptyIso.inv (𝟙 A.depProdObj) ≫
        LinEuc.prodSnd LinEuc.zero A.depProdObj := by
  have h := Functor.LaxMonoidal.left_unitality (TypedFinSet.depProdFunctor (C := LinEuc)) (op A)
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, unop_tensorUnit,
    TypedFinSet.tensorObj_eq, TypedFinSet.tensorUnit_eq, TypedFinSet.depProdFunctor_ε,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, unop_op,
    unop_hom_leftUnitor] at h
  have h1 : TypedFinSet.depProdMap (λ_ A).inv =
      (TypedFinSet.depProdSumIso TypedFinSet.empty A).inv ≫
        (TypedFinSet.depProdEmptyIso.inv ▷ A.depProdObj) ≫ (λ_ A.depProdObj).hom := by
    rw [Iso.eq_inv_comp, h, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [h1, ← MonoidalCategory.tensorHom_id, linEuc_tensorHom_eq]; rfl

private lemma linDepProdMap_rightUnitor_inv (A : TypedFinSet LinEuc) :
    TypedFinSet.depProdMap (ρ_ A).inv =
      (TypedFinSet.depProdSumIso A TypedFinSet.empty).inv ≫
        LinEuc.prodMap (𝟙 A.depProdObj) TypedFinSet.depProdEmptyIso.inv ≫
        LinEuc.prodFst A.depProdObj LinEuc.zero := by
  have h := Functor.LaxMonoidal.right_unitality (TypedFinSet.depProdFunctor (C := LinEuc)) (op A)
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, unop_tensorUnit,
    TypedFinSet.tensorObj_eq, TypedFinSet.tensorUnit_eq, TypedFinSet.depProdFunctor_ε,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, unop_op,
    unop_hom_rightUnitor] at h
  have h1 : TypedFinSet.depProdMap (ρ_ A).inv =
      (TypedFinSet.depProdSumIso A TypedFinSet.empty).inv ≫
        (A.depProdObj ◁ TypedFinSet.depProdEmptyIso.inv) ≫ (ρ_ A.depProdObj).hom := by
    rw [Iso.eq_inv_comp, h, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [h1, ← MonoidalCategory.id_tensorHom, linEuc_tensorHom_eq]; rfl

private lemma linDepProdMap_braiding_inv (A B : TypedFinSet LinEuc) :
    TypedFinSet.depProdMap (β_ A B).inv =
      (TypedFinSet.depProdSumIso A B).inv ≫
        (β_ A.depProdObj B.depProdObj).hom ≫ (TypedFinSet.depProdSumIso B A).hom := by
  have h := Functor.LaxBraided.braided (F := TypedFinSet.depProdFunctor (C := LinEuc))
    (op A) (op B)
  simp only [TypedFinSet.depProdFunctor_obj, unop_tensorObj, TypedFinSet.tensorObj_eq,
    TypedFinSet.depProdFunctor_μ, TypedFinSet.depProdFunctor_map, unop_op, unop_hom_braiding] at h
  rw [Iso.eq_inv_comp, ← h, SymmetricCategory.braiding_swap_eq_inv_braiding]

private lemma linStateIso_of_typedIso {X Y : WiringBox LinEuc} {Φ : X ⟶ Y}
    (eIn : X.input ≅ Y.input) (eOut : Y.output ≅ X.output)
    (hΦ : Φ = WiringDiagram.ofTypedIso eIn eOut)
    {sys : RawLinOpenSystem X} {tgt : RawLinOpenSystem Y}
    (eS : sys.stateVars ≅ tgt.stateVars)
    (ψ : sys.toLinOpenDynSys ⟶ tgt.toLinOpenDynSys)
    (hS : ψ.stateHom = TypedFinSet.depProdMap eS.inv)
    (hIn : TypedFinSet.depProdMap eIn.hom ≫ ψ.inHom = 𝟙 Y.input.depProdObj)
    (hOut : TypedFinSet.depProdMap eOut.inv ≫ ψ.outHom = 𝟙 Y.output.depProdObj) :
    LinStateIso (rawLinMap Φ sys) tgt := by
  subst hΦ
  exact linStateIso_of_linOpenDynSysHom eS (rawLinMapOfTypedIsoInv X Y eIn eOut sys ≫ ψ)
    (by rw [LinOpenDynSys.comp_stateHom]; exact (Category.id_comp _).trans hS)
    (by rw [LinOpenDynSys.comp_inHom]; exact hIn)
    (by rw [LinOpenDynSys.comp_outHom]; exact hOut)

private lemma wiring_assoc_eq (X Y Z : WiringBox LinEuc) :
    (α_ X Y Z).hom =
      WiringDiagram.ofTypedIso (α_ X.input Y.input Z.input) (α_ X.output Y.output Z.output).symm :=
  WiringDiagram.ext_components (by simp) (by simp)

private lemma wiring_leftUnitor_eq (X : WiringBox LinEuc) :
    (λ_ X).hom = WiringDiagram.ofTypedIso (λ_ X.input) (λ_ X.output).symm :=
  WiringDiagram.ext_components (by simp) (by simp)

private lemma wiring_rightUnitor_eq (X : WiringBox LinEuc) :
    (ρ_ X).hom = WiringDiagram.ofTypedIso (ρ_ X.input) (ρ_ X.output).symm :=
  WiringDiagram.ext_components (by simp) (by simp)

private lemma wiring_braiding_eq (X Y : WiringBox LinEuc) :
    (β_ X Y).hom = WiringDiagram.ofTypedIso (β_ X.input Y.input) (β_ X.output Y.output).symm :=
  WiringDiagram.ext_components (by simp) (by simp)

/-- Associativity coherence for `rawLinMu` up to `LinStateIso`. -/
theorem rawLin_associativity_stateIso (X Y Z : WiringBox LinEuc)
    (x : RawLinOpenSystem X) (y : RawLinOpenSystem Y) (z : RawLinOpenSystem Z) :
    LinStateIso (rawLinMap (α_ X Y Z).hom (rawLinMu (X ⊗ Y) Z (rawLinMu X Y (x, y), z)))
      (rawLinMu X (Y ⊗ Z) (x, rawLinMu Y Z (y, z))) := by
  refine linStateIso_of_typedIso (α_ X.input Y.input Z.input) (α_ X.output Y.output Z.output).symm
    (wiring_assoc_eq X Y Z) (α_ x.stateVars y.stateVars z.stateVars)
    ((rawLinMuIso (rawLinMu X Y (x, y)) z).inv ≫ linOpenDynSysProdMap (rawLinMuIso x y).inv (𝟙 _) ≫
      linOpenDynSysAssoc x.toLinOpenDynSys y.toLinOpenDynSys z.toLinOpenDynSys ≫
      linOpenDynSysProdMap (𝟙 _) (rawLinMuIso y z).hom ≫
      (rawLinMuIso x (rawLinMu Y Z (y, z))).hom) ?_ ?_ ?_
  · simp only [LinOpenDynSys.comp_stateHom, rawLinMuIso_inv_stateHom, linOpenDynSysProdMap_stateHom,
      LinOpenDynSys.id_stateHom, linOpenDynSysAssoc_stateHom, rawLinMuIso_hom_stateHom]
    exact (linDepProdMap_associator_inv x.stateVars y.stateVars z.stateVars).symm
  · simp only [LinOpenDynSys.comp_inHom, rawLinMuIso_inv_inHom, linOpenDynSysProdMap_inHom,
      LinOpenDynSys.id_inHom, linOpenDynSysAssoc_inHom, rawLinMuIso_hom_inHom]
    exact linDepProdMap_iso_cancel (α_ X.input Y.input Z.input) (linDepProdMap_associator_inv ..)
  · simp only [LinOpenDynSys.comp_outHom, rawLinMuIso_inv_outHom, linOpenDynSysProdMap_outHom,
      LinOpenDynSys.id_outHom, linOpenDynSysAssoc_outHom, rawLinMuIso_hom_outHom, Iso.symm_inv]
    exact linDepProdMap_iso_cancel (α_ X.output Y.output Z.output) (linDepProdMap_associator_inv ..)

/-- Left unitality coherence for `(rawLinEps, rawLinMu)` up to `LinStateIso`. -/
theorem rawLin_left_unitality_stateIso (X : WiringBox LinEuc) (x : RawLinOpenSystem X) :
    LinStateIso
      (rawLinMap (λ_ X).hom (rawLinMu (𝟙_ (WiringBox LinEuc)) X (rawLinEps PUnit.unit, x))) x := by
  refine linStateIso_of_typedIso (λ_ X.input) (λ_ X.output).symm (wiring_leftUnitor_eq X)
    (λ_ x.stateVars)
    ((rawLinMuIso (rawLinEps PUnit.unit) x).inv ≫ linOpenDynSysProdMap rawLinEpsInv (𝟙 _) ≫
      LinOpenDynSys.prodSnd LinOpenDynSys.zero x.toLinOpenDynSys) ?_ ?_ ?_
  · simp only [LinOpenDynSys.comp_stateHom, rawLinMuIso_inv_stateHom, linOpenDynSysProdMap_stateHom,
      rawLinEpsInv_stateHom, LinOpenDynSys.id_stateHom, LinOpenDynSys.prodSnd_stateHom]
    exact (linDepProdMap_leftUnitor_inv x.stateVars).symm
  · simp only [LinOpenDynSys.comp_inHom, rawLinMuIso_inv_inHom, linOpenDynSysProdMap_inHom,
      rawLinEpsInv_inHom, LinOpenDynSys.id_inHom, LinOpenDynSys.prodSnd_inHom]
    exact linDepProdMap_iso_cancel (λ_ X.input) (linDepProdMap_leftUnitor_inv X.input)
  · simp only [LinOpenDynSys.comp_outHom, rawLinMuIso_inv_outHom, linOpenDynSysProdMap_outHom,
      rawLinEpsInv_outHom, LinOpenDynSys.id_outHom, LinOpenDynSys.prodSnd_outHom, Iso.symm_inv]
    exact linDepProdMap_iso_cancel (λ_ X.output) (linDepProdMap_leftUnitor_inv X.output)

/-- Right unitality coherence for `(rawLinEps, rawLinMu)` up to `LinStateIso`. -/
theorem rawLin_right_unitality_stateIso (X : WiringBox LinEuc) (x : RawLinOpenSystem X) :
    LinStateIso
      (rawLinMap (ρ_ X).hom (rawLinMu X (𝟙_ (WiringBox LinEuc)) (x, rawLinEps PUnit.unit))) x := by
  refine linStateIso_of_typedIso (ρ_ X.input) (ρ_ X.output).symm (wiring_rightUnitor_eq X)
    (ρ_ x.stateVars)
    ((rawLinMuIso x (rawLinEps PUnit.unit)).inv ≫ linOpenDynSysProdMap (𝟙 _) rawLinEpsInv ≫
      LinOpenDynSys.prodFst x.toLinOpenDynSys LinOpenDynSys.zero) ?_ ?_ ?_
  · simp only [LinOpenDynSys.comp_stateHom, rawLinMuIso_inv_stateHom, linOpenDynSysProdMap_stateHom,
      LinOpenDynSys.id_stateHom, rawLinEpsInv_stateHom, LinOpenDynSys.prodFst_stateHom]
    exact (linDepProdMap_rightUnitor_inv x.stateVars).symm
  · simp only [LinOpenDynSys.comp_inHom, rawLinMuIso_inv_inHom, linOpenDynSysProdMap_inHom,
      LinOpenDynSys.id_inHom, rawLinEpsInv_inHom, LinOpenDynSys.prodFst_inHom]
    exact linDepProdMap_iso_cancel (ρ_ X.input) (linDepProdMap_rightUnitor_inv X.input)
  · simp only [LinOpenDynSys.comp_outHom, rawLinMuIso_inv_outHom, linOpenDynSysProdMap_outHom,
      LinOpenDynSys.id_outHom, rawLinEpsInv_outHom, LinOpenDynSys.prodFst_outHom, Iso.symm_inv]
    exact linDepProdMap_iso_cancel (ρ_ X.output) (linDepProdMap_rightUnitor_inv X.output)

/-- Braided symmetry coherence for `rawLinMu` up to `LinStateIso`. -/
theorem rawLin_braided_stateIso (X Y : WiringBox LinEuc)
    (x : RawLinOpenSystem X) (y : RawLinOpenSystem Y) :
    LinStateIso (rawLinMap (β_ X Y).hom (rawLinMu X Y (x, y))) (rawLinMu Y X (y, x)) := by
  refine linStateIso_of_typedIso (β_ X.input Y.input) (β_ X.output Y.output).symm
    (wiring_braiding_eq X Y) (β_ x.stateVars y.stateVars)
    ((rawLinMuIso x y).inv ≫ linOpenDynSysBraid x.toLinOpenDynSys y.toLinOpenDynSys ≫
      (rawLinMuIso y x).hom) ?_ ?_ ?_
  · simp only [LinOpenDynSys.comp_stateHom, rawLinMuIso_inv_stateHom, linOpenDynSysBraid_stateHom,
      rawLinMuIso_hom_stateHom]
    exact (linDepProdMap_braiding_inv x.stateVars y.stateVars).symm
  · simp only [LinOpenDynSys.comp_inHom, rawLinMuIso_inv_inHom, linOpenDynSysBraid_inHom,
      rawLinMuIso_hom_inHom]
    exact linDepProdMap_iso_cancel (β_ X.input Y.input) (linDepProdMap_braiding_inv ..)
  · simp only [LinOpenDynSys.comp_outHom, rawLinMuIso_inv_outHom, linOpenDynSysBraid_outHom,
      rawLinMuIso_hom_outHom, Iso.symm_inv]
    exact linDepProdMap_iso_cancel (β_ X.output Y.output) (linDepProdMap_braiding_inv ..)

/-! ### Concrete counterexample: failure of strict braiding before quotienting -/

private abbrev linRealPort : TypedFinSet LinEuc := ⟨PUnit, fun _ ↦ ⟨1⟩⟩

private def linRealPortDepProdIso : linRealPort.depProdObj ≅ ⟨1⟩ where
  hom := Pi.π linRealPort.typing PUnit.unit
  inv := Pi.lift fun (_ : linRealPort.carrier) ↦ 𝟙 (⟨1⟩ : LinEuc)
  hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by
    rw [Category.assoc, Pi.lift_comp_π, Category.comp_id, Category.id_comp]
  inv_hom_id := Pi.lift_comp_π _ PUnit.unit

/-- Explicit counterexample proving unquotiented linear `(S, f)` fails literal symmetric monoidal
coherence even when both systems share the same 1-element state-variable set `S`: on `X` with no
inputs and one `ℝ¹`-typed output, `x₁` with readout `s ↦ s` and `x₂` with readout `s ↦ 2 s` give
`rawLinMap (β_ X X).hom (rawLinMu X X (x₂, x₁)) ≠ rawLinMu X X (x₁, x₂)`. -/
theorem rawLinMu_braiding_ne :
    ∃ (X : WiringBox LinEuc) (x₁ x₂ : RawLinOpenSystem X),
      rawLinMap (β_ X X).hom (rawLinMu X X (x₂, x₁)) ≠ rawLinMu X X (x₁, x₂) := by
  let X : WiringBox LinEuc := ⟨TypedFinSet.empty, linRealPort⟩
  let x₁ : RawLinOpenSystem X := ⟨linRealPort, 0, 𝟙 _⟩
  let x₂ : RawLinOpenSystem X := ⟨linRealPort, 0, (2 : ℝ) • 𝟙 _⟩
  refine ⟨X, x₁, x₂, fun h ↦ ?_⟩
  let enc : (⟨1⟩ : LinEuc).prod ⟨1⟩ ⟶ (linRealPort.sum linRealPort).depProdObj :=
    (linRealPortDepProdIso.inv ⊗ₘ linRealPortDepProdIso.inv) ≫ (TypedFinSet.depProdSumIso _ _).hom
  let dec : (linRealPort.sum linRealPort).depProdObj ⟶ (⟨1⟩ : LinEuc) :=
    (TypedFinSet.depProdSumIso _ _).inv ≫ (linRealPortDepProdIso.hom ⊗ₘ linRealPortDepProdIso.hom) ≫
      LinEuc.prodFst ⟨1⟩ ⟨1⟩
  have heq : enc ≫ (rawLinMap (β_ X X).hom (rawLinMu X X (x₂, x₁))).readout ≫ dec =
      enc ≫ (rawLinMu X X (x₁, x₂)).readout ≫ dec :=
    (show ∀ {a b : RawLinOpenSystem (X ⊗ X)} (ha : a.stateVars = linRealPort.sum linRealPort)
        (hb : b.stateVars = linRealPort.sum linRealPort), a = b →
        enc ≫ eqToHom (congrArg TypedFinSet.depProdObj ha.symm) ≫ a.readout ≫ dec =
          enc ≫ eqToHom (congrArg TypedFinSet.depProdObj hb.symm) ≫ b.readout ≫ dec by
      rintro a _ ha hb rfl; rfl) rfl rfl h
  have hlhs : enc ≫ (rawLinMap (β_ X X).hom (rawLinMu X X (x₂, x₁))).readout ≫ dec =
      LinEuc.prodSnd ⟨1⟩ ⟨1⟩ := by
    change enc ≫ ((rawLinMu X X (x₂, x₁)).readout ≫ linPhiYX (β_ X X).hom) ≫ dec = _
    rw [linPhiYX_def, rawLinMu_readout_def, WiringDiagram.depProdOut_braiding_hom]
    dsimp only [enc, dec, x₁, x₂, X]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← linEuc_tensorHom_eq,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [← Category.assoc ((_ ⊗ₘ _) : _),
      BraidedCategory.braiding_naturality
        (linRealPortDepProdIso.inv ≫ ((2 : ℝ) • 𝟙 linRealPort.depProdObj))
        linRealPortDepProdIso.inv, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.assoc,
      linEuc_tensorHom_eq, LinEuc.prodMap_fst, Category.comp_id, ← linEuc_fst_eq,
      CartesianMonoidalCategory.braiding_hom_fst, linEuc_snd_eq]
  have hrhs : enc ≫ (rawLinMu X X (x₁, x₂)).readout ≫ dec = LinEuc.prodFst ⟨1⟩ ⟨1⟩ := by
    change enc ≫ ((TypedFinSet.depProdSumIso _ _).inv ≫ LinEuc.prodMap x₁.readout x₂.readout ≫
      (TypedFinSet.depProdSumIso _ _).hom) ≫ dec = _
    dsimp only [enc, dec, x₁, x₂, X]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← linEuc_tensorHom_eq,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [linEuc_tensorHom_eq, LinEuc.prodMap_fst, Iso.inv_hom_id, Category.comp_id]
  rw [hlhs, hrhs] at heq
  let e1 : (⟨1⟩ : LinEuc).space := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  have h01 := congrArg (fun f : (⟨1⟩ : LinEuc).prod ⟨1⟩ ⟶ ⟨1⟩ ↦
    (f.toLinearMap ((LinEuc.prodEquiv ⟨1⟩ ⟨1⟩).symm (e1, 0))) 0) heq
  simp only [LinEuc.prodSnd_apply, LinEuc.prodFst_apply, ContinuousLinearEquiv.apply_symm_apply]
    at h01
  exact zero_ne_one (show (0 : ℝ) = 1 from h01)

/-! ### Quotiented `W_L`-algebra `linearFunctor` and operadic evaluation -/

/-- The type of linear open dynamical systems on a box `X` modulo state-variable isomorphism
`LinStateIso`. -/
@[expose] def LinOpenSystemsQuot (X : WiringBox LinEuc) : Type 1 := Quotient (rawLinSetoid X)

/-- The linear algebra functor `L : WiringBox LinEuc ⥤ Type 1`. -/
@[expose] def linearFunctor : WiringBox LinEuc ⥤ Type 1 where
  obj X := LinOpenSystemsQuot X
  map {X Y} Φ :=
    TypeCat.ofHom (Quotient.map (rawLinMap Φ) fun _ _ h ↦ rawLinMap_respects_stateIso Φ h)
  map_id X := by
    ext q; exact Quotient.inductionOn q fun x ↦
      congrArg (Quotient.mk (rawLinSetoid X)) (rawLinMap_id x)
  map_comp {X Y Z} Φ Ψ := by
    ext q; exact Quotient.inductionOn q fun x ↦
      congrArg (Quotient.mk _) (rawLinMap_comp Φ Ψ x)

@[simp] lemma linearFunctor_map_mk {X Y : WiringBox LinEuc} (Φ : X ⟶ Y)
    (x : RawLinOpenSystem X) :
    linearFunctor.map Φ (Quotient.mk (rawLinSetoid X) x) =
      Quotient.mk (rawLinSetoid Y) (rawLinMap Φ x) := rfl

/-- Lax monoidal structure on `linearFunctor : WiringBox LinEuc ⥤ Type 1`. -/
instance instLaxMonoidalLinearFunctor : linearFunctor.LaxMonoidal where
  ε := TypeCat.ofHom fun u ↦ Quotient.mk (rawLinSetoid _) (rawLinEps u)
  μ X Y := TypeCat.ofHom fun p ↦
    Quotient.lift₂ (fun x y ↦ Quotient.mk (rawLinSetoid (X ⊗ Y)) (rawLinMu X Y (x, y)))
      (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (rawLinMu_respects_stateIso X Y h₁ h₂)) p.1 p.2
  μ_natural_left {X Y} Φ Z := by
    ext ⟨q₁, q₂⟩; exact Quotient.inductionOn₂ q₁ q₂ fun x z ↦
      congrArg (Quotient.mk _) (rawLinMu_natural_left Φ Z x z)
  μ_natural_right {Y Z} X Ψ := by
    ext ⟨q₁, q₂⟩; exact Quotient.inductionOn₂ q₁ q₂ fun x y ↦
      congrArg (Quotient.mk _) (rawLinMu_natural_right X Ψ x y)
  associativity X Y Z := by
    ext ⟨⟨q₁, q₂⟩, q₃⟩; exact Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
      Quotient.sound (rawLin_associativity_stateIso X Y Z x y z)
  left_unitality X := by
    ext ⟨⟨⟩, q⟩
    exact Quotient.inductionOn q fun x ↦ (Quotient.sound (rawLin_left_unitality_stateIso X x)).symm
  right_unitality X := by
    ext ⟨q, ⟨⟩⟩
    exact Quotient.inductionOn q fun x ↦
      (Quotient.sound (rawLin_right_unitality_stateIso X x)).symm

/-- Evaluation of `linearFunctor`'s monoidal unit `ε`. -/
theorem linearFunctor_ε_apply (u : 𝟙_ (Type 1)) :
    Functor.LaxMonoidal.ε linearFunctor u =
      Quotient.mk (rawLinSetoid (𝟙_ (WiringBox LinEuc))) (rawLinEps u) := rfl

/-- Evaluation of `linearFunctor`'s binary laxator `μ` on quotient classes. -/
theorem linearFunctor_μ_mk (X Y : WiringBox LinEuc) (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    Functor.LaxMonoidal.μ linearFunctor X Y
      (Quotient.mk (rawLinSetoid X) x, Quotient.mk (rawLinSetoid Y) y) =
      Quotient.mk (rawLinSetoid (X ⊗ Y)) (rawLinMu X Y (x, y)) := rfl

/-- Lax braided (symmetric) monoidal structure on `linearFunctor`. -/
instance instLaxBraidedLinearFunctor : linearFunctor.LaxBraided where
  braided X Y := by
    ext ⟨q₁, q₂⟩
    exact Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Quotient.sound (rawLin_braided_stateIso X Y x y)

/-- The linear `W_L`-algebra of open dynamical systems, packaged as an `SMCAlgebra`. -/
@[expose] def linearAlgebra : SMCAlgebra.{1, 0, 1} (WiringBox LinEuc) :=
  LaxMonoidalFunctor.of linearFunctor

@[simp] lemma linearAlgebra_toFunctor : linearAlgebra.toFunctor = linearFunctor := rfl

/-- Iterated product of a right-associated list of raw linear open systems. -/
@[expose] def rawLinMuList : (L : List (WiringBox LinEuc)) → tensorList (L.map RawLinOpenSystem) →
    RawLinOpenSystem (tensorList L)
  | [], u => rawLinEps u
  | X :: Xs, (x, xs) => rawLinMu X (tensorList Xs) (x, rawLinMuList Xs xs)

/-- Map a right-associated list of raw linear open systems to their quotient classes. -/
@[expose] def linQuotList : (L : List (WiringBox LinEuc)) → tensorList (L.map RawLinOpenSystem) →
    tensorList (L.map linearFunctor.obj)
  | [], u => u
  | X :: Xs, (x, xs) => (Quotient.mk (rawLinSetoid X) x, linQuotList Xs xs)

/-- Right-associated disjoint union of the state-variable sets of a list of raw linear open
systems. -/
@[expose] def linStateVarsList : (L : List (WiringBox LinEuc)) →
    tensorList (L.map RawLinOpenSystem) → TypedFinSet LinEuc
  | [], _ => TypedFinSet.empty
  | _ :: Xs, (x, xs) => x.stateVars.sum (linStateVarsList Xs xs)

/-- Indexed lookup of the `i`-th state-variable set in a list of raw linear open systems. -/
@[expose] def linStateVarsAt : (L : List (WiringBox LinEuc)) →
    tensorList (L.map RawLinOpenSystem) → Fin L.length → TypedFinSet LinEuc
  | [], _, i => Fin.elim0 i
  | _ :: Xs, (x, xs), i => Fin.cases x.stateVars (linStateVarsAt Xs xs) i

@[simp] lemma rawLinMuList_stateVars :
    ∀ (L : List (WiringBox LinEuc)) (xs : tensorList (L.map RawLinOpenSystem)),
      (rawLinMuList L xs).stateVars = linStateVarsList L xs
  | [], _ => rfl
  | _ :: Xs, (_, xs) => congrArg (TypedFinSet.sum _) (rawLinMuList_stateVars Xs xs)

/-- Canonical typed bijection identifying `linStateVarsList L xs` with `TypedFinSet.sigma`
(`∐_{i=1}^n S_i`). -/
def linStateVarsListIsoSigma :
    (L : List (WiringBox LinEuc)) → (xs : tensorList (L.map RawLinOpenSystem)) →
      linStateVarsList L xs ≅ TypedFinSet.sigma (linStateVarsAt L xs)
  | [], _ => TypedFinSet.isoOfEquiv
      ⟨fun e ↦ e.elim, fun p ↦ Fin.elim0 p.1, fun e ↦ e.elim, fun p ↦ Fin.elim0 p.1⟩
      fun e ↦ e.elim
  | _ :: Xs, (x, xs) =>
      (Iso.refl x.stateVars ⊗ᵢ linStateVarsListIsoSigma Xs xs) ≪≫
      TypedFinSet.isoOfEquiv
        { toFun := fun | .inl a => ⟨0, a⟩ | .inr ⟨j, b⟩ => ⟨j.succ, b⟩
          invFun := fun ⟨i, c⟩ ↦
            Fin.cases (motive := fun i ↦ (linStateVarsAt (_ :: Xs) (x, xs) i).carrier →
              x.stateVars.carrier ⊕ (Σ j : Fin Xs.length, (linStateVarsAt Xs xs j).carrier))
              Sum.inl (fun j b ↦ Sum.inr ⟨j, b⟩) i c
          left_inv := fun s ↦ by rcases s with a | ⟨j, b⟩ <;> rfl
          right_inv := fun ⟨i, c⟩ ↦ by revert c; exact Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i }
        fun s ↦ by rcases s with a | ⟨j, b⟩ <;> rfl

private lemma μList_linearFunctor_linQuotList :
    ∀ (L : List (WiringBox LinEuc)) (xs : tensorList (L.map RawLinOpenSystem)),
      MonoidalOperad.μList linearFunctor L (linQuotList L xs) =
        Quotient.mk (rawLinSetoid (tensorList L)) (rawLinMuList L xs)
  | [], _ => rfl
  | X :: Xs, (x, xs) => by
      change Functor.LaxMonoidal.μ linearFunctor X (tensorList Xs)
        (Quotient.mk (rawLinSetoid X) x,
          MonoidalOperad.μList linearFunctor Xs (linQuotList Xs xs)) = _
      rw [μList_linearFunctor_linQuotList Xs xs]; rfl

/-- Operadic evaluation of `linearAlgebra` on a list `[X₁, ..., Xₙ]` of boxes acts on quotient
classes by forming the iterated product `rawLinMuList L xs` and applying `rawLinMap Φ`. -/
theorem linearEval_list {L : List (WiringBox LinEuc)} {Y : WiringBox LinEuc}
    (Φ : MonoidalOperad.Hom L Y) (xs : tensorList (L.map RawLinOpenSystem)) :
    SMCAlgebra.eval linearAlgebra Φ (linQuotList L xs) =
      Quotient.mk (rawLinSetoid Y) (rawLinMap Φ (rawLinMuList L xs)) := by
  rw [SMCAlgebra.eval_def, MonoidalOperad.mapFunctor_def]
  change linearFunctor.map Φ (MonoidalOperad.μList linearFunctor L (linQuotList L xs)) = _
  rw [μList_linearFunctor_linQuotList L xs]; rfl

/-- Every representative of `SMCAlgebra.eval linearAlgebra Φ (linQuotList L xs)` has state-variable
set canonically isomorphic to `TypedFinSet.sigma (linStateVarsAt L xs)` (`∐_{i=1}^n S_i`). -/
theorem linearEval_list_stateVars {L : List (WiringBox LinEuc)} {Y : WiringBox LinEuc}
    (Φ : MonoidalOperad.Hom L Y) (xs : tensorList (L.map RawLinOpenSystem))
    (y : RawLinOpenSystem Y)
    (hy : Quotient.mk (rawLinSetoid Y) y = SMCAlgebra.eval linearAlgebra Φ (linQuotList L xs)) :
    Nonempty (y.stateVars ≅ TypedFinSet.sigma (linStateVarsAt L xs)) := by
  rw [linearEval_list] at hy; obtain ⟨e, _, _⟩ := Quotient.exact hy
  exact ⟨e ≪≫ eqToIso (rawLinMuList_stateVars L xs) ≪≫ linStateVarsListIsoSigma L xs⟩

end Papers.arxiv_1408_1598

end
