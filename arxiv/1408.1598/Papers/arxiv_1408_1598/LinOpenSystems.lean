module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.LinEuc
public import Papers.arxiv_1408_1598.OpenSystems

/-!
# Linear Open Dynamical Systems

Formalizes linear open dynamical systems (`ODS_L`) from Section 2.3 and Section 5 of
`arXiv:1408.1598` under standard Lean axioms: `LinOpenDynSys`, its `2 × 2` block-matrix form
(`f^{U,U} = 0`), tangent-bundle compatibility of Euclidean linear maps, the category
`LinOpenDynSys.instCategory`, finite products, isomorphism transport, and the faithful
finite-product-preserving inclusion `linOpenToOpenFunctor : LinOpenDynSys ⥤ OpenDynSys`.

## Main declarations

* `Papers.arxiv_1408_1598.LinOpenDynSys`: linear open dynamical systems in `LinEuc`, with blocks
  `dynMM`/`dynMU`, combined map `toProdHom` (`toProdHom_eq_blockHom`), `ofBlocks`, and bijections
  `equivBlockHom` and `equivThreeBlocks`.
* `Papers.arxiv_1408_1598.tangentMap_linToMan`,
  `Papers.arxiv_1408_1598.LinOpenDynSys.toOpenDynSys`,
  `Papers.arxiv_1408_1598.LinOpenDynSys.Hom`,
  `Papers.arxiv_1408_1598.LinOpenDynSys.instCategory`,
  `Papers.arxiv_1408_1598.LinOpenDynSys.hom_comm_iff_toProdHom`: smooth realization and `ODS_L`.
* `Papers.arxiv_1408_1598.LinOpenDynSys.zero`, `Papers.arxiv_1408_1598.LinOpenDynSys.prod`,
  `Papers.arxiv_1408_1598.LinOpenDynSys.pi`, `Papers.arxiv_1408_1598.LinOpenDynSys.transport`,
  `Papers.arxiv_1408_1598.LinOpenDynSys.isoTransport`: finite products and transport.
* `Papers.arxiv_1408_1598.linOpenToOpenFunctor`,
  `Papers.arxiv_1408_1598.instFaithfulLinOpenToOpenFunctor`,
  `Papers.arxiv_1408_1598.linOpenToOpen_hom_iff`,
  `Papers.arxiv_1408_1598.instPreservesFiniteProductsLinOpenToOpen`,
  `Papers.arxiv_1408_1598.instBraidedLinOpenToOpen`: faithful finite-product-preserving
  inclusion `ODS_L ⥤ ODS`.

## Source correspondence

Corresponds to Section 2.3 and Section 5 of `main.tex`
(`arXiv:1408.1598`): Definition 2.9 (linear case: `LinOpenDynSys`, `toOpenDynSys`),
Definition 2.13 (`ODS_L ⊆ ODS`: `Hom`, `instCategory`, `hom_comm_iff_toProdHom`,
`linOpenToOpenFunctor`, `instFaithfulLinOpenToOpenFunctor`, `linOpenToOpen_hom_iff`),
Lemma 2.14 (`zero`, `prod`, `pi`, `instPreservesFiniteProductsLinOpenToOpen`,
`instBraidedLinOpenToOpen`), and Definition 5.1, Eq. (12) (`dynMM`,
`dynMU`, `toProdHom`, `toProdHom_eq_blockHom`, `ofBlocks`, `equivBlockHom`, `equivThreeBlocks`).
-/

public section

noncomputable section

namespace Papers.arxiv_1408_1598

open scoped ContDiff Manifold
open CategoryTheory Limits MonoidalCategory BraidedCategory

/-! ### Linear open dynamical systems and block-matrix form -/

/-- A linear open dynamical system `(M, U^in, U^out, f^in, f^out)` in `LinEuc`, where
`dyn : M × U^in ⟶ M` (identifying `T_m M ≅ M`) and `readout : M ⟶ U^out` are `ℝ`-linear maps. -/
structure LinOpenDynSys : Type where
  /-- The Euclidean state space `M`. -/
  state : LinEuc
  /-- The Euclidean input space `U^in`. -/
  input : LinEuc
  /-- The Euclidean output space `U^out`. -/
  output : LinEuc
  /-- The linear differential equation `f^in : M × U^in ⟶ M`. -/
  dyn : state.prod input ⟶ state
  /-- The linear readout map `f^out : M ⟶ U^out`. -/
  readout : state ⟶ output

namespace LinOpenDynSys

/-- The state-to-state block `f^{M,M} : M ⟶ M` of a linear open dynamical system. -/
def dynMM (L : LinOpenDynSys) : L.state ⟶ L.state := LinEuc.prodInl L.state L.input ≫ L.dyn
/-- Definitional formula for `LinOpenDynSys.dynMM`. -/
lemma dynMM_def (L : LinOpenDynSys) : L.dynMM = LinEuc.prodInl L.state L.input ≫ L.dyn := by rfl
/-- The input-to-state block `f^{M,U} : U^in ⟶ M` of a linear open dynamical system. -/
def dynMU (L : LinOpenDynSys) : L.input ⟶ L.state := LinEuc.prodInr L.state L.input ≫ L.dyn
/-- Definitional formula for `LinOpenDynSys.dynMU`. -/
lemma dynMU_def (L : LinOpenDynSys) : L.dynMU = LinEuc.prodInr L.state L.input ≫ L.dyn := by rfl

/-- Decomposition of `L.dyn` into its state-to-state and input-to-state blocks. -/
theorem dyn_eq_add (L : LinOpenDynSys) :
    L.dyn = LinEuc.prodFst L.state L.input ≫ L.dynMM +
      LinEuc.prodSnd L.state L.input ≫ L.dynMU := by
  rw [dynMM_def, dynMU_def, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
    LinEuc.prodFst_comp_inl_add_snd_comp_inr, Category.id_comp]

/-- The combined linear map `M × U^in ⟶ M × U^out` of a linear open dynamical system. -/
@[expose] def toProdHom (L : LinOpenDynSys) : L.state.prod L.input ⟶ L.state.prod L.output :=
  LinEuc.prodLift L.dyn (LinEuc.prodFst L.state L.input ≫ L.readout)
/-- Definitional formula for `LinOpenDynSys.toProdHom`. -/
lemma toProdHom_def (L : LinOpenDynSys) :
    L.toProdHom = LinEuc.prodLift L.dyn (LinEuc.prodFst L.state L.input ≫ L.readout) := rfl
@[reassoc (attr := simp)] theorem toProdHom_fst (L : LinOpenDynSys) :
    L.toProdHom ≫ LinEuc.prodFst L.state L.output = L.dyn := LinEuc.prodLift_fst _ _
@[reassoc (attr := simp)] theorem toProdHom_snd (L : LinOpenDynSys) :
    L.toProdHom ≫ LinEuc.prodSnd L.state L.output =
      LinEuc.prodFst L.state L.input ≫ L.readout := LinEuc.prodLift_snd _ _

/-- Matrix-block form of a linear open dynamical system: its input-to-output block `f^{U,U}` is
zero. -/
theorem toProdHom_eq_blockHom (L : LinOpenDynSys) :
    L.toProdHom = LinEuc.blockHom L.dynMM L.dynMU L.readout 0 := by
  apply LinEuc.prod_hom_ext
  · rw [toProdHom_fst, LinEuc.blockHom_comp_fst, dyn_eq_add]
  · rw [toProdHom_snd, LinEuc.blockHom_comp_snd, comp_zero, add_zero]

section Blocks
variable {M Uin Uout : LinEuc} (fMM : M ⟶ M) (fMU : Uin ⟶ M) (fUM : M ⟶ Uout)

/-- Construct a linear open dynamical system from its three nonzero matrix blocks
`(f^{M,M}, f^{M,U}, f^{U,M})`. -/
@[expose] def ofBlocks : LinOpenDynSys :=
  ⟨M, Uin, Uout, LinEuc.prodFst M Uin ≫ fMM + LinEuc.prodSnd M Uin ≫ fMU, fUM⟩
@[simp] lemma ofBlocks_state : (ofBlocks fMM fMU fUM).state = M := rfl
@[simp] lemma ofBlocks_input : (ofBlocks fMM fMU fUM).input = Uin := rfl
@[simp] lemma ofBlocks_output : (ofBlocks fMM fMU fUM).output = Uout := rfl
@[simp] lemma ofBlocks_dyn :
    (ofBlocks fMM fMU fUM).dyn = LinEuc.prodFst M Uin ≫ fMM + LinEuc.prodSnd M Uin ≫ fMU := rfl
@[simp] lemma ofBlocks_readout : (ofBlocks fMM fMU fUM).readout = fUM := rfl
@[simp] theorem ofBlocks_dynMM : (ofBlocks fMM fMU fUM).dynMM = fMM := by
  change LinEuc.prodInl M Uin ≫ (LinEuc.prodFst M Uin ≫ fMM + LinEuc.prodSnd M Uin ≫ fMU) = fMM
  rw [Preadditive.comp_add, LinEuc.prodInl_fst_assoc, LinEuc.prodInl_snd_assoc, zero_comp, add_zero]
@[simp] theorem ofBlocks_dynMU : (ofBlocks fMM fMU fUM).dynMU = fMU := by
  change LinEuc.prodInr M Uin ≫ (LinEuc.prodFst M Uin ≫ fMM + LinEuc.prodSnd M Uin ≫ fMU) = fMU
  rw [Preadditive.comp_add, LinEuc.prodInr_fst_assoc, LinEuc.prodInr_snd_assoc, zero_comp, zero_add]
@[simp] theorem ofBlocks_toProdHom :
    (ofBlocks fMM fMU fUM).toProdHom = LinEuc.blockHom fMM fMU fUM 0 := by
  rw [toProdHom_eq_blockHom, ofBlocks_dynMM, ofBlocks_dynMU, ofBlocks_readout]; rfl
end Blocks

section BlockEquivs
variable (M Uin Uout : LinEuc)

/-- Bijection between linear open system pairs `(dyn, readout)` on `(M, Uin, Uout)` and linear
maps `F : M × Uin ⟶ M × Uout` whose input-to-output block `f^{U,U}` vanishes. -/
def equivBlockHom :
    (M.prod Uin ⟶ M) × (M ⟶ Uout) ≃
      { F : M.prod Uin ⟶ M.prod Uout //
        LinEuc.prodInr M Uin ≫ F ≫ LinEuc.prodSnd M Uout = 0 } where
  toFun p := ⟨LinEuc.prodLift p.1 (LinEuc.prodFst M Uin ≫ p.2), by
    rw [LinEuc.prodLift_snd, LinEuc.prodInr_fst_assoc, zero_comp]⟩
  invFun F := (F.1 ≫ LinEuc.prodFst M Uout, LinEuc.prodInl M Uin ≫ F.1 ≫ LinEuc.prodSnd M Uout)
  left_inv := by
    rintro ⟨d, r⟩; ext1
    · exact LinEuc.prodLift_fst _ _
    · dsimp only; rw [LinEuc.prodLift_snd, LinEuc.prodInl_fst_assoc]
  right_inv := by
    rintro ⟨F, hF⟩; apply Subtype.ext; apply LinEuc.prod_hom_ext
    · exact LinEuc.prodLift_fst _ _
    · rw [LinEuc.prodLift_snd]
      calc LinEuc.prodFst M Uin ≫ LinEuc.prodInl M Uin ≫ F ≫ LinEuc.prodSnd M Uout
          = (LinEuc.prodFst M Uin ≫ LinEuc.prodInl M Uin +
              LinEuc.prodSnd M Uin ≫ LinEuc.prodInr M Uin) ≫ (F ≫ LinEuc.prodSnd M Uout) := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc, hF, comp_zero, add_zero]
        _ = F ≫ LinEuc.prodSnd M Uout := by
            rw [LinEuc.prodFst_comp_inl_add_snd_comp_inr, Category.id_comp]

@[simp] lemma equivBlockHom_apply_val (p : (M.prod Uin ⟶ M) × (M ⟶ Uout)) :
    (equivBlockHom M Uin Uout p).1 = LinEuc.prodLift p.1 (LinEuc.prodFst M Uin ≫ p.2) := by rfl
@[simp] lemma equivBlockHom_symm_apply_fst
    (F : { F : M.prod Uin ⟶ M.prod Uout //
      LinEuc.prodInr M Uin ≫ F ≫ LinEuc.prodSnd M Uout = 0 }) :
    ((equivBlockHom M Uin Uout).symm F).1 = F.1 ≫ LinEuc.prodFst M Uout := by rfl
@[simp] lemma equivBlockHom_symm_apply_snd
    (F : { F : M.prod Uin ⟶ M.prod Uout //
      LinEuc.prodInr M Uin ≫ F ≫ LinEuc.prodSnd M Uout = 0 }) :
    ((equivBlockHom M Uin Uout).symm F).2 =
      LinEuc.prodInl M Uin ≫ F.1 ≫ LinEuc.prodSnd M Uout := by rfl

/-- Bijection between linear open system pairs `(dyn, readout)` on `(M, Uin, Uout)` and triples
of linear blocks `(f^{M,M}, f^{M,U}, f^{U,M})`. -/
def equivThreeBlocks :
    (M.prod Uin ⟶ M) × (M ⟶ Uout) ≃ (M ⟶ M) × (Uin ⟶ M) × (M ⟶ Uout) where
  toFun p := (LinEuc.prodInl M Uin ≫ p.1, LinEuc.prodInr M Uin ≫ p.1, p.2)
  invFun t := (LinEuc.prodFst M Uin ≫ t.1 + LinEuc.prodSnd M Uin ≫ t.2.1, t.2.2)
  left_inv := by
    rintro ⟨d, r⟩; refine Prod.ext ?_ rfl
    calc LinEuc.prodFst M Uin ≫ LinEuc.prodInl M Uin ≫ d +
          LinEuc.prodSnd M Uin ≫ LinEuc.prodInr M Uin ≫ d
        = (LinEuc.prodFst M Uin ≫ LinEuc.prodInl M Uin +
            LinEuc.prodSnd M Uin ≫ LinEuc.prodInr M Uin) ≫ d := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = d := by rw [LinEuc.prodFst_comp_inl_add_snd_comp_inr, Category.id_comp]
  right_inv := by
    rintro ⟨fMM, fMU, fUM⟩; refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · dsimp only
      rw [Preadditive.comp_add, LinEuc.prodInl_fst_assoc, LinEuc.prodInl_snd_assoc,
        zero_comp, add_zero]
    · dsimp only
      rw [Preadditive.comp_add, LinEuc.prodInr_fst_assoc, LinEuc.prodInr_snd_assoc,
        zero_comp, zero_add]

@[simp] lemma equivThreeBlocks_apply (p : (M.prod Uin ⟶ M) × (M ⟶ Uout)) :
    equivThreeBlocks M Uin Uout p =
      (LinEuc.prodInl M Uin ≫ p.1, LinEuc.prodInr M Uin ≫ p.1, p.2) := by rfl
@[simp] lemma equivThreeBlocks_symm_apply (t : (M ⟶ M) × (Uin ⟶ M) × (M ⟶ Uout)) :
    (equivThreeBlocks M Uin Uout).symm t =
      (LinEuc.prodFst M Uin ≫ t.1 + LinEuc.prodSnd M Uin ≫ t.2.1, t.2.2) := by rfl
end BlockEquivs

end LinOpenDynSys

/-! ### Tangent maps of Euclidean linear maps and coercion to `OpenDynSys` -/

/-- Under the canonical trivializations `T(ℝ^n) ≅ ℝ^n × ℝ^n`, the tangent map of a linear map
`f : E ⟶ F` in `LinEuc` is `f × f`. -/
@[reassoc]
theorem tangentMap_linToMan {E F : LinEuc} (f : E ⟶ F) :
    SmoothMan.tangentMap (linToMan.map f) ≫ (SmoothMan.tangentEuclidIso F.dim).hom =
      (SmoothMan.tangentEuclidIso E.dim).hom ≫
        SmoothMan.prodMap (linToMan.map f) (linToMan.map f) := by
  apply SmoothMan.hom_ext
  funext ⟨(x : E.space), (v : E.space)⟩
  change (f.toLinearMap x,
      mfderiv (𝓡 E.dim) (𝓡 F.dim) (f.toLinearMap.toContinuousLinearMap) x v) =
    (f.toLinearMap x, f.toLinearMap v)
  rw [ContinuousLinearMap.mfderiv_eq]; rfl

private def tangentLinIso (E : LinEuc) :
    (linToMan.obj E).tangentObj ≅ (linToMan.obj E).prod (linToMan.obj E) :=
  SmoothMan.tangentEuclidIso E.dim

/-- Inverse-trivialization form of `tangentMap_linToMan`. -/
@[reassoc]
theorem tangentEuclidIso_inv_comp_tangentMap_linToMan {E F : LinEuc} (f : E ⟶ F) :
    (SmoothMan.tangentEuclidIso E.dim).inv ≫ SmoothMan.tangentMap (linToMan.map f) =
      SmoothMan.prodMap (linToMan.map f) (linToMan.map f) ≫
        (SmoothMan.tangentEuclidIso F.dim).inv := by
  change (tangentLinIso E).inv ≫ SmoothMan.tangentMap (linToMan.map f) =
    SmoothMan.prodMap (linToMan.map f) (linToMan.map f) ≫ (tangentLinIso F).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact tangentMap_linToMan f

private lemma linToManProdIso_hom_naturality {E₁ E₂ F₁ F₂ : LinEuc} (f : E₁ ⟶ E₂) (g : F₁ ⟶ F₂) :
    linToMan.map (LinEuc.prodMap f g) ≫ (linToManProdIso E₂ F₂).hom =
      (linToManProdIso E₁ F₁).hom ≫ SmoothMan.prodMap (linToMan.map f) (linToMan.map g) := by
  apply SmoothMan.prod_hom_ext
  · rw [Category.assoc, linToManProdIso_hom_comp_fst, ← linToMan.map_comp, LinEuc.prodMap_fst,
      linToMan.map_comp, Category.assoc, SmoothMan.prodMap_fst, linToManProdIso_hom_comp_fst_assoc]
  · rw [Category.assoc, linToManProdIso_hom_comp_snd, ← linToMan.map_comp, LinEuc.prodMap_snd,
      linToMan.map_comp, Category.assoc, SmoothMan.prodMap_snd, linToManProdIso_hom_comp_snd_assoc]

private lemma linToManProdIso_inv_naturality {E₁ E₂ F₁ F₂ : LinEuc} (f : E₁ ⟶ E₂) (g : F₁ ⟶ F₂) :
    SmoothMan.prodMap (linToMan.map f) (linToMan.map g) ≫ (linToManProdIso E₂ F₂).inv =
      (linToManProdIso E₁ F₁).inv ≫ linToMan.map (LinEuc.prodMap f g) := by
  rw [Iso.comp_inv_eq, Category.assoc, linToManProdIso_hom_naturality, Iso.inv_hom_id_assoc]

namespace LinOpenDynSys

/-- View a linear open dynamical system as a smooth open dynamical system in `OpenDynSys`,
identifying `T(ℝ^n) ≅ ℝ^n × ℝ^n` via `SmoothMan.tangentEuclidIso`. -/
@[expose] def toOpenDynSys (L : LinOpenDynSys) : OpenDynSys where
  state := linToMan.obj L.state
  input := linToMan.obj L.input
  output := linToMan.obj L.output
  dyn := SmoothMan.prodLift (SmoothMan.prodFst (linToMan.obj L.state) (linToMan.obj L.input))
    ((linToManProdIso L.state L.input).inv ≫ linToMan.map L.dyn) ≫
    (SmoothMan.tangentEuclidIso L.state.dim).inv
  dyn_proj := by
    have hfst : (tangentLinIso L.state).hom ≫ SmoothMan.prodFst _ _ =
        SmoothMan.tangentProj (linToMan.obj L.state) :=
      SmoothMan.tangentEuclidIso_hom_comp_fst L.state.dim
    change (SmoothMan.prodLift _ _ ≫ (tangentLinIso L.state).inv) ≫
      SmoothMan.tangentProj (linToMan.obj L.state) = _
    rw [Category.assoc, ← hfst, Iso.inv_hom_id_assoc, SmoothMan.prodLift_fst]
  readout := linToMan.map L.readout

@[simp] lemma toOpenDynSys_state (L : LinOpenDynSys) :
    L.toOpenDynSys.state = linToMan.obj L.state := rfl
@[simp] lemma toOpenDynSys_input (L : LinOpenDynSys) :
    L.toOpenDynSys.input = linToMan.obj L.input := rfl
@[simp] lemma toOpenDynSys_output (L : LinOpenDynSys) :
    L.toOpenDynSys.output = linToMan.obj L.output := rfl
@[simp] lemma toOpenDynSys_readout (L : LinOpenDynSys) :
    L.toOpenDynSys.readout = linToMan.map L.readout := rfl
/-- Definitional formula for `(L.toOpenDynSys).dyn`. -/
lemma toOpenDynSys_dyn_def (L : LinOpenDynSys) :
    L.toOpenDynSys.dyn = SmoothMan.prodLift
      (SmoothMan.prodFst (linToMan.obj L.state) (linToMan.obj L.input))
      ((linToManProdIso L.state L.input).inv ≫ linToMan.map L.dyn) ≫
      (SmoothMan.tangentEuclidIso L.state.dim).inv := rfl
@[simp] lemma toOpenDynSys_dyn_toFun (L : LinOpenDynSys) (m : L.state.space) (u : L.input.space) :
    L.toOpenDynSys.dyn.toFun (m, u) =
      ⟨m, L.dyn.toLinearMap ((LinEuc.prodEquiv L.state L.input).symm (m, u))⟩ := rfl

/-! ### Category structure on `LinOpenDynSys` -/

/-- A morphism of linear open dynamical systems `L₁ ⟶ L₂` is a triple `(ζ_M, ζ_in, ζ_out)` of
linear maps intertwining both `dyn` and `readout`. -/
@[ext]
structure Hom (L₁ L₂ : LinOpenDynSys) : Type where
  /-- Linear map on state spaces `M₁ ⟶ M₂`. -/
  stateHom : L₁.state ⟶ L₂.state
  /-- Linear map on input spaces `U₁^in ⟶ U₂^in`. -/
  inHom : L₁.input ⟶ L₂.input
  /-- Linear map on output spaces `U₁^out ⟶ U₂^out`. -/
  outHom : L₁.output ⟶ L₂.output
  /-- Compatibility of the linear differential equation with `ζ_M` and `ζ_M × ζ_in`. -/
  dyn_comm : L₁.dyn ≫ stateHom = LinEuc.prodMap stateHom inHom ≫ L₂.dyn
  /-- Compatibility of the linear readout map with `ζ_M` and `ζ_out`. -/
  readout_comm : L₁.readout ≫ outHom = stateHom ≫ L₂.readout

/-- Category structure on `LinOpenDynSys` (`ODS_L`). -/
instance instCategory : Category.{0, 0} LinOpenDynSys where
  Hom := Hom
  id L := ⟨𝟙 L.state, 𝟙 L.input, 𝟙 L.output, by simp, by simp⟩
  comp f g :=
    { stateHom := f.stateHom ≫ g.stateHom, inHom := f.inHom ≫ g.inHom
      outHom := f.outHom ≫ g.outHom
      dyn_comm := by
        rw [← Category.assoc, f.dyn_comm, Category.assoc, g.dyn_comm,
          ← Category.assoc, LinEuc.prodMap_comp]
      readout_comm := by
        rw [← Category.assoc, f.readout_comm, Category.assoc, g.readout_comm, Category.assoc] }

@[ext] lemma hom_ext {L₁ L₂ : LinOpenDynSys} {f g : L₁ ⟶ L₂}
    (hs : f.stateHom = g.stateHom) (hi : f.inHom = g.inHom) (ho : f.outHom = g.outHom) :
    f = g := Hom.ext hs hi ho
@[simp] lemma id_stateHom (L : LinOpenDynSys) : (𝟙 L : L ⟶ L).stateHom = 𝟙 L.state := rfl
@[simp] lemma id_inHom (L : LinOpenDynSys) : (𝟙 L : L ⟶ L).inHom = 𝟙 L.input := rfl
@[simp] lemma id_outHom (L : LinOpenDynSys) : (𝟙 L : L ⟶ L).outHom = 𝟙 L.output := rfl
@[simp] lemma comp_stateHom {L₁ L₂ L₃ : LinOpenDynSys} (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) :
    (f ≫ g).stateHom = f.stateHom ≫ g.stateHom := rfl
@[simp] lemma comp_inHom {L₁ L₂ L₃ : LinOpenDynSys} (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) :
    (f ≫ g).inHom = f.inHom ≫ g.inHom := rfl
@[simp] lemma comp_outHom {L₁ L₂ L₃ : LinOpenDynSys} (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) :
    (f ≫ g).outHom = f.outHom ≫ g.outHom := rfl

/-- Compatibility of a triple `(ζM, ζin, ζout)` of linear maps with `dyn` and `readout` is
unconditionally equivalent to commutativity of the single square on `toProdHom`. -/
theorem hom_comm_iff_toProdHom {L₁ L₂ : LinOpenDynSys}
    (ζM : L₁.state ⟶ L₂.state) (ζin : L₁.input ⟶ L₂.input) (ζout : L₁.output ⟶ L₂.output) :
    (L₁.dyn ≫ ζM = LinEuc.prodMap ζM ζin ≫ L₂.dyn ∧
      L₁.readout ≫ ζout = ζM ≫ L₂.readout) ↔
      L₁.toProdHom ≫ LinEuc.prodMap ζM ζout =
        LinEuc.prodMap ζM ζin ≫ L₂.toProdHom := by
  constructor
  · rintro ⟨hd, hr⟩; apply LinEuc.prod_hom_ext
    · rw [Category.assoc, LinEuc.prodMap_fst, toProdHom_fst_assoc, hd, Category.assoc,
        toProdHom_fst]
    · rw [Category.assoc, LinEuc.prodMap_snd, toProdHom_snd_assoc, Category.assoc, hr,
        toProdHom_snd, LinEuc.prodMap_fst_assoc]
  · intro h; refine ⟨?_, ?_⟩
    · have h1 := congrArg (· ≫ LinEuc.prodFst L₂.state L₂.output) h
      simpa [Category.assoc, LinEuc.prodMap_fst] using h1
    · have h2 := congrArg
        (fun k ↦ LinEuc.prodInl L₁.state L₁.input ≫ k ≫ LinEuc.prodSnd L₂.state L₂.output) h
      simpa [Category.assoc, LinEuc.prodMap_snd, LinEuc.prodMap_fst_assoc] using h2

/-! ### Finite products and isomorphism transport in `LinOpenDynSys` -/

/-- The zero-dimensional terminal linear open dynamical system on `ℝ⁰`. -/
@[expose] def zero : LinOpenDynSys := ⟨LinEuc.zero, LinEuc.zero, LinEuc.zero, 0, 0⟩
/-- Unique morphism from any linear open dynamical system `L` to `LinOpenDynSys.zero`. -/
def toZero (L : LinOpenDynSys) : L ⟶ zero :=
  ⟨0, 0, 0, LinEuc.isTerminalZero.hom_ext _ _, LinEuc.isTerminalZero.hom_ext _ _⟩
/-- `LinOpenDynSys.zero` is terminal in `LinOpenDynSys`. -/
def isTerminalZero : IsTerminal zero :=
  IsTerminal.ofUniqueHom toZero fun _ _ ↦ hom_ext
    (LinEuc.isTerminalZero.hom_ext _ _) (LinEuc.isTerminalZero.hom_ext _ _)
    (LinEuc.isTerminalZero.hom_ext _ _)

/-- Binary product of two linear open dynamical systems. -/
@[expose] def prod (L₁ L₂ : LinOpenDynSys) : LinOpenDynSys where
  state := L₁.state.prod L₂.state
  input := L₁.input.prod L₂.input
  output := L₁.output.prod L₂.output
  dyn := LinEuc.prodLift
    (LinEuc.prodMap (LinEuc.prodFst L₁.state L₂.state)
      (LinEuc.prodFst L₁.input L₂.input) ≫ L₁.dyn)
    (LinEuc.prodMap (LinEuc.prodSnd L₁.state L₂.state)
      (LinEuc.prodSnd L₁.input L₂.input) ≫ L₂.dyn)
  readout := LinEuc.prodMap L₁.readout L₂.readout

theorem prod_dyn_def (L₁ L₂ : LinOpenDynSys) :
    (L₁.prod L₂).dyn = LinEuc.prodLift
      (LinEuc.prodMap (LinEuc.prodFst L₁.state L₂.state)
        (LinEuc.prodFst L₁.input L₂.input) ≫ L₁.dyn)
      (LinEuc.prodMap (LinEuc.prodSnd L₁.state L₂.state)
        (LinEuc.prodSnd L₁.input L₂.input) ≫ L₂.dyn) := rfl

/-- First projection from `LinOpenDynSys.prod L₁ L₂`. -/
@[expose] def prodFst (L₁ L₂ : LinOpenDynSys) : prod L₁ L₂ ⟶ L₁ :=
  ⟨LinEuc.prodFst _ _, LinEuc.prodFst _ _, LinEuc.prodFst _ _,
    LinEuc.prodLift_fst _ _, LinEuc.prodMap_fst _ _⟩
/-- Second projection from `LinOpenDynSys.prod L₁ L₂`. -/
@[expose] def prodSnd (L₁ L₂ : LinOpenDynSys) : prod L₁ L₂ ⟶ L₂ :=
  ⟨LinEuc.prodSnd _ _, LinEuc.prodSnd _ _, LinEuc.prodSnd _ _,
    LinEuc.prodLift_snd _ _, LinEuc.prodMap_snd _ _⟩

/-- Universal morphism into `LinOpenDynSys.prod L₁ L₂`. -/
@[expose] def prodLift {T L₁ L₂ : LinOpenDynSys} (f : T ⟶ L₁) (g : T ⟶ L₂) :
    T ⟶ prod L₁ L₂ where
  stateHom := LinEuc.prodLift f.stateHom g.stateHom
  inHom := LinEuc.prodLift f.inHom g.inHom
  outHom := LinEuc.prodLift f.outHom g.outHom
  dyn_comm := by
    dsimp only [prod]; apply LinEuc.prod_hom_ext
    · rw [Category.assoc, LinEuc.prodLift_fst, f.dyn_comm, Category.assoc, LinEuc.prodLift_fst,
        ← Category.assoc, LinEuc.prodMap_comp, LinEuc.prodLift_fst, LinEuc.prodLift_fst]
    · rw [Category.assoc, LinEuc.prodLift_snd, g.dyn_comm, Category.assoc, LinEuc.prodLift_snd,
        ← Category.assoc, LinEuc.prodMap_comp, LinEuc.prodLift_snd, LinEuc.prodLift_snd]
  readout_comm := by
    dsimp only [prod]; apply LinEuc.prod_hom_ext
    · rw [Category.assoc, LinEuc.prodLift_fst, f.readout_comm, Category.assoc,
        LinEuc.prodMap_fst, LinEuc.prodLift_fst_assoc]
    · rw [Category.assoc, LinEuc.prodLift_snd, g.readout_comm, Category.assoc,
        LinEuc.prodMap_snd, LinEuc.prodLift_snd_assoc]

section ProdLemmas
variable (L₁ L₂ : LinOpenDynSys)
@[simp] lemma prodFst_stateHom : (prodFst L₁ L₂).stateHom = LinEuc.prodFst L₁.state L₂.state := rfl
@[simp] lemma prodFst_inHom : (prodFst L₁ L₂).inHom = LinEuc.prodFst L₁.input L₂.input := rfl
@[simp] lemma prodFst_outHom : (prodFst L₁ L₂).outHom = LinEuc.prodFst L₁.output L₂.output := rfl
@[simp] lemma prodSnd_stateHom : (prodSnd L₁ L₂).stateHom = LinEuc.prodSnd L₁.state L₂.state := rfl
@[simp] lemma prodSnd_inHom : (prodSnd L₁ L₂).inHom = LinEuc.prodSnd L₁.input L₂.input := rfl
@[simp] lemma prodSnd_outHom : (prodSnd L₁ L₂).outHom = LinEuc.prodSnd L₁.output L₂.output := rfl
end ProdLemmas

@[simp] lemma prodLift_stateHom {T L₁ L₂ : LinOpenDynSys} (f : T ⟶ L₁) (g : T ⟶ L₂) :
    (prodLift f g).stateHom = LinEuc.prodLift f.stateHom g.stateHom := rfl
@[simp] lemma prodLift_inHom {T L₁ L₂ : LinOpenDynSys} (f : T ⟶ L₁) (g : T ⟶ L₂) :
    (prodLift f g).inHom = LinEuc.prodLift f.inHom g.inHom := rfl
@[simp] lemma prodLift_outHom {T L₁ L₂ : LinOpenDynSys} (f : T ⟶ L₁) (g : T ⟶ L₂) :
    (prodLift f g).outHom = LinEuc.prodLift f.outHom g.outHom := rfl
@[reassoc (attr := simp)] theorem prodLift_fst {T L₁ L₂ : LinOpenDynSys} (f : T ⟶ L₁)
    (g : T ⟶ L₂) : prodLift f g ≫ prodFst L₁ L₂ = f :=
  hom_ext (LinEuc.prodLift_fst _ _) (LinEuc.prodLift_fst _ _) (LinEuc.prodLift_fst _ _)
@[reassoc (attr := simp)] theorem prodLift_snd {T L₁ L₂ : LinOpenDynSys} (f : T ⟶ L₁)
    (g : T ⟶ L₂) : prodLift f g ≫ prodSnd L₁ L₂ = g :=
  hom_ext (LinEuc.prodLift_snd _ _) (LinEuc.prodLift_snd _ _) (LinEuc.prodLift_snd _ _)

/-- Extensionality for morphisms into `LinOpenDynSys.prod L₁ L₂`. -/
theorem prod_hom_ext {T L₁ L₂ : LinOpenDynSys} {f g : T ⟶ prod L₁ L₂}
    (hfst : f ≫ prodFst L₁ L₂ = g ≫ prodFst L₁ L₂)
    (hsnd : f ≫ prodSnd L₁ L₂ = g ≫ prodSnd L₁ L₂) : f = g :=
  hom_ext
    (LinEuc.prod_hom_ext (congrArg Hom.stateHom hfst) (congrArg Hom.stateHom hsnd))
    (LinEuc.prod_hom_ext (congrArg Hom.inHom hfst) (congrArg Hom.inHom hsnd))
    (LinEuc.prod_hom_ext (congrArg Hom.outHom hfst) (congrArg Hom.outHom hsnd))

/-- The binary fan `(prodFst L₁ L₂, prodSnd L₁ L₂)` is a limit cone in `LinOpenDynSys`. -/
def isLimitProd (L₁ L₂ : LinOpenDynSys) :
    IsLimit (BinaryFan.mk (prodFst L₁ L₂) (prodSnd L₁ L₂)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g) prodLift_fst prodLift_snd
    fun _ _ _ h₁ h₂ ↦ prod_hom_ext (by simpa using h₁) (by simpa using h₂)

/-- Cartesian monoidal structure on `LinOpenDynSys`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory LinOpenDynSys :=
  .ofChosenFiniteProducts ⟨_, isTerminalZero⟩ fun L₁ L₂ ↦ ⟨_, isLimitProd L₁ L₂⟩
/-- Braided monoidal structure on `LinOpenDynSys` induced by its Cartesian product. -/
instance instBraidedCategory : BraidedCategory LinOpenDynSys := .ofCartesianMonoidalCategory
@[simp] theorem tensorObj_eq (L₁ L₂ : LinOpenDynSys) : L₁ ⊗ L₂ = prod L₁ L₂ := rfl
@[simp] theorem tensorUnit_eq : (𝟙_ LinOpenDynSys) = zero := rfl

section Pi
variable {I : Type} [Fintype I]

/-- Finite indexed product of a family of linear open dynamical systems. -/
@[expose] def pi (L : I → LinOpenDynSys) : LinOpenDynSys where
  state := LinEuc.pi fun i ↦ (L i).state
  input := LinEuc.pi fun i ↦ (L i).input
  output := LinEuc.pi fun i ↦ (L i).output
  dyn := LinEuc.piLift fun i ↦
    LinEuc.prodMap (LinEuc.piProj _ i) (LinEuc.piProj _ i) ≫ (L i).dyn
  readout := LinEuc.piMap fun i ↦ (L i).readout

/-- Coordinate projection out of `LinOpenDynSys.pi L`. -/
@[expose] def piProj (L : I → LinOpenDynSys) (i : I) : pi L ⟶ L i :=
  ⟨LinEuc.piProj _ i, LinEuc.piProj _ i, LinEuc.piProj _ i,
    LinEuc.piLift_comp_piProj _ i, LinEuc.piMap_comp_piProj _ i⟩

/-- Universal morphism into `LinOpenDynSys.pi L`. -/
@[expose] def piLift {T : LinOpenDynSys} {L : I → LinOpenDynSys} (f : ∀ i, T ⟶ L i) :
    T ⟶ pi L where
  stateHom := LinEuc.piLift fun i ↦ (f i).stateHom
  inHom := LinEuc.piLift fun i ↦ (f i).inHom
  outHom := LinEuc.piLift fun i ↦ (f i).outHom
  dyn_comm := by
    dsimp only [pi]; apply LinEuc.pi_hom_ext; intro i
    rw [Category.assoc, LinEuc.piLift_comp_piProj, (f i).dyn_comm, Category.assoc,
      LinEuc.piLift_comp_piProj, ← Category.assoc, LinEuc.prodMap_comp,
      LinEuc.piLift_comp_piProj, LinEuc.piLift_comp_piProj]
  readout_comm := by
    dsimp only [pi]; apply LinEuc.pi_hom_ext; intro i
    rw [Category.assoc, LinEuc.piLift_comp_piProj, (f i).readout_comm, Category.assoc,
      LinEuc.piMap_comp_piProj, LinEuc.piLift_comp_piProj_assoc]

@[simp] lemma piProj_stateHom (L : I → LinOpenDynSys) (i : I) :
    (piProj L i).stateHom = LinEuc.piProj (fun j ↦ (L j).state) i := rfl
@[simp] lemma piProj_inHom (L : I → LinOpenDynSys) (i : I) :
    (piProj L i).inHom = LinEuc.piProj (fun j ↦ (L j).input) i := rfl
@[simp] lemma piProj_outHom (L : I → LinOpenDynSys) (i : I) :
    (piProj L i).outHom = LinEuc.piProj (fun j ↦ (L j).output) i := rfl
@[simp] lemma piLift_stateHom {T : LinOpenDynSys} {L : I → LinOpenDynSys} (f : ∀ i, T ⟶ L i) :
    (piLift f).stateHom = LinEuc.piLift fun i ↦ (f i).stateHom := rfl
@[simp] lemma piLift_inHom {T : LinOpenDynSys} {L : I → LinOpenDynSys} (f : ∀ i, T ⟶ L i) :
    (piLift f).inHom = LinEuc.piLift fun i ↦ (f i).inHom := rfl
@[simp] lemma piLift_outHom {T : LinOpenDynSys} {L : I → LinOpenDynSys} (f : ∀ i, T ⟶ L i) :
    (piLift f).outHom = LinEuc.piLift fun i ↦ (f i).outHom := rfl
@[reassoc (attr := simp)] theorem piLift_comp_piProj {T : LinOpenDynSys} {L : I → LinOpenDynSys}
    (f : ∀ i, T ⟶ L i) (i : I) : piLift f ≫ piProj L i = f i :=
  hom_ext (LinEuc.piLift_comp_piProj _ i) (LinEuc.piLift_comp_piProj _ i)
    (LinEuc.piLift_comp_piProj _ i)

/-- Extensionality for morphisms into `LinOpenDynSys.pi L`. -/
theorem pi_hom_ext {T : LinOpenDynSys} {L : I → LinOpenDynSys} {f g : T ⟶ pi L}
    (h : ∀ i, f ≫ piProj L i = g ≫ piProj L i) : f = g :=
  hom_ext
    (LinEuc.pi_hom_ext fun i ↦ congrArg Hom.stateHom (h i))
    (LinEuc.pi_hom_ext fun i ↦ congrArg Hom.inHom (h i))
    (LinEuc.pi_hom_ext fun i ↦ congrArg Hom.outHom (h i))

/-- The fan `(pi L, piProj L)` is a limit cone in `LinOpenDynSys`. -/
def isLimitPi (L : I → LinOpenDynSys) : IsLimit (Fan.mk (pi L) (piProj L)) :=
  Fan.IsLimit.mk _ (fun s ↦ piLift fun i ↦ s.proj i) (fun _ _ ↦ piLift_comp_piProj _ _)
    fun _ _ w ↦ pi_hom_ext fun i ↦ by simpa using w i
/-- Canonical isomorphism `(∏ᶜ L) ≅ LinOpenDynSys.pi L`. -/
def piIso (L : I → LinOpenDynSys) : (∏ᶜ L) ≅ pi L :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (isLimitPi L)
@[reassoc (attr := simp)] theorem piIso_hom_comp_piProj (L : I → LinOpenDynSys) (i : I) :
    (piIso L).hom ≫ piProj L i = Limits.Pi.π L i :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (isLimitPi L) ⟨i⟩
@[reassoc (attr := simp)] theorem piIso_inv_comp_π (L : I → LinOpenDynSys) (i : I) :
    (piIso L).inv ≫ Limits.Pi.π L i = piProj L i :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _) (isLimitPi L) ⟨i⟩
/-- The inverse of `LinOpenDynSys.piIso` is `Limits.Pi.lift` of `piProj`. -/
theorem piIso_inv_eq_lift (L : I → LinOpenDynSys) :
    (piIso L).inv = Limits.Pi.lift (piProj L) := by apply Limits.Pi.hom_ext; intro i; simp
end Pi

section Transport
variable (L : LinOpenDynSys) {M₂ U₂in U₂out : LinEuc}
  (eM : L.state ≅ M₂) (eIn : L.input ≅ U₂in) (eOut : L.output ≅ U₂out)

/-- Transport a linear open dynamical system `L` along linear isomorphisms on its state, input,
and output Euclidean spaces. -/
@[expose] def transport : LinOpenDynSys :=
  ⟨M₂, U₂in, U₂out, LinEuc.prodMap eM.inv eIn.inv ≫ L.dyn ≫ eM.hom,
    eM.inv ≫ L.readout ≫ eOut.hom⟩
@[simp] lemma transport_state : (L.transport eM eIn eOut).state = M₂ := rfl
@[simp] lemma transport_input : (L.transport eM eIn eOut).input = U₂in := rfl
@[simp] lemma transport_output : (L.transport eM eIn eOut).output = U₂out := rfl
@[simp] lemma transport_dyn :
    (L.transport eM eIn eOut).dyn = LinEuc.prodMap eM.inv eIn.inv ≫ L.dyn ≫ eM.hom := rfl
@[simp] lemma transport_readout :
    (L.transport eM eIn eOut).readout = eM.inv ≫ L.readout ≫ eOut.hom := rfl

/-- Canonical isomorphism `L ≅ L.transport eM eIn eOut` in `LinOpenDynSys`. -/
def isoTransport : L ≅ L.transport eM eIn eOut where
  hom :=
    { stateHom := eM.hom, inHom := eIn.hom, outHom := eOut.hom
      dyn_comm := by
        dsimp only [transport]
        rw [← Category.assoc, LinEuc.prodMap_comp, eM.hom_inv_id, eIn.hom_inv_id,
          LinEuc.prodMap_id, Category.id_comp]
      readout_comm := by dsimp only [transport]; rw [eM.hom_inv_id_assoc] }
  inv :=
    { stateHom := eM.inv, inHom := eIn.inv, outHom := eOut.inv
      dyn_comm := by
        dsimp only [transport]; rw [Category.assoc, Category.assoc, eM.hom_inv_id, Category.comp_id]
      readout_comm := by
        dsimp only [transport]
        rw [Category.assoc, Category.assoc, eOut.hom_inv_id, Category.comp_id] }
  hom_inv_id := by apply hom_ext <;> simp
  inv_hom_id := by apply hom_ext <;> simp

@[simp] lemma isoTransport_hom_stateHom : (L.isoTransport eM eIn eOut).hom.stateHom = eM.hom := by
  rfl
@[simp] lemma isoTransport_hom_inHom : (L.isoTransport eM eIn eOut).hom.inHom = eIn.hom := by rfl
@[simp] lemma isoTransport_hom_outHom : (L.isoTransport eM eIn eOut).hom.outHom = eOut.hom := by
  rfl
@[simp] lemma isoTransport_inv_stateHom : (L.isoTransport eM eIn eOut).inv.stateHom = eM.inv := by
  rfl
@[simp] lemma isoTransport_inv_inHom : (L.isoTransport eM eIn eOut).inv.inHom = eIn.inv := by rfl
@[simp] lemma isoTransport_inv_outHom : (L.isoTransport eM eIn eOut).inv.outHom = eOut.inv := by
  rfl
end Transport

end LinOpenDynSys

/-! ### Faithful finite-product-preserving inclusion `LinOpenDynSys ⥤ OpenDynSys` -/

private lemma smoothMan_prodLift_comp_prodMap {T M₁ M₂ N₁ N₂ : SmoothMan}
    (a : T ⟶ M₁) (b : T ⟶ N₁) (c : M₁ ⟶ M₂) (d : N₁ ⟶ N₂) :
    SmoothMan.prodLift a b ≫ SmoothMan.prodMap c d = SmoothMan.prodLift (a ≫ c) (b ≫ d) := by
  apply SmoothMan.prod_hom_ext <;> simp

private lemma smoothMan_comp_prodLift {T₁ T₂ M N : SmoothMan}
    (h : T₁ ⟶ T₂) (a : T₂ ⟶ M) (b : T₂ ⟶ N) :
    h ≫ SmoothMan.prodLift a b = SmoothMan.prodLift (h ≫ a) (h ≫ b) := by
  apply SmoothMan.prod_hom_ext <;> simp

/-- Fullness of the subcategory inclusion `ODS_L ⊆ ODS` on linear component triples: a triple
`(ζM, ζin, ζout)` of linear maps defines a morphism `L₁ ⟶ L₂` iff its image under `linToMan`
satisfies the morphism compatibility diagrams of `L₁.toOpenDynSys ⟶ L₂.toOpenDynSys`. -/
theorem linOpenToOpen_hom_iff {L₁ L₂ : LinOpenDynSys}
    (ζM : L₁.state ⟶ L₂.state) (ζin : L₁.input ⟶ L₂.input) (ζout : L₁.output ⟶ L₂.output) :
    (L₁.dyn ≫ ζM = LinEuc.prodMap ζM ζin ≫ L₂.dyn ∧
      L₁.readout ≫ ζout = ζM ≫ L₂.readout) ↔
      (L₁.toOpenDynSys.dyn ≫ SmoothMan.tangentMap (linToMan.map ζM) =
          SmoothMan.prodMap (linToMan.map ζM) (linToMan.map ζin) ≫ L₂.toOpenDynSys.dyn ∧
        L₁.toOpenDynSys.readout ≫ linToMan.map ζout =
          linToMan.map ζM ≫ L₂.toOpenDynSys.readout) := by
  have he : (tangentLinIso L₁.state).inv ≫ SmoothMan.tangentMap (linToMan.map ζM) =
      SmoothMan.prodMap (linToMan.map ζM) (linToMan.map ζM) ≫ (tangentLinIso L₂.state).inv :=
    tangentEuclidIso_inv_comp_tangentMap_linToMan ζM
  let p₁ := SmoothMan.prodFst (linToMan.obj L₁.state) (linToMan.obj L₁.input)
  have hlhs : L₁.toOpenDynSys.dyn ≫ SmoothMan.tangentMap (linToMan.map ζM) =
      SmoothMan.prodLift (p₁ ≫ linToMan.map ζM)
        ((linToManProdIso L₁.state L₁.input).inv ≫ linToMan.map (L₁.dyn ≫ ζM)) ≫
        (tangentLinIso L₂.state).inv := by
    change (SmoothMan.prodLift p₁ ((linToManProdIso _ _).inv ≫ linToMan.map L₁.dyn) ≫
      (tangentLinIso L₁.state).inv) ≫ SmoothMan.tangentMap (linToMan.map ζM) = _
    rw [Category.assoc, he, ← Category.assoc, smoothMan_prodLift_comp_prodMap, Category.assoc,
      ← linToMan.map_comp]
  have hrhs : SmoothMan.prodMap (linToMan.map ζM) (linToMan.map ζin) ≫ L₂.toOpenDynSys.dyn =
      SmoothMan.prodLift (p₁ ≫ linToMan.map ζM)
        ((linToManProdIso L₁.state L₁.input).inv ≫
          linToMan.map (LinEuc.prodMap ζM ζin ≫ L₂.dyn)) ≫ (tangentLinIso L₂.state).inv := by
    change SmoothMan.prodMap (linToMan.map ζM) (linToMan.map ζin) ≫
      (SmoothMan.prodLift (SmoothMan.prodFst _ _)
        ((linToManProdIso _ _).inv ≫ linToMan.map L₂.dyn) ≫ (tangentLinIso L₂.state).inv) = _
    rw [← Category.assoc, smoothMan_comp_prodLift, SmoothMan.prodMap_fst, ← Category.assoc,
      linToManProdIso_inv_naturality, Category.assoc, ← linToMan.map_comp]
  refine and_congr ?_ ?_
  · rw [hlhs, hrhs]; refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have h1 := (cancel_mono (tangentLinIso L₂.state).inv).1 h
    have h2 := congrArg (· ≫ SmoothMan.prodSnd (linToMan.obj L₂.state) (linToMan.obj L₂.state)) h1
    rw [SmoothMan.prodLift_snd, SmoothMan.prodLift_snd] at h2
    exact linToMan.map_injective ((cancel_epi (linToManProdIso L₁.state L₁.input).inv).1 h2)
  · change L₁.readout ≫ ζout = ζM ≫ L₂.readout ↔
      linToMan.map L₁.readout ≫ linToMan.map ζout = linToMan.map ζM ≫ linToMan.map L₂.readout
    rw [← linToMan.map_comp, ← linToMan.map_comp]; exact linToMan.map_injective.eq_iff.symm

/-- The canonical faithful subcategory inclusion functor `ODS_L ⥤ ODS`. -/
@[expose] def linOpenToOpenFunctor : LinOpenDynSys ⥤ OpenDynSys where
  obj := LinOpenDynSys.toOpenDynSys
  map f :=
    { stateHom := linToMan.map f.stateHom, inHom := linToMan.map f.inHom
      outHom := linToMan.map f.outHom
      dyn_comm := ((linOpenToOpen_hom_iff f.stateHom f.inHom f.outHom).1
        ⟨f.dyn_comm, f.readout_comm⟩).1
      readout_comm := ((linOpenToOpen_hom_iff f.stateHom f.inHom f.outHom).1
        ⟨f.dyn_comm, f.readout_comm⟩).2 }
  map_id L := OpenDynSys.hom_ext (linToMan.map_id L.state) (linToMan.map_id L.input)
    (linToMan.map_id L.output)
  map_comp f g := OpenDynSys.hom_ext (linToMan.map_comp f.stateHom g.stateHom)
    (linToMan.map_comp f.inHom g.inHom) (linToMan.map_comp f.outHom g.outHom)

/-- Object action of `linOpenToOpenFunctor`. -/
theorem linOpenToOpenFunctor_obj (L : LinOpenDynSys) :
    linOpenToOpenFunctor.obj L = L.toOpenDynSys := rfl
@[simp] lemma linOpenToOpenFunctor_map_stateHom {L₁ L₂ : LinOpenDynSys} (f : L₁ ⟶ L₂) :
    (linOpenToOpenFunctor.map f).stateHom = linToMan.map f.stateHom := rfl
@[simp] lemma linOpenToOpenFunctor_map_inHom {L₁ L₂ : LinOpenDynSys} (f : L₁ ⟶ L₂) :
    (linOpenToOpenFunctor.map f).inHom = linToMan.map f.inHom := rfl
@[simp] lemma linOpenToOpenFunctor_map_outHom {L₁ L₂ : LinOpenDynSys} (f : L₁ ⟶ L₂) :
    (linOpenToOpenFunctor.map f).outHom = linToMan.map f.outHom := rfl

/-- `linOpenToOpenFunctor` is faithful: linear open system morphisms are determined by their
images in `OpenDynSys`. -/
instance instFaithfulLinOpenToOpenFunctor : linOpenToOpenFunctor.Faithful where
  map_injective h := LinOpenDynSys.hom_ext
    (linToMan.map_injective (congrArg OpenDynSys.Hom.stateHom h))
    (linToMan.map_injective (congrArg OpenDynSys.Hom.inHom h))
    (linToMan.map_injective (congrArg OpenDynSys.Hom.outHom h))

/-- Canonical isomorphism `linOpenToOpenFunctor.obj LinOpenDynSys.zero ≅ OpenDynSys.punit`. -/
def linOpenToOpenZeroIso : linOpenToOpenFunctor.obj LinOpenDynSys.zero ≅ OpenDynSys.punit where
  hom := OpenDynSys.toPUnit _
  inv :=
    { stateHom := linToManZeroIso.inv, inHom := linToManZeroIso.inv, outHom := linToManZeroIso.inv
      dyn_comm := by
        apply (cancel_mono (tangentLinIso LinEuc.zero).hom).1; apply SmoothMan.prod_hom_ext <;>
          exact (cancel_mono linToManZeroIso.hom).1 (SmoothMan.isTerminalPUnit.hom_ext _ _)
      readout_comm :=
        (cancel_mono linToManZeroIso.hom).1 (SmoothMan.isTerminalPUnit.hom_ext _ _) }
  hom_inv_id := by
    apply OpenDynSys.hom_ext <;>
      exact (cancel_mono linToManZeroIso.hom).1 (SmoothMan.isTerminalPUnit.hom_ext _ _)
  inv_hom_id := OpenDynSys.isTerminalPUnit.hom_ext _ _

/-- Canonical isomorphism preserving binary products along `linOpenToOpenFunctor`. -/
def linOpenToOpenProdIso (L₁ L₂ : LinOpenDynSys) :
    linOpenToOpenFunctor.obj (L₁.prod L₂) ≅
      (linOpenToOpenFunctor.obj L₁).prod (linOpenToOpenFunctor.obj L₂) := by
  let eS := linToManProdIso L₁.state L₂.state
  let eI := linToManProdIso L₁.input L₂.input
  let eO := linToManProdIso L₁.output L₂.output
  let eT := SmoothMan.tangentProdIso (linToMan.obj L₁.state) (linToMan.obj L₂.state)
  let d : (linToMan.obj (L₁.state.prod L₂.state)).prod (linToMan.obj (L₁.input.prod L₂.input)) ⟶
      (linToMan.obj (L₁.state.prod L₂.state)).tangentObj := (L₁.prod L₂).toOpenDynSys.dyn
  let d₁ : (linToMan.obj L₁.state).prod (linToMan.obj L₁.input) ⟶
      (linToMan.obj L₁.state).tangentObj := L₁.toOpenDynSys.dyn
  let d₂ : (linToMan.obj L₂.state).prod (linToMan.obj L₂.input) ⟶
      (linToMan.obj L₂.state).tangentObj := L₂.toOpenDynSys.dyn
  let dP : ((linToMan.obj L₁.state).prod (linToMan.obj L₂.state)).prod
        ((linToMan.obj L₁.input).prod (linToMan.obj L₂.input)) ⟶
      ((linToMan.obj L₁.state).prod (linToMan.obj L₂.state)).tangentObj :=
    (L₁.toOpenDynSys.prod L₂.toOpenDynSys).dyn
  have hdP : dP = SmoothMan.prodLift
      (SmoothMan.prodMap (SmoothMan.prodFst _ _) (SmoothMan.prodFst _ _) ≫ d₁)
      (SmoothMan.prodMap (SmoothMan.prodSnd _ _) (SmoothMan.prodSnd _ _) ≫ d₂) ≫ eT.inv := rfl
  have hdynHom : d ≫ SmoothMan.tangentMap eS.hom = SmoothMan.prodMap eS.hom eI.hom ≫ dP := by
    apply (cancel_mono eT.hom).1; apply SmoothMan.prod_hom_ext
    · have hf : d ≫ SmoothMan.tangentMap (linToMan.map (LinEuc.prodFst L₁.state L₂.state)) =
          SmoothMan.prodMap (linToMan.map (LinEuc.prodFst L₁.state L₂.state))
            (linToMan.map (LinEuc.prodFst L₁.input L₂.input)) ≫ d₁ :=
        (linOpenToOpenFunctor.map (LinOpenDynSys.prodFst L₁ L₂)).dyn_comm
      rw [Category.assoc, Category.assoc, SmoothMan.tangentProdIso_hom_comp_fst,
        ← SmoothMan.tangentMap_comp, linToManProdIso_hom_comp_fst, hf, hdP, Category.assoc,
        Category.assoc, Category.assoc, eT.inv_hom_id_assoc, SmoothMan.prodLift_fst,
        ← Category.assoc, SmoothMan.prodMap_comp, linToManProdIso_hom_comp_fst,
        linToManProdIso_hom_comp_fst]
    · have hs : d ≫ SmoothMan.tangentMap (linToMan.map (LinEuc.prodSnd L₁.state L₂.state)) =
          SmoothMan.prodMap (linToMan.map (LinEuc.prodSnd L₁.state L₂.state))
            (linToMan.map (LinEuc.prodSnd L₁.input L₂.input)) ≫ d₂ :=
        (linOpenToOpenFunctor.map (LinOpenDynSys.prodSnd L₁ L₂)).dyn_comm
      rw [Category.assoc, Category.assoc, SmoothMan.tangentProdIso_hom_comp_snd,
        ← SmoothMan.tangentMap_comp, linToManProdIso_hom_comp_snd, hs, hdP, Category.assoc,
        Category.assoc, Category.assoc, eT.inv_hom_id_assoc, SmoothMan.prodLift_snd,
        ← Category.assoc, SmoothMan.prodMap_comp, linToManProdIso_hom_comp_snd,
        linToManProdIso_hom_comp_snd]
  refine
    { hom := ⟨eS.hom, eI.hom, eO.hom, hdynHom, linToManProdIso_hom_naturality L₁.readout L₂.readout⟩
      inv :=
        { stateHom := eS.inv, inHom := eI.inv, outHom := eO.inv
          dyn_comm := by
            change dP ≫ SmoothMan.tangentMap eS.inv = SmoothMan.prodMap eS.inv eI.inv ≫ d
            calc dP ≫ SmoothMan.tangentMap eS.inv
                = (SmoothMan.prodMap eS.inv eI.inv ≫ SmoothMan.prodMap eS.hom eI.hom) ≫
                    dP ≫ SmoothMan.tangentMap eS.inv := by
                  rw [SmoothMan.prodMap_comp, eS.inv_hom_id, eI.inv_hom_id, SmoothMan.prodMap_id,
                    Category.id_comp]
              _ = SmoothMan.prodMap eS.inv eI.inv ≫
                    (d ≫ SmoothMan.tangentMap eS.hom) ≫ SmoothMan.tangentMap eS.inv := by
                  rw [Category.assoc, ← Category.assoc (SmoothMan.prodMap eS.hom eI.hom), ← hdynHom]
              _ = SmoothMan.prodMap eS.inv eI.inv ≫ d := by
                  rw [Category.assoc, ← SmoothMan.tangentMap_comp, eS.hom_inv_id,
                    SmoothMan.tangentMap_id, Category.comp_id]
          readout_comm := linToManProdIso_inv_naturality L₁.readout L₂.readout }
      hom_inv_id := OpenDynSys.hom_ext eS.hom_inv_id eI.hom_inv_id eO.hom_inv_id
      inv_hom_id := OpenDynSys.hom_ext eS.inv_hom_id eI.inv_hom_id eO.inv_hom_id }

section ProdIsoLemmas
variable (L₁ L₂ : LinOpenDynSys)
@[simp] lemma linOpenToOpenProdIso_hom_stateHom :
    (linOpenToOpenProdIso L₁ L₂).hom.stateHom = (linToManProdIso L₁.state L₂.state).hom := by rfl
@[simp] lemma linOpenToOpenProdIso_hom_inHom :
    (linOpenToOpenProdIso L₁ L₂).hom.inHom = (linToManProdIso L₁.input L₂.input).hom := by rfl
@[simp] lemma linOpenToOpenProdIso_hom_outHom :
    (linOpenToOpenProdIso L₁ L₂).hom.outHom = (linToManProdIso L₁.output L₂.output).hom := by rfl
@[simp] lemma linOpenToOpenProdIso_inv_stateHom :
    (linOpenToOpenProdIso L₁ L₂).inv.stateHom = (linToManProdIso L₁.state L₂.state).inv := by rfl
@[simp] lemma linOpenToOpenProdIso_inv_inHom :
    (linOpenToOpenProdIso L₁ L₂).inv.inHom = (linToManProdIso L₁.input L₂.input).inv := by rfl
@[simp] lemma linOpenToOpenProdIso_inv_outHom :
    (linOpenToOpenProdIso L₁ L₂).inv.outHom = (linToManProdIso L₁.output L₂.output).inv := by rfl
@[reassoc (attr := simp)] theorem linOpenToOpenProdIso_hom_comp_fst :
    (linOpenToOpenProdIso L₁ L₂).hom ≫
      OpenDynSys.prodFst (linOpenToOpenFunctor.obj L₁) (linOpenToOpenFunctor.obj L₂) =
      linOpenToOpenFunctor.map (LinOpenDynSys.prodFst L₁ L₂) :=
  OpenDynSys.hom_ext (linToManProdIso_hom_comp_fst _ _) (linToManProdIso_hom_comp_fst _ _)
    (linToManProdIso_hom_comp_fst _ _)
@[reassoc (attr := simp)] theorem linOpenToOpenProdIso_hom_comp_snd :
    (linOpenToOpenProdIso L₁ L₂).hom ≫
      OpenDynSys.prodSnd (linOpenToOpenFunctor.obj L₁) (linOpenToOpenFunctor.obj L₂) =
      linOpenToOpenFunctor.map (LinOpenDynSys.prodSnd L₁ L₂) :=
  OpenDynSys.hom_ext (linToManProdIso_hom_comp_snd _ _) (linToManProdIso_hom_comp_snd _ _)
    (linToManProdIso_hom_comp_snd _ _)
end ProdIsoLemmas

/-- `linOpenToOpenFunctor` preserves all finite products. -/
instance instPreservesFiniteProductsLinOpenToOpen :
    PreservesFiniteProducts linOpenToOpenFunctor := by
  have : PreservesLimit (Functor.empty.{0} LinOpenDynSys) linOpenToOpenFunctor :=
    preservesTerminal_of_iso linOpenToOpenFunctor
      (linOpenToOpenFunctor.mapIso (terminalIsoIsTerminal LinOpenDynSys.isTerminalZero) ≪≫
        linOpenToOpenZeroIso ≪≫ (terminalIsoIsTerminal OpenDynSys.isTerminalPUnit).symm)
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) linOpenToOpenFunctor :=
    preservesLimitsOfShape_pempty_of_preservesTerminal linOpenToOpenFunctor
  have : PreservesLimitsOfShape (Discrete WalkingPair) linOpenToOpenFunctor :=
    { preservesLimit := fun {K} ↦ by
        let L₁ := K.obj ⟨WalkingPair.left⟩
        let L₂ := K.obj ⟨WalkingPair.right⟩
        have hpair : PreservesLimit (pair L₁ L₂) linOpenToOpenFunctor := by
          apply preservesLimit_of_preserves_limit_cone (LinOpenDynSys.isLimitProd L₁ L₂)
          refine (isLimitMapConeBinaryFanEquiv linOpenToOpenFunctor _ _).symm ?_
          exact IsLimit.ofIsoLimit
            (OpenDynSys.isLimitProd (linOpenToOpenFunctor.obj L₁) (linOpenToOpenFunctor.obj L₂))
            (BinaryFan.ext (linOpenToOpenProdIso L₁ L₂).symm
              (by simp only [BinaryFan.mk_fst, Iso.symm_hom, Iso.eq_inv_comp,
                    linOpenToOpenProdIso_hom_comp_fst])
              (by simp only [BinaryFan.mk_snd, Iso.symm_hom, Iso.eq_inv_comp,
                    linOpenToOpenProdIso_hom_comp_snd]))
        exact preservesLimit_of_iso_diagram linOpenToOpenFunctor (diagramIsoPair K).symm }
  exact Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal linOpenToOpenFunctor

/-- `linOpenToOpenFunctor` is a braided (hence monoidal) functor for the Cartesian products. -/
instance instBraidedLinOpenToOpen : linOpenToOpenFunctor.Braided := .ofChosenFiniteProducts _

end Papers.arxiv_1408_1598

end
