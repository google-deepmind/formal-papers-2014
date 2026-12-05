module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Papers.arxiv_1408_1598.SmoothManifolds

/-!
# Vector Fields and Open Dynamical Systems

This module formalizes Section 2.3 of `arXiv:1408.1598` under standard Lean axioms: smooth vector
fields `VectorField`, smooth open dynamical systems `OpenDynSys` (`ODS`), their single-map and
controlled-vector-field characterizations, feedback constructions, the category structure
`OpenDynSys.instCategory`, and all finite products (terminal object, binary products, Cartesian
monoidal structure, and finite indexed products).

## Main declarations

* `Papers.arxiv_1408_1598.VectorField`: smooth vector fields on a manifold `M : SmoothMan`.
* `Papers.arxiv_1408_1598.OpenDynSys`: smooth open dynamical systems `(M, U^in, U^out, f)` with
  product-map equivalence `OpenDynSys.equivProdHom`, autonomous vector-field equivalence
  `OpenDynSys.equivVectorField`, controlled vector field `OpenDynSys.controlledVectorField`, and
  feedback operations `OpenDynSys.feedbackSelf` and `OpenDynSys.feedbackTwo`.
* `Papers.arxiv_1408_1598.OpenDynSys.Hom`, `Papers.arxiv_1408_1598.OpenDynSys.instCategory`,
  `Papers.arxiv_1408_1598.OpenDynSys.hom_comm_iff_toProdHom`: category of open dynamical systems
  and equivalence with the `TM × U^out` commuting diagram on nonempty input spaces.
* `Papers.arxiv_1408_1598.OpenDynSys.punit`, `Papers.arxiv_1408_1598.OpenDynSys.prod`,
  `Papers.arxiv_1408_1598.OpenDynSys.pi`,
  `Papers.arxiv_1408_1598.OpenDynSys.instCartesianMonoidalCategory`,
  `Papers.arxiv_1408_1598.OpenDynSys.isLimitPi`: finite products in `OpenDynSys`.

## Source correspondence

Corresponds to Section 2.3 of `main.tex` (`arXiv:1408.1598`):

* Definition 2.9: `Papers.arxiv_1408_1598.VectorField`,
  `Papers.arxiv_1408_1598.OpenDynSys`, `Papers.arxiv_1408_1598.OpenDynSys.toProdHom`,
  `Papers.arxiv_1408_1598.OpenDynSys.equivProdHom`.
* Remark 2.10 and Remark 2.11:
  `Papers.arxiv_1408_1598.OpenDynSys.ofVectorField`,
  `Papers.arxiv_1408_1598.OpenDynSys.equivVectorField`,
  `Papers.arxiv_1408_1598.OpenDynSys.controlledVectorField`.
* Remark 2.12: `Papers.arxiv_1408_1598.OpenDynSys.feedbackSelf`,
  `Papers.arxiv_1408_1598.OpenDynSys.feedbackTwo`.
* Definition 2.13: `Papers.arxiv_1408_1598.OpenDynSys.Hom`,
  `Papers.arxiv_1408_1598.OpenDynSys.instCategory`,
  `Papers.arxiv_1408_1598.OpenDynSys.hom_comm_iff_toProdHom`.
* Lemma 2.14: `Papers.arxiv_1408_1598.OpenDynSys.punit`,
  `Papers.arxiv_1408_1598.OpenDynSys.isTerminalPUnit`,
  `Papers.arxiv_1408_1598.OpenDynSys.prod`,
  `Papers.arxiv_1408_1598.OpenDynSys.isLimitProd`,
  `Papers.arxiv_1408_1598.OpenDynSys.instCartesianMonoidalCategory`,
  `Papers.arxiv_1408_1598.OpenDynSys.pi`,
  `Papers.arxiv_1408_1598.OpenDynSys.isLimitPi`,
  `Papers.arxiv_1408_1598.OpenDynSys.piIso`.

## Formalization notes

For empty `U^in`, the single map `M × U^in ⟶ TM × U^out` does not determine the readout
map `M ⟶ U^out`; `OpenDynSys` stores `(f^in, f^out)` directly and `equivProdHom` assumes
`Nonempty Uin.carrier`.
-/

public section

noncomputable section

namespace Papers.arxiv_1408_1598

open scoped ContDiff Manifold
open CategoryTheory Limits MonoidalCategory BraidedCategory

/-! ### Smooth vector fields and open dynamical systems -/

/-- A smooth vector field on a manifold `M : SmoothMan` is a smooth section of `TM ⟶ M`. -/
@[ext]
structure VectorField (M : SmoothMan) : Type where
  /-- The underlying smooth section `M ⟶ TM`. -/
  toHom : M ⟶ M.tangentObj
  /-- Section condition `p ∘ v = id_M`. -/
  proj_comp : toHom ≫ SmoothMan.tangentProj M = 𝟙 M

/-- A smooth open dynamical system `(M, U^in, U^out, f^in, f^out)` in `SmoothMan`. -/
structure OpenDynSys : Type 1 where
  /-- The state space manifold `M`. -/
  state : SmoothMan
  /-- The input space manifold `U^in`. -/
  input : SmoothMan
  /-- The output space manifold `U^out`. -/
  output : SmoothMan
  /-- The differential equation `f^in : M × U^in ⟶ TM`. -/
  dyn : state.prod input ⟶ state.tangentObj
  /-- Fiber condition `p ∘ f^in = π_M`. -/
  dyn_proj : dyn ≫ SmoothMan.tangentProj state = SmoothMan.prodFst state input
  /-- The readout map `f^out : M ⟶ U^out`. -/
  readout : state ⟶ output

namespace OpenDynSys

/-- The single smooth map `f : M × U^in ⟶ TM × U^out` associated to an open dynamical system. -/
@[expose] def toProdHom (S : OpenDynSys) :
    S.state.prod S.input ⟶ S.state.tangentObj.prod S.output :=
  SmoothMan.prodLift S.dyn (SmoothMan.prodFst S.state S.input ≫ S.readout)

lemma toProdHom_def (S : OpenDynSys) :
    S.toProdHom = SmoothMan.prodLift S.dyn (SmoothMan.prodFst S.state S.input ≫ S.readout) := rfl

@[reassoc (attr := simp)]
theorem toProdHom_fst (S : OpenDynSys) :
    S.toProdHom ≫ SmoothMan.prodFst S.state.tangentObj S.output = S.dyn :=
  SmoothMan.prodLift_fst _ _

@[reassoc (attr := simp)]
theorem toProdHom_snd (S : OpenDynSys) :
    S.toProdHom ≫ SmoothMan.prodSnd S.state.tangentObj S.output =
      SmoothMan.prodFst S.state S.input ≫ S.readout :=
  SmoothMan.prodLift_snd _ _

@[reassoc]
theorem toProdHom_fst_proj (S : OpenDynSys) :
    S.toProdHom ≫ SmoothMan.prodFst S.state.tangentObj S.output ≫ SmoothMan.tangentProj S.state =
      SmoothMan.prodFst S.state S.input := by
  rw [toProdHom_fst_assoc, S.dyn_proj]

/-- On a nonempty input space `Uin`, a pair `(f^in, f^out)` is equivalent to a smooth map
`f : M × U^in ⟶ TM × U^out` over `M` whose output projection factors through `π_M`. -/
@[expose] def equivProdHom (M Uin Uout : SmoothMan) (hUin : Nonempty Uin.carrier) :
    { p : (M.prod Uin ⟶ M.tangentObj) × (M ⟶ Uout) //
        p.1 ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M Uin } ≃
      { f : M.prod Uin ⟶ M.tangentObj.prod Uout //
        f ≫ SmoothMan.prodFst M.tangentObj Uout ≫ SmoothMan.tangentProj M =
          SmoothMan.prodFst M Uin ∧
        ∃ r : M ⟶ Uout, f ≫ SmoothMan.prodSnd M.tangentObj Uout =
          SmoothMan.prodFst M Uin ≫ r } where
  toFun p :=
    ⟨SmoothMan.prodLift p.1.1 (SmoothMan.prodFst M Uin ≫ p.1.2),
      ⟨by rw [SmoothMan.prodLift_fst_assoc, p.2], ⟨p.1.2, SmoothMan.prodLift_snd _ _⟩⟩⟩
  invFun f :=
    ⟨(f.1 ≫ SmoothMan.prodFst M.tangentObj Uout, f.2.2.choose),
      by simpa [Category.assoc] using f.2.1⟩
  left_inv := by
    intro ⟨⟨dyn, r⟩, hproj⟩
    apply Subtype.ext
    ext1
    · exact SmoothMan.prodLift_fst _ _
    · let hEx : ∃ r' : M ⟶ Uout,
          SmoothMan.prodLift dyn (SmoothMan.prodFst M Uin ≫ r) ≫
            SmoothMan.prodSnd M.tangentObj Uout = SmoothMan.prodFst M Uin ≫ r' :=
        ⟨r, SmoothMan.prodLift_snd _ _⟩
      have hr : SmoothMan.prodFst M Uin ≫ r = SmoothMan.prodFst M Uin ≫ hEx.choose := by
        simpa [SmoothMan.prodLift_snd] using hEx.choose_spec
      obtain ⟨u₀⟩ := hUin
      ext m
      exact (congrFun (congrArg SmoothMan.Hom.toFun hr) (m, u₀)).symm
  right_inv := by
    intro ⟨f, hproj, hr⟩
    apply Subtype.ext
    apply SmoothMan.prod_hom_ext
    · rw [SmoothMan.prodLift_fst]
    · rw [SmoothMan.prodLift_snd]
      exact hr.choose_spec.symm

@[simp]
lemma equivProdHom_apply_val (M Uin Uout : SmoothMan) (hUin : Nonempty Uin.carrier)
    (p : { p : (M.prod Uin ⟶ M.tangentObj) × (M ⟶ Uout) //
        p.1 ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M Uin }) :
    (equivProdHom M Uin Uout hUin p).1 =
      SmoothMan.prodLift p.1.1 (SmoothMan.prodFst M Uin ≫ p.1.2) := rfl

@[simp]
lemma equivProdHom_symm_apply_fst (M Uin Uout : SmoothMan) (hUin : Nonempty Uin.carrier)
    (f : { f : M.prod Uin ⟶ M.tangentObj.prod Uout //
        f ≫ SmoothMan.prodFst M.tangentObj Uout ≫ SmoothMan.tangentProj M =
          SmoothMan.prodFst M Uin ∧
        ∃ r : M ⟶ Uout, f ≫ SmoothMan.prodSnd M.tangentObj Uout =
          SmoothMan.prodFst M Uin ≫ r }) :
    ((equivProdHom M Uin Uout hUin).symm f).1.1 = f.1 ≫ SmoothMan.prodFst M.tangentObj Uout := rfl

/-- Embed a smooth vector field `v` on `M` as a closed/autonomous open dynamical system with
trivial input and output manifolds `PUnit`. -/
@[expose] def ofVectorField {M : SmoothMan} (v : VectorField M) : OpenDynSys where
  state := M
  input := SmoothMan.punit
  output := SmoothMan.punit
  dyn := SmoothMan.prodFst M SmoothMan.punit ≫ v.toHom
  dyn_proj := by rw [Category.assoc, v.proj_comp, Category.comp_id]
  readout := SmoothMan.toPUnit M

/-- Equivalence between open dynamical system data with trivial input/output `PUnit` and smooth
vector fields on `M`. -/
@[expose] def equivVectorField (M : SmoothMan) :
    { p : (M.prod SmoothMan.punit ⟶ M.tangentObj) × (M ⟶ SmoothMan.punit) //
        p.1 ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M SmoothMan.punit } ≃
      VectorField M where
  toFun p :=
    { toHom := ⟨fun m ↦ p.1.1.toFun (m, PUnit.unit),
        p.1.1.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩
      proj_comp := by
        ext m
        exact congrFun (congrArg SmoothMan.Hom.toFun p.2) (m, PUnit.unit) }
  invFun v :=
    ⟨(SmoothMan.prodFst M SmoothMan.punit ≫ v.toHom, SmoothMan.toPUnit M),
      by rw [Category.assoc, v.proj_comp, Category.comp_id]⟩
  left_inv := by
    intro ⟨⟨f, r⟩, hf⟩
    apply Subtype.ext
    ext1
    · ext ⟨m, ⟨⟩⟩; rfl
    · apply SmoothMan.isTerminalPUnit.hom_ext
  right_inv := by
    intro v
    ext m
    rfl

@[simp]
lemma equivVectorField_apply_toFun (M : SmoothMan)
    (p : { p : (M.prod SmoothMan.punit ⟶ M.tangentObj) × (M ⟶ SmoothMan.punit) //
        p.1 ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M SmoothMan.punit })
    (m : M.carrier) :
    (equivVectorField M p).toHom.toFun m = p.1.1.toFun (m, PUnit.unit) := rfl

@[simp]
lemma equivVectorField_symm_apply_fst (M : SmoothMan) (v : VectorField M) :
    ((equivVectorField M).symm v).1.1 = SmoothMan.prodFst M SmoothMan.punit ≫ v.toHom := rfl

/-- Fixing an input `u : S.input.carrier` produces a controlled vector field on `S.state`. -/
@[expose] def controlledVectorField (S : OpenDynSys) (u : S.input.carrier) :
    VectorField S.state where
  toHom :=
    ⟨fun m ↦ S.dyn.toFun (m, u), S.dyn.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩
  proj_comp := by
    ext m
    exact congrFun (congrArg SmoothMan.Hom.toFun S.dyn_proj) (m, u)

@[simp]
lemma controlledVectorField_toFun (S : OpenDynSys) (u : S.input.carrier) (m : S.state.carrier) :
    (S.controlledVectorField u).toHom.toFun m = S.dyn.toFun (m, u) := rfl

/-- Feeding back the second output factor `gB : M ⟶ B` of an open system on `(M, A × B, C × B)`
into its second input factor `B` produces a new open system on `(M, A, C)`. -/
@[expose] def feedbackSelf {M A B C : SmoothMan}
    (F : M.prod (A.prod B) ⟶ M.tangentObj)
    (hF : F ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M (A.prod B))
    (gA : M ⟶ C) (gB : M ⟶ B) : OpenDynSys where
  state := M
  input := A
  output := C
  dyn := SmoothMan.prodLift (SmoothMan.prodFst M A)
    (SmoothMan.prodLift (SmoothMan.prodSnd M A) (SmoothMan.prodFst M A ≫ gB)) ≫ F
  dyn_proj := by
    rw [Category.assoc, hF, SmoothMan.prodLift_fst]
  readout := gA

@[simp]
lemma feedbackSelf_dyn_toFun {M A B C : SmoothMan}
    (F : M.prod (A.prod B) ⟶ M.tangentObj)
    (hF : F ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M (A.prod B))
    (gA : M ⟶ C) (gB : M ⟶ B) (m : M.carrier) (a : A.carrier) :
    (feedbackSelf F hF gA gB).dyn.toFun (m, a) = F.toFun (m, (a, gB.toFun m)) := rfl

/-- Coupling two open systems `(M₁, A × B, C)` and `(M₂, C, B × D)` by feeding `g₁ : M₁ ⟶ C`
into the second input and `gB : M₂ ⟶ B` into the first input yields an open system on
`(M₁ × M₂, A, D)`. -/
@[expose] def feedbackTwo {M₁ M₂ A B C D : SmoothMan}
    (F₁ : M₁.prod (A.prod B) ⟶ M₁.tangentObj)
    (hF₁ : F₁ ≫ SmoothMan.tangentProj M₁ = SmoothMan.prodFst M₁ (A.prod B))
    (g₁ : M₁ ⟶ C)
    (F₂ : M₂.prod C ⟶ M₂.tangentObj)
    (hF₂ : F₂ ≫ SmoothMan.tangentProj M₂ = SmoothMan.prodFst M₂ C)
    (gB : M₂ ⟶ B) (gD : M₂ ⟶ D) : OpenDynSys where
  state := M₁.prod M₂
  input := A
  output := D
  dyn := SmoothMan.prodLift
    (SmoothMan.prodLift
      (SmoothMan.prodFst (M₁.prod M₂) A ≫ SmoothMan.prodFst M₁ M₂)
      (SmoothMan.prodLift (SmoothMan.prodSnd (M₁.prod M₂) A)
        (SmoothMan.prodFst (M₁.prod M₂) A ≫ SmoothMan.prodSnd M₁ M₂ ≫ gB)) ≫ F₁)
    (SmoothMan.prodLift
      (SmoothMan.prodFst (M₁.prod M₂) A ≫ SmoothMan.prodSnd M₁ M₂)
      (SmoothMan.prodFst (M₁.prod M₂) A ≫ SmoothMan.prodFst M₁ M₂ ≫ g₁) ≫ F₂) ≫
    (SmoothMan.tangentProdIso M₁ M₂).inv
  dyn_proj := by
    rw [Category.assoc, SmoothMan.tangentProdIso_inv_comp_proj]
    apply SmoothMan.prod_hom_ext
    · rw [Category.assoc, SmoothMan.prodMap_fst, SmoothMan.prodLift_fst_assoc, Category.assoc,
        hF₁, SmoothMan.prodLift_fst]
    · rw [Category.assoc, SmoothMan.prodMap_snd, SmoothMan.prodLift_snd_assoc, Category.assoc,
        hF₂, SmoothMan.prodLift_fst]
  readout := SmoothMan.prodSnd M₁ M₂ ≫ gD

@[simp]
lemma feedbackTwo_dyn_toFun {M₁ M₂ A B C D : SmoothMan}
    (F₁ : M₁.prod (A.prod B) ⟶ M₁.tangentObj)
    (hF₁ : F₁ ≫ SmoothMan.tangentProj M₁ = SmoothMan.prodFst M₁ (A.prod B))
    (g₁ : M₁ ⟶ C)
    (F₂ : M₂.prod C ⟶ M₂.tangentObj)
    (hF₂ : F₂ ≫ SmoothMan.tangentProj M₂ = SmoothMan.prodFst M₂ C)
    (gB : M₂ ⟶ B) (gD : M₂ ⟶ D)
    (m₁ : M₁.carrier) (m₂ : M₂.carrier) (a : A.carrier) :
    (feedbackTwo F₁ hF₁ g₁ F₂ hF₂ gB gD).dyn.toFun ((m₁, m₂), a) =
      (equivTangentBundleProd M₁.modelWithCorners M₁.carrier
        M₂.modelWithCorners M₂.carrier).symm
        (F₁.toFun (m₁, (a, gB.toFun m₂)), F₂.toFun (m₂, g₁.toFun m₁)) := rfl

/-! ### Category structure on `OpenDynSys` -/

/-- A morphism of open dynamical systems `S₁ ⟶ S₂` is a triple `(ζ_M, ζ_in, ζ_out)` of smooth
maps intertwining both the differential equation `f^in` and the readout map `f^out`. -/
@[ext]
structure Hom (S₁ S₂ : OpenDynSys) : Type where
  /-- Smooth map on state spaces `M₁ ⟶ M₂`. -/
  stateHom : S₁.state ⟶ S₂.state
  /-- Smooth map on input spaces `U₁^in ⟶ U₂^in`. -/
  inHom : S₁.input ⟶ S₂.input
  /-- Smooth map on output spaces `U₁^out ⟶ U₂^out`. -/
  outHom : S₁.output ⟶ S₂.output
  /-- Compatibility of the differential equation with `Tζ_M` and `ζ_M × ζ_in`. -/
  dyn_comm :
    S₁.dyn ≫ SmoothMan.tangentMap stateHom =
      SmoothMan.prodMap stateHom inHom ≫ S₂.dyn
  /-- Compatibility of the readout map with `ζ_M` and `ζ_out`. -/
  readout_comm : S₁.readout ≫ outHom = stateHom ≫ S₂.readout

/-- Category structure on `OpenDynSys` (`ODS`). -/
instance instCategory : Category.{0, 1} OpenDynSys where
  Hom := Hom
  id S :=
    { stateHom := 𝟙 S.state
      inHom := 𝟙 S.input
      outHom := 𝟙 S.output
      dyn_comm := by simp
      readout_comm := by simp }
  comp f g :=
    { stateHom := f.stateHom ≫ g.stateHom
      inHom := f.inHom ≫ g.inHom
      outHom := f.outHom ≫ g.outHom
      dyn_comm := by
        rw [SmoothMan.tangentMap_comp, ← Category.assoc, f.dyn_comm, Category.assoc,
          g.dyn_comm, ← Category.assoc, SmoothMan.prodMap_comp]
      readout_comm := by
        rw [← Category.assoc, f.readout_comm, Category.assoc, g.readout_comm, Category.assoc] }

@[ext]
lemma hom_ext {S₁ S₂ : OpenDynSys} {f g : S₁ ⟶ S₂}
    (hs : f.stateHom = g.stateHom) (hi : f.inHom = g.inHom) (ho : f.outHom = g.outHom) :
    f = g :=
  Hom.ext hs hi ho

@[simp] lemma id_stateHom (S : OpenDynSys) : (𝟙 S : S ⟶ S).stateHom = 𝟙 S.state := rfl
@[simp] lemma id_inHom (S : OpenDynSys) : (𝟙 S : S ⟶ S).inHom = 𝟙 S.input := rfl
@[simp] lemma id_outHom (S : OpenDynSys) : (𝟙 S : S ⟶ S).outHom = 𝟙 S.output := rfl

@[simp] lemma comp_stateHom {S₁ S₂ S₃ : OpenDynSys} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) :
    (f ≫ g).stateHom = f.stateHom ≫ g.stateHom := rfl
@[simp] lemma comp_inHom {S₁ S₂ S₃ : OpenDynSys} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) :
    (f ≫ g).inHom = f.inHom ≫ g.inHom := rfl
@[simp] lemma comp_outHom {S₁ S₂ S₃ : OpenDynSys} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) :
    (f ≫ g).outHom = f.outHom ≫ g.outHom := rfl

/-- When `S₁.input` is nonempty, compatibility of `(stateHom, inHom, outHom)` with `dyn` and
`readout` is equivalent to commutativity of the single square on `toProdHom`. -/
theorem hom_comm_iff_toProdHom {S₁ S₂ : OpenDynSys} (hUin : Nonempty S₁.input.carrier)
    (ζM : S₁.state ⟶ S₂.state) (ζin : S₁.input ⟶ S₂.input) (ζout : S₁.output ⟶ S₂.output) :
    (S₁.dyn ≫ SmoothMan.tangentMap ζM = SmoothMan.prodMap ζM ζin ≫ S₂.dyn ∧
      S₁.readout ≫ ζout = ζM ≫ S₂.readout) ↔
      S₁.toProdHom ≫ SmoothMan.prodMap (SmoothMan.tangentMap ζM) ζout =
        SmoothMan.prodMap ζM ζin ≫ S₂.toProdHom := by
  constructor
  · rintro ⟨hd, hr⟩
    apply SmoothMan.prod_hom_ext
    · rw [Category.assoc, SmoothMan.prodMap_fst, toProdHom_fst_assoc, hd, Category.assoc,
        toProdHom_fst]
    · rw [Category.assoc, SmoothMan.prodMap_snd, toProdHom_snd_assoc, Category.assoc, hr,
        toProdHom_snd, SmoothMan.prodMap_fst_assoc]
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (· ≫ SmoothMan.prodFst S₂.state.tangentObj S₂.output) h
      simpa [Category.assoc, SmoothMan.prodMap_fst] using h1
    · have h2 := congrArg (· ≫ SmoothMan.prodSnd S₂.state.tangentObj S₂.output) h
      simp only [Category.assoc, SmoothMan.prodMap_snd, toProdHom_snd_assoc, toProdHom_snd,
        SmoothMan.prodMap_fst_assoc] at h2
      obtain ⟨u₀⟩ := hUin
      ext m
      exact congrFun (congrArg SmoothMan.Hom.toFun h2) (m, u₀)

/-! ### Finite products in `OpenDynSys` -/

/-- The terminal open dynamical system on `PUnit`. -/
@[expose] def punit : OpenDynSys where
  state := SmoothMan.punit
  input := SmoothMan.punit
  output := SmoothMan.punit
  dyn := SmoothMan.prodFst SmoothMan.punit SmoothMan.punit ≫ SmoothMan.tangentPUnitIso.inv
  dyn_proj := by
    rw [Category.assoc]
    apply SmoothMan.isTerminalPUnit.hom_ext
  readout := SmoothMan.toPUnit SmoothMan.punit

/-- Unique morphism from any open dynamical system `S` to `OpenDynSys.punit`. -/
def toPUnit (S : OpenDynSys) : S ⟶ punit where
  stateHom := SmoothMan.toPUnit S.state
  inHom := SmoothMan.toPUnit S.input
  outHom := SmoothMan.toPUnit S.output
  dyn_comm :=
    (cancel_mono SmoothMan.tangentPUnitIso.hom).1 (SmoothMan.isTerminalPUnit.hom_ext _ _)
  readout_comm := SmoothMan.isTerminalPUnit.hom_ext _ _

/-- `OpenDynSys.punit` is terminal in `OpenDynSys`. -/
def isTerminalPUnit : IsTerminal punit :=
  IsTerminal.ofUniqueHom toPUnit fun _ _ ↦ hom_ext
    (SmoothMan.isTerminalPUnit.hom_ext _ _)
    (SmoothMan.isTerminalPUnit.hom_ext _ _)
    (SmoothMan.isTerminalPUnit.hom_ext _ _)

/-- Binary product of two open dynamical systems. -/
@[expose] def prod (S₁ S₂ : OpenDynSys) : OpenDynSys where
  state := S₁.state.prod S₂.state
  input := S₁.input.prod S₂.input
  output := S₁.output.prod S₂.output
  dyn := SmoothMan.prodLift
    (SmoothMan.prodMap (SmoothMan.prodFst S₁.state S₂.state)
      (SmoothMan.prodFst S₁.input S₂.input) ≫ S₁.dyn)
    (SmoothMan.prodMap (SmoothMan.prodSnd S₁.state S₂.state)
      (SmoothMan.prodSnd S₁.input S₂.input) ≫ S₂.dyn) ≫
    (SmoothMan.tangentProdIso S₁.state S₂.state).inv
  dyn_proj := by
    rw [Category.assoc, SmoothMan.tangentProdIso_inv_comp_proj]
    apply SmoothMan.prod_hom_ext
    · rw [Category.assoc, SmoothMan.prodMap_fst, SmoothMan.prodLift_fst_assoc, Category.assoc,
        S₁.dyn_proj, SmoothMan.prodMap_fst]
    · rw [Category.assoc, SmoothMan.prodMap_snd, SmoothMan.prodLift_snd_assoc, Category.assoc,
        S₂.dyn_proj, SmoothMan.prodMap_fst]
  readout := SmoothMan.prodMap S₁.readout S₂.readout

/-- First projection from `OpenDynSys.prod S₁ S₂`. -/
@[expose] def prodFst (S₁ S₂ : OpenDynSys) : prod S₁ S₂ ⟶ S₁ where
  stateHom := SmoothMan.prodFst S₁.state S₂.state
  inHom := SmoothMan.prodFst S₁.input S₂.input
  outHom := SmoothMan.prodFst S₁.output S₂.output
  dyn_comm := by
    dsimp only [prod]
    rw [Category.assoc, SmoothMan.tangentProdIso_inv_comp_tangentMap_fst,
      SmoothMan.prodLift_fst]
  readout_comm := SmoothMan.prodMap_fst _ _

/-- Second projection from `OpenDynSys.prod S₁ S₂`. -/
@[expose] def prodSnd (S₁ S₂ : OpenDynSys) : prod S₁ S₂ ⟶ S₂ where
  stateHom := SmoothMan.prodSnd S₁.state S₂.state
  inHom := SmoothMan.prodSnd S₁.input S₂.input
  outHom := SmoothMan.prodSnd S₁.output S₂.output
  dyn_comm := by
    dsimp only [prod]
    rw [Category.assoc, SmoothMan.tangentProdIso_inv_comp_tangentMap_snd,
      SmoothMan.prodLift_snd]
  readout_comm := SmoothMan.prodMap_snd _ _

/-- Universal morphism into `OpenDynSys.prod S₁ S₂`. -/
@[expose] def prodLift {T S₁ S₂ : OpenDynSys} (f : T ⟶ S₁) (g : T ⟶ S₂) : T ⟶ prod S₁ S₂ where
  stateHom := SmoothMan.prodLift f.stateHom g.stateHom
  inHom := SmoothMan.prodLift f.inHom g.inHom
  outHom := SmoothMan.prodLift f.outHom g.outHom
  dyn_comm := by
    dsimp only [prod]
    rw [← Category.assoc (SmoothMan.prodMap _ _), Iso.eq_comp_inv]
    apply SmoothMan.prod_hom_ext
    · rw [Category.assoc, Category.assoc, SmoothMan.tangentProdIso_hom_comp_fst,
        ← SmoothMan.tangentMap_comp, SmoothMan.prodLift_fst, f.dyn_comm, Category.assoc,
        SmoothMan.prodLift_fst, ← Category.assoc, SmoothMan.prodMap_comp,
        SmoothMan.prodLift_fst, SmoothMan.prodLift_fst]
    · rw [Category.assoc, Category.assoc, SmoothMan.tangentProdIso_hom_comp_snd,
        ← SmoothMan.tangentMap_comp, SmoothMan.prodLift_snd, g.dyn_comm, Category.assoc,
        SmoothMan.prodLift_snd, ← Category.assoc, SmoothMan.prodMap_comp,
        SmoothMan.prodLift_snd, SmoothMan.prodLift_snd]
  readout_comm := by
    dsimp only [prod]
    apply SmoothMan.prod_hom_ext
    · rw [Category.assoc, SmoothMan.prodLift_fst, f.readout_comm, Category.assoc,
        SmoothMan.prodMap_fst, SmoothMan.prodLift_fst_assoc]
    · rw [Category.assoc, SmoothMan.prodLift_snd, g.readout_comm, Category.assoc,
        SmoothMan.prodMap_snd, SmoothMan.prodLift_snd_assoc]

@[simp] lemma prodFst_stateHom (S₁ S₂ : OpenDynSys) :
    (prodFst S₁ S₂).stateHom = SmoothMan.prodFst S₁.state S₂.state := rfl
@[simp] lemma prodFst_inHom (S₁ S₂ : OpenDynSys) :
    (prodFst S₁ S₂).inHom = SmoothMan.prodFst S₁.input S₂.input := rfl
@[simp] lemma prodFst_outHom (S₁ S₂ : OpenDynSys) :
    (prodFst S₁ S₂).outHom = SmoothMan.prodFst S₁.output S₂.output := rfl
@[simp] lemma prodSnd_stateHom (S₁ S₂ : OpenDynSys) :
    (prodSnd S₁ S₂).stateHom = SmoothMan.prodSnd S₁.state S₂.state := rfl
@[simp] lemma prodSnd_inHom (S₁ S₂ : OpenDynSys) :
    (prodSnd S₁ S₂).inHom = SmoothMan.prodSnd S₁.input S₂.input := rfl
@[simp] lemma prodSnd_outHom (S₁ S₂ : OpenDynSys) :
    (prodSnd S₁ S₂).outHom = SmoothMan.prodSnd S₁.output S₂.output := rfl
@[simp] lemma prodLift_stateHom {T S₁ S₂ : OpenDynSys} (f : T ⟶ S₁) (g : T ⟶ S₂) :
    (prodLift f g).stateHom = SmoothMan.prodLift f.stateHom g.stateHom := rfl
@[simp] lemma prodLift_inHom {T S₁ S₂ : OpenDynSys} (f : T ⟶ S₁) (g : T ⟶ S₂) :
    (prodLift f g).inHom = SmoothMan.prodLift f.inHom g.inHom := rfl
@[simp] lemma prodLift_outHom {T S₁ S₂ : OpenDynSys} (f : T ⟶ S₁) (g : T ⟶ S₂) :
    (prodLift f g).outHom = SmoothMan.prodLift f.outHom g.outHom := rfl

@[reassoc (attr := simp)]
theorem prodLift_fst {T S₁ S₂ : OpenDynSys} (f : T ⟶ S₁) (g : T ⟶ S₂) :
    prodLift f g ≫ prodFst S₁ S₂ = f :=
  hom_ext (SmoothMan.prodLift_fst _ _) (SmoothMan.prodLift_fst _ _) (SmoothMan.prodLift_fst _ _)

@[reassoc (attr := simp)]
theorem prodLift_snd {T S₁ S₂ : OpenDynSys} (f : T ⟶ S₁) (g : T ⟶ S₂) :
    prodLift f g ≫ prodSnd S₁ S₂ = g :=
  hom_ext (SmoothMan.prodLift_snd _ _) (SmoothMan.prodLift_snd _ _) (SmoothMan.prodLift_snd _ _)

/-- Extensionality for morphisms into `OpenDynSys.prod S₁ S₂`. -/
theorem prod_hom_ext {T S₁ S₂ : OpenDynSys} {f g : T ⟶ prod S₁ S₂}
    (hfst : f ≫ prodFst S₁ S₂ = g ≫ prodFst S₁ S₂)
    (hsnd : f ≫ prodSnd S₁ S₂ = g ≫ prodSnd S₁ S₂) : f = g := by
  apply hom_ext
  · exact SmoothMan.prod_hom_ext (congrArg Hom.stateHom hfst) (congrArg Hom.stateHom hsnd)
  · exact SmoothMan.prod_hom_ext (congrArg Hom.inHom hfst) (congrArg Hom.inHom hsnd)
  · exact SmoothMan.prod_hom_ext (congrArg Hom.outHom hfst) (congrArg Hom.outHom hsnd)

/-- The binary fan `(prodFst S₁ S₂, prodSnd S₁ S₂)` is a limit cone in `OpenDynSys`. -/
def isLimitProd (S₁ S₂ : OpenDynSys) : IsLimit (BinaryFan.mk (prodFst S₁ S₂) (prodSnd S₁ S₂)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g) prodLift_fst prodLift_snd
    fun _ _ _ h₁ h₂ ↦ prod_hom_ext (by simpa using h₁) (by simpa using h₂)

/-- Cartesian monoidal structure on `OpenDynSys`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory OpenDynSys :=
  .ofChosenFiniteProducts ⟨_, isTerminalPUnit⟩ fun S₁ S₂ ↦ ⟨_, isLimitProd S₁ S₂⟩

/-- Braided monoidal structure on `OpenDynSys` induced by its Cartesian product. -/
instance instBraidedCategory : BraidedCategory OpenDynSys := .ofCartesianMonoidalCategory

@[simp] theorem tensorObj_eq (S₁ S₂ : OpenDynSys) : S₁ ⊗ S₂ = prod S₁ S₂ := rfl
@[simp] theorem tensorUnit_eq : (𝟙_ OpenDynSys) = punit := rfl

/-- Finite indexed product of a family of open dynamical systems. -/
@[expose] def pi {I : Type} [Fintype I] (S : I → OpenDynSys) : OpenDynSys where
  state := SmoothMan.pi fun i ↦ (S i).state
  input := SmoothMan.pi fun i ↦ (S i).input
  output := SmoothMan.pi fun i ↦ (S i).output
  dyn := SmoothMan.piLift (fun i ↦
    SmoothMan.prodMap (SmoothMan.piProj _ i) (SmoothMan.piProj _ i) ≫ (S i).dyn) ≫
    (SmoothMan.tangentPiIso fun i ↦ (S i).state).inv
  dyn_proj := by
    rw [Category.assoc, SmoothMan.tangentPiIso_inv_comp_proj]
    apply SmoothMan.pi_hom_ext
    intro i
    rw [Category.assoc, SmoothMan.piMap_comp_piProj, SmoothMan.piLift_comp_piProj_assoc,
      Category.assoc, (S i).dyn_proj, SmoothMan.prodMap_fst]
  readout := SmoothMan.piMap fun i ↦ (S i).readout

/-- Coordinate projection out of `OpenDynSys.pi S`. -/
@[expose] def piProj {I : Type} [Fintype I] (S : I → OpenDynSys) (i : I) : pi S ⟶ S i where
  stateHom := SmoothMan.piProj (fun j ↦ (S j).state) i
  inHom := SmoothMan.piProj (fun j ↦ (S j).input) i
  outHom := SmoothMan.piProj (fun j ↦ (S j).output) i
  dyn_comm := by
    dsimp only [pi]
    rw [Category.assoc, SmoothMan.tangentPiIso_inv_comp_tangentMap_piProj,
      SmoothMan.piLift_comp_piProj]
  readout_comm := SmoothMan.piMap_comp_piProj _ i

/-- Universal morphism into `OpenDynSys.pi S`. -/
@[expose] def piLift {I : Type} [Fintype I] {T : OpenDynSys} {S : I → OpenDynSys}
    (f : ∀ i, T ⟶ S i) : T ⟶ pi S where
  stateHom := SmoothMan.piLift fun i ↦ (f i).stateHom
  inHom := SmoothMan.piLift fun i ↦ (f i).inHom
  outHom := SmoothMan.piLift fun i ↦ (f i).outHom
  dyn_comm := by
    dsimp only [pi]
    rw [← Category.assoc (SmoothMan.prodMap _ _), Iso.eq_comp_inv]
    apply SmoothMan.pi_hom_ext
    intro i
    rw [Category.assoc, Category.assoc, SmoothMan.tangentPiIso_hom_comp_piProj,
      ← SmoothMan.tangentMap_comp, SmoothMan.piLift_comp_piProj, (f i).dyn_comm, Category.assoc,
      SmoothMan.piLift_comp_piProj, ← Category.assoc, SmoothMan.prodMap_comp,
      SmoothMan.piLift_comp_piProj, SmoothMan.piLift_comp_piProj]
  readout_comm := by
    dsimp only [pi]
    apply SmoothMan.pi_hom_ext
    intro i
    rw [Category.assoc, SmoothMan.piLift_comp_piProj, (f i).readout_comm, Category.assoc,
      SmoothMan.piMap_comp_piProj, SmoothMan.piLift_comp_piProj_assoc]

@[simp] lemma piProj_stateHom {I : Type} [Fintype I] (S : I → OpenDynSys) (i : I) :
    (piProj S i).stateHom = SmoothMan.piProj (fun j ↦ (S j).state) i := rfl
@[simp] lemma piProj_inHom {I : Type} [Fintype I] (S : I → OpenDynSys) (i : I) :
    (piProj S i).inHom = SmoothMan.piProj (fun j ↦ (S j).input) i := rfl
@[simp] lemma piProj_outHom {I : Type} [Fintype I] (S : I → OpenDynSys) (i : I) :
    (piProj S i).outHom = SmoothMan.piProj (fun j ↦ (S j).output) i := rfl
@[simp] lemma piLift_stateHom {I : Type} [Fintype I] {T : OpenDynSys} {S : I → OpenDynSys}
    (f : ∀ i, T ⟶ S i) : (piLift f).stateHom = SmoothMan.piLift fun i ↦ (f i).stateHom := rfl
@[simp] lemma piLift_inHom {I : Type} [Fintype I] {T : OpenDynSys} {S : I → OpenDynSys}
    (f : ∀ i, T ⟶ S i) : (piLift f).inHom = SmoothMan.piLift fun i ↦ (f i).inHom := rfl
@[simp] lemma piLift_outHom {I : Type} [Fintype I] {T : OpenDynSys} {S : I → OpenDynSys}
    (f : ∀ i, T ⟶ S i) : (piLift f).outHom = SmoothMan.piLift fun i ↦ (f i).outHom := rfl

@[reassoc (attr := simp)]
theorem piLift_comp_piProj {I : Type} [Fintype I] {T : OpenDynSys} {S : I → OpenDynSys}
    (f : ∀ i, T ⟶ S i) (i : I) : piLift f ≫ piProj S i = f i :=
  hom_ext (SmoothMan.piLift_comp_piProj _ i) (SmoothMan.piLift_comp_piProj _ i)
    (SmoothMan.piLift_comp_piProj _ i)

/-- Extensionality for morphisms into `OpenDynSys.pi S`. -/
theorem pi_hom_ext {I : Type} [Fintype I] {T : OpenDynSys} {S : I → OpenDynSys}
    {f g : T ⟶ pi S} (h : ∀ i, f ≫ piProj S i = g ≫ piProj S i) : f = g := by
  apply hom_ext
  · exact SmoothMan.pi_hom_ext fun i ↦ congrArg Hom.stateHom (h i)
  · exact SmoothMan.pi_hom_ext fun i ↦ congrArg Hom.inHom (h i)
  · exact SmoothMan.pi_hom_ext fun i ↦ congrArg Hom.outHom (h i)

/-- The fan `(pi S, piProj S)` is a limit cone in `OpenDynSys`. -/
def isLimitPi {I : Type} [Fintype I] (S : I → OpenDynSys) : IsLimit (Fan.mk (pi S) (piProj S)) :=
  Fan.IsLimit.mk _ (fun s ↦ piLift fun i ↦ s.proj i) (fun _ _ ↦ piLift_comp_piProj _ _)
    fun _ _ w ↦ pi_hom_ext fun i ↦ by simpa using w i

/-- Canonical isomorphism between the categorical finite product `∏ᶜ S` and `OpenDynSys.pi S`. -/
def piIso {I : Type} [Fintype I] (S : I → OpenDynSys) : (∏ᶜ S) ≅ pi S :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (isLimitPi S)

@[reassoc (attr := simp)] theorem piIso_hom_comp_piProj {I : Type} [Fintype I]
    (S : I → OpenDynSys) (i : I) : (piIso S).hom ≫ piProj S i = Limits.Pi.π S i :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (isLimitPi S) ⟨i⟩

@[reassoc (attr := simp)] theorem piIso_inv_comp_π {I : Type} [Fintype I]
    (S : I → OpenDynSys) (i : I) : (piIso S).inv ≫ Limits.Pi.π S i = piProj S i :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _) (isLimitPi S) ⟨i⟩

/-- The inverse of `OpenDynSys.piIso` is `Limits.Pi.lift` of the projections `piProj`. -/
theorem piIso_inv_eq_lift {I : Type} [Fintype I] (S : I → OpenDynSys) :
    (piIso S).inv = Limits.Pi.lift (piProj S) := by apply Limits.Pi.hom_ext; intro i; simp

end OpenDynSys

end Papers.arxiv_1408_1598

end
