module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.GeneralAlgebra

/-!
# Concrete Wiring-Diagram and Open-System Examples

This module formalizes the concrete non-linear wiring-diagram and open-system examples and remarks
from Sections 2.3 and 3 of `arXiv:1408.1598` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1408_1598.singlePort`, `Papers.arxiv_1408_1598.pairPort`,
  `Papers.arxiv_1408_1598.triplePort`, `Papers.arxiv_1408_1598.depProdSingleIso`,
  `Papers.arxiv_1408_1598.depProdPairIso`: small typed finite port sets and their canonical
  dependent-product isomorphisms in `SmoothMan`.
* `Papers.arxiv_1408_1598.pictorialBox`: box with inputs `(ℝ, S¹)` and output `T²`.
* `Papers.arxiv_1408_1598.exBoxX`, `Papers.arxiv_1408_1598.exBoxY`,
  `Papers.arxiv_1408_1598.exWiringDiagram`, `Papers.arxiv_1408_1598.wire_typing_eq`,
  `Papers.arxiv_1408_1598.exWiringDiagram_rem_samestate`: one-box feedback wiring diagram and
  port-type equality along wires.
* `Papers.arxiv_1408_1598.singleFeedbackRawSys`, `Papers.arxiv_1408_1598.twoSysBox1`,
  `Papers.arxiv_1408_1598.twoSysBox2`, `Papers.arxiv_1408_1598.twoSysBoxY`,
  `Papers.arxiv_1408_1598.twoSysFeedbackWD`,
  `Papers.arxiv_1408_1598.rawMap_exWiringDiagram_eq_feedbackSelf`,
  `Papers.arxiv_1408_1598.rawMap_twoSysFeedbackWD_eq_feedbackTwo`: identification of single- and
  two-system feedback with the general algebra action `rawMap`.
* `Papers.arxiv_1408_1598.compBoxX`, `Papers.arxiv_1408_1598.compBoxY`,
  `Papers.arxiv_1408_1598.compBoxZ`, `Papers.arxiv_1408_1598.compPhi`,
  `Papers.arxiv_1408_1598.compPsi`: concrete wiring-diagram composition and full step-by-step
  wire trace.
* `Papers.arxiv_1408_1598.not_wiringDiagram_of_not_injective`,
  `Papers.arxiv_1408_1598.not_wiringDiagram_of_not_surjective`,
  `Papers.arxiv_1408_1598.unsafeBoxX`, `Papers.arxiv_1408_1598.unsafeBoxY`,
  `Papers.arxiv_1408_1598.unsafeFauxMap`, `Papers.arxiv_1408_1598.unsafeMidBox`,
  `Papers.arxiv_1408_1598.unsafePassingIso`, `Papers.arxiv_1408_1598.unsafeLoopOuter`:
  obstructions from split ports, exposed ports, and passing wires.
* `Papers.arxiv_1408_1598.monExBoxX`, `Papers.arxiv_1408_1598.monExBoxY`,
  `Papers.arxiv_1408_1598.monExPhi1`, `Papers.arxiv_1408_1598.monExPhi2`: monoidal product
  of boxes and stacked wiring diagrams.
* `Papers.arxiv_1408_1598.brineBox1`, `Papers.arxiv_1408_1598.brineBox2`,
  `Papers.arxiv_1408_1598.brineBoxY`, `Papers.arxiv_1408_1598.brineWiringDiagram`,
  `Papers.arxiv_1408_1598.brineOperadicWD`: polymorphic two-tank wiring diagram in `W` and
  `Opd(W)`.

## Source correspondence

Corresponds to Sections 2.3 and 3 of `main.tex` (`arXiv:1408.1598`):

* Example 3.3, Figure 2: `pictorialBox`, `pictorialBox_in_a`,
  `pictorialBox_in_b`, `pictorialBox_out_c`, `pictorialBox_in_card`, `pictorialBox_out_card`.
* Example 3.4, Table 1, Figure 3, Remark 3.5: `exBoxX`, `exBoxY`, `exWiringDiagram`,
  `exWiringDiagram_wire_a`, `exWiringDiagram_wire_b`, `exWiringDiagram_wire_n`, `wire_typing_eq`,
  `exWiringDiagram_rem_samestate`.
* Remark 2.12: `singleFeedbackRawSys`, `rawMap_exWiringDiagram_eq_feedbackSelf`,
  `rawMap_exWiringDiagram_eval`, `twoSysFeedbackWD`, `twoSysRawSys1`, `twoSysRawSys2`,
  `rawMap_twoSysFeedbackWD_eq_feedbackTwo`, `rawMap_twoSysFeedbackWD_eval`.
* Example 3.6, Table 2, Figure 4: `compBoxX`, `compBoxY`,
  `compBoxZ`, `compPhi`, `compPsi`, `comp_trace_in`, `comp_trace_out`.
* Remark 3.7, Figure 5: `not_wiringDiagram_of_not_injective`,
  `not_wiringDiagram_of_not_surjective`, `wiringDiagram_card_eq`, `unsafeFauxMap_not_injective`,
  `unsafeFauxMap_not_surjective`, `unsafeBox_no_wiringDiagram`,
  `unsafePassingIso_violates_noPassingWires`, `unsafePassingBox_no_wiringDiagram`,
  `unsafePassing_closed_loop`.
* Section 3.2 monoidal product example (Example 3.10): `monExBoxX`, `monExBoxY`,
  `monExBox_tensor_card`, `monExPhi1`, `monExPhi2`, `monEx_tensor_card`, `monEx_tensor_wires`.
* Example 3.12, Table 3, Figure 7, Figure 8:
  `brineBox1`, `brineBox2`, `brineBoxY`, `brineWiringDiagram`, `brineOperadicWD`,
  `brineWiringDiagram_table`, `brineOperadicWD_eq`.
-/

public section
noncomputable section

namespace Papers.arxiv_1408_1598

open CategoryTheory Limits MonoidalCategory BraidedCategory

universe u

/-! ### Small typed finite port sets and dependent-product isomorphisms -/

/-- A one-port `K`-typed finite set with a single port of type `T`. -/
abbrev singlePort {K : Type u} (T : K) : TypedFinSet K :=
  ⟨PUnit, fun _ ↦ T⟩

/-- A two-port `K`-typed finite set with port `0` of type `T₀` and port `1` of type `T₁`. -/
abbrev pairPort {K : Type u} (T₀ T₁ : K) : TypedFinSet K :=
  ⟨Fin 2, fun | ⟨0, _⟩ => T₀ | ⟨1, _⟩ => T₁⟩

/-- A three-port `K`-typed finite set with ports `0, 1, 2` of types `T₀, T₁, T₂`. -/
abbrev triplePort {K : Type u} (T₀ T₁ T₂ : K) : TypedFinSet K :=
  ⟨Fin 3, fun | ⟨0, _⟩ => T₀ | ⟨1, _⟩ => T₁ | ⟨2, _⟩ => T₂⟩

@[simp] lemma singlePort_typing {K : Type u} (T : K) (u : PUnit) :
    (singlePort T).typing u = T := rfl
@[simp] lemma pairPort_typing_zero {K : Type u} (T₀ T₁ : K) :
    (pairPort T₀ T₁).typing 0 = T₀ := rfl
@[simp] lemma pairPort_typing_one {K : Type u} (T₀ T₁ : K) :
    (pairPort T₀ T₁).typing 1 = T₁ := rfl
@[simp] lemma triplePort_typing_zero {K : Type u} (T₀ T₁ T₂ : K) :
    (triplePort T₀ T₁ T₂).typing 0 = T₀ := rfl
@[simp] lemma triplePort_typing_one {K : Type u} (T₀ T₁ T₂ : K) :
    (triplePort T₀ T₁ T₂).typing 1 = T₁ := rfl
@[simp] lemma triplePort_typing_two {K : Type u} (T₀ T₁ T₂ : K) :
    (triplePort T₀ T₁ T₂).typing 2 = T₂ := rfl

/-- Canonical isomorphism identifying `(singlePort M).depProdObj` with `M` in `SmoothMan`. -/
def depProdSingleIso (M : SmoothMan) : (singlePort M).depProdObj ≅ M where
  hom := Pi.π (singlePort M).typing PUnit.unit
  inv := Pi.lift fun (_ : PUnit) ↦ 𝟙 M
  hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by
    rw [Category.assoc, Pi.lift_comp_π, Category.comp_id, Category.id_comp]
  inv_hom_id := Pi.lift_comp_π _ PUnit.unit

@[simp] lemma depProdSingleIso_hom_eq (M : SmoothMan) :
    (depProdSingleIso M).hom = Pi.π (singlePort M).typing PUnit.unit := by
  dsimp only [depProdSingleIso]

@[reassoc (attr := simp)] lemma depProdSingleIso_inv_π (M : SmoothMan) :
    (depProdSingleIso M).inv ≫ Pi.π (singlePort M).typing PUnit.unit = 𝟙 M :=
  Pi.lift_comp_π _ PUnit.unit

/-- Canonical isomorphism identifying `(pairPort A B).depProdObj` with `A.prod B` in
`SmoothMan`. -/
def depProdPairIso (A B : SmoothMan) : (pairPort A B).depProdObj ≅ A.prod B where
  hom := SmoothMan.prodLift (Pi.π (pairPort A B).typing 0) (Pi.π (pairPort A B).typing 1)
  inv := Pi.lift fun | ⟨0, _⟩ => SmoothMan.prodFst A B | ⟨1, _⟩ => SmoothMan.prodSnd A B
  hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨i, hi⟩ ↦ by
    match i, hi with
    | 0, _ => rw [Category.assoc, Pi.lift_comp_π, SmoothMan.prodLift_fst, Category.id_comp]; rfl
    | 1, _ => rw [Category.assoc, Pi.lift_comp_π, SmoothMan.prodLift_snd, Category.id_comp]; rfl
  inv_hom_id := SmoothMan.prod_hom_ext
    (by rw [Category.assoc, SmoothMan.prodLift_fst, Pi.lift_comp_π, Category.id_comp])
    (by rw [Category.assoc, SmoothMan.prodLift_snd, Pi.lift_comp_π, Category.id_comp])

@[reassoc (attr := simp)] lemma depProdPairIso_hom_fst (A B : SmoothMan) :
    (depProdPairIso A B).hom ≫ SmoothMan.prodFst A B = Pi.π (pairPort A B).typing 0 :=
  SmoothMan.prodLift_fst _ _

@[reassoc (attr := simp)] lemma depProdPairIso_hom_snd (A B : SmoothMan) :
    (depProdPairIso A B).hom ≫ SmoothMan.prodSnd A B = Pi.π (pairPort A B).typing 1 :=
  SmoothMan.prodLift_snd _ _

@[reassoc (attr := simp)] lemma depProdPairIso_inv_π_zero (A B : SmoothMan) :
    (depProdPairIso A B).inv ≫ Pi.π (pairPort A B).typing 0 = SmoothMan.prodFst A B :=
  Pi.lift_comp_π _ 0

@[reassoc (attr := simp)] lemma depProdPairIso_inv_π_one (A B : SmoothMan) :
    (depProdPairIso A B).inv ≫ Pi.π (pairPort A B).typing 1 = SmoothMan.prodSnd A B :=
  Pi.lift_comp_π _ 1

private lemma openDynSys_ext_same {M Uin Uout : SmoothMan}
    {d₁ d₂ : M.prod Uin ⟶ M.tangentObj} {dp₁ dp₂} {r₁ r₂ : M ⟶ Uout}
    (hd : d₁ = d₂) (hr : r₁ = r₂) :
    (⟨M, Uin, Uout, d₁, dp₁, r₁⟩ : OpenDynSys) = ⟨M, Uin, Uout, d₂, dp₂, r₂⟩ := by
  subst hd; subst hr; rfl

private lemma depProdMap_comp_π_of_eq {X Y : TypedFinSet SmoothMan} (q : X ⟶ Y)
    {a : X.carrier} {b : Y.carrier} (hb : q.toFun a = b) (ht : Y.typing b = X.typing a) :
    TypedFinSet.depProdMap q ≫ Pi.π X.typing a = Pi.π Y.typing b ≫ eqToHom ht := by
  subst hb
  exact TypedFinSet.depProdMap_comp_π q a

private lemma depProdIn_eq {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y) :
    Φ.depProdIn = (TypedFinSet.depProdSumIso X.output Y.input).hom ≫
      TypedFinSet.depProdMap Φ.inMap := rfl

private lemma depProdOut_eq {X Y : WiringBox SmoothMan} (Φ : X ⟶ Y) :
    Φ.depProdOut = TypedFinSet.depProdMap Φ.outMap := rfl

private lemma depProdSumIso_inv_prodFst_assoc (X Y : TypedFinSet SmoothMan) {Z : SmoothMan}
    (f : X.depProdObj ⟶ Z) :
    (TypedFinSet.depProdSumIso X Y).inv ≫ SmoothMan.prodFst X.depProdObj Y.depProdObj ≫ f =
      TypedFinSet.depProdMap (TypedFinSet.inl X Y) ≫ f := by
  rw [← Category.assoc]
  exact congrArg (· ≫ f) (TypedFinSet.depProdSumIso_inv_fst X Y)

private lemma depProdSumIso_inv_prodSnd_assoc (X Y : TypedFinSet SmoothMan) {Z : SmoothMan}
    (f : Y.depProdObj ⟶ Z) :
    (TypedFinSet.depProdSumIso X Y).inv ≫ SmoothMan.prodSnd X.depProdObj Y.depProdObj ≫ f =
      TypedFinSet.depProdMap (TypedFinSet.inr X Y) ≫ f := by
  rw [← Category.assoc]
  exact congrArg (· ≫ f) (TypedFinSet.depProdSumIso_inv_snd X Y)

private lemma feedbackSelf_dyn_eq {M A B C : SmoothMan}
    (F : M.prod (A.prod B) ⟶ M.tangentObj)
    (hF : F ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M (A.prod B))
    (gC : M ⟶ C) (gB : M ⟶ B) :
    (OpenDynSys.feedbackSelf F hF gC gB).dyn =
      SmoothMan.prodLift (SmoothMan.prodFst M A)
        (SmoothMan.prodLift (SmoothMan.prodSnd M A) (SmoothMan.prodFst M A ≫ gB)) ≫ F := rfl

/-! ### Section 3.1: Pictorial box example (Example 3.3) -/

/-- A `SmoothMan`-typed box with input ports `{a : ℝ, b : S¹}` and output port `{c : T²}`. -/
abbrev pictorialBox : WiringBox SmoothMan :=
  ⟨pairPort SmoothMan.real SmoothMan.circle, singlePort SmoothMan.torus⟩

/-- Input port `a` of `pictorialBox` has type `ℝ`. -/
@[simp] theorem pictorialBox_in_a : pictorialBox.input.typing 0 = SmoothMan.real := rfl

/-- Input port `b` of `pictorialBox` has type `S¹`. -/
@[simp] theorem pictorialBox_in_b : pictorialBox.input.typing 1 = SmoothMan.circle := rfl

/-- Output port `c` of `pictorialBox` has type `T²`. -/
@[simp] theorem pictorialBox_out_c : pictorialBox.output.typing PUnit.unit = SmoothMan.torus := rfl

/-- `pictorialBox` has two input ports. -/
theorem pictorialBox_in_card : Fintype.card pictorialBox.input.carrier = 2 := by decide

/-- `pictorialBox` has one output port. -/
theorem pictorialBox_out_card : Fintype.card pictorialBox.output.carrier = 1 := by decide

/-! ### Section 3.1: Feedback diagram (Example 3.4, Remark 3.5) -/

/-- Inner box `X = ({a : A, b : B}, {c : C, d : B})` with two inputs and two outputs. -/
abbrev exBoxX {K : Type u} (A B C : K) : WiringBox K :=
  ⟨pairPort A B, pairPort C B⟩

/-- Outer box `Y = ({m : A}, {n : C})` with one input and one output. -/
abbrev exBoxY {K : Type u} (A C : K) : WiringBox K :=
  ⟨singlePort A, singlePort C⟩

private def exWiringEquiv : (Fin 2 ⊕ PUnit) ≃ (Fin 2 ⊕ PUnit) where
  toFun
    | .inl ⟨0, _⟩ => .inr PUnit.unit
    | .inl ⟨1, _⟩ => .inl 1
    | .inr PUnit.unit => .inl 0
  invFun
    | .inl ⟨0, _⟩ => .inr PUnit.unit
    | .inl ⟨1, _⟩ => .inl 1
    | .inr PUnit.unit => .inl 0
  left_inv
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inr PUnit.unit => rfl
  right_inv
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inr PUnit.unit => rfl

/-- Explicit wiring diagram `exBoxX A B C ⟶ exBoxY A C` with wires `a ↦ m`, `b ↦ d`, `n ↦ c`. -/
def exWiringDiagram {K : Type u} (A B C : K) : exBoxX A B C ⟶ exBoxY A C where
  toIso := TypedFinSet.isoOfEquiv exWiringEquiv fun
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inr PUnit.unit => rfl
  noPassingWires _ := ⟨0, rfl⟩

/-- Wire `a ↦ m` in `exWiringDiagram`. -/
theorem exWiringDiagram_wire_a {K : Type u} (A B C : K) :
    (exWiringDiagram A B C).Wire (Sum.inl 0) (Sum.inr PUnit.unit) := by rfl

/-- Feedback wire `b ↦ d` in `exWiringDiagram`. -/
theorem exWiringDiagram_wire_b {K : Type u} (A B C : K) :
    (exWiringDiagram A B C).Wire (Sum.inl 1) (Sum.inl 1) := by rfl

/-- Wire `n ↦ c` in `exWiringDiagram`. -/
theorem exWiringDiagram_wire_n {K : Type u} (A B C : K) :
    (exWiringDiagram A B C).Wire (Sum.inr PUnit.unit) (Sum.inl 0) := by rfl

@[simp] lemma exWiringDiagram_inMap_zero {K : Type u} (A B C : K) :
    (exWiringDiagram A B C).inMap.toFun 0 = Sum.inr PUnit.unit := by rfl

@[simp] lemma exWiringDiagram_inMap_one {K : Type u} (A B C : K) :
    (exWiringDiagram A B C).inMap.toFun 1 = Sum.inl 1 := by rfl

@[simp] lemma exWiringDiagram_outMap_unit {K : Type u} (A B C : K) :
    (exWiringDiagram A B C).outMap.toFun PUnit.unit = 0 :=
  WiringDiagram.outMap_toFun_eq_of_eq_inl (exWiringDiagram A B C) (x := (0 : Fin 2)) (by rfl)

/-- Any two ports connected by a wire in a wiring diagram must carry the same type. -/
theorem wire_typing_eq {K : Type u} {X Y : WiringBox K} (Φ : X ⟶ Y)
    {p : (X.input.sum Y.output).carrier} {q : (X.output.sum Y.input).carrier}
    (h : Φ.Wire p q) :
    (X.input.sum Y.output).typing p = (X.output.sum Y.input).typing q := by
  have ht := Φ.toIso.hom.typing_comp p
  rw [h] at ht
  exact ht.symm

/-- Any wiring diagram with the connectivity `a ↦ m`, `b ↦ d`, `n ↦ c` forces the type tuples
`(τ a, τ b, τ n)` and `(τ m, τ d, τ c)` to coincide. -/
theorem exWiringDiagram_rem_samestate {K : Type u}
    (τIn τOut : Fin 2 → K) (τM τN : PUnit → K)
    (Φ : (⟨⟨Fin 2, τIn⟩, ⟨Fin 2, τOut⟩⟩ : WiringBox K) ⟶ ⟨⟨PUnit, τM⟩, ⟨PUnit, τN⟩⟩)
    (ha : Φ.Wire (Sum.inl 0) (Sum.inr PUnit.unit))
    (hb : Φ.Wire (Sum.inl 1) (Sum.inl 1))
    (hn : Φ.Wire (Sum.inr PUnit.unit) (Sum.inl 0)) :
    (τIn 0, τIn 1, τN PUnit.unit) = (τM PUnit.unit, τOut 1, τOut 0) :=
  Prod.ext (wire_typing_eq Φ ha) (Prod.ext (wire_typing_eq Φ hb) (wire_typing_eq Φ hn))

/-! ### Section 2.3: Feedback of one and two open systems (Remark 2.12) -/

private lemma depProdIn_exWiringDiagram (A B C : SmoothMan) :
    (exWiringDiagram A B C).depProdIn ≫ (depProdPairIso A B).hom =
      SmoothMan.prodLift
        (SmoothMan.prodSnd (pairPort C B).depProdObj (singlePort A).depProdObj ≫
          (depProdSingleIso A).hom)
        (SmoothMan.prodFst (pairPort C B).depProdObj (singlePort A).depProdObj ≫
          (depProdPairIso C B).hom ≫ SmoothMan.prodSnd C B) := by
  apply SmoothMan.prod_hom_ext
  · rw [Category.assoc, depProdPairIso_hom_fst, SmoothMan.prodLift_fst, depProdIn_eq,
      Category.assoc, depProdMap_comp_π_of_eq (exWiringDiagram A B C).inMap
        (exWiringDiagram_inMap_zero A B C) rfl,
      eqToHom_refl, Category.comp_id, TypedFinSet.depProdSumIso_hom_π_inr,
      depProdSingleIso_hom_eq]
    exact SmoothMan.Hom.ext rfl
  · rw [Category.assoc, depProdPairIso_hom_snd, SmoothMan.prodLift_snd, depProdIn_eq,
      Category.assoc, depProdMap_comp_π_of_eq (exWiringDiagram A B C).inMap
        (exWiringDiagram_inMap_one A B C) rfl,
      eqToHom_refl, Category.comp_id, TypedFinSet.depProdSumIso_hom_π_inl,
      depProdPairIso_hom_snd]
    exact SmoothMan.Hom.ext rfl

private lemma depProdOut_exWiringDiagram (A B C : SmoothMan) :
    (exWiringDiagram A B C).depProdOut ≫ (depProdSingleIso C).hom =
      (depProdPairIso C B).hom ≫ SmoothMan.prodFst C B := by
  rw [depProdOut_eq, depProdSingleIso_hom_eq,
    depProdMap_comp_π_of_eq (exWiringDiagram A B C).outMap
      (exWiringDiagram_outMap_unit A B C) rfl,
    eqToHom_refl, Category.comp_id, depProdPairIso_hom_fst]

/-- Raw open system on `exBoxX A B C` corresponding to `F : M × (A × B) ⟶ TM` and
`g = (gC, gB) : M ⟶ C × B`. -/
@[expose] def singleFeedbackRawSys {M A B C : SmoothMan}
    (F : M.prod (A.prod B) ⟶ M.tangentObj)
    (hF : F ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M (A.prod B))
    (gC : M ⟶ C) (gB : M ⟶ B) : RawOpenSystem (exBoxX A B C) :=
  let S := openDynSysTransport ⟨M, A.prod B, C.prod B, F, hF, SmoothMan.prodLift gC gB⟩
    (depProdSingleIso M).symm (depProdPairIso A B).symm (depProdPairIso C B).symm
  ⟨singlePort M, S.dyn, S.dyn_proj, S.readout⟩

private lemma rawMap_exWiringDiagram_dyn {M A B C : SmoothMan}
    (F : M.prod (A.prod B) ⟶ M.tangentObj)
    (hF : F ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M (A.prod B))
    (gC : M ⟶ C) (gB : M ⟶ B) :
    (openDynSysTransport
        (rawMap (exWiringDiagram A B C) (singleFeedbackRawSys F hF gC gB)).toOpenDynSys
        (depProdSingleIso M) (depProdSingleIso A) (depProdSingleIso C)).dyn =
      (OpenDynSys.feedbackSelf F hF gC gB).dyn := by
  let r : (singlePort M).depProdObj ⟶ (pairPort C B).depProdObj :=
    (depProdSingleIso M).hom ≫ SmoothMan.prodLift gC gB ≫ (depProdPairIso C B).inv
  change SmoothMan.prodMap (depProdSingleIso M).inv (depProdSingleIso A).inv ≫
      (SmoothMan.prodLift (SmoothMan.prodFst (singlePort M).depProdObj (singlePort A).depProdObj)
        (SmoothMan.prodLift
          (SmoothMan.prodFst (singlePort M).depProdObj (singlePort A).depProdObj ≫ r)
          (SmoothMan.prodSnd (singlePort M).depProdObj (singlePort A).depProdObj) ≫
          (exWiringDiagram A B C).depProdIn) ≫
        SmoothMan.prodMap (depProdSingleIso M).hom (depProdPairIso A B).hom ≫ F ≫
        SmoothMan.tangentMap (depProdSingleIso M).inv) ≫
      SmoothMan.tangentMap (depProdSingleIso M).hom = _
  rw [feedbackSelf_dyn_eq]
  simp only [Category.assoc, ← SmoothMan.tangentMap_comp, Iso.inv_hom_id,
    SmoothMan.tangentMap_id, Category.comp_id]
  rw [← Category.assoc _ _ F, ← Category.assoc _ _ F]
  refine congrArg (· ≫ F) ?_
  apply SmoothMan.prod_hom_ext
  · simp only [Category.assoc, SmoothMan.prodMap_fst, SmoothMan.prodLift_fst,
      SmoothMan.prodLift_fst_assoc, SmoothMan.prodMap_fst_assoc, Iso.inv_hom_id, Category.comp_id]
  · simp only [Category.assoc, SmoothMan.prodMap_snd, SmoothMan.prodLift_snd,
      SmoothMan.prodLift_snd_assoc, depProdIn_exWiringDiagram]
    apply SmoothMan.prod_hom_ext
    · simp only [Category.assoc, SmoothMan.prodLift_fst, SmoothMan.prodLift_snd_assoc,
        SmoothMan.prodMap_snd_assoc, Iso.inv_hom_id, Category.comp_id]
    · simp only [r, Category.assoc, SmoothMan.prodLift_snd, SmoothMan.prodLift_fst_assoc,
        SmoothMan.prodMap_fst_assoc, Iso.inv_hom_id_assoc]

private lemma rawMap_exWiringDiagram_readout {M A B C : SmoothMan}
    (F : M.prod (A.prod B) ⟶ M.tangentObj)
    (hF : F ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M (A.prod B))
    (gC : M ⟶ C) (gB : M ⟶ B) :
    (openDynSysTransport
        (rawMap (exWiringDiagram A B C) (singleFeedbackRawSys F hF gC gB)).toOpenDynSys
        (depProdSingleIso M) (depProdSingleIso A) (depProdSingleIso C)).readout =
      (OpenDynSys.feedbackSelf F hF gC gB).readout := by
  change (depProdSingleIso M).inv ≫
      (((depProdSingleIso M).hom ≫ SmoothMan.prodLift gC gB ≫ (depProdPairIso C B).inv) ≫
        (exWiringDiagram A B C).depProdOut) ≫
      (depProdSingleIso C).hom = gC
  simp only [Category.assoc, depProdOut_exWiringDiagram, Iso.inv_hom_id_assoc,
    SmoothMan.prodLift_fst]

/-- Applying `rawMap (exWiringDiagram A B C)` to `singleFeedbackRawSys` and transporting along the
canonical single-port manifold isomorphisms recovers `OpenDynSys.feedbackSelf`. -/
theorem rawMap_exWiringDiagram_eq_feedbackSelf {M A B C : SmoothMan}
    (F : M.prod (A.prod B) ⟶ M.tangentObj)
    (hF : F ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M (A.prod B))
    (gC : M ⟶ C) (gB : M ⟶ B) :
    openDynSysTransport
        (rawMap (exWiringDiagram A B C) (singleFeedbackRawSys F hF gC gB)).toOpenDynSys
        (depProdSingleIso M) (depProdSingleIso A) (depProdSingleIso C) =
      OpenDynSys.feedbackSelf F hF gC gB :=
  openDynSys_ext_same (rawMap_exWiringDiagram_dyn F hF gC gB)
    (rawMap_exWiringDiagram_readout F hF gC gB)

/-- Pointwise evaluation of the single-system feedback obtained via `exWiringDiagram`:
`F'(m, a) = F(m, (a, gB(m)))` and readout `gC(m)`. -/
theorem rawMap_exWiringDiagram_eval {M A B C : SmoothMan}
    (F : M.prod (A.prod B) ⟶ M.tangentObj)
    (hF : F ≫ SmoothMan.tangentProj M = SmoothMan.prodFst M (A.prod B))
    (gC : M ⟶ C) (gB : M ⟶ B) (m : M.carrier) (a : A.carrier) :
    (openDynSysTransport
        (rawMap (exWiringDiagram A B C) (singleFeedbackRawSys F hF gC gB)).toOpenDynSys
        (depProdSingleIso M) (depProdSingleIso A) (depProdSingleIso C)).dyn.toFun (m, a) =
      F.toFun (m, (a, gB.toFun m)) ∧
    (openDynSysTransport
        (rawMap (exWiringDiagram A B C) (singleFeedbackRawSys F hF gC gB)).toOpenDynSys
        (depProdSingleIso M) (depProdSingleIso A) (depProdSingleIso C)).readout.toFun m =
      gC.toFun m := by
  rw [rawMap_exWiringDiagram_dyn F hF gC gB, rawMap_exWiringDiagram_readout F hF gC gB]
  exact ⟨OpenDynSys.feedbackSelf_dyn_toFun F hF gC gB m a, rfl⟩

/-- First inner box `X₁ = ({a : A, b : B}, {c : C})` for two-system feedback. -/
abbrev twoSysBox1 {K : Type u} (A B C : K) : WiringBox K :=
  ⟨pairPort A B, singlePort C⟩

/-- Second inner box `X₂ = ({c' : C}, {b' : B, d : D})` for two-system feedback. -/
abbrev twoSysBox2 {K : Type u} (B C D : K) : WiringBox K :=
  ⟨singlePort C, pairPort B D⟩

/-- Outer box `Y = ({a' : A}, {d' : D})` for two-system feedback. -/
abbrev twoSysBoxY {K : Type u} (A D : K) : WiringBox K :=
  ⟨singlePort A, singlePort D⟩

private def twoSysFeedbackEquiv :
    ((Fin 2 ⊕ PUnit) ⊕ PUnit) ≃ ((PUnit ⊕ Fin 2) ⊕ PUnit) where
  toFun
    | .inl (.inl ⟨0, _⟩) => .inr PUnit.unit
    | .inl (.inl ⟨1, _⟩) => .inl (.inr 0)
    | .inl (.inr PUnit.unit) => .inl (.inl PUnit.unit)
    | .inr PUnit.unit => .inl (.inr 1)
  invFun
    | .inl (.inl PUnit.unit) => .inl (.inr PUnit.unit)
    | .inl (.inr ⟨0, _⟩) => .inl (.inl 1)
    | .inl (.inr ⟨1, _⟩) => .inr PUnit.unit
    | .inr PUnit.unit => .inl (.inl 0)
  left_inv
    | .inl (.inl ⟨0, _⟩) | .inl (.inl ⟨1, _⟩) | .inl (.inr PUnit.unit) | .inr PUnit.unit => rfl
  right_inv
    | .inl (.inl PUnit.unit) | .inl (.inr ⟨0, _⟩) | .inl (.inr ⟨1, _⟩) | .inr PUnit.unit => rfl

/-- Explicit wiring diagram `X₁ ⊗ X₂ ⟶ Y` coupling two systems by plugging `gB` into `B` and
`g₁` into `C`. -/
def twoSysFeedbackWD {K : Type u} (A B C D : K) :
    twoSysBox1 A B C ⊗ twoSysBox2 B C D ⟶ twoSysBoxY A D where
  toIso := TypedFinSet.isoOfEquiv twoSysFeedbackEquiv fun
    | .inl (.inl ⟨0, _⟩) | .inl (.inl ⟨1, _⟩) | .inl (.inr PUnit.unit) | .inr PUnit.unit => rfl
  noPassingWires _ := ⟨Sum.inr 1, rfl⟩

lemma twoSysFeedbackWD_inMap_inl_zero {K : Type u} (A B C D : K) :
    (twoSysFeedbackWD A B C D).inMap.toFun (Sum.inl 0) = Sum.inr PUnit.unit := by rfl

lemma twoSysFeedbackWD_inMap_inl_one {K : Type u} (A B C D : K) :
    (twoSysFeedbackWD A B C D).inMap.toFun (Sum.inl 1) = Sum.inl (Sum.inr 0) := by rfl

lemma twoSysFeedbackWD_inMap_inr {K : Type u} (A B C D : K) :
    (twoSysFeedbackWD A B C D).inMap.toFun (Sum.inr PUnit.unit) =
      Sum.inl (Sum.inl PUnit.unit) := by rfl

@[simp] lemma twoSysFeedbackWD_outMap_unit {K : Type u} (A B C D : K) :
    (twoSysFeedbackWD A B C D).outMap.toFun PUnit.unit = Sum.inr 1 :=
  WiringDiagram.outMap_toFun_eq_of_eq_inl (twoSysFeedbackWD A B C D)
    (x := Sum.inr (1 : Fin 2)) (by rfl)

/-- First raw open system on `twoSysBox1 A B C` with dynamics `F₁` and readout `g₁`. -/
@[expose] def twoSysRawSys1 {M₁ A B C : SmoothMan}
    (F₁ : M₁.prod (A.prod B) ⟶ M₁.tangentObj)
    (hF₁ : F₁ ≫ SmoothMan.tangentProj M₁ = SmoothMan.prodFst M₁ (A.prod B))
    (g₁ : M₁ ⟶ C) : RawOpenSystem (twoSysBox1 A B C) :=
  let S := openDynSysTransport ⟨M₁, A.prod B, C, F₁, hF₁, g₁⟩
    (depProdSingleIso M₁).symm (depProdPairIso A B).symm (depProdSingleIso C).symm
  ⟨singlePort M₁, S.dyn, S.dyn_proj, S.readout⟩

/-- Second raw open system on `twoSysBox2 B C D` with dynamics `F₂` and readout `(gB, gD)`. -/
@[expose] def twoSysRawSys2 {M₂ B C D : SmoothMan}
    (F₂ : M₂.prod C ⟶ M₂.tangentObj)
    (hF₂ : F₂ ≫ SmoothMan.tangentProj M₂ = SmoothMan.prodFst M₂ C)
    (gB : M₂ ⟶ B) (gD : M₂ ⟶ D) : RawOpenSystem (twoSysBox2 B C D) :=
  let S := openDynSysTransport ⟨M₂, C, B.prod D, F₂, hF₂, SmoothMan.prodLift gB gD⟩
    (depProdSingleIso M₂).symm (depProdSingleIso C).symm (depProdPairIso B D).symm
  ⟨singlePort M₂, S.dyn, S.dyn_proj, S.readout⟩

/-- Canonical isomorphism identifying the combined state space of two single-state systems with
`M₁.prod M₂`. -/
def twoSysStateIso (M₁ M₂ : SmoothMan) :
    ((singlePort M₁).sum (singlePort M₂)).depProdObj ≅ M₁.prod M₂ :=
  (TypedFinSet.depProdSumIso (singlePort M₁) (singlePort M₂)).symm ≪≫
    (depProdSingleIso M₁ ⊗ᵢ depProdSingleIso M₂)

private lemma twoSysStateIso_hom (M₁ M₂ : SmoothMan) :
    (twoSysStateIso M₁ M₂).hom =
      (TypedFinSet.depProdSumIso (singlePort M₁) (singlePort M₂)).inv ≫
        SmoothMan.prodMap (depProdSingleIso M₁).hom (depProdSingleIso M₂).hom := by
  simp only [twoSysStateIso, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
    SmoothMan.tensorHom_eq_prodMap]

private lemma twoSysStateIso_inv (M₁ M₂ : SmoothMan) :
    (twoSysStateIso M₁ M₂).inv =
      SmoothMan.prodMap (depProdSingleIso M₁).inv (depProdSingleIso M₂).inv ≫
        (TypedFinSet.depProdSumIso (singlePort M₁) (singlePort M₂)).hom := by
  simp only [twoSysStateIso, Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_inv,
    SmoothMan.tensorHom_eq_prodMap]

private lemma depProdIn_twoSysFeedbackWD_comp (A B C D : SmoothMan) :
    (twoSysFeedbackWD A B C D).depProdIn ≫
      (TypedFinSet.depProdSumIso (pairPort A B) (singlePort C)).inv ≫
      SmoothMan.prodMap (depProdPairIso A B).hom (depProdSingleIso C).hom =
    SmoothMan.prodLift
      (SmoothMan.prodLift
        (SmoothMan.prodSnd _ _ ≫ (depProdSingleIso A).hom)
        (SmoothMan.prodFst _ _ ≫
          (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).inv ≫
          SmoothMan.prodSnd _ _ ≫ (depProdPairIso B D).hom ≫ SmoothMan.prodFst B D))
      (SmoothMan.prodFst _ _ ≫
        (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).inv ≫
        SmoothMan.prodFst _ _ ≫ (depProdSingleIso C).hom) := by
  have h1 :
      (twoSysFeedbackWD A B C D).depProdIn ≫
        (TypedFinSet.depProdSumIso (pairPort A B) (singlePort C)).inv ≫
        SmoothMan.prodFst _ _ ≫ (depProdPairIso A B).hom =
      SmoothMan.prodLift
        (SmoothMan.prodSnd _ _ ≫ (depProdSingleIso A).hom)
        (SmoothMan.prodFst _ _ ≫
          (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).inv ≫
          SmoothMan.prodSnd _ _ ≫ (depProdPairIso B D).hom ≫ SmoothMan.prodFst B D) := by
    apply SmoothMan.prod_hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, depProdPairIso_hom_fst,
        SmoothMan.prodLift_fst, depProdSumIso_inv_prodFst_assoc,
        TypedFinSet.depProdMap_inl_comp_π, depProdIn_eq, Category.assoc]
      change ((twoSysBox1 A B C ⊗ twoSysBox2 B C D).output.depProdSumIso
          (twoSysBoxY A D).input).hom ≫
        TypedFinSet.depProdMap (twoSysFeedbackWD A B C D).inMap ≫
        Pi.π (twoSysBox1 A B C ⊗ twoSysBox2 B C D).input.typing (Sum.inl 0) = _
      rw [depProdMap_comp_π_of_eq (twoSysFeedbackWD A B C D).inMap
          (twoSysFeedbackWD_inMap_inl_zero A B C D) rfl,
        eqToHom_refl, Category.comp_id, TypedFinSet.depProdSumIso_hom_π_inr,
        depProdSingleIso_hom_eq]
      exact SmoothMan.Hom.ext rfl
    · rw [Category.assoc, Category.assoc, Category.assoc, depProdPairIso_hom_snd,
        SmoothMan.prodLift_snd, depProdSumIso_inv_prodFst_assoc,
        TypedFinSet.depProdMap_inl_comp_π, depProdIn_eq, Category.assoc]
      change ((twoSysBox1 A B C ⊗ twoSysBox2 B C D).output.depProdSumIso
          (twoSysBoxY A D).input).hom ≫
        TypedFinSet.depProdMap (twoSysFeedbackWD A B C D).inMap ≫
        Pi.π (twoSysBox1 A B C ⊗ twoSysBox2 B C D).input.typing (Sum.inl 1) = _
      rw [depProdMap_comp_π_of_eq (twoSysFeedbackWD A B C D).inMap
          (twoSysFeedbackWD_inMap_inl_one A B C D) rfl,
        eqToHom_refl, Category.comp_id, TypedFinSet.depProdSumIso_hom_π_inl,
        depProdPairIso_hom_fst, depProdSumIso_inv_prodSnd_assoc,
        TypedFinSet.depProdMap_inr_comp_π]
      exact SmoothMan.Hom.ext rfl
  have h2 :
      (twoSysFeedbackWD A B C D).depProdIn ≫
        (TypedFinSet.depProdSumIso (pairPort A B) (singlePort C)).inv ≫
        SmoothMan.prodSnd _ _ ≫ (depProdSingleIso C).hom =
      SmoothMan.prodFst _ _ ≫
        (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).inv ≫
        SmoothMan.prodFst _ _ ≫ (depProdSingleIso C).hom := by
    rw [depProdSingleIso_hom_eq, depProdSumIso_inv_prodSnd_assoc,
      TypedFinSet.depProdMap_inr_comp_π, depProdIn_eq, Category.assoc]
    change ((twoSysBox1 A B C ⊗ twoSysBox2 B C D).output.depProdSumIso
        (twoSysBoxY A D).input).hom ≫
      TypedFinSet.depProdMap (twoSysFeedbackWD A B C D).inMap ≫
      Pi.π (twoSysBox1 A B C ⊗ twoSysBox2 B C D).input.typing (Sum.inr PUnit.unit) = _
    rw [depProdMap_comp_π_of_eq (twoSysFeedbackWD A B C D).inMap
        (twoSysFeedbackWD_inMap_inr A B C D) rfl,
      eqToHom_refl, Category.comp_id, TypedFinSet.depProdSumIso_hom_π_inl,
      depProdSumIso_inv_prodFst_assoc, TypedFinSet.depProdMap_inl_comp_π]
    exact SmoothMan.Hom.ext rfl
  apply SmoothMan.prod_hom_ext
  · rw [Category.assoc, Category.assoc, SmoothMan.prodMap_fst, SmoothMan.prodLift_fst]
    simpa only [Category.assoc] using h1
  · rw [Category.assoc, Category.assoc, SmoothMan.prodMap_snd, SmoothMan.prodLift_snd]
    simpa only [Category.assoc] using h2

private lemma depProdOut_twoSysFeedbackWD_comp (A B C D : SmoothMan) :
    (twoSysFeedbackWD A B C D).depProdOut ≫ (depProdSingleIso D).hom =
      (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).inv ≫
        SmoothMan.prodSnd _ _ ≫ (depProdPairIso B D).hom ≫ SmoothMan.prodSnd B D := by
  rw [depProdOut_eq, depProdSingleIso_hom_eq,
    depProdMap_comp_π_of_eq (twoSysFeedbackWD A B C D).outMap
      (twoSysFeedbackWD_outMap_unit A B C D) rfl,
    eqToHom_refl, Category.comp_id, depProdPairIso_hom_snd,
    depProdSumIso_inv_prodSnd_assoc, TypedFinSet.depProdMap_inr_comp_π]
  rfl

private lemma twoSysProd_readout_comp {M₁ M₂ B C D : SmoothMan}
    (g₁ : M₁ ⟶ C) (gB : M₂ ⟶ B) (gD : M₂ ⟶ D) :
    (twoSysStateIso M₁ M₂).inv ≫
      ((TypedFinSet.depProdSumIso (singlePort M₁) (singlePort M₂)).inv ≫
        SmoothMan.prodMap
          ((depProdSingleIso M₁).hom ≫ g₁ ≫ (depProdSingleIso C).inv)
          ((depProdSingleIso M₂).hom ≫ SmoothMan.prodLift gB gD ≫ (depProdPairIso B D).inv) ≫
        (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).hom) ≫
      (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).inv =
    SmoothMan.prodMap (g₁ ≫ (depProdSingleIso C).inv)
      (SmoothMan.prodLift gB gD ≫ (depProdPairIso B D).inv) := by
  rw [twoSysStateIso_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [SmoothMan.prodMap_comp]
  simp only [Iso.inv_hom_id_assoc]

private lemma rawMap_twoSysFeedbackWD_dyn {M₁ M₂ A B C D : SmoothMan}
    (F₁ : M₁.prod (A.prod B) ⟶ M₁.tangentObj)
    (hF₁ : F₁ ≫ SmoothMan.tangentProj M₁ = SmoothMan.prodFst M₁ (A.prod B))
    (g₁ : M₁ ⟶ C)
    (F₂ : M₂.prod C ⟶ M₂.tangentObj)
    (hF₂ : F₂ ≫ SmoothMan.tangentProj M₂ = SmoothMan.prodFst M₂ C)
    (gB : M₂ ⟶ B) (gD : M₂ ⟶ D) :
    (openDynSysTransport
        (rawMap (twoSysFeedbackWD A B C D)
          (rawMu (twoSysBox1 A B C) (twoSysBox2 B C D)
            (twoSysRawSys1 F₁ hF₁ g₁, twoSysRawSys2 F₂ hF₂ gB gD))).toOpenDynSys
        (twoSysStateIso M₁ M₂) (depProdSingleIso A) (depProdSingleIso D)).dyn =
      (OpenDynSys.feedbackTwo F₁ hF₁ g₁ F₂ hF₂ gB gD).dyn := by
  let S₁ := twoSysRawSys1 F₁ hF₁ g₁
  let S₂ := twoSysRawSys2 F₂ hF₂ gB gD
  let d12 : ((singlePort M₁).depProdObj.prod (singlePort M₂).depProdObj).prod
        ((pairPort A B).depProdObj.prod (singlePort C).depProdObj) ⟶
      ((singlePort M₁).depProdObj.prod (singlePort M₂).depProdObj).tangentObj :=
    (OpenDynSys.prod S₁.toOpenDynSys S₂.toOpenDynSys).dyn
  let r : ((singlePort M₁).sum (singlePort M₂)).depProdObj ⟶
      ((singlePort C).sum (pairPort B D)).depProdObj :=
    (TypedFinSet.depProdSumIso (singlePort M₁) (singlePort M₂)).inv ≫
      SmoothMan.prodMap
        ((depProdSingleIso M₁).hom ≫ g₁ ≫ (depProdSingleIso C).inv)
        ((depProdSingleIso M₂).hom ≫ SmoothMan.prodLift gB gD ≫ (depProdPairIso B D).inv) ≫
      (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).hom
  have hread : (twoSysStateIso M₁ M₂).inv ≫ r ≫
      (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).inv =
      SmoothMan.prodMap (g₁ ≫ (depProdSingleIso C).inv)
        (SmoothMan.prodLift gB gD ≫ (depProdPairIso B D).inv) :=
    twoSysProd_readout_comp g₁ gB gD
  apply (cancel_mono (SmoothMan.tangentProdIso M₁ M₂).hom).1
  change (SmoothMan.prodMap (twoSysStateIso M₁ M₂).inv (depProdSingleIso A).inv ≫
      (SmoothMan.prodLift (SmoothMan.prodFst ((singlePort M₁).sum (singlePort M₂)).depProdObj
          (singlePort A).depProdObj)
        (SmoothMan.prodLift
          (SmoothMan.prodFst ((singlePort M₁).sum (singlePort M₂)).depProdObj
            (singlePort A).depProdObj ≫ r)
          (SmoothMan.prodSnd ((singlePort M₁).sum (singlePort M₂)).depProdObj
            (singlePort A).depProdObj) ≫
          (twoSysFeedbackWD A B C D).depProdIn) ≫
        SmoothMan.prodMap (TypedFinSet.depProdSumIso (singlePort M₁) (singlePort M₂)).inv
          (TypedFinSet.depProdSumIso (pairPort A B) (singlePort C)).inv ≫
        d12 ≫
        SmoothMan.tangentMap (TypedFinSet.depProdSumIso (singlePort M₁) (singlePort M₂)).hom) ≫
      SmoothMan.tangentMap (twoSysStateIso M₁ M₂).hom) ≫
      (SmoothMan.tangentProdIso M₁ M₂).hom =
    (SmoothMan.prodLift
      (SmoothMan.prodLift
        (SmoothMan.prodFst (M₁.prod M₂) A ≫ SmoothMan.prodFst M₁ M₂)
        (SmoothMan.prodLift (SmoothMan.prodSnd (M₁.prod M₂) A)
          (SmoothMan.prodFst (M₁.prod M₂) A ≫ SmoothMan.prodSnd M₁ M₂ ≫ gB)) ≫ F₁)
      (SmoothMan.prodLift
        (SmoothMan.prodFst (M₁.prod M₂) A ≫ SmoothMan.prodSnd M₁ M₂)
        (SmoothMan.prodFst (M₁.prod M₂) A ≫ SmoothMan.prodFst M₁ M₂ ≫ g₁) ≫ F₂) ≫
      (SmoothMan.tangentProdIso M₁ M₂).inv) ≫ (SmoothMan.tangentProdIso M₁ M₂).hom
  rw [twoSysStateIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, SmoothMan.tangentMap_comp]
  rw [← SmoothMan.tangentMap_comp_assoc (TypedFinSet.depProdSumIso _ _).hom, Iso.hom_inv_id,
    SmoothMan.tangentMap_id, Category.id_comp, SmoothMan.tangentProdIso_hom_naturality]
  apply SmoothMan.prod_hom_ext
  · simp only [Category.assoc, SmoothMan.prodMap_fst, SmoothMan.prodLift_fst]
    have hdyn1 :
        d12 ≫ (SmoothMan.tangentProdIso (singlePort M₁).depProdObj (singlePort M₂).depProdObj).hom ≫
          SmoothMan.prodFst (singlePort M₁).depProdObj.tangentObj
            (singlePort M₂).depProdObj.tangentObj =
        SmoothMan.prodMap (SmoothMan.prodFst (singlePort M₁).depProdObj (singlePort M₂).depProdObj)
          (SmoothMan.prodFst (pairPort A B).depProdObj (singlePort C).depProdObj) ≫
          (SmoothMan.prodMap (depProdSingleIso M₁).hom (depProdPairIso A B).hom ≫ F₁ ≫
            SmoothMan.tangentMap (depProdSingleIso M₁).inv) := by
      rw [SmoothMan.tangentProdIso_hom_comp_fst]
      exact (OpenDynSys.prodFst S₁.toOpenDynSys S₂.toOpenDynSys).dyn_comm
    rw [← Category.assoc (SmoothMan.tangentProdIso _ _).hom, ← Category.assoc d12, hdyn1]
    simp only [Category.assoc, ← SmoothMan.tangentMap_comp, Iso.inv_hom_id,
      SmoothMan.tangentMap_id, Category.comp_id]
    rw [← Category.assoc _ _ F₁, ← Category.assoc _ _ F₁,
      ← Category.assoc _ _ F₁, ← Category.assoc _ _ F₁]
    refine congrArg (· ≫ F₁) ?_
    apply SmoothMan.prod_hom_ext
    · simp only [Category.assoc, SmoothMan.prodMap_fst, SmoothMan.prodMap_fst_assoc,
        SmoothMan.tensorObj_eq, SmoothMan.prodLift_fst, SmoothMan.prodLift_fst_assoc,
        twoSysStateIso_inv, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    · simp only [Category.assoc, SmoothMan.prodMap_snd, SmoothMan.prodMap_snd_assoc,
        SmoothMan.tensorObj_eq, SmoothMan.prodLift_snd, SmoothMan.prodLift_snd_assoc]
      have hcomp := congrArg (· ≫ SmoothMan.prodFst (A.prod B) C)
        (depProdIn_twoSysFeedbackWD_comp A B C D)
      simp only [Category.assoc, SmoothMan.prodMap_fst, SmoothMan.prodLift_fst] at hcomp
      rw [hcomp]
      apply SmoothMan.prod_hom_ext
      · simp only [Category.assoc, SmoothMan.prodLift_fst, SmoothMan.prodLift_snd_assoc,
          SmoothMan.prodMap_snd_assoc, Iso.inv_hom_id, Category.comp_id]
      · simp only [Category.assoc, SmoothMan.prodLift_snd, SmoothMan.prodLift_fst_assoc,
          SmoothMan.prodMap_fst_assoc]
        rw [← Category.assoc r, ← Category.assoc (twoSysStateIso M₁ M₂).inv, hread]
        simp only [Category.assoc, SmoothMan.prodMap_snd_assoc, Iso.inv_hom_id_assoc,
          SmoothMan.prodLift_fst]
  · simp only [Category.assoc, SmoothMan.prodMap_snd, SmoothMan.prodLift_snd]
    have hdyn2 :
        d12 ≫ (SmoothMan.tangentProdIso (singlePort M₁).depProdObj (singlePort M₂).depProdObj).hom ≫
          SmoothMan.prodSnd (singlePort M₁).depProdObj.tangentObj
            (singlePort M₂).depProdObj.tangentObj =
        SmoothMan.prodMap (SmoothMan.prodSnd (singlePort M₁).depProdObj (singlePort M₂).depProdObj)
          (SmoothMan.prodSnd (pairPort A B).depProdObj (singlePort C).depProdObj) ≫
          (SmoothMan.prodMap (depProdSingleIso M₂).hom (depProdSingleIso C).hom ≫ F₂ ≫
            SmoothMan.tangentMap (depProdSingleIso M₂).inv) := by
      rw [SmoothMan.tangentProdIso_hom_comp_snd]
      exact (OpenDynSys.prodSnd S₁.toOpenDynSys S₂.toOpenDynSys).dyn_comm
    rw [← Category.assoc (SmoothMan.tangentProdIso _ _).hom, ← Category.assoc d12, hdyn2]
    simp only [Category.assoc, ← SmoothMan.tangentMap_comp, Iso.inv_hom_id,
      SmoothMan.tangentMap_id, Category.comp_id]
    rw [← Category.assoc _ _ F₂, ← Category.assoc _ _ F₂,
      ← Category.assoc _ _ F₂, ← Category.assoc _ _ F₂]
    refine congrArg (· ≫ F₂) ?_
    apply SmoothMan.prod_hom_ext
    · simp only [Category.assoc, SmoothMan.prodMap_fst, SmoothMan.prodMap_fst_assoc,
        SmoothMan.tensorObj_eq, SmoothMan.prodLift_fst, SmoothMan.prodLift_fst_assoc,
        twoSysStateIso_inv, Iso.hom_inv_id_assoc, SmoothMan.prodMap_snd_assoc, Iso.inv_hom_id,
        Category.comp_id]
    · simp only [Category.assoc, SmoothMan.prodMap_snd, SmoothMan.prodMap_snd_assoc,
        SmoothMan.tensorObj_eq, SmoothMan.prodLift_snd, SmoothMan.prodLift_snd_assoc]
      have hcomp := congrArg (· ≫ SmoothMan.prodSnd (A.prod B) C)
        (depProdIn_twoSysFeedbackWD_comp A B C D)
      simp only [Category.assoc, SmoothMan.prodMap_snd, SmoothMan.prodLift_snd] at hcomp
      rw [hcomp]
      simp only [Category.assoc, SmoothMan.prodLift_fst_assoc, SmoothMan.prodMap_fst_assoc]
      rw [← Category.assoc r, ← Category.assoc (twoSysStateIso M₁ M₂).inv, hread]
      simp only [Category.assoc, SmoothMan.prodMap_fst_assoc, Iso.inv_hom_id, Category.comp_id]

private lemma rawMap_twoSysFeedbackWD_readout {M₁ M₂ A B C D : SmoothMan}
    (F₁ : M₁.prod (A.prod B) ⟶ M₁.tangentObj)
    (hF₁ : F₁ ≫ SmoothMan.tangentProj M₁ = SmoothMan.prodFst M₁ (A.prod B))
    (g₁ : M₁ ⟶ C)
    (F₂ : M₂.prod C ⟶ M₂.tangentObj)
    (hF₂ : F₂ ≫ SmoothMan.tangentProj M₂ = SmoothMan.prodFst M₂ C)
    (gB : M₂ ⟶ B) (gD : M₂ ⟶ D) :
    (openDynSysTransport
        (rawMap (twoSysFeedbackWD A B C D)
          (rawMu (twoSysBox1 A B C) (twoSysBox2 B C D)
            (twoSysRawSys1 F₁ hF₁ g₁, twoSysRawSys2 F₂ hF₂ gB gD))).toOpenDynSys
        (twoSysStateIso M₁ M₂) (depProdSingleIso A) (depProdSingleIso D)).readout =
      (OpenDynSys.feedbackTwo F₁ hF₁ g₁ F₂ hF₂ gB gD).readout := by
  let r : ((singlePort M₁).sum (singlePort M₂)).depProdObj ⟶
      ((singlePort C).sum (pairPort B D)).depProdObj :=
    (TypedFinSet.depProdSumIso (singlePort M₁) (singlePort M₂)).inv ≫
      SmoothMan.prodMap
        ((depProdSingleIso M₁).hom ≫ g₁ ≫ (depProdSingleIso C).inv)
        ((depProdSingleIso M₂).hom ≫ SmoothMan.prodLift gB gD ≫ (depProdPairIso B D).inv) ≫
      (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).hom
  have hread : (twoSysStateIso M₁ M₂).inv ≫ r ≫
      (TypedFinSet.depProdSumIso (singlePort C) (pairPort B D)).inv =
      SmoothMan.prodMap (g₁ ≫ (depProdSingleIso C).inv)
        (SmoothMan.prodLift gB gD ≫ (depProdPairIso B D).inv) :=
    twoSysProd_readout_comp g₁ gB gD
  change (twoSysStateIso M₁ M₂).inv ≫ (r ≫ (twoSysFeedbackWD A B C D).depProdOut) ≫
      (depProdSingleIso D).hom = SmoothMan.prodSnd M₁ M₂ ≫ gD
  rw [Category.assoc r, depProdOut_twoSysFeedbackWD_comp, ← Category.assoc r,
    ← Category.assoc (twoSysStateIso M₁ M₂).inv, hread]
  simp only [Category.assoc, SmoothMan.prodMap_snd_assoc, Iso.inv_hom_id_assoc,
    SmoothMan.prodLift_snd]

/-- Applying `rawMap (twoSysFeedbackWD A B C D)` to `rawMu _ _ (twoSysRawSys1, twoSysRawSys2)`
and transporting along the canonical manifold isomorphisms recovers `OpenDynSys.feedbackTwo`. -/
theorem rawMap_twoSysFeedbackWD_eq_feedbackTwo {M₁ M₂ A B C D : SmoothMan}
    (F₁ : M₁.prod (A.prod B) ⟶ M₁.tangentObj)
    (hF₁ : F₁ ≫ SmoothMan.tangentProj M₁ = SmoothMan.prodFst M₁ (A.prod B))
    (g₁ : M₁ ⟶ C)
    (F₂ : M₂.prod C ⟶ M₂.tangentObj)
    (hF₂ : F₂ ≫ SmoothMan.tangentProj M₂ = SmoothMan.prodFst M₂ C)
    (gB : M₂ ⟶ B) (gD : M₂ ⟶ D) :
    openDynSysTransport
        (rawMap (twoSysFeedbackWD A B C D)
          (rawMu (twoSysBox1 A B C) (twoSysBox2 B C D)
            (twoSysRawSys1 F₁ hF₁ g₁, twoSysRawSys2 F₂ hF₂ gB gD))).toOpenDynSys
        (twoSysStateIso M₁ M₂) (depProdSingleIso A) (depProdSingleIso D) =
      OpenDynSys.feedbackTwo F₁ hF₁ g₁ F₂ hF₂ gB gD :=
  openDynSys_ext_same (rawMap_twoSysFeedbackWD_dyn F₁ hF₁ g₁ F₂ hF₂ gB gD)
    (rawMap_twoSysFeedbackWD_readout F₁ hF₁ g₁ F₂ hF₂ gB gD)

/-- Pointwise evaluation of the coupled two-system feedback obtained via `twoSysFeedbackWD`:
dynamics `(F₁(m₁, (a, gB(m₂))), F₂(m₂, g₁(m₁)))` and readout `gD(m₂)`. -/
theorem rawMap_twoSysFeedbackWD_eval {M₁ M₂ A B C D : SmoothMan}
    (F₁ : M₁.prod (A.prod B) ⟶ M₁.tangentObj)
    (hF₁ : F₁ ≫ SmoothMan.tangentProj M₁ = SmoothMan.prodFst M₁ (A.prod B))
    (g₁ : M₁ ⟶ C)
    (F₂ : M₂.prod C ⟶ M₂.tangentObj)
    (hF₂ : F₂ ≫ SmoothMan.tangentProj M₂ = SmoothMan.prodFst M₂ C)
    (gB : M₂ ⟶ B) (gD : M₂ ⟶ D)
    (m₁ : M₁.carrier) (m₂ : M₂.carrier) (a : A.carrier) :
    ((openDynSysTransport
        (rawMap (twoSysFeedbackWD A B C D)
          (rawMu (twoSysBox1 A B C) (twoSysBox2 B C D)
            (twoSysRawSys1 F₁ hF₁ g₁, twoSysRawSys2 F₂ hF₂ gB gD))).toOpenDynSys
        (twoSysStateIso M₁ M₂) (depProdSingleIso A) (depProdSingleIso D)).dyn ≫
      (SmoothMan.tangentProdIso M₁ M₂).hom).toFun ((m₁, m₂), a) =
      (F₁.toFun (m₁, (a, gB.toFun m₂)), F₂.toFun (m₂, g₁.toFun m₁)) ∧
    (openDynSysTransport
        (rawMap (twoSysFeedbackWD A B C D)
          (rawMu (twoSysBox1 A B C) (twoSysBox2 B C D)
            (twoSysRawSys1 F₁ hF₁ g₁, twoSysRawSys2 F₂ hF₂ gB gD))).toOpenDynSys
        (twoSysStateIso M₁ M₂) (depProdSingleIso A) (depProdSingleIso D)).readout.toFun (m₁, m₂) =
      gD.toFun m₂ := by
  rw [rawMap_twoSysFeedbackWD_dyn F₁ hF₁ g₁ F₂ hF₂ gB gD,
    rawMap_twoSysFeedbackWD_readout F₁ hF₁ g₁ F₂ hF₂ gB gD]
  refine ⟨?_, rfl⟩
  change (SmoothMan.tangentProdIso M₁ M₂).hom.toFun
    ((OpenDynSys.feedbackTwo F₁ hF₁ g₁ F₂ hF₂ gB gD).dyn.toFun ((m₁, m₂), a)) = _
  rw [OpenDynSys.feedbackTwo_dyn_toFun]
  exact congrFun (congrArg SmoothMan.Hom.toFun (SmoothMan.tangentProdIso M₁ M₂).inv_hom_id) _

/-! ### Section 3.1: Composition example (Example 3.6, Table 2) -/

/-- Inner box `X = ({a : T₁, b : T₂, c : T₃}, {d : T₁, e : T₄, f : T₃})` for composition. -/
abbrev compBoxX {K : Type u} (T₁ T₂ T₃ T₄ : K) : WiringBox K :=
  ⟨triplePort T₁ T₂ T₃, triplePort T₁ T₄ T₃⟩

/-- Intermediate box `Y = ({k : T₂, l : T₃}, {m : T₄, n : T₃})` for composition. -/
abbrev compBoxY {K : Type u} (T₂ T₃ T₄ : K) : WiringBox K :=
  ⟨pairPort T₂ T₃, pairPort T₄ T₃⟩

/-- Outer box `Z = ({u : T₂}, {v : T₄})` for composition. -/
abbrev compBoxZ {K : Type u} (T₂ T₄ : K) : WiringBox K :=
  ⟨singlePort T₂, singlePort T₄⟩

private def compPhiEquiv : (Fin 3 ⊕ Fin 2) ≃ (Fin 3 ⊕ Fin 2) where
  toFun
    | .inl ⟨0, _⟩ => .inl 0
    | .inl ⟨1, _⟩ => .inr 0
    | .inl ⟨2, _⟩ => .inr 1
    | .inr ⟨0, _⟩ => .inl 1
    | .inr ⟨1, _⟩ => .inl 2
  invFun
    | .inl ⟨0, _⟩ => .inl 0
    | .inl ⟨1, _⟩ => .inr 0
    | .inl ⟨2, _⟩ => .inr 1
    | .inr ⟨0, _⟩ => .inl 1
    | .inr ⟨1, _⟩ => .inl 2
  left_inv
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inl ⟨2, _⟩ | .inr ⟨0, _⟩ | .inr ⟨1, _⟩ => rfl
  right_inv
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inl ⟨2, _⟩ | .inr ⟨0, _⟩ | .inr ⟨1, _⟩ => rfl

private def compPsiEquiv : (Fin 2 ⊕ PUnit) ≃ (Fin 2 ⊕ PUnit) where
  toFun
    | .inl ⟨0, _⟩ => .inr PUnit.unit
    | .inl ⟨1, _⟩ => .inl 1
    | .inr PUnit.unit => .inl 0
  invFun
    | .inl ⟨0, _⟩ => .inr PUnit.unit
    | .inl ⟨1, _⟩ => .inl 1
    | .inr PUnit.unit => .inl 0
  left_inv
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inr PUnit.unit => rfl
  right_inv
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inr PUnit.unit => rfl

/-- Inner wiring diagram `Φ : compBoxX ⟶ compBoxY` with `a ↦ d`, `b ↦ k`, `c ↦ l`, `m ↦ e`,
`n ↦ f`. -/
def compPhi {K : Type u} (T₁ T₂ T₃ T₄ : K) : compBoxX T₁ T₂ T₃ T₄ ⟶ compBoxY T₂ T₃ T₄ where
  toIso := TypedFinSet.isoOfEquiv compPhiEquiv fun
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inl ⟨2, _⟩ | .inr ⟨0, _⟩ | .inr ⟨1, _⟩ => rfl
  noPassingWires
    | ⟨0, _⟩ => ⟨1, rfl⟩
    | ⟨1, _⟩ => ⟨2, rfl⟩

/-- Outer wiring diagram `Ψ : compBoxY ⟶ compBoxZ` with `k ↦ u`, `l ↦ n`, `v ↦ m`. -/
def compPsi {K : Type u} (T₂ T₃ T₄ : K) : compBoxY T₂ T₃ T₄ ⟶ compBoxZ T₂ T₄ where
  toIso := TypedFinSet.isoOfEquiv compPsiEquiv fun
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inr PUnit.unit => rfl
  noPassingWires _ := ⟨0, rfl⟩

/-- Step-by-step trace of inputs `a, b, c` through the intermediate stages `γ¹, γ², γ³` and final
composite `(Φ ≫ Ψ).inMap`. -/
theorem comp_trace_in {K : Type u} (T₁ T₂ T₃ T₄ : K) :
    let Φ := compPhi T₁ T₂ T₃ T₄
    let Ψ := compPsi T₂ T₃ T₄
    let s1 := Φ.inMap
    let s2 := s1 ≫ TypedFinSet.sumMap (𝟙 _) Ψ.inMap ≫ (α_ _ _ _).inv
    let s3 := s2 ≫ TypedFinSet.sumMap (TypedFinSet.sumMap (𝟙 _) Φ.outMap) (𝟙 _)
    (s1.toFun 0 = Sum.inl 0 ∧ s1.toFun 1 = Sum.inr 0 ∧ s1.toFun 2 = Sum.inr 1) ∧
    (s2.toFun 0 = Sum.inl (Sum.inl 0) ∧ s2.toFun 1 = Sum.inr PUnit.unit ∧
      s2.toFun 2 = Sum.inl (Sum.inr 1)) ∧
    (s3.toFun 0 = Sum.inl (Sum.inl 0) ∧ s3.toFun 1 = Sum.inr PUnit.unit ∧
      s3.toFun 2 = Sum.inl (Sum.inr 2)) ∧
    ((Φ ≫ Ψ).inMap.toFun 0 = Sum.inl 0 ∧ (Φ ≫ Ψ).inMap.toFun 1 = Sum.inr PUnit.unit ∧
      (Φ ≫ Ψ).inMap.toFun 2 = Sum.inl 2) := by
  have hf : (compPhi T₁ T₂ T₃ T₄).outMap.toFun 1 = 2 :=
    WiringDiagram.outMap_toFun_eq_of_eq_inl (compPhi T₁ T₂ T₃ T₄) (x := (2 : Fin 3)) rfl
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩⟩
  · change Sum.inl (Sum.inr ((compPhi T₁ T₂ T₃ T₄).outMap.toFun 1)) = Sum.inl (Sum.inr 2)
    rw [hf]
  · rw [WiringDiagram.comp_inMap, WiringDiagram.compInMap_toFun]
    change Sum.inl ((compPhi T₁ T₂ T₃ T₄).outMap.toFun 1) = Sum.inl 2
    rw [hf]

/-- Trace of the outer output port `v` through `γ' = m` to `(Φ ≫ Ψ).outMap(v) = e`. -/
theorem comp_trace_out {K : Type u} (T₁ T₂ T₃ T₄ : K) :
    (compPsi T₂ T₃ T₄).outMap.toFun PUnit.unit = 0 ∧
    (compPhi T₁ T₂ T₃ T₄ ≫ compPsi T₂ T₃ T₄).outMap.toFun PUnit.unit = 1 := by
  have hm : (compPsi T₂ T₃ T₄).outMap.toFun PUnit.unit = 0 :=
    WiringDiagram.outMap_toFun_eq_of_eq_inl (compPsi T₂ T₃ T₄) (x := (0 : Fin 2)) rfl
  refine ⟨hm, ?_⟩
  rw [WiringDiagram.comp_outMap]
  change (compPhi T₁ T₂ T₃ T₄).outMap.toFun ((compPsi T₂ T₃ T₄).outMap.toFun PUnit.unit) = 1
  rw [hm]
  exact WiringDiagram.outMap_toFun_eq_of_eq_inl (compPhi T₁ T₂ T₃ T₄) (x := (1 : Fin 3)) rfl

/-! ### Section 3.1: Pathologies (Remark 3.7, Figure 5) -/

/-- A non-injective typed map (exhibiting a split port) cannot underlie a wiring diagram. -/
theorem not_wiringDiagram_of_not_injective {K : Type u} {X Y : WiringBox K}
    (f : X.input.sum Y.output ⟶ X.output.sum Y.input) (hni : ¬ Function.Injective f.toFun) :
    ¬ ∃ Φ : X ⟶ Y, Φ.toIso.hom = f := by
  rintro ⟨Φ, hΦ⟩
  have hbij : TypedFinSet.IsTypedBijection Φ.toIso.hom :=
    (TypedFinSet.isIso_iff_isTypedBijection Φ.toIso.hom).1 inferInstance
  rw [hΦ] at hbij
  exact hni hbij.1

/-- A non-surjective typed map (exhibiting an exposed port) cannot underlie a wiring diagram. -/
theorem not_wiringDiagram_of_not_surjective {K : Type u} {X Y : WiringBox K}
    (f : X.input.sum Y.output ⟶ X.output.sum Y.input) (hns : ¬ Function.Surjective f.toFun) :
    ¬ ∃ Φ : X ⟶ Y, Φ.toIso.hom = f := by
  rintro ⟨Φ, hΦ⟩
  have hbij : TypedFinSet.IsTypedBijection Φ.toIso.hom :=
    (TypedFinSet.isIso_iff_isTypedBijection Φ.toIso.hom).1 inferInstance
  rw [hΦ] at hbij
  exact hns hbij.2

/-- Every wiring diagram `Φ : X ⟶ Y` balances total port counts `|X^in| + |Y^out| =
|X^out| + |Y^in|`. -/
theorem wiringDiagram_card_eq {K : Type u} {X Y : WiringBox K} (Φ : X ⟶ Y) :
    Fintype.card X.input.carrier + Fintype.card Y.output.carrier =
      Fintype.card X.output.carrier + Fintype.card Y.input.carrier := by
  have he : (X.input.carrier ⊕ Y.output.carrier) ≃ (X.output.carrier ⊕ Y.input.carrier) :=
    TypedFinSet.equivOfIso Φ.toIso
  simpa only [Fintype.card_sum] using Fintype.card_congr he

/-- Inner box with 2 inputs and 2 outputs for the faux-wiring diagram obstruction. -/
abbrev unsafeBoxX {K : Type u} (T : K) : WiringBox K :=
  ⟨pairPort T T, pairPort T T⟩

/-- Outer box with 2 inputs and 1 output for the faux-wiring diagram obstruction. -/
abbrev unsafeBoxY {K : Type u} (T : K) : WiringBox K :=
  ⟨pairPort T T, singlePort T⟩

/-- Faux-wiring map with both a split port (`inl 0` hit by `inl 0` and `inr ()`) and exposed
ports (`inl 1` and `inr 0` missed). -/
def unsafeFauxMap {K : Type u} (T : K) :
    (unsafeBoxX T).input.sum (unsafeBoxY T).output ⟶
      (unsafeBoxX T).output.sum (unsafeBoxY T).input where
  toFun
    | .inl ⟨0, _⟩ => .inl 0
    | .inl ⟨1, _⟩ => .inr 1
    | .inr PUnit.unit => .inl 0
  typing_comp
    | .inl ⟨0, _⟩ | .inl ⟨1, _⟩ | .inr PUnit.unit => rfl

/-- `unsafeFauxMap` is not injective (split port) and therefore cannot underlie a wiring
diagram. -/
theorem unsafeFauxMap_not_injective {K : Type u} (T : K) :
    ¬ Function.Injective (unsafeFauxMap T).toFun ∧
    ¬ ∃ Φ : unsafeBoxX T ⟶ unsafeBoxY T, Φ.toIso.hom = unsafeFauxMap T := by
  have hni : ¬ Function.Injective (unsafeFauxMap T).toFun := fun hinj ↦ by
    have h := hinj (a₁ := Sum.inl 0) (a₂ := Sum.inr PUnit.unit) rfl
    cases h
  exact ⟨hni, not_wiringDiagram_of_not_injective (unsafeFauxMap T) hni⟩

/-- `unsafeFauxMap` is not surjective (exposed ports `inl 1` and `inr 0`) and cannot underlie a
wiring diagram. -/
theorem unsafeFauxMap_not_surjective {K : Type u} (T : K) :
    ¬ Function.Surjective (unsafeFauxMap T).toFun ∧
    ¬ ∃ Φ : unsafeBoxX T ⟶ unsafeBoxY T, Φ.toIso.hom = unsafeFauxMap T := by
  have hns : ¬ Function.Surjective (unsafeFauxMap T).toFun := fun hsurj ↦ by
    obtain ⟨p, hp⟩ := hsurj (Sum.inl 1)
    rcases p with (⟨i, hi⟩ | ⟨⟩)
    · match i, hi with
      | 0, _ => cases hp
      | 1, _ => cases hp
    · cases hp
  exact ⟨hns, not_wiringDiagram_of_not_surjective (unsafeFauxMap T) hns⟩

/-- No wiring diagram exists at all from `unsafeBoxX T` to `unsafeBoxY T`, as `2 + 1 ≠ 2 + 2`. -/
theorem unsafeBox_no_wiringDiagram {K : Type u} (T : K) :
    IsEmpty (unsafeBoxX T ⟶ unsafeBoxY T) :=
  ⟨fun Φ ↦ by
    have h := wiringDiagram_card_eq Φ
    have hne : Fintype.card (Fin 2) + Fintype.card PUnit.{1} ≠
        Fintype.card (Fin 2) + Fintype.card (Fin 2) := by decide
    exact hne h⟩

/-- Intermediate box `Y = ({p : T}, {q : T})` for the passing-wire obstruction. -/
abbrev unsafeMidBox {K : Type u} (T : K) : WiringBox K :=
  ⟨singlePort T, singlePort T⟩

/-- Typed bijection `∅ + {q} ≅ ∅ + {p}` exhibiting a passing wire `q ↦ p`. -/
def unsafePassingIso {K : Type u} (T : K) :
    (WiringBox.empty (C := K)).input.sum (unsafeMidBox T).output ≅
      (WiringBox.empty (C := K)).output.sum (unsafeMidBox T).input :=
  TypedFinSet.isoOfEquiv (Equiv.refl (PEmpty ⊕ PUnit)) fun
    | .inl e => e.elim
    | .inr PUnit.unit => rfl

/-- Valid outer wiring diagram `unsafeMidBox T ⟶ WiringBox.empty` forming a feedback loop
`p ↦ q`. -/
def unsafeLoopOuter {K : Type u} (T : K) : unsafeMidBox T ⟶ WiringBox.empty where
  toIso := TypedFinSet.isoOfEquiv (Equiv.refl (PUnit ⊕ PEmpty)) fun
    | .inl PUnit.unit => rfl
    | .inr e => e.elim
  noPassingWires e := e.elim

/-- `unsafePassingIso` violates the no-passing-wires condition. -/
theorem unsafePassingIso_violates_noPassingWires {K : Type u} (T : K) :
    ¬ ∀ y : (unsafeMidBox T).output.carrier,
        ∃ x : (WiringBox.empty (C := K)).output.carrier,
          (unsafePassingIso T).hom.toFun (Sum.inr y) = Sum.inl x := by
  intro h
  obtain ⟨x, _⟩ := h PUnit.unit
  exact x.elim

/-- No wiring diagram exists from the closed box `WiringBox.empty` to `unsafeMidBox T`. -/
theorem unsafePassingBox_no_wiringDiagram {K : Type u} (T : K) :
    IsEmpty (WiringBox.empty (C := K) ⟶ unsafeMidBox T) :=
  ⟨fun Φ ↦ by
    obtain ⟨x, _⟩ := Φ.noPassingWires PUnit.unit
    exact x.elim⟩

/-- Composing the passing wire `q ↦ p` with the outer feedback loop `p ↦ q` produces a closed
2-cycle on `unsafeMidBox T` with empty inner/outer boundary sets. -/
theorem unsafePassing_closed_loop {K : Type u} (T : K) :
    (unsafePassingIso T).hom.toFun (Sum.inr PUnit.unit) = Sum.inr PUnit.unit ∧
    (unsafeLoopOuter T).toIso.hom.toFun (Sum.inl PUnit.unit) = Sum.inl PUnit.unit ∧
    IsEmpty ((WiringBox.empty (C := K)).input.sum (WiringBox.empty (C := K)).output).carrier :=
  ⟨rfl, rfl, ⟨fun p ↦ p.elim PEmpty.elim PEmpty.elim⟩⟩

/-! ### Section 3.2: Monoidal product of boxes and wiring diagrams -/

/-- Box `X = ({x₁, x₂}, {x₃, x₄})` for the monoidal product example. -/
abbrev monExBoxX {K : Type u} (T₁ T₂ T₃ T₄ : K) : WiringBox K :=
  ⟨pairPort T₁ T₂, pairPort T₃ T₄⟩

/-- Box `Y = ({y₁}, {y₂, y₃})` for the monoidal product example. -/
abbrev monExBoxY {K : Type u} (S₁ S₂ S₃ : K) : WiringBox K :=
  ⟨singlePort S₁, pairPort S₂ S₃⟩

/-- The tensor `monExBoxX ⊗ monExBoxY` has 3 input ports and 4 output ports with the stacked
types. -/
theorem monExBox_tensor_card {K : Type u} (T₁ T₂ T₃ T₄ S₁ S₂ S₃ : K) :
    let XY := monExBoxX T₁ T₂ T₃ T₄ ⊗ monExBoxY S₁ S₂ S₃
    Fintype.card XY.input.carrier = 3 ∧
    Fintype.card XY.output.carrier = 4 ∧
    (XY.input.typing (Sum.inl 0) = T₁ ∧ XY.input.typing (Sum.inl 1) = T₂ ∧
      XY.input.typing (Sum.inr PUnit.unit) = S₁) ∧
    (XY.output.typing (Sum.inl 0) = T₃ ∧ XY.output.typing (Sum.inl 1) = T₄ ∧
      XY.output.typing (Sum.inr 0) = S₂ ∧ XY.output.typing (Sum.inr 1) = S₃) :=
  ⟨by change Fintype.card (Fin 2 ⊕ PUnit) = 3; decide,
    by change Fintype.card (Fin 2 ⊕ Fin 2) = 4; decide,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- First summand diagram `Φ₁ : X₁ ⟶ Y₁` with one straight wire and one feedback loop. -/
def monExPhi1 {K : Type u} (A B C : K) : exBoxX A B C ⟶ exBoxY A C :=
  exWiringDiagram A B C

/-- Second summand diagram `Φ₂ : X₂ ⟶ Y₂` with one straight-through input and output wire. -/
def monExPhi2 {K : Type u} (D E : K) : exBoxY D E ⟶ exBoxY D E :=
  𝟙 (exBoxY D E)

/-- Port counts of the stacked boxes `X₁ ⊗ X₂` (3 inputs, 3 outputs) and `Y₁ ⊗ Y₂` (2 inputs,
2 outputs). -/
theorem monEx_tensor_card {K : Type u} (A B C D E : K) :
    Fintype.card (exBoxX A B C ⊗ exBoxY D E).input.carrier = 3 ∧
    Fintype.card (exBoxX A B C ⊗ exBoxY D E).output.carrier = 3 ∧
    Fintype.card (exBoxY A C ⊗ exBoxY D E).input.carrier = 2 ∧
    Fintype.card (exBoxY A C ⊗ exBoxY D E).output.carrier = 2 :=
  ⟨by change Fintype.card (Fin 2 ⊕ PUnit) = 3; decide,
    by change Fintype.card (Fin 2 ⊕ PUnit) = 3; decide,
    by change Fintype.card (PUnit ⊕ PUnit) = 2; decide,
    by change Fintype.card (PUnit ⊕ PUnit) = 2; decide⟩

/-- Verification of all 5 wires of the stacked wiring diagram `Φ₁ ⊗ₘ Φ₂` (1 feedback loop and
4 straight wires). -/
theorem monEx_tensor_wires {K : Type u} (A B C D E : K) :
    let Φ := monExPhi1 A B C ⊗ₘ monExPhi2 D E
    Φ.inMap.toFun (Sum.inl 0) = Sum.inr (Sum.inl PUnit.unit) ∧
    Φ.inMap.toFun (Sum.inl 1) = Sum.inl (Sum.inl 1) ∧
    Φ.inMap.toFun (Sum.inr PUnit.unit) = Sum.inr (Sum.inr PUnit.unit) ∧
    Φ.outMap.toFun (Sum.inl PUnit.unit) = Sum.inl 0 ∧
    Φ.outMap.toFun (Sum.inr PUnit.unit) = Sum.inr PUnit.unit := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · rw [WiringBox.tensorHom_outMap]
    change Sum.inl ((exWiringDiagram A B C).outMap.toFun PUnit.unit) = Sum.inl 0
    rw [exWiringDiagram_outMap_unit]
  · rw [WiringBox.tensorHom_outMap]
    change Sum.inr ((WiringDiagram.outMap (𝟙 (exBoxY D E))).toFun PUnit.unit) = Sum.inr PUnit.unit
    rw [WiringDiagram.id_outMap]

/-! ### Section 3.2: Two-tank brine wiring diagram (Example 3.12) -/

/-- Tank-1 box `X₁ = ({X₁a^in, X₁b^in}, {X₁a^out})` polymorphic in the wire type `T`. -/
abbrev brineBox1 {K : Type u} (T : K) : WiringBox K :=
  ⟨pairPort T T, singlePort T⟩

/-- Tank-2 box `X₂ = ({X₂a^in, X₂b^in}, {X₂a^out, X₂b^out})` polymorphic in the wire type `T`. -/
abbrev brineBox2 {K : Type u} (T : K) : WiringBox K :=
  ⟨pairPort T T, pairPort T T⟩

/-- Outer brine box `Y = ({Y_a^in, Y_b^in}, {Y_a^out})` polymorphic in the wire type `T`. -/
abbrev brineBoxY {K : Type u} (T : K) : WiringBox K :=
  ⟨pairPort T T, singlePort T⟩

private def brineEquiv :
    ((Fin 2 ⊕ Fin 2) ⊕ PUnit) ≃ ((PUnit ⊕ Fin 2) ⊕ Fin 2) where
  toFun
    | .inl (.inl ⟨0, _⟩) => .inr 1
    | .inl (.inl ⟨1, _⟩) => .inl (.inr 1)
    | .inl (.inr ⟨0, _⟩) => .inr 0
    | .inl (.inr ⟨1, _⟩) => .inl (.inl PUnit.unit)
    | .inr PUnit.unit => .inl (.inr 0)
  invFun
    | .inl (.inl PUnit.unit) => .inl (.inr 1)
    | .inl (.inr ⟨0, _⟩) => .inr PUnit.unit
    | .inl (.inr ⟨1, _⟩) => .inl (.inl 1)
    | .inr ⟨0, _⟩ => .inl (.inr 0)
    | .inr ⟨1, _⟩ => .inl (.inl 0)
  left_inv
    | .inl (.inl ⟨0, _⟩) | .inl (.inl ⟨1, _⟩) | .inl (.inr ⟨0, _⟩) | .inl (.inr ⟨1, _⟩)
    | .inr PUnit.unit => rfl
  right_inv
    | .inl (.inl PUnit.unit) | .inl (.inr ⟨0, _⟩) | .inl (.inr ⟨1, _⟩) | .inr ⟨0, _⟩
    | .inr ⟨1, _⟩ => rfl

/-- Explicit wiring diagram `brineBox1 T ⊗ brineBox2 T ⟶ brineBoxY T` encoding the two-tank
brine interconnection. -/
def brineWiringDiagram {K : Type u} (T : K) :
    brineBox1 T ⊗ brineBox2 T ⟶ brineBoxY T where
  toIso := TypedFinSet.isoOfEquiv brineEquiv fun
    | .inl (.inl ⟨0, _⟩) | .inl (.inl ⟨1, _⟩) | .inl (.inr ⟨0, _⟩) | .inl (.inr ⟨1, _⟩)
    | .inr PUnit.unit => rfl
  noPassingWires _ := ⟨Sum.inr 0, rfl⟩

/-- Operadic wiring diagram `[brineBox1 T, brineBox2 T] ⟶ brineBoxY T` in `MonoidalOperad`. -/
def brineOperadicWD {K : Type u} (T : K) :
    MonoidalOperad.Hom [brineBox1 T, brineBox2 T] (brineBoxY T) :=
  (brineBox1 T ◁ (ρ_ (brineBox2 T)).hom) ≫ brineWiringDiagram T

/-- Definitional relation between the operadic diagram `brineOperadicWD` and the monoidal
diagram `brineWiringDiagram`. -/
theorem brineOperadicWD_eq {K : Type u} (T : K) :
    brineOperadicWD T = (brineBox1 T ◁ (ρ_ (brineBox2 T)).hom) ≫ brineWiringDiagram T := by rfl

lemma brineWiringDiagram_inMap_1a {K : Type u} (T : K) :
    (brineWiringDiagram T).inMap.toFun (Sum.inl 0) = Sum.inr 1 := by rfl

lemma brineWiringDiagram_inMap_1b {K : Type u} (T : K) :
    (brineWiringDiagram T).inMap.toFun (Sum.inl 1) = Sum.inl (Sum.inr 1) := by rfl

lemma brineWiringDiagram_inMap_2a {K : Type u} (T : K) :
    (brineWiringDiagram T).inMap.toFun (Sum.inr 0) = Sum.inr 0 := by rfl

lemma brineWiringDiagram_inMap_2b {K : Type u} (T : K) :
    (brineWiringDiagram T).inMap.toFun (Sum.inr 1) = Sum.inl (Sum.inl PUnit.unit) := by rfl

@[simp] lemma brineWiringDiagram_outMap_a {K : Type u} (T : K) :
    (brineWiringDiagram T).outMap.toFun PUnit.unit = Sum.inr 0 :=
  WiringDiagram.outMap_toFun_eq_of_eq_inl (brineWiringDiagram T) (x := Sum.inr (0 : Fin 2)) (by rfl)

/-- Complete verification of all five wires of the two-tank brine wiring diagram:
`X₁a^in ↦ Y_b^in`, `X₁b^in ↦ X₂b^out`, `X₂a^in ↦ Y_a^in`, `X₂b^in ↦ X₁a^out`,
`Y_a^out ↦ X₂a^out`. -/
theorem brineWiringDiagram_table {K : Type u} (T : K) :
    (brineWiringDiagram T).Wire (Sum.inl (Sum.inl 0)) (Sum.inr 1) ∧
    (brineWiringDiagram T).Wire (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inr 1)) ∧
    (brineWiringDiagram T).Wire (Sum.inl (Sum.inr 0)) (Sum.inr 0) ∧
    (brineWiringDiagram T).Wire (Sum.inl (Sum.inr 1)) (Sum.inl (Sum.inl PUnit.unit)) ∧
    (brineWiringDiagram T).Wire (Sum.inr PUnit.unit) (Sum.inl (Sum.inr 0)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Papers.arxiv_1408_1598

end
