module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.Operads
public import Papers.arxiv_1408_1598.LinOpenSystems
public import Papers.arxiv_1408_1598.WiringDiagramsDepProd

/-!
# Matrix Block Form of Linear Wiring Diagrams

Formalizes the matrix-block representation of linear wiring diagrams from Section 5 of
`arXiv:1408.1598` (Definition 5.2, Remark 5.3, Eq. (14)): the four
blocks `linPhiXX`, `linPhiXY`, `linPhiYX`, `linPhiYY`, the block-matrix identity
`depProdIso_hom_eq_blockHom`, the standard-coordinate permutation-matrix property
`depProdIso_isPermutationMatrix`, and the block-matrix composition law `depProdIso_comp_blockHom`.

## Source correspondence

* Definition 5.2: `linPhiXX`, `linPhiXY`, `linPhiYX`, `linPhiYY`,
  `depProdIso_hom_inr_snd`, `depProdIn_eq_add`, `depProdIso_hom_eq_blockHom`.
* Remark 5.3 (permutation matrix): `depProdIsoPi`, `depProdIso_isPermutationMatrix`,
  `depProdIso_dim_eq`.
* Eq. (14): `linPhiXX_comp`, `linPhiXY_comp`, `linPhiYX_comp`,
  `depProdIso_comp_blockHom`.

## Formalization notes

In Definition 5.2 of `arXiv:1408.1598`, the off-diagonal blocks of `\overline{\varphi}` are
printed with domains/codomains
`\overline{\varphi}^{X,Y} : \overline{X^{out}} → \overline{Y^{out}}` and
`\overline{\varphi}^{Y,X} : \overline{Y^{in}} → \overline{X^{out}}`, whereas Eq. (13) and
Eq. (14) use the mathematically consistent types
`\overline{\varphi}^{X,Y} : \overline{Y^{in}} → \overline{X^{in}}` (`linPhiXY`) and
`\overline{\varphi}^{Y,X} : \overline{X^{out}} → \overline{Y^{out}}` (`linPhiYX`).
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

/-! ### Matrix-block form of linear wiring diagrams and permutation-matrix property -/

/-- The `(1,1)` block `φ̄^{X,X} : X̄^out ⟶ X̄^in` of a linear wiring diagram `Φ : X ⟶ Y`
(Definition 5.2). -/
def linPhiXX {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    X.output.depProdObj ⟶ X.input.depProdObj :=
  LinEuc.prodInl X.output.depProdObj Y.input.depProdObj ≫ Φ.depProdIn

/-- Definitional formula for `linPhiXX`. -/
lemma linPhiXX_def {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    linPhiXX Φ = LinEuc.prodInl X.output.depProdObj Y.input.depProdObj ≫ Φ.depProdIn := by rfl

/-- The `(1,2)` block `φ̄^{X,Y} : Ȳ^in ⟶ X̄^in` of a linear wiring diagram `Φ : X ⟶ Y`
(Definition 5.2, Eq. (13)). -/
def linPhiXY {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    Y.input.depProdObj ⟶ X.input.depProdObj :=
  LinEuc.prodInr X.output.depProdObj Y.input.depProdObj ≫ Φ.depProdIn

/-- Definitional formula for `linPhiXY`. -/
lemma linPhiXY_def {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    linPhiXY Φ = LinEuc.prodInr X.output.depProdObj Y.input.depProdObj ≫ Φ.depProdIn := by rfl

/-- The `(2,1)` block `φ̄^{Y,X} : X̄^out ⟶ Ȳ^out` of a linear wiring diagram `Φ : X ⟶ Y`
(Definition 5.2, Eq. (13)). -/
def linPhiYX {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    X.output.depProdObj ⟶ Y.output.depProdObj :=
  Φ.depProdOut

/-- Definitional formula for `linPhiYX`. -/
lemma linPhiYX_def {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    linPhiYX Φ = Φ.depProdOut := by rfl

/-- The `(2,2)` block `φ̄^{Y,Y} : Ȳ^in ⟶ Ȳ^out` of a linear wiring diagram, which vanishes by the
no-passing-wires condition (Definition 5.2). -/
def linPhiYY {X Y : WiringBox LinEuc} (_Φ : X ⟶ Y) :
    Y.input.depProdObj ⟶ Y.output.depProdObj := 0

@[simp] lemma linPhiYY_eq_zero {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    linPhiYY Φ = 0 := by rfl

/-- Vanishing of the `(2,2)` block extracted directly from `Φ.depProdIso.hom`. -/
@[simp] theorem depProdIso_hom_inr_snd {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    LinEuc.prodInr X.output.depProdObj Y.input.depProdObj ≫ Φ.depProdIso.hom ≫
      LinEuc.prodSnd X.input.depProdObj Y.output.depProdObj = 0 := by
  rw [← linEuc_snd_eq, WiringDiagram.depProdIso_hom_snd, linEuc_fst_eq,
    LinEuc.prodInr_fst_assoc, zero_comp]

/-- Additive decomposition of `Φ.depProdIn` into `linPhiXX Φ` and `linPhiXY Φ`. -/
theorem depProdIn_eq_add {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    Φ.depProdIn =
      LinEuc.prodFst X.output.depProdObj Y.input.depProdObj ≫ linPhiXX Φ +
        LinEuc.prodSnd X.output.depProdObj Y.input.depProdObj ≫ linPhiXY Φ := by
  rw [linPhiXX_def, linPhiXY_def, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
    LinEuc.prodFst_comp_inl_add_snd_comp_inr, Category.id_comp]

/-- Matrix-block decomposition of `Φ.depProdIso.hom` (Definition 5.2). -/
theorem depProdIso_hom_eq_blockHom {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    Φ.depProdIso.hom =
      LinEuc.blockHom (linPhiXX Φ) (linPhiXY Φ) (linPhiYX Φ) 0 := by
  apply LinEuc.prod_hom_ext
  · rw [LinEuc.blockHom_comp_fst, ← linEuc_fst_eq, WiringDiagram.depProdIso_hom_fst,
      depProdIn_eq_add]
  · rw [LinEuc.blockHom_comp_snd, ← linEuc_snd_eq, WiringDiagram.depProdIso_hom_snd,
      linEuc_fst_eq, comp_zero, add_zero, linPhiYX_def]

@[simp] theorem linPhiXX_id (X : WiringBox LinEuc) : linPhiXX (𝟙 X) = 0 := by
  rw [linPhiXX_def, WiringDiagram.depProdIn_id, linEuc_snd_eq, LinEuc.prodInl_snd]

@[simp] theorem linPhiXY_id (X : WiringBox LinEuc) :
    linPhiXY (𝟙 X) = 𝟙 X.input.depProdObj := by
  rw [linPhiXY_def, WiringDiagram.depProdIn_id, linEuc_snd_eq, LinEuc.prodInr_snd]

@[simp] theorem linPhiYX_id (X : WiringBox LinEuc) :
    linPhiYX (𝟙 X) = 𝟙 X.output.depProdObj := by
  rw [linPhiYX_def, WiringDiagram.depProdOut_id]

/-- Standard-coordinate presentation of `Φ.depProdIso` obtained by conjugating with the canonical
product-basis isomorphisms `LinEuc.piIso`. -/
def depProdIsoPi {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    (LinEuc.pi X.output.typing).prod (LinEuc.pi Y.input.typing) ≅
      (LinEuc.pi X.input.typing).prod (LinEuc.pi Y.output.typing) :=
  (LinEuc.piIso X.output.typing ⊗ᵢ LinEuc.piIso Y.input.typing).symm ≪≫
    Φ.depProdIso ≪≫
    (LinEuc.piIso X.input.typing ⊗ᵢ LinEuc.piIso Y.output.typing)

private def sumSigmaEquiv (A B : TypedFinSet LinEuc) :
    ((p : (A.sum B).carrier) × Fin ((A.sum B).typing p).dim) ≃
      ((a : A.carrier) × Fin (A.typing a).dim) ⊕ ((b : B.carrier) × Fin (B.typing b).dim) where
  toFun
    | ⟨.inl a, k⟩ => .inl ⟨a, k⟩
    | ⟨.inr b, k⟩ => .inr ⟨b, k⟩
  invFun
    | .inl ⟨a, k⟩ => ⟨.inl a, k⟩
    | .inr ⟨b, k⟩ => ⟨.inr b, k⟩
  left_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl

private def prodPiIndexEquiv (A B : TypedFinSet LinEuc) :
    ((p : (A.sum B).carrier) × Fin ((A.sum B).typing p).dim) ≃
      Fin ((LinEuc.pi A.typing).prod (LinEuc.pi B.typing)).dim :=
  (sumSigmaEquiv A B).trans <|
    (Equiv.sumCongr (LinEuc.piIndexEquiv A.typing) (LinEuc.piIndexEquiv B.typing)).trans
      finSumFinEquiv

private def depProdIsoPiIndexEquiv {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    Fin ((LinEuc.pi X.input.typing).prod (LinEuc.pi Y.output.typing)).dim ≃
      Fin ((LinEuc.pi X.output.typing).prod (LinEuc.pi Y.input.typing)).dim :=
  (prodPiIndexEquiv X.input Y.output).symm.trans <|
    (Equiv.sigmaCongr (TypedFinSet.equivOfIso Φ.toIso) fun p ↦
      finCongr (congrArg LinEuc.dim (Φ.toIso.hom.typing_comp p)).symm).trans <|
      prodPiIndexEquiv X.output Y.input

private lemma eqToHom_toLinearMap_apply {E F : LinEuc} (h : E = F) (w : E.space)
    (k : Fin F.dim) :
    (eqToHom h).toLinearMap w k = w (finCongr (congrArg LinEuc.dim h).symm k) := by
  subst h; rfl

private lemma prodPi_proj_apply (A B : TypedFinSet LinEuc)
    (v : ((LinEuc.pi A.typing).prod (LinEuc.pi B.typing)).space) :
    (∀ (a : A.carrier) (k : Fin (A.typing a).dim),
      ((LinEuc.prodFst _ _ ≫ LinEuc.piProj A.typing a).toLinearMap v) k =
        v (prodPiIndexEquiv A B ⟨Sum.inl a, k⟩)) ∧
    (∀ (b : B.carrier) (k : Fin (B.typing b).dim),
      ((LinEuc.prodSnd _ _ ≫ LinEuc.piProj B.typing b).toLinearMap v) k =
        v (prodPiIndexEquiv A B ⟨Sum.inr b, k⟩)) := by
  constructor <;> intro c k
  · change (LinEuc.prodEquiv (LinEuc.pi A.typing) (LinEuc.pi B.typing) v).1
      (LinEuc.piIndexEquiv A.typing ⟨c, k⟩) = _
    rfl
  · change (LinEuc.prodEquiv (LinEuc.pi A.typing) (LinEuc.pi B.typing) v).2
      (LinEuc.piIndexEquiv B.typing ⟨c, k⟩) = _
    rfl

private lemma depProdIsoPi_hom_apply {X Y : WiringBox LinEuc} (Φ : X ⟶ Y)
    (v : ((LinEuc.pi X.output.typing).prod (LinEuc.pi Y.input.typing)).space)
    (i : Fin ((LinEuc.pi X.input.typing).prod (LinEuc.pi Y.output.typing)).dim) :
    (depProdIsoPi Φ).hom.toLinearMap v i = v (depProdIsoPiIndexEquiv Φ i) := by
  obtain ⟨⟨p, k⟩, rfl⟩ := (prodPiIndexEquiv X.input Y.output).surjective i
  have hcoord : ∀ q : (X.output.sum Y.input).carrier,
      ∀ (j : Fin ((X.output.sum Y.input).typing q).dim),
        (((LinEuc.piIso X.output.typing ⊗ᵢ LinEuc.piIso Y.input.typing).inv ≫
          (TypedFinSet.depProdSumIso X.output Y.input).hom ≫
          Pi.π (X.output.sum Y.input).typing q).toLinearMap v) j =
        v (prodPiIndexEquiv X.output Y.input ⟨q, j⟩) := by
    rintro (x | y') j
    · have h1 : (LinEuc.piIso X.output.typing ⊗ᵢ LinEuc.piIso Y.input.typing).inv ≫
          (TypedFinSet.depProdSumIso X.output Y.input).hom ≫
          Pi.π (X.output.sum Y.input).typing (Sum.inl x) =
          LinEuc.prodFst _ _ ≫ LinEuc.piProj X.output.typing x := by
        rw [TypedFinSet.depProdSumIso_hom_π_inl, linEuc_fst_eq, MonoidalCategory.tensorIso_inv,
          linEuc_tensorHom_eq, LinEuc.prodMap_fst_assoc, LinEuc.piIso_inv_comp_π]
      rw [h1]; exact (prodPi_proj_apply X.output Y.input v).1 x j
    · have h1 : (LinEuc.piIso X.output.typing ⊗ᵢ LinEuc.piIso Y.input.typing).inv ≫
          (TypedFinSet.depProdSumIso X.output Y.input).hom ≫
          Pi.π (X.output.sum Y.input).typing (Sum.inr y') =
          LinEuc.prodSnd _ _ ≫ LinEuc.piProj Y.input.typing y' := by
        rw [TypedFinSet.depProdSumIso_hom_π_inr, linEuc_snd_eq, MonoidalCategory.tensorIso_inv,
          linEuc_tensorHom_eq, LinEuc.prodMap_snd_assoc, LinEuc.piIso_inv_comp_π]
      rw [h1]; exact (prodPi_proj_apply X.output Y.input v).2 y' j
  have hstep : ((depProdIsoPi Φ).hom.toLinearMap v) (prodPiIndexEquiv X.input Y.output ⟨p, k⟩) =
      (((LinEuc.piIso X.output.typing ⊗ᵢ LinEuc.piIso Y.input.typing).inv ≫
        (TypedFinSet.depProdSumIso X.output Y.input).hom ≫
        Pi.π (X.output.sum Y.input).typing (Φ.toIso.hom.toFun p) ≫
        eqToHom (Φ.toIso.hom.typing_comp p)).toLinearMap v) k := by
    cases p with
    | inl a =>
      rw [← (prodPi_proj_apply X.input Y.output ((depProdIsoPi Φ).hom.toLinearMap v)).1 a k]
      have hproj : (depProdIsoPi Φ).hom ≫ LinEuc.prodFst _ _ ≫ LinEuc.piProj X.input.typing a =
          (LinEuc.piIso X.output.typing ⊗ᵢ LinEuc.piIso Y.input.typing).inv ≫
            (TypedFinSet.depProdSumIso X.output Y.input).hom ≫
            Pi.π (X.output.sum Y.input).typing (Φ.toIso.hom.toFun (Sum.inl a)) ≫
            eqToHom (Φ.toIso.hom.typing_comp (Sum.inl a)) := by
        dsimp only [depProdIsoPi]
        rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
          linEuc_tensorHom_eq, Category.assoc, Category.assoc, LinEuc.prodMap_fst_assoc,
          LinEuc.piIso_hom_comp_piProj, ← linEuc_fst_eq, WiringDiagram.depProdIso_hom_fst_assoc]
        change (LinEuc.piIso X.output.typing ⊗ᵢ LinEuc.piIso Y.input.typing).inv ≫
          ((TypedFinSet.depProdSumIso X.output Y.input).hom ≫
            TypedFinSet.depProdMap Φ.inMap) ≫ Pi.π X.input.typing a = _
        rw [Category.assoc, WiringDiagram.inMap_def, TypedFinSet.depProdMap_comp, Category.assoc,
          TypedFinSet.depProdMap_inl_comp_π, TypedFinSet.depProdMap_comp_π]
      exact congrFun (congrArg (fun f ↦ f.toLinearMap v) hproj) k
    | inr y =>
      rw [← (prodPi_proj_apply X.input Y.output ((depProdIsoPi Φ).hom.toLinearMap v)).2 y k]
      have hproj : (depProdIsoPi Φ).hom ≫ LinEuc.prodSnd _ _ ≫ LinEuc.piProj Y.output.typing y =
          (LinEuc.piIso X.output.typing ⊗ᵢ LinEuc.piIso Y.input.typing).inv ≫
            (TypedFinSet.depProdSumIso X.output Y.input).hom ≫
            Pi.π (X.output.sum Y.input).typing (Φ.toIso.hom.toFun (Sum.inr y)) ≫
            eqToHom (Φ.toIso.hom.typing_comp (Sum.inr y)) := by
        dsimp only [depProdIsoPi]
        rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
          linEuc_tensorHom_eq, Category.assoc, Category.assoc, LinEuc.prodMap_snd_assoc,
          LinEuc.piIso_hom_comp_piProj, ← linEuc_snd_eq, WiringDiagram.depProdIso_hom_snd_assoc]
        change (LinEuc.piIso X.output.typing ⊗ᵢ LinEuc.piIso Y.input.typing).inv ≫
          CartesianMonoidalCategory.fst _ _ ≫ TypedFinSet.depProdMap Φ.outMap ≫
          Pi.π Y.output.typing y = _
        have hfst : CartesianMonoidalCategory.fst X.output.depProdObj Y.input.depProdObj =
            (TypedFinSet.depProdSumIso X.output Y.input).hom ≫
              TypedFinSet.depProdMap (TypedFinSet.inl X.output Y.input) := by
          rw [← TypedFinSet.depProdSumIso_inv_fst, Iso.hom_inv_id_assoc]
        rw [hfst, Category.assoc, ← Category.assoc (TypedFinSet.depProdMap _),
          ← TypedFinSet.depProdMap_comp, WiringDiagram.outMap_comp_inl,
          TypedFinSet.depProdMap_comp, Category.assoc,
          TypedFinSet.depProdMap_inr_comp_π, TypedFinSet.depProdMap_comp_π]
      exact congrFun (congrArg (fun f ↦ f.toLinearMap v) hproj) k
  rw [hstep, ← Category.assoc, ← Category.assoc, LinEuc.comp_toLinearMap, LinearMap.comp_apply,
    eqToHom_toLinearMap_apply]
  simp only [Category.assoc]
  rw [hcoord]
  refine congrArg (fun j ↦ v j) ?_
  simp only [depProdIsoPiIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- In standard product coordinates (`depProdIsoPi Φ`), the linear isomorphism `Φ.depProdIso.hom`
is represented by a permutation matrix: there is a coordinate bijection `e` such that entry `(i, j)`
of `LinEuc.toMatrix (depProdIsoPi Φ).hom` equals `1` if `j = e i` and `0` otherwise. -/
theorem depProdIso_isPermutationMatrix {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    ∃ e : Fin ((LinEuc.pi X.input.typing).prod (LinEuc.pi Y.output.typing)).dim ≃
        Fin ((LinEuc.pi X.output.typing).prod (LinEuc.pi Y.input.typing)).dim,
      ∀ i j, LinEuc.toMatrix (depProdIsoPi Φ).hom i j = if j = e i then 1 else 0 := by
  refine ⟨depProdIsoPiIndexEquiv Φ, fun i j ↦ ?_⟩
  change ((depProdIsoPi Φ).hom.toLinearMap
      ((EuclideanSpace.equiv _ ℝ).symm (Pi.single j (1 : ℝ)))) i = _
  rw [depProdIsoPi_hom_apply]
  change (Pi.single j (1 : ℝ) : Fin _ → ℝ) (depProdIsoPiIndexEquiv Φ i) = _
  by_cases h : j = depProdIsoPiIndexEquiv Φ i
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (Ne.symm h) 1

/-- Source and target dimensions of `Φ.depProdIso` agree (both in `depProdObj` and in `LinEuc.pi`
coordinates). -/
theorem depProdIso_dim_eq {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    ((LinEuc.pi X.output.typing).prod (LinEuc.pi Y.input.typing)).dim =
      ((LinEuc.pi X.input.typing).prod (LinEuc.pi Y.output.typing)).dim := by
  have h := Fintype.card_congr (depProdIsoPiIndexEquiv Φ).symm
  simpa using h

/-! ### Block-matrix composition law (Eq. (14)) -/

private lemma linEuc_prodInl_comp_compPrefix {A B C : LinEuc} (f : A ⟶ B) :
    LinEuc.prodInl A C ≫
        (CartesianMonoidalCategory.lift (𝟙 A) f ⊗ₘ 𝟙 C) ≫ (α_ A B C).hom =
      LinEuc.prodLift (𝟙 A) (f ≫ LinEuc.prodInl B C) := by
  apply LinEuc.prod_hom_ext
  · change (LinEuc.prodInl A C ≫
        (CartesianMonoidalCategory.lift (𝟙 A) f ⊗ₘ 𝟙 C) ≫ (α_ A B C).hom) ≫
        CartesianMonoidalCategory.fst A (B ⊗ C) =
      LinEuc.prodLift (𝟙 A) (f ≫ LinEuc.prodInl B C) ≫ LinEuc.prodFst A (B.prod C)
    rw [LinEuc.prodLift_fst, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.associator_hom_fst, linEuc_tensorHom_eq,
      linEuc_fst_eq, linEuc_fst_eq, LinEuc.prodMap_fst_assoc, linEuc_lift_eq,
      LinEuc.prodLift_fst, LinEuc.prodInl_fst_assoc]
  · apply LinEuc.prod_hom_ext
    · change ((LinEuc.prodInl A C ≫
          (CartesianMonoidalCategory.lift (𝟙 A) f ⊗ₘ 𝟙 C) ≫ (α_ A B C).hom) ≫
          CartesianMonoidalCategory.snd A (B ⊗ C)) ≫ CartesianMonoidalCategory.fst B C =
        (LinEuc.prodLift (𝟙 A) (f ≫ LinEuc.prodInl B C) ≫ LinEuc.prodSnd A (B.prod C)) ≫
          LinEuc.prodFst B C
      rw [LinEuc.prodLift_snd, Category.assoc f, LinEuc.prodInl_fst, Category.comp_id,
        Category.assoc, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.associator_hom_snd_fst, linEuc_tensorHom_eq,
        linEuc_fst_eq, linEuc_snd_eq, LinEuc.prodMap_fst_assoc, linEuc_lift_eq,
        LinEuc.prodLift_snd, LinEuc.prodInl_fst_assoc]
    · change ((LinEuc.prodInl A C ≫
          (CartesianMonoidalCategory.lift (𝟙 A) f ⊗ₘ 𝟙 C) ≫ (α_ A B C).hom) ≫
          CartesianMonoidalCategory.snd A (B ⊗ C)) ≫ CartesianMonoidalCategory.snd B C =
        (LinEuc.prodLift (𝟙 A) (f ≫ LinEuc.prodInl B C) ≫ LinEuc.prodSnd A (B.prod C)) ≫
          LinEuc.prodSnd B C
      rw [LinEuc.prodLift_snd, Category.assoc f, LinEuc.prodInl_snd, comp_zero,
        Category.assoc, Category.assoc, Category.assoc,
        CartesianMonoidalCategory.associator_hom_snd_snd, linEuc_tensorHom_eq,
        linEuc_snd_eq, LinEuc.prodMap_snd, Category.comp_id, LinEuc.prodInl_snd]

private lemma linEuc_prodInr_comp_compPrefix {A B C : LinEuc} (f : A ⟶ B) :
    LinEuc.prodInr A C ≫
        (CartesianMonoidalCategory.lift (𝟙 A) f ⊗ₘ 𝟙 C) ≫ (α_ A B C).hom =
      LinEuc.prodInr B C ≫ LinEuc.prodInr A (B.prod C) := by
  apply LinEuc.prod_hom_ext
  · change (LinEuc.prodInr A C ≫
        (CartesianMonoidalCategory.lift (𝟙 A) f ⊗ₘ 𝟙 C) ≫ (α_ A B C).hom) ≫
        CartesianMonoidalCategory.fst A (B ⊗ C) =
      (LinEuc.prodInr B C ≫ LinEuc.prodInr A (B.prod C)) ≫ LinEuc.prodFst A (B.prod C)
    rw [Category.assoc, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.associator_hom_fst, linEuc_tensorHom_eq, linEuc_fst_eq,
      linEuc_fst_eq, LinEuc.prodMap_fst_assoc, linEuc_lift_eq, LinEuc.prodLift_fst,
      LinEuc.prodInr_fst_assoc, zero_comp, LinEuc.prodInr_fst, comp_zero]
  · apply LinEuc.prod_hom_ext
    · change ((LinEuc.prodInr A C ≫
          (CartesianMonoidalCategory.lift (𝟙 A) f ⊗ₘ 𝟙 C) ≫ (α_ A B C).hom) ≫
          CartesianMonoidalCategory.snd A (B ⊗ C)) ≫ CartesianMonoidalCategory.fst B C =
        ((LinEuc.prodInr B C ≫ LinEuc.prodInr A (B.prod C)) ≫ LinEuc.prodSnd A (B.prod C)) ≫
          LinEuc.prodFst B C
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc (LinEuc.prodInr B C), LinEuc.prodInr_snd_assoc, LinEuc.prodInr_fst,
        CartesianMonoidalCategory.associator_hom_snd_fst, linEuc_tensorHom_eq, linEuc_fst_eq,
        linEuc_snd_eq, LinEuc.prodMap_fst_assoc, linEuc_lift_eq, LinEuc.prodLift_snd,
        LinEuc.prodInr_fst_assoc, zero_comp]
    · change ((LinEuc.prodInr A C ≫
          (CartesianMonoidalCategory.lift (𝟙 A) f ⊗ₘ 𝟙 C) ≫ (α_ A B C).hom) ≫
          CartesianMonoidalCategory.snd A (B ⊗ C)) ≫ CartesianMonoidalCategory.snd B C =
        ((LinEuc.prodInr B C ≫ LinEuc.prodInr A (B.prod C)) ≫ LinEuc.prodSnd A (B.prod C)) ≫
          LinEuc.prodSnd B C
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc (LinEuc.prodInr B C), LinEuc.prodInr_snd_assoc, LinEuc.prodInr_snd,
        CartesianMonoidalCategory.associator_hom_snd_snd, linEuc_tensorHom_eq, linEuc_snd_eq,
        LinEuc.prodMap_snd, Category.comp_id, LinEuc.prodInr_snd]

/-- Composition formula for the `(1,1)` block `linPhiXX` (Eq. (14)). -/
theorem linPhiXX_comp {X Y Z : WiringBox LinEuc} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    linPhiXX (Φ ≫ Ψ) = linPhiXX Φ + linPhiYX Φ ≫ linPhiXX Ψ ≫ linPhiXY Φ := by
  rw [linPhiXX_def, WiringDiagram.depProdIn_comp, ← Category.assoc, ← Category.assoc,
    Category.assoc (LinEuc.prodInl _ _), linEuc_prodInl_comp_compPrefix,
    ← MonoidalCategory.id_tensorHom, linEuc_tensorHom_eq]
  have h1 : LinEuc.prodLift (𝟙 X.output.depProdObj) (Φ.depProdOut ≫ LinEuc.prodInl _ _) ≫
      LinEuc.prodMap (𝟙 X.output.depProdObj) Ψ.depProdIn =
      LinEuc.prodLift (𝟙 X.output.depProdObj) (linPhiYX Φ ≫ linPhiXX Ψ) := by
    apply LinEuc.prod_hom_ext <;> simp [linPhiYX_def, linPhiXX_def]
  rw [← Category.assoc, h1, depProdIn_eq_add Φ, Preadditive.comp_add,
    LinEuc.prodLift_fst_assoc, Category.id_comp, LinEuc.prodLift_snd_assoc, Category.assoc]

/-- Composition formula for the `(1,2)` block `linPhiXY` (Eq. (14)). -/
theorem linPhiXY_comp {X Y Z : WiringBox LinEuc} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    linPhiXY (Φ ≫ Ψ) = linPhiXY Ψ ≫ linPhiXY Φ := by
  rw [linPhiXY_def, WiringDiagram.depProdIn_comp, ← Category.assoc, ← Category.assoc,
    Category.assoc (LinEuc.prodInr _ _), linEuc_prodInr_comp_compPrefix, Category.assoc,
    ← MonoidalCategory.id_tensorHom, linEuc_tensorHom_eq]
  have h1 : LinEuc.prodInr X.output.depProdObj (Y.output.depProdObj.prod Z.input.depProdObj) ≫
      LinEuc.prodMap (𝟙 X.output.depProdObj) Ψ.depProdIn =
      Ψ.depProdIn ≫ LinEuc.prodInr X.output.depProdObj Y.input.depProdObj := by
    apply LinEuc.prod_hom_ext <;> simp
  rw [← Category.assoc (LinEuc.prodInr X.output.depProdObj _), h1, ← Category.assoc,
    ← Category.assoc, ← linPhiXY_def Ψ, Category.assoc, ← linPhiXY_def Φ]

/-- Composition formula for the `(2,1)` block `linPhiYX` (Eq. (14)). -/
theorem linPhiYX_comp {X Y Z : WiringBox LinEuc} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    linPhiYX (Φ ≫ Ψ) = linPhiYX Φ ≫ linPhiYX Ψ := by
  rw [linPhiYX_def, linPhiYX_def, linPhiYX_def, WiringDiagram.depProdOut_comp]

/-- `2 × 2` block-matrix composition law for linear wiring diagrams (Eq. (14)). -/
theorem depProdIso_comp_blockHom {X Y Z : WiringBox LinEuc} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    (Φ ≫ Ψ).depProdIso.hom =
      LinEuc.blockHom (linPhiYX Φ) 0 0 (𝟙 Z.input.depProdObj) ≫
        Ψ.depProdIso.hom ≫
        LinEuc.blockHom (linPhiXY Φ) 0 0 (𝟙 Z.output.depProdObj) +
      LinEuc.blockHom (linPhiXX Φ) 0 0 0 := by
  rw [depProdIso_hom_eq_blockHom (Φ ≫ Ψ), depProdIso_hom_eq_blockHom Ψ,
    linPhiXX_comp, linPhiXY_comp, linPhiYX_comp]
  simp only [LinEuc.blockHom_comp, comp_zero, zero_comp, add_zero, zero_add,
    Category.id_comp, Category.comp_id]
  rw [LinEuc.blockHom_add, add_zero, add_zero, add_zero, add_comm (linPhiXX Φ)]


end Papers.arxiv_1408_1598
