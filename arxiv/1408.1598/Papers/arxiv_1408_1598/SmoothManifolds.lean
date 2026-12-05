module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.ContMDiff.Pi
public import TauCeti.Geometry.Manifold.IsManifold.Pi

import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Smooth manifolds and the tangent bundle functor

This module constructs the category `SmoothMan` of real `C^∞` manifolds and smooth maps, its
Cartesian and braided (symmetric) monoidal structures, finite indexed products, and its finite-
product-preserving tangent bundle functor `SmoothMan.tangent : SmoothMan ⥤ SmoothMan` for the
formalization of `arXiv:1408.1598` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1408_1598.SmoothMan`: category of `C^∞` real manifolds and smooth maps
  (`CartesianMonoidalCategory`, `BraidedCategory`, `SmoothMan.punit`, `SmoothMan.ofEuclid`,
  `SmoothMan.real`, `SmoothMan.real_ne_punit`, `SmoothMan.circle`, `SmoothMan.torus`,
  `SmoothMan.prod`, `SmoothMan.pi`, `SmoothMan.piIso`).
* `Papers.arxiv_1408_1598.SmoothMan.tangent`: the tangent bundle functor
  `SmoothMan ⥤ SmoothMan`, with bundle projection `SmoothMan.tangentProj`, projection naturality
  `SmoothMan.tangentMap_comp_proj`, finite-product preservation (`SmoothMan.tangentPUnitIso`,
  `SmoothMan.tangentProdIso`, `SmoothMan.tangentPiIso`,
  `SmoothMan.instPreservesFiniteProductsTangent`, `SmoothMan.instBraidedTangent`), and Euclidean
  trivialization `SmoothMan.tangentEuclidIso`.

## Source correspondence

* Remark 2.7: `Papers.arxiv_1408_1598.SmoothMan`,
  `Papers.arxiv_1408_1598.SmoothMan.instCategory`,
  `Papers.arxiv_1408_1598.SmoothMan.instCartesianMonoidalCategory`,
  `Papers.arxiv_1408_1598.SmoothMan.pi`
* Remark 2.8: `Papers.arxiv_1408_1598.SmoothMan.ofEuclid`
* Definition 2.9: `Papers.arxiv_1408_1598.SmoothMan.tangentObj`,
  `Papers.arxiv_1408_1598.SmoothMan.tangentProj`,
  `Papers.arxiv_1408_1598.SmoothMan.tangent`,
  `Papers.arxiv_1408_1598.SmoothMan.tangentEuclidIso`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1408_1598

open scoped ContDiff Manifold
open CategoryTheory Limits MonoidalCategory BraidedCategory Bundle

/-! ### The category of smooth manifolds -/

/-- A `C^∞` real smooth manifold bundled with its model space, corner model, and atlas. -/
structure SmoothMan : Type 1 where
  /-- The underlying topological manifold carrier. -/
  carrier : Type
  /-- The topology on `carrier`. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The real normed vector space on which charts are modelled. -/
  modelSpace : Type
  /-- The normed additive commutative group structure on `modelSpace`. -/
  [normedAddCommGroup : NormedAddCommGroup modelSpace]
  /-- The real normed space structure on `modelSpace`. -/
  [normedSpace : NormedSpace ℝ modelSpace]
  /-- The model topological space (with boundary/corners) of the charts. -/
  model : Type
  /-- The topology on `model`. -/
  [topologicalSpaceModel : TopologicalSpace model]
  /-- The charted space structure of `carrier` over `model`. -/
  [chartedSpace : ChartedSpace model carrier]
  /-- The model with corners relating `model` to `modelSpace`. -/
  modelWithCorners : ModelWithCorners ℝ modelSpace model
  /-- The `C^∞` smooth manifold atlas structure on `carrier`. -/
  [isManifold : IsManifold modelWithCorners ∞ carrier]

attribute [scoped instance]
  SmoothMan.topologicalSpace SmoothMan.normedAddCommGroup SmoothMan.normedSpace
  SmoothMan.topologicalSpaceModel SmoothMan.chartedSpace SmoothMan.isManifold

namespace SmoothMan

/-- Every `C^∞` manifold in `SmoothMan` is in particular `C^1`. -/
instance instIsManifoldOne (M : SmoothMan) : IsManifold M.modelWithCorners 1 M.carrier :=
  IsManifold.of_le (n := ∞) (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

/-- A morphism in `SmoothMan` is a `C^∞` smooth map between the underlying manifolds. -/
@[ext]
structure Hom (M N : SmoothMan) : Type where
  /-- The underlying function between manifold carriers. -/
  toFun : M.carrier → N.carrier
  /-- Proof that `toFun` is smooth (`C^∞`). -/
  contMDiff : ContMDiff M.modelWithCorners N.modelWithCorners ∞ toFun

/-- Category structure on `SmoothMan` with smooth maps as morphisms. -/
instance instCategory : Category.{0, 1} SmoothMan where
  Hom M N := Hom M N
  id _ := ⟨id, contMDiff_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.contMDiff.comp f.contMDiff⟩

@[ext]
theorem hom_ext {M N : SmoothMan} {f g : M ⟶ N} (h : f.toFun = g.toFun) : f = g := Hom.ext h
@[simp] theorem id_toFun (M : SmoothMan) : (𝟙 M : M ⟶ M).toFun = id := rfl
@[simp] theorem comp_toFun {L M N : SmoothMan} (f : L ⟶ M) (g : M ⟶ N) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- Construct an object of `SmoothMan` from a smooth manifold `M` modelled on `I`. -/
abbrev of {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : SmoothMan := ⟨M, E, H, I⟩

/-- The one-point smooth manifold `PUnit`. -/
def punit : SmoothMan := of 𝓘(ℝ, PUnit) PUnit
/-- The `n`-dimensional Euclidean space `ℝ^n` as a smooth manifold. -/
def ofEuclid (n : ℕ) : SmoothMan := of (𝓡 n) (EuclideanSpace ℝ (Fin n))
/-- The real line `ℝ` as a smooth manifold. -/
def real : SmoothMan := of 𝓘(ℝ, ℝ) ℝ
/-- The unit circle `S¹` as a smooth manifold. -/
def circle : SmoothMan := of (𝓡 1) Circle

/-- The real line `ℝ` and the one-point manifold `PUnit` are distinct objects of `SmoothMan`. -/
theorem real_ne_punit : real ≠ punit := fun h ↦ by
  have hc : PUnit.{1} = ℝ := (congrArg carrier h).symm
  have : Finite ℝ := hc ▸ (inferInstance : Finite PUnit.{1})
  exact not_finite ℝ

/-- The canonical diffeomorphism between `ℝ` and `ℝ¹`. -/
def realIsoOfEuclidOne : real ≅ ofEuclid 1 :=
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  { hom := ⟨e, e.toContinuousLinearMap.contMDiff⟩
    inv := ⟨e.symm, e.symm.toContinuousLinearMap.contMDiff⟩
    hom_inv_id := by ext x; exact e.symm_apply_apply x
    inv_hom_id := by ext x; exact e.apply_symm_apply x }

/-- The unique morphism from any smooth manifold to `SmoothMan.punit`. -/
def toPUnit (M : SmoothMan) : M ⟶ punit := ⟨fun _ ↦ PUnit.unit, contMDiff_const⟩
/-- `SmoothMan.punit` is a terminal object in `SmoothMan`. -/
def isTerminalPUnit : IsTerminal punit := IsTerminal.ofUniqueHom toPUnit fun _ _ ↦ by ext _; rfl
@[simp] theorem toPUnit_toFun (M : SmoothMan) : (toPUnit M).toFun = fun _ ↦ PUnit.unit := rfl

/-- The binary product of two smooth manifolds. -/
def prod (M N : SmoothMan) : SmoothMan :=
  ⟨M.carrier × N.carrier, M.modelSpace × N.modelSpace, ModelProd M.model N.model,
   M.modelWithCorners.prod N.modelWithCorners⟩

/-- The 2-torus `S¹ × S¹` as a smooth manifold. -/
def torus : SmoothMan := prod circle circle
/-- First projection from a binary product of smooth manifolds. -/
def prodFst (M N : SmoothMan) : prod M N ⟶ M := ⟨_root_.Prod.fst, contMDiff_fst⟩
/-- Second projection from a binary product of smooth manifolds. -/
def prodSnd (M N : SmoothMan) : prod M N ⟶ N := ⟨_root_.Prod.snd, contMDiff_snd⟩
/-- Universal map into a binary product of smooth manifolds. -/
def prodLift {T M N : SmoothMan} (f : T ⟶ M) (g : T ⟶ N) : T ⟶ prod M N :=
  ⟨fun x ↦ (f.toFun x, g.toFun x), f.contMDiff.prodMk g.contMDiff⟩
/-- Product of two smooth maps. -/
def prodMap {M₁ M₂ N₁ N₂ : SmoothMan} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    prod M₁ N₁ ⟶ prod M₂ N₂ := ⟨_root_.Prod.map f.toFun g.toFun, f.contMDiff.prodMap g.contMDiff⟩

@[simp] theorem prodFst_toFun (M N : SmoothMan) : (prodFst M N).toFun = _root_.Prod.fst := rfl
@[simp] theorem prodSnd_toFun (M N : SmoothMan) : (prodSnd M N).toFun = _root_.Prod.snd := rfl
@[simp] theorem prodLift_toFun {T M N : SmoothMan} (f : T ⟶ M) (g : T ⟶ N) :
    (prodLift f g).toFun = fun x ↦ (f.toFun x, g.toFun x) := rfl
@[simp] theorem prodMap_toFun {M₁ M₂ N₁ N₂ : SmoothMan} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    (prodMap f g).toFun = _root_.Prod.map f.toFun g.toFun := rfl
@[reassoc (attr := simp)] theorem prodLift_fst {T M N : SmoothMan} (f : T ⟶ M) (g : T ⟶ N) :
    prodLift f g ≫ prodFst M N = f := rfl
@[reassoc (attr := simp)] theorem prodLift_snd {T M N : SmoothMan} (f : T ⟶ M) (g : T ⟶ N) :
    prodLift f g ≫ prodSnd M N = g := rfl
@[reassoc (attr := simp)] theorem prodMap_fst {M₁ M₂ N₁ N₂ : SmoothMan} (f : M₁ ⟶ M₂)
    (g : N₁ ⟶ N₂) : prodMap f g ≫ prodFst M₂ N₂ = prodFst M₁ N₁ ≫ f := rfl
@[reassoc (attr := simp)] theorem prodMap_snd {M₁ M₂ N₁ N₂ : SmoothMan} (f : M₁ ⟶ M₂)
    (g : N₁ ⟶ N₂) : prodMap f g ≫ prodSnd M₂ N₂ = prodSnd M₁ N₁ ≫ g := rfl
@[simp] theorem prodMap_id (M N : SmoothMan) : prodMap (𝟙 M) (𝟙 N) = 𝟙 (prod M N) := by
  ext x; rfl
@[reassoc, simp] theorem prodMap_comp {M₁ M₂ M₃ N₁ N₂ N₃ : SmoothMan} (f₁ : M₁ ⟶ M₂)
    (f₂ : M₂ ⟶ M₃) (g₁ : N₁ ⟶ N₂) (g₂ : N₂ ⟶ N₃) :
    prodMap f₁ g₁ ≫ prodMap f₂ g₂ = prodMap (f₁ ≫ f₂) (g₁ ≫ g₂) := rfl

/-- Two morphisms into `SmoothMan.prod M N` agree iff their projections agree. -/
theorem prod_hom_ext {T M N : SmoothMan} {f g : T ⟶ prod M N}
    (hfst : f ≫ prodFst M N = g ≫ prodFst M N)
    (hsnd : f ≫ prodSnd M N = g ≫ prodSnd M N) : f = g := by
  ext x; exact Prod.ext (congr_fun (congrArg Hom.toFun hfst) x)
    (congr_fun (congrArg Hom.toFun hsnd) x)
/-- The binary fan `(prodFst M N, prodSnd M N)` is a categorical product cone in `SmoothMan`. -/
def isLimitProd (M N : SmoothMan) : IsLimit (BinaryFan.mk (prodFst M N) (prodSnd M N)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ _ _ h₁ h₂ ↦ prod_hom_ext h₁ h₂
/-- Cartesian monoidal structure on `SmoothMan` with chosen unit `punit` and tensor `prod`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory SmoothMan :=
  .ofChosenFiniteProducts ⟨_, isTerminalPUnit⟩ fun M N ↦ ⟨_, isLimitProd M N⟩
/-- Braided monoidal structure on `SmoothMan` induced by its Cartesian product. -/
instance instBraidedCategory : BraidedCategory SmoothMan := .ofCartesianMonoidalCategory
@[simp] theorem tensorObj_eq (M N : SmoothMan) : M ⊗ N = prod M N := rfl
@[simp] theorem tensorUnit_eq : (𝟙_ SmoothMan) = punit := rfl
@[simp] theorem fst_toFun (M N : SmoothMan) :
    (CartesianMonoidalCategory.fst M N).toFun = _root_.Prod.fst := rfl
@[simp] theorem snd_toFun (M N : SmoothMan) :
    (CartesianMonoidalCategory.snd M N).toFun = _root_.Prod.snd := rfl
@[simp] theorem lift_toFun {T M N : SmoothMan} (f : T ⟶ M) (g : T ⟶ N) :
    (CartesianMonoidalCategory.lift f g).toFun = fun x ↦ (f.toFun x, g.toFun x) := rfl
/-- The monoidal tensor of morphisms in `SmoothMan` coincides with `SmoothMan.prodMap`. -/
theorem tensorHom_eq_prodMap {M₁ M₂ N₁ N₂ : SmoothMan} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    f ⊗ₘ g = prodMap f g := rfl
@[simp] theorem tensorHom_toFun {M₁ M₂ N₁ N₂ : SmoothMan} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    (f ⊗ₘ g).toFun = _root_.Prod.map f.toFun g.toFun := rfl
@[simp] theorem whiskerLeft_toFun (M : SmoothMan) {N₁ N₂ : SmoothMan} (g : N₁ ⟶ N₂) :
    (M ◁ g).toFun = _root_.Prod.map id g.toFun := rfl
@[simp] theorem whiskerRight_toFun {M₁ M₂ : SmoothMan} (f : M₁ ⟶ M₂) (N : SmoothMan) :
    (f ▷ N).toFun = _root_.Prod.map f.toFun id := rfl
@[simp] theorem braiding_hom_toFun (M N : SmoothMan) :
    (β_ M N).hom.toFun = _root_.Prod.swap := rfl
@[simp] theorem braiding_inv_toFun (M N : SmoothMan) :
    (β_ M N).inv.toFun = _root_.Prod.swap := rfl
@[simp] theorem associator_hom_toFun (L M N : SmoothMan) :
    (α_ L M N).hom.toFun = fun p ↦ (p.1.1, (p.1.2, p.2)) := rfl
@[simp] theorem associator_inv_toFun (L M N : SmoothMan) :
    (α_ L M N).inv.toFun = fun p ↦ ((p.1, p.2.1), p.2.2) := rfl
@[simp] theorem leftUnitor_hom_toFun (M : SmoothMan) : (λ_ M).hom.toFun = _root_.Prod.snd := rfl
@[simp] theorem leftUnitor_inv_toFun (M : SmoothMan) :
    (λ_ M).inv.toFun = fun x ↦ (PUnit.unit, x) := rfl
@[simp] theorem rightUnitor_hom_toFun (M : SmoothMan) : (ρ_ M).hom.toFun = _root_.Prod.fst := rfl
@[simp] theorem rightUnitor_inv_toFun (M : SmoothMan) :
    (ρ_ M).inv.toFun = fun x ↦ (x, PUnit.unit) := rfl

/-- Finite indexed product of smooth manifolds, modelled on `ModelWithCorners.pi`. -/
def pi {I : Type} [Fintype I] (M : I → SmoothMan) : SmoothMan :=
  ⟨∀ i, (M i).carrier, ∀ i, (M i).modelSpace, ModelPi (fun i ↦ (M i).model),
   ModelWithCorners.pi (fun i ↦ (M i).modelWithCorners)⟩
/-- Coordinate projection out of a finite product of smooth manifolds. -/
def piProj {I : Type} [Fintype I] (M : I → SmoothMan) (i : I) : pi M ⟶ M i :=
  ⟨fun x ↦ x i, contMDiff_apply⟩
/-- Universal map into a finite product of smooth manifolds. -/
def piLift {I : Type} [Fintype I] {T : SmoothMan} {M : I → SmoothMan} (f : ∀ i, T ⟶ M i) :
    T ⟶ pi M := ⟨fun x i ↦ (f i).toFun x, contMDiff_pi_iff.2 fun i ↦ (f i).contMDiff⟩
/-- Indexed product of a family of smooth maps. -/
def piMap {I : Type} [Fintype I] {M N : I → SmoothMan} (f : ∀ i, M i ⟶ N i) : pi M ⟶ pi N :=
  ⟨Pi.map (fun i ↦ (f i).toFun), ContMDiff.piMap fun i ↦ (f i).contMDiff⟩
@[simp] theorem piProj_toFun {I : Type} [Fintype I] (M : I → SmoothMan) (i : I) :
    (piProj M i).toFun = fun x ↦ x i := rfl
@[simp] theorem piLift_toFun {I : Type} [Fintype I] {T : SmoothMan} {M : I → SmoothMan}
    (f : ∀ i, T ⟶ M i) : (piLift f).toFun = fun x i ↦ (f i).toFun x := rfl
@[simp] theorem piMap_toFun {I : Type} [Fintype I] {M N : I → SmoothMan} (f : ∀ i, M i ⟶ N i) :
    (piMap f).toFun = Pi.map (fun i ↦ (f i).toFun) := rfl
@[reassoc (attr := simp)] theorem piLift_comp_piProj {I : Type} [Fintype I] {T : SmoothMan}
    {M : I → SmoothMan} (f : ∀ i, T ⟶ M i) (i : I) : piLift f ≫ piProj M i = f i := rfl
@[reassoc (attr := simp)] theorem piMap_comp_piProj {I : Type} [Fintype I] {M N : I → SmoothMan}
    (f : ∀ i, M i ⟶ N i) (i : I) : piMap f ≫ piProj N i = piProj M i ≫ f i := rfl
/-- Two morphisms into `SmoothMan.pi M` agree iff all their projections agree. -/
theorem pi_hom_ext {I : Type} [Fintype I] {T : SmoothMan} {M : I → SmoothMan}
    {f g : T ⟶ pi M} (h : ∀ i, f ≫ piProj M i = g ≫ piProj M i) : f = g := by
  ext x; funext i; exact congr_fun (congrArg Hom.toFun (h i)) x
/-- The fan `(pi M, piProj M)` is a categorical product cone in `SmoothMan`. -/
def isLimitPi {I : Type} [Fintype I] (M : I → SmoothMan) : IsLimit (Fan.mk (pi M) (piProj M)) :=
  Fan.IsLimit.mk _ (fun s ↦ piLift fun i ↦ s.proj i) (fun _ _ ↦ rfl) fun _ _ w ↦ pi_hom_ext w
/-- Canonical isomorphism between the categorical finite product `∏ᶜ M` and `SmoothMan.pi M`. -/
def piIso {I : Type} [Fintype I] (M : I → SmoothMan) : (∏ᶜ M) ≅ pi M :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (isLimitPi M)

@[reassoc (attr := simp)] theorem piIso_hom_comp_piProj {I : Type} [Fintype I] (M : I → SmoothMan)
    (i : I) : (piIso M).hom ≫ piProj M i = Limits.Pi.π M i :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (isLimitPi M) ⟨i⟩
@[reassoc (attr := simp)] theorem piIso_inv_comp_π {I : Type} [Fintype I] (M : I → SmoothMan)
    (i : I) : (piIso M).inv ≫ Limits.Pi.π M i = piProj M i :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _) (isLimitPi M) ⟨i⟩
/-- The inverse of `SmoothMan.piIso` is `Limits.Pi.lift` of the projections `piProj`. -/
theorem piIso_inv_eq_lift {I : Type} [Fintype I] (M : I → SmoothMan) :
    (piIso M).inv = Limits.Pi.lift (piProj M) := by ext i; simp

/-! ### The tangent bundle functor on `SmoothMan` -/

/-- The tangent bundle `TM` of a smooth manifold `M`, as an object of `SmoothMan`. -/
def tangentObj (M : SmoothMan) : SmoothMan :=
  ⟨TangentBundle M.modelWithCorners M.carrier, M.modelSpace × M.modelSpace,
   ModelProd M.model M.modelSpace, M.modelWithCorners.tangent⟩

/-- Smoothness of the bundle projection `TM → M`. -/
theorem contMDiff_tangentProj_aux (E H M : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] :
    ContMDiff I.tangent I ∞ (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
  contMDiff_proj (TangentSpace I)

/-- The canonical bundle projection `TM ⟶ M`. -/
def tangentProj (M : SmoothMan) : M.tangentObj ⟶ M :=
  ⟨Bundle.TotalSpace.proj,
   contMDiff_tangentProj_aux M.modelSpace M.model M.carrier M.modelWithCorners⟩

/-- The induced tangent map `Tf : TM ⟶ TN` of a smooth map `f : M ⟶ N`. -/
def tangentMap {M N : SmoothMan} (f : M ⟶ N) : M.tangentObj ⟶ N.tangentObj :=
  ⟨_root_.tangentMap M.modelWithCorners N.modelWithCorners f.toFun,
   f.contMDiff.contMDiff_tangentMap le_rfl⟩

@[simp] theorem tangentProj_toFun (M : SmoothMan) :
    (tangentProj M).toFun = Bundle.TotalSpace.proj := rfl
@[simp] theorem tangentMap_toFun {M N : SmoothMan} (f : M ⟶ N) :
    (tangentMap f).toFun = _root_.tangentMap M.modelWithCorners N.modelWithCorners f.toFun := rfl
@[reassoc (attr := simp)] theorem tangentMap_comp_proj {M N : SmoothMan} (f : M ⟶ N) :
    tangentMap f ≫ tangentProj N = tangentProj M ≫ f := rfl

@[simp] theorem tangentMap_id (M : SmoothMan) : tangentMap (𝟙 M) = 𝟙 M.tangentObj := by
  ext p; exact congr_fun _root_.tangentMap_id p
@[reassoc, simp] theorem tangentMap_comp {L M N : SmoothMan} (f : L ⟶ M) (g : M ⟶ N) :
    tangentMap (f ≫ g) = tangentMap f ≫ tangentMap g := by
  ext p
  exact congr_fun (_root_.tangentMap_comp (g.contMDiff.mdifferentiable (by simp))
    (f.contMDiff.mdifferentiable (by simp))) p
/-- The tangent bundle functor `T : SmoothMan ⥤ SmoothMan`. -/
def tangent : SmoothMan ⥤ SmoothMan :=
  { obj := tangentObj, map := tangentMap, map_id := tangentMap_id, map_comp := tangentMap_comp }
@[simp] theorem tangent_obj (M : SmoothMan) : tangent.obj M = M.tangentObj := rfl
@[simp] theorem tangent_map {M N : SmoothMan} (f : M ⟶ N) : tangent.map f = tangentMap f := rfl
/-- The canonical isomorphism `T(*) ≅ *` for the one-point manifold. -/
def tangentPUnitIso : punit.tangentObj ≅ punit :=
  { hom := tangentProj punit, inv := ⟨fun _ ↦ ⟨PUnit.unit, PUnit.unit⟩, contMDiff_const⟩
    hom_inv_id := by ext ⟨⟨⟩, ⟨⟩⟩; rfl, inv_hom_id := by ext ⟨⟩; rfl }
/-- The canonical isomorphism `T(M × N) ≅ TM × TN` of smooth manifolds. -/
def tangentProdIso (M N : SmoothMan) : (prod M N).tangentObj ≅ prod M.tangentObj N.tangentObj :=
  let e := equivTangentBundleProd M.modelWithCorners M.carrier N.modelWithCorners N.carrier
  { hom := ⟨e, contMDiff_equivTangentBundleProd⟩
    inv := ⟨e.symm, contMDiff_equivTangentBundleProd_symm⟩
    hom_inv_id := by ext p; exact e.symm_apply_apply p
    inv_hom_id := by ext p; exact e.apply_symm_apply p }

@[simp] theorem tangentProdIso_hom_toFun (M N : SmoothMan) :
    (tangentProdIso M N).hom.toFun =
      equivTangentBundleProd M.modelWithCorners M.carrier N.modelWithCorners N.carrier := rfl
@[simp] theorem tangentProdIso_inv_toFun (M N : SmoothMan) :
    (tangentProdIso M N).inv.toFun =
      (equivTangentBundleProd M.modelWithCorners M.carrier N.modelWithCorners N.carrier).symm :=
  rfl
@[reassoc (attr := simp)] theorem tangentProdIso_hom_comp_fst (M N : SmoothMan) :
    (tangentProdIso M N).hom ≫ prodFst M.tangentObj N.tangentObj = tangentMap (prodFst M N) := by
  ext p
  exact (tangentMap_prodFst (I := M.modelWithCorners) (I' := N.modelWithCorners) (p := p)).symm
@[reassoc (attr := simp)] theorem tangentProdIso_hom_comp_snd (M N : SmoothMan) :
    (tangentProdIso M N).hom ≫ prodSnd M.tangentObj N.tangentObj = tangentMap (prodSnd M N) := by
  ext p
  exact (tangentMap_prodSnd (I := M.modelWithCorners) (I' := N.modelWithCorners) (p := p)).symm
@[reassoc (attr := simp)] theorem tangentProdIso_inv_comp_tangentMap_fst (M N : SmoothMan) :
    (tangentProdIso M N).inv ≫ tangentMap (prodFst M N) = prodFst M.tangentObj N.tangentObj := by
  rw [Iso.inv_comp_eq, tangentProdIso_hom_comp_fst]
@[reassoc (attr := simp)] theorem tangentProdIso_inv_comp_tangentMap_snd (M N : SmoothMan) :
    (tangentProdIso M N).inv ≫ tangentMap (prodSnd M N) = prodSnd M.tangentObj N.tangentObj := by
  rw [Iso.inv_comp_eq, tangentProdIso_hom_comp_snd]
@[reassoc (attr := simp)] theorem tangentProdIso_hom_comp_proj (M N : SmoothMan) :
    (tangentProdIso M N).hom ≫ prodMap (tangentProj M) (tangentProj N) =
      tangentProj (prod M N) := rfl
@[reassoc (attr := simp)] theorem tangentProdIso_inv_comp_proj (M N : SmoothMan) :
    (tangentProdIso M N).inv ≫ tangentProj (prod M N) =
      prodMap (tangentProj M) (tangentProj N) := rfl

private theorem tangentMap_prodMap_apply {M₁ M₂ N₁ N₂ : SmoothMan} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂)
    (x : M₁.carrier) (y : N₁.carrier) (vx : M₁.modelSpace) (vy : N₁.modelSpace) :
    _root_.tangentMap (M₁.modelWithCorners.prod N₁.modelWithCorners)
      (M₂.modelWithCorners.prod N₂.modelWithCorners) (_root_.Prod.map f.toFun g.toFun)
      ⟨(x, y), (vx, vy)⟩ =
    ⟨(f.toFun x, g.toFun y),
     ((_root_.tangentMap M₁.modelWithCorners M₂.modelWithCorners f.toFun ⟨x, vx⟩).2,
      (_root_.tangentMap N₁.modelWithCorners N₂.modelWithCorners g.toFun ⟨y, vy⟩).2)⟩ := by
  simp only [_root_.tangentMap]
  rw [mfderiv_prodMap (f.contMDiff.mdifferentiable (by simp) x)
    (g.contMDiff.mdifferentiable (by simp) y)]
  rfl

/-- Naturality of `SmoothMan.tangentProdIso` with respect to product maps. -/
@[reassoc] theorem tangentProdIso_hom_naturality {M₁ M₂ N₁ N₂ : SmoothMan} (f : M₁ ⟶ M₂)
    (g : N₁ ⟶ N₂) :
    tangentMap (prodMap f g) ≫ (tangentProdIso M₂ N₂).hom =
      (tangentProdIso M₁ N₁).hom ≫ prodMap (tangentMap f) (tangentMap g) := by
  ext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩
  change equivTangentBundleProd _ _ _ _ (_root_.tangentMap (M₁.modelWithCorners.prod
      N₁.modelWithCorners) (M₂.modelWithCorners.prod N₂.modelWithCorners)
      (_root_.Prod.map f.toFun g.toFun) ⟨(x, y), (vx, vy)⟩) = _
  rw [tangentMap_prodMap_apply]; rfl
/-- Naturality of `(SmoothMan.tangentProdIso _ _).inv` with respect to product maps. -/
@[reassoc] theorem tangentProdIso_inv_naturality {M₁ M₂ N₁ N₂ : SmoothMan} (f : M₁ ⟶ M₂)
    (g : N₁ ⟶ N₂) :
    prodMap (tangentMap f) (tangentMap g) ≫ (tangentProdIso M₂ N₂).inv =
      (tangentProdIso M₁ N₁).inv ≫ tangentMap (prodMap f g) := by
  rw [Iso.comp_inv_eq, Category.assoc, tangentProdIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- Canonical equivalence between `T(∏ M_i)` and `∏ T(M_i)`. -/
def equivTangentBundlePi {I : Type} [Fintype I] (M : I → SmoothMan) :
    TangentBundle (ModelWithCorners.pi fun i ↦ (M i).modelWithCorners) (∀ i, (M i).carrier) ≃
      ∀ i, TangentBundle (M i).modelWithCorners (M i).carrier where
  toFun p i := ⟨p.1 i, p.2 i⟩
  invFun q := ⟨fun i ↦ (q i).1, fun i ↦ (q i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem equivTangentBundlePi_apply_eq_tangentMap {I : Type} [Fintype I]
    (M : I → SmoothMan)
    (p : TangentBundle (ModelWithCorners.pi fun i ↦ (M i).modelWithCorners) (∀ i, (M i).carrier))
    (i : I) :
    equivTangentBundlePi M p i =
      _root_.tangentMap (ModelWithCorners.pi fun j ↦ (M j).modelWithCorners)
        (M i).modelWithCorners (fun x ↦ x i) p := by
  simp only [equivTangentBundlePi, _root_.tangentMap, TauCeti.mfderiv_apply]
  rfl

/-- Smoothness of the forward equivalence `T(∏ M_i) → ∏ T(M_i)`. -/
theorem contMDiff_equivTangentBundlePi {I : Type} [Fintype I] (M : I → SmoothMan) :
    ContMDiff (ModelWithCorners.pi fun i ↦ (M i).modelWithCorners).tangent
      (ModelWithCorners.pi fun i ↦ (M i).modelWithCorners.tangent) ∞
      (equivTangentBundlePi M) := by
  refine contMDiff_pi_iff.2 fun i ↦ ?_
  have heq : (fun p ↦ equivTangentBundlePi M p i) =
      _root_.tangentMap (ModelWithCorners.pi fun j ↦ (M j).modelWithCorners)
        (M i).modelWithCorners (fun x ↦ x i) :=
    funext fun p ↦ equivTangentBundlePi_apply_eq_tangentMap M p i
  rw [heq]
  exact (contMDiff_apply (i := i)).contMDiff_tangentMap le_rfl

/-- Smoothness of the inverse equivalence `∏ T(M_i) → T(∏ M_i)`. -/
theorem contMDiff_equivTangentBundlePi_symm {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {H : ι → Type*} [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners ℝ (E i) (H i)}
    {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
    [∀ i, IsManifold (I i) 1 (M i)] :
    ContMDiff (ModelWithCorners.pi fun i ↦ (I i).tangent) (ModelWithCorners.pi I).tangent ∞
      (fun q : ∀ i, TangentBundle (I i) (M i) ↦
        (⟨fun i ↦ (q i).1, fun i ↦ (q i).2⟩ :
          TangentBundle (ModelWithCorners.pi I) (∀ i, M i))) := by
  intro q₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_pi_iff.2 fun i ↦
      (contMDiffAt_proj (TangentSpace (I i))).comp q₀ contMDiffAt_apply,
    contMDiffAt_pi_module_iff.2 fun i ↦ ?_⟩
  have happly : ContMDiffAt (ModelWithCorners.pi fun j ↦ (I j).tangent) ((I i).prod 𝓘(ℝ, E i)) ∞
      (fun q : ∀ j, TangentBundle (I j) (M j) ↦ q i) q₀ := contMDiffAt_apply
  refine (Bundle.contMDiffAt_totalSpace_iff.1 happly).2.congr_of_eventuallyEq ?_
  have hchart : ∀ᶠ q in nhds q₀, ∀ j, (q j).1 ∈ (chartAt (H j) (q₀ j).1).source :=
    Filter.eventually_all.2 fun j ↦
      ((FiberBundle.continuous_proj (E j) (TangentSpace (I j))).continuousAt.comp
        (continuous_apply j).continuousAt).preimage_mem_nhds
          (chart_source_mem_nhds (H j) (q₀ j).1)
  filter_upwards [hchart] with q hq
  let x₀ : ∀ j, M j := fun j ↦ (q₀ j).1
  let x : ∀ j, M j := fun j ↦ (q j).1
  let φ : ∀ j, E j → E j := fun j y ↦
    extChartAt (I j) (x₀ j) ((extChartAt (I j) (x j)).symm y)
  let L : ∀ j, E j →L[ℝ] E j := fun j ↦ tangentCoordChange (I j) (x j) (x₀ j) (x j)
  have hPhi : HasFDerivWithinAt (fun v : ∀ j, E j ↦ fun j ↦ φ j (v j))
      (ContinuousLinearMap.pi fun j ↦ (L j).comp (ContinuousLinearMap.proj j))
      (Set.range (ModelWithCorners.pi I)) (extChartAt (ModelWithCorners.pi I) x x) := by
    refine hasFDerivWithinAt_pi.2 fun j ↦ ?_
    have hmem : x j ∈ (extChartAt (I j) (x j)).source ∩ (extChartAt (I j) (x₀ j)).source :=
      ⟨mem_extChartAt_source (x j), by simpa [extChartAt_source] using hq j⟩
    have hmaps : Set.MapsTo (fun v : ∀ k, E k ↦ v j)
        (Set.range (ModelWithCorners.pi I)) (Set.range (I j)) := by
      rintro v ⟨y, rfl⟩; exact ⟨y j, rfl⟩
    have hj : HasFDerivWithinAt (φ j) (L j) (Set.range (I j))
        (extChartAt (ModelWithCorners.pi I) x x j) := by
      rw [TauCeti.extChartAt_pi_apply]; exact hasFDerivWithinAt_tangentCoordChange hmem
    exact hj.comp (extChartAt (ModelWithCorners.pi I) x x) (hasFDerivWithinAt_apply j _ _) hmaps
  have hU : UniqueDiffWithinAt ℝ (Set.range (ModelWithCorners.pi I))
      (extChartAt (ModelWithCorners.pi I) x x) := by
    rw [extChartAt_coe]; exact ModelWithCorners.uniqueDiffWithinAt_image (ModelWithCorners.pi I)
  have hcomp :
      extChartAt (ModelWithCorners.pi I) x₀ ∘ (extChartAt (ModelWithCorners.pi I) x).symm =
        fun v j ↦ φ j (v j) := funext fun _ ↦ rfl
  have hfderiv : fderivWithin ℝ
      (extChartAt (ModelWithCorners.pi I) x₀ ∘ (extChartAt (ModelWithCorners.pi I) x).symm)
      (Set.range (ModelWithCorners.pi I)) (extChartAt (ModelWithCorners.pi I) x x) =
      ContinuousLinearMap.pi fun j ↦ (L j).comp (ContinuousLinearMap.proj j) := by
    rw [← hPhi.fderivWithin hU]
    exact fderivWithin_congr (fun v _ ↦ congr_fun hcomp v) (congr_fun hcomp _)
  change fderivWithin ℝ
      (extChartAt (ModelWithCorners.pi I) x₀ ∘ (extChartAt (ModelWithCorners.pi I) x).symm)
      (Set.range (ModelWithCorners.pi I)) (extChartAt (ModelWithCorners.pi I) x x)
      (fun j ↦ (q j).2) i = L i (q i).2
  rw [hfderiv]; rfl

/-- The canonical isomorphism `T(∏_{i} M_i) ≅ ∏_{i} T(M_i)` of smooth manifolds. -/
def tangentPiIso {I : Type} [Fintype I] (M : I → SmoothMan) :
    (pi M).tangentObj ≅ pi (fun i ↦ (M i).tangentObj) where
  hom := ⟨equivTangentBundlePi M, contMDiff_equivTangentBundlePi M⟩
  inv := ⟨(equivTangentBundlePi M).symm, contMDiff_equivTangentBundlePi_symm⟩
  hom_inv_id := by ext p; rfl
  inv_hom_id := by ext q; rfl

@[simp] theorem tangentPiIso_hom_toFun {I : Type} [Fintype I] (M : I → SmoothMan)
    (p : (pi M).tangentObj.carrier) (i : I) :
    (tangentPiIso M).hom.toFun p i = ⟨p.1 i, p.2 i⟩ := rfl
@[simp] theorem tangentPiIso_inv_toFun {I : Type} [Fintype I] (M : I → SmoothMan)
    (q : (pi fun i ↦ (M i).tangentObj).carrier) :
    (tangentPiIso M).inv.toFun q = ⟨fun i ↦ (q i).1, fun i ↦ (q i).2⟩ := rfl
@[reassoc (attr := simp)] theorem tangentPiIso_hom_comp_piProj {I : Type} [Fintype I]
    (M : I → SmoothMan) (i : I) :
    (tangentPiIso M).hom ≫ piProj (fun j ↦ (M j).tangentObj) i = tangentMap (piProj M i) := by
  ext p; exact equivTangentBundlePi_apply_eq_tangentMap M p i
@[reassoc (attr := simp)] theorem tangentPiIso_inv_comp_tangentMap_piProj {I : Type} [Fintype I]
    (M : I → SmoothMan) (i : I) :
    (tangentPiIso M).inv ≫ tangentMap (piProj M i) = piProj (fun j ↦ (M j).tangentObj) i := by
  rw [Iso.inv_comp_eq, tangentPiIso_hom_comp_piProj]
@[reassoc (attr := simp)] theorem tangentPiIso_hom_comp_proj {I : Type} [Fintype I]
    (M : I → SmoothMan) :
    (tangentPiIso M).hom ≫ piMap (fun i ↦ tangentProj (M i)) = tangentProj (pi M) := rfl
@[reassoc (attr := simp)] theorem tangentPiIso_inv_comp_proj {I : Type} [Fintype I]
    (M : I → SmoothMan) :
    (tangentPiIso M).inv ≫ tangentProj (pi M) = piMap (fun i ↦ tangentProj (M i)) := rfl
/-- Naturality of `SmoothMan.tangentPiIso` with respect to indexed product maps. -/
@[reassoc] theorem tangentPiIso_hom_naturality {I : Type} [Fintype I] {M N : I → SmoothMan}
    (f : ∀ i, M i ⟶ N i) :
    tangentMap (piMap f) ≫ (tangentPiIso N).hom =
      (tangentPiIso M).hom ≫ piMap (fun i ↦ tangentMap (f i)) := by
  apply pi_hom_ext; intro i
  rw [Category.assoc, tangentPiIso_hom_comp_piProj, Category.assoc, piMap_comp_piProj,
    ← tangentMap_comp, piMap_comp_piProj, tangentMap_comp, ← tangentPiIso_hom_comp_piProj_assoc]
/-- Naturality of `(SmoothMan.tangentPiIso _).inv` with respect to indexed product maps. -/
@[reassoc] theorem tangentPiIso_inv_naturality {I : Type} [Fintype I] {M N : I → SmoothMan}
    (f : ∀ i, M i ⟶ N i) :
    piMap (fun i ↦ tangentMap (f i)) ≫ (tangentPiIso N).inv =
      (tangentPiIso M).inv ≫ tangentMap (piMap f) := by
  rw [Iso.comp_inv_eq, Category.assoc, tangentPiIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- The tangent bundle functor `SmoothMan.tangent` preserves all finite products. -/
instance instPreservesFiniteProductsTangent : PreservesFiniteProducts SmoothMan.tangent := by
  have : PreservesLimit (Functor.empty.{0} SmoothMan) SmoothMan.tangent :=
    preservesTerminal_of_iso SmoothMan.tangent
      (SmoothMan.tangent.mapIso (terminalIsoIsTerminal isTerminalPUnit) ≪≫
        tangentPUnitIso ≪≫ (terminalIsoIsTerminal isTerminalPUnit).symm)
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) SmoothMan.tangent :=
    preservesLimitsOfShape_pempty_of_preservesTerminal SmoothMan.tangent
  have hprod : ∀ M N : SmoothMan,
      IsIso (CartesianMonoidalCategory.prodComparison SmoothMan.tangent M N) := by
    intro M N
    have heq : CartesianMonoidalCategory.prodComparison SmoothMan.tangent M N =
        (tangentProdIso M N).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.prodComparison_fst]
        exact (tangentProdIso_hom_comp_fst M N).symm
      · rw [CartesianMonoidalCategory.prodComparison_snd]
        exact (tangentProdIso_hom_comp_snd M N).symm
    rw [heq]; exact Iso.isIso_hom (tangentProdIso M N)
  have : PreservesLimitsOfShape (Discrete WalkingPair) SmoothMan.tangent :=
    CartesianMonoidalCategory.preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison
      SmoothMan.tangent
  exact Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal SmoothMan.tangent

/-- The tangent bundle functor is braided (hence monoidal) for the Cartesian product. -/
instance instBraidedTangent : SmoothMan.tangent.Braided := .ofChosenFiniteProducts _

/-- Smoothness of `T(ℝ^n) → ℝ^n × ℝ^n`. -/
theorem contMDiff_tangentEuclidIso_hom (n : ℕ) :
    ContMDiff (𝓡 n).tangent ((𝓡 n).prod (𝓡 n)) ∞
      (fun p : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n)) ↦ (p.1, p.2)) :=
  (contMDiff_prod_iff _).2 ⟨contMDiff_proj (TangentSpace (𝓡 n)),
    contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin n)) (𝓡 n)⟩
/-- Smoothness of `ℝ^n × ℝ^n → T(ℝ^n)`. -/
theorem contMDiff_tangentEuclidIso_inv (n : ℕ) :
    ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n).tangent ∞
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (⟨p.1, p.2⟩ : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n)))) := by
  intro p₀; rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_fst, ?_⟩
  refine contMDiffAt_snd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  exact congrArg _root_.Prod.snd (trivializationAt_model_space_apply (I := 𝓡 n) ⟨p.1, p.2⟩ p₀.1)
/-- Canonical diffeomorphism `T(ℝ^n) ≅ ℝ^n × ℝ^n` for Euclidean spaces. -/
def tangentEuclidIso (n : ℕ) : (ofEuclid n).tangentObj ≅ prod (ofEuclid n) (ofEuclid n) :=
  { hom := ⟨fun p ↦ (p.1, p.2), contMDiff_tangentEuclidIso_hom n⟩
    inv := ⟨fun p ↦ ⟨p.1, p.2⟩, contMDiff_tangentEuclidIso_inv n⟩
    hom_inv_id := by ext p; rfl, inv_hom_id := by ext p; rfl }
@[simp] theorem tangentEuclidIso_hom_toFun (n : ℕ) (p : (ofEuclid n).tangentObj.carrier) :
    (tangentEuclidIso n).hom.toFun p = (p.1, p.2) := rfl
@[simp] theorem tangentEuclidIso_inv_toFun (n : ℕ)
    (p : (prod (ofEuclid n) (ofEuclid n)).carrier) :
    (tangentEuclidIso n).inv.toFun p = ⟨p.1, p.2⟩ := rfl
@[reassoc (attr := simp)] theorem tangentEuclidIso_hom_comp_fst (n : ℕ) :
    (tangentEuclidIso n).hom ≫ prodFst (ofEuclid n) (ofEuclid n) = tangentProj (ofEuclid n) := rfl

end SmoothMan

end Papers.arxiv_1408_1598
