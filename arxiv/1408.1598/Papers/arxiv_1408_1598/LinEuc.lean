module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_1408_1598.SmoothManifolds

/-!
# Finite-dimensional Euclidean spaces and linear maps

This module constructs the category `LinEuc` of finite-dimensional real Euclidean spaces `ℝ^n` and
`ℝ`-linear maps, equips it with its preadditive, Cartesian monoidal, braided (symmetric) monoidal,
finite-product, `2 × 2` block-morphism, and standard-coordinate matrix structures, and establishes
its faithful finite-product-preserving inclusion `linToMan : LinEuc ⥤ SmoothMan` for the
formalization of `arXiv:1408.1598` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1408_1598.LinEuc`, `Papers.arxiv_1408_1598.LinEuc.space`,
  `Papers.arxiv_1408_1598.LinEuc.Hom`, `Papers.arxiv_1408_1598.LinEuc.instCategory`:
  finite-dimensional real Euclidean spaces and `ℝ`-linear maps.
* `Papers.arxiv_1408_1598.LinEuc.instAddCommGroupHom`,
  `Papers.arxiv_1408_1598.LinEuc.instModuleHom`,
  `Papers.arxiv_1408_1598.LinEuc.instPreadditive`: additive and `ℝ`-linear hom-space structure.
* `Papers.arxiv_1408_1598.LinEuc.toMatrix`, `Papers.arxiv_1408_1598.LinEuc.ofMatrix`:
  standard-coordinate matrix representation of morphisms in `LinEuc`.
* `Papers.arxiv_1408_1598.LinEuc.zero`, `Papers.arxiv_1408_1598.LinEuc.prod`,
  `Papers.arxiv_1408_1598.LinEuc.instCartesianMonoidalCategory`,
  `Papers.arxiv_1408_1598.LinEuc.instBraidedCategory`,
  `Papers.arxiv_1408_1598.LinEuc.blockHom`, `Papers.arxiv_1408_1598.LinEuc.pi`,
  `Papers.arxiv_1408_1598.LinEuc.piIso`: terminal object, binary products, `2 × 2` block
  morphisms, and finite indexed products in `LinEuc`.
* `Papers.arxiv_1408_1598.linToMan`, `Papers.arxiv_1408_1598.instFaithfulLinToMan`,
  `Papers.arxiv_1408_1598.linToManZeroIso`, `Papers.arxiv_1408_1598.linToManProdIso`,
  `Papers.arxiv_1408_1598.linToManPiIso`,
  `Papers.arxiv_1408_1598.instPreservesFiniteProductsLinToMan`,
  `Papers.arxiv_1408_1598.instBraidedLinToMan`: faithful finite-product-preserving inclusion
  `LinEuc ⥤ SmoothMan`.

## Source correspondence

* Remark 2.8: `Papers.arxiv_1408_1598.LinEuc`, `Papers.arxiv_1408_1598.linToMan`,
  `Papers.arxiv_1408_1598.instFaithfulLinToMan`,
  `Papers.arxiv_1408_1598.instPreservesFiniteProductsLinToMan`
* Definition 5.1, Eq. (12): `Papers.arxiv_1408_1598.LinEuc.blockHom`,
  `Papers.arxiv_1408_1598.LinEuc.eq_blockHom`, `Papers.arxiv_1408_1598.LinEuc.toMatrix`,
  `Papers.arxiv_1408_1598.LinEuc.ofMatrix`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1408_1598

open scoped ContDiff Manifold
open CategoryTheory Limits MonoidalCategory BraidedCategory

/-! ### The category of Euclidean spaces and linear maps -/

/-- An object of the category `LinEuc` of finite-dimensional real Euclidean spaces, specified by
dimension. -/
@[ext]
structure LinEuc : Type where
  /-- Dimension `n` of the Euclidean space `ℝ^n`. -/
  dim : ℕ

namespace LinEuc

/-- The underlying Euclidean space `ℝ^n` of an object `E` in `LinEuc`. -/
abbrev space (E : LinEuc) : Type := EuclideanSpace ℝ (Fin E.dim)
/-- A morphism in `LinEuc` is an `ℝ`-linear map between the underlying Euclidean spaces. -/
@[ext]
structure Hom (E F : LinEuc) : Type where
  /-- The underlying `ℝ`-linear map. -/
  toLinearMap : E.space →ₗ[ℝ] F.space
/-- Category structure on `LinEuc`. -/
instance instCategory : Category.{0, 0} LinEuc :=
  { Hom := Hom, id := fun _ ↦ ⟨LinearMap.id⟩
    comp := fun f g ↦ ⟨g.toLinearMap.comp f.toLinearMap⟩ }
@[ext] theorem hom_ext {E F : LinEuc} {f g : E ⟶ F} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Hom.ext h
@[simp] theorem id_toLinearMap (E : LinEuc) : (𝟙 E : E ⟶ E).toLinearMap = LinearMap.id := rfl
@[simp] theorem comp_toLinearMap {D E F : LinEuc} (f : D ⟶ E) (g : E ⟶ F) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Pointwise additive group structure on morphisms in `LinEuc`. -/
instance instAddCommGroupHom (E F : LinEuc) : AddCommGroup (E ⟶ F) :=
  { zero := ⟨0⟩, add := fun f g ↦ ⟨f.toLinearMap + g.toLinearMap⟩
    neg := fun f ↦ ⟨-f.toLinearMap⟩, sub := fun f g ↦ ⟨f.toLinearMap - g.toLinearMap⟩
    nsmul := fun n f ↦ ⟨n • f.toLinearMap⟩, zsmul := fun z f ↦ ⟨z • f.toLinearMap⟩
    add_assoc := fun _ _ _ ↦ Hom.ext (add_assoc _ _ _)
    zero_add := fun _ ↦ Hom.ext (zero_add _), add_zero := fun _ ↦ Hom.ext (add_zero _)
    nsmul_zero := fun _ ↦ Hom.ext (zero_smul ℕ _)
    nsmul_succ := fun n _ ↦ Hom.ext (succ_nsmul _ n)
    zsmul_zero' := fun _ ↦ Hom.ext (zero_zsmul _)
    zsmul_succ' := fun n f ↦ Hom.ext (by
      change ((n.succ : ℤ) • f.toLinearMap) = (n : ℤ) • f.toLinearMap + f.toLinearMap
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
    zsmul_neg' := fun n f ↦ Hom.ext (by
      change ((Int.negSucc n) • f.toLinearMap) = -((↑(n + 1) : ℤ) • f.toLinearMap)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
    neg_add_cancel := fun _ ↦ Hom.ext (neg_add_cancel _)
    add_comm := fun _ _ ↦ Hom.ext (add_comm _ _)
    sub_eq_add_neg := fun _ _ ↦ Hom.ext (sub_eq_add_neg _ _) }

/-- Pointwise `ℝ`-module structure on morphisms in `LinEuc`. -/
instance instModuleHom (E F : LinEuc) : Module ℝ (E ⟶ F) :=
  { smul := fun c f ↦ ⟨c • f.toLinearMap⟩, one_smul := fun _ ↦ Hom.ext (one_smul ℝ _)
    mul_smul := fun c d _ ↦ Hom.ext (mul_smul c d _), smul_zero := fun _ ↦ Hom.ext (smul_zero _)
    smul_add := fun c _ _ ↦ Hom.ext (smul_add c _ _)
    add_smul := fun c d _ ↦ Hom.ext (add_smul c d _), zero_smul := fun _ ↦ Hom.ext (zero_smul ℝ _) }

@[simp] theorem zero_toLinearMap (E F : LinEuc) : (0 : E ⟶ F).toLinearMap = 0 := rfl
@[simp] theorem add_toLinearMap {E F : LinEuc} (f g : E ⟶ F) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl
@[simp] theorem neg_toLinearMap {E F : LinEuc} (f : E ⟶ F) :
    (-f).toLinearMap = -f.toLinearMap := rfl
@[simp] theorem sub_toLinearMap {E F : LinEuc} (f g : E ⟶ F) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl
@[simp] theorem smul_toLinearMap {E F : LinEuc} (c : ℝ) (f : E ⟶ F) :
    (c • f).toLinearMap = c • f.toLinearMap := rfl

/-- Preadditive structure on `LinEuc`. -/
instance instPreadditive : Preadditive LinEuc where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f g h := Hom.ext (LinearMap.ext fun x ↦
    map_add h.toLinearMap (f.toLinearMap x) (g.toLinearMap x))
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.ext fun _ ↦ rfl)

/-! ### Standard-coordinate matrix representation -/

/-- Represent a morphism `f : E ⟶ F` in `LinEuc` by its `F.dim × E.dim` real matrix in standard
Euclidean coordinates. -/
def toMatrix {E F : LinEuc} (f : E ⟶ F) : Matrix (Fin F.dim) (Fin E.dim) ℝ :=
  LinearMap.toMatrix' <|
    (EuclideanSpace.equiv (Fin F.dim) ℝ).toLinearEquiv.toLinearMap.comp <|
      f.toLinearMap.comp (EuclideanSpace.equiv (Fin E.dim) ℝ).symm.toLinearEquiv.toLinearMap

/-- Construct a morphism `⟨n⟩ ⟶ ⟨m⟩` in `LinEuc` from a concrete `m × n` real matrix. -/
def ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (⟨n⟩ : LinEuc) ⟶ ⟨m⟩ :=
  ⟨(EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv.toLinearMap.comp <|
    (Matrix.toLin' A).comp (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap⟩

@[simp] theorem ofMatrix_toLinearMap_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : (⟨n⟩ : LinEuc).space) :
    (ofMatrix A).toLinearMap x =
      (EuclideanSpace.equiv (Fin m) ℝ).symm (A.mulVec (EuclideanSpace.equiv (Fin n) ℝ x)) := rfl
@[simp] theorem toMatrix_ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    toMatrix (ofMatrix A) = A := LinearMap.toMatrix'_toLin' A
theorem toMatrix_apply {E F : LinEuc} (f : E ⟶ F) (i : Fin F.dim) (j : Fin E.dim) :
    toMatrix f i j = (f.toLinearMap ((EuclideanSpace.equiv (Fin E.dim) ℝ).symm
      (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ)))) i := by
  simp [toMatrix]
@[simp] theorem ofMatrix_toMatrix {E F : LinEuc} (f : E ⟶ F) : ofMatrix (toMatrix f) = f := by
  ext x i; simp [toMatrix]
@[simp] theorem toMatrix_comp {D E F : LinEuc} (f : D ⟶ E) (g : E ⟶ F) :
    toMatrix (f ≫ g) = toMatrix g * toMatrix f := by
  rw [toMatrix, toMatrix, toMatrix, ← LinearMap.toMatrix'_comp]; congr 1
@[simp] theorem toMatrix_add {E F : LinEuc} (f g : E ⟶ F) :
    toMatrix (f + g) = toMatrix f + toMatrix g := by
  rw [toMatrix, toMatrix, toMatrix, ← map_add LinearMap.toMatrix']; congr 1
@[simp] theorem toMatrix_id (E : LinEuc) : toMatrix (𝟙 E) = 1 := by
  rw [toMatrix, ← LinearMap.toMatrix'_id]; congr 1
@[simp] theorem toMatrix_zero (E F : LinEuc) : toMatrix (0 : E ⟶ F) = 0 := by
  rw [toMatrix, ← map_zero LinearMap.toMatrix']; congr 1

/-! ### Terminal object, binary products, and block morphisms -/

/-- The zero-dimensional Euclidean space `ℝ⁰` in `LinEuc`. -/
def zero : LinEuc := ⟨0⟩
/-- The underlying space of `LinEuc.zero` is a subsingleton. -/
instance instSubsingletonZeroSpace : Subsingleton zero.space :=
  ⟨fun _ _ ↦ by ext i; exact Fin.elim0 i⟩
/-- `LinEuc.zero` is terminal in `LinEuc`. -/
def isTerminalZero : IsTerminal zero :=
  IsTerminal.ofUniqueHom (fun E ↦ (0 : E ⟶ zero)) fun _ _ ↦
    Hom.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- The direct sum (product) of two Euclidean spaces `E.prod F = ℝ^{dim E + dim F}`. -/
def prod (E F : LinEuc) : LinEuc := ⟨E.dim + F.dim⟩
/-- The canonical linear homeomorphism `(E.prod F).space ≃L[ℝ] E.space × F.space`. -/
def prodEquiv (E F : LinEuc) : (E.prod F).space ≃L[ℝ] E.space × F.space :=
  EuclideanSpace.finAddEquivProd
/-- First projection from `E.prod F`. -/
def prodFst (E F : LinEuc) : E.prod F ⟶ E :=
  ⟨(ContinuousLinearMap.fst ℝ E.space F.space).toLinearMap.comp
    (prodEquiv E F).toLinearEquiv.toLinearMap⟩
/-- Second projection from `E.prod F`. -/
def prodSnd (E F : LinEuc) : E.prod F ⟶ F :=
  ⟨(ContinuousLinearMap.snd ℝ E.space F.space).toLinearMap.comp
    (prodEquiv E F).toLinearEquiv.toLinearMap⟩
/-- Universal pairing map into `E.prod F`. -/
def prodLift {T E F : LinEuc} (f : T ⟶ E) (g : T ⟶ F) : T ⟶ E.prod F :=
  ⟨(prodEquiv E F).symm.toLinearEquiv.toLinearMap.comp (f.toLinearMap.prod g.toLinearMap)⟩
/-- Left inclusion `E ⟶ E.prod F`. -/
def prodInl (E F : LinEuc) : E ⟶ E.prod F := prodLift (𝟙 E) 0
/-- Right inclusion `F ⟶ E.prod F`. -/
def prodInr (E F : LinEuc) : F ⟶ E.prod F := prodLift 0 (𝟙 F)
/-- Product of two morphisms in `LinEuc`. -/
def prodMap {E₁ E₂ F₁ F₂ : LinEuc} (f : E₁ ⟶ E₂) (g : F₁ ⟶ F₂) : E₁.prod F₁ ⟶ E₂.prod F₂ :=
  prodLift (prodFst E₁ F₁ ≫ f) (prodSnd E₁ F₁ ≫ g)
theorem prodInl_def (E F : LinEuc) : prodInl E F = prodLift (𝟙 E) 0 := rfl
theorem prodInr_def (E F : LinEuc) : prodInr E F = prodLift 0 (𝟙 F) := rfl
theorem prodMap_def {E₁ E₂ F₁ F₂ : LinEuc} (f : E₁ ⟶ E₂) (g : F₁ ⟶ F₂) :
    prodMap f g = prodLift (prodFst E₁ F₁ ≫ f) (prodSnd E₁ F₁ ≫ g) := rfl

@[simp] theorem prodFst_apply (E F : LinEuc) (x : (E.prod F).space) :
    (prodFst E F).toLinearMap x = (prodEquiv E F x).1 := rfl
@[simp] theorem prodSnd_apply (E F : LinEuc) (x : (E.prod F).space) :
    (prodSnd E F).toLinearMap x = (prodEquiv E F x).2 := rfl
@[simp] theorem prodLift_apply {T E F : LinEuc} (f : T ⟶ E) (g : T ⟶ F) (x : T.space) :
    (prodLift f g).toLinearMap x = (prodEquiv E F).symm (f.toLinearMap x, g.toLinearMap x) := rfl
@[reassoc (attr := simp)] theorem prodLift_fst {T E F : LinEuc} (f : T ⟶ E) (g : T ⟶ F) :
    prodLift f g ≫ prodFst E F = f := by apply Hom.ext; ext x; simp
@[reassoc (attr := simp)] theorem prodLift_snd {T E F : LinEuc} (f : T ⟶ E) (g : T ⟶ F) :
    prodLift f g ≫ prodSnd E F = g := by apply Hom.ext; ext x; simp
@[reassoc (attr := simp)] theorem prodInl_fst (E F : LinEuc) : prodInl E F ≫ prodFst E F = 𝟙 E :=
  prodLift_fst _ _
@[reassoc (attr := simp)] theorem prodInl_snd (E F : LinEuc) : prodInl E F ≫ prodSnd E F = 0 :=
  prodLift_snd _ _
@[reassoc (attr := simp)] theorem prodInr_fst (E F : LinEuc) : prodInr E F ≫ prodFst E F = 0 :=
  prodLift_fst _ _
@[reassoc (attr := simp)] theorem prodInr_snd (E F : LinEuc) : prodInr E F ≫ prodSnd E F = 𝟙 F :=
  prodLift_snd _ _

/-- Two morphisms into `LinEuc.prod E F` agree iff their projections agree. -/
theorem prod_hom_ext {T E F : LinEuc} {f g : T ⟶ E.prod F}
    (hfst : f ≫ prodFst E F = g ≫ prodFst E F)
    (hsnd : f ≫ prodSnd E F = g ≫ prodSnd E F) : f = g := by
  apply Hom.ext; apply LinearMap.ext; intro x
  apply (prodEquiv E F).injective
  exact Prod.ext (DFunLike.congr_fun (congrArg Hom.toLinearMap hfst) x)
    (DFunLike.congr_fun (congrArg Hom.toLinearMap hsnd) x)

@[simp] theorem prodFst_comp_inl_add_snd_comp_inr (E F : LinEuc) :
    prodFst E F ≫ prodInl E F + prodSnd E F ≫ prodInr E F = 𝟙 (E.prod F) := by
  apply prod_hom_ext <;> simp [Preadditive.add_comp]
@[reassoc (attr := simp)] theorem prodMap_fst {E₁ E₂ F₁ F₂ : LinEuc} (f : E₁ ⟶ E₂) (g : F₁ ⟶ F₂) :
    prodMap f g ≫ prodFst E₂ F₂ = prodFst E₁ F₁ ≫ f := prodLift_fst _ _
@[reassoc (attr := simp)] theorem prodMap_snd {E₁ E₂ F₁ F₂ : LinEuc} (f : E₁ ⟶ E₂) (g : F₁ ⟶ F₂) :
    prodMap f g ≫ prodSnd E₂ F₂ = prodSnd E₁ F₁ ≫ g := prodLift_snd _ _
@[simp] theorem prodMap_id (E F : LinEuc) : prodMap (𝟙 E) (𝟙 F) = 𝟙 (E.prod F) := by
  apply prod_hom_ext <;> simp
@[reassoc, simp] theorem prodMap_comp {E₁ E₂ E₃ F₁ F₂ F₃ : LinEuc} (f₁ : E₁ ⟶ E₂)
    (f₂ : E₂ ⟶ E₃) (g₁ : F₁ ⟶ F₂) (g₂ : F₂ ⟶ F₃) :
    prodMap f₁ g₁ ≫ prodMap f₂ g₂ = prodMap (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  apply prod_hom_ext <;> simp

/-- The binary fan `(prodFst E F, prodSnd E F)` is a limit cone in `LinEuc`. -/
def isLimitProd (E F : LinEuc) : IsLimit (BinaryFan.mk (prodFst E F) (prodSnd E F)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g) prodLift_fst prodLift_snd
    fun _ _ _ h₁ h₂ ↦ prod_hom_ext (by simpa using h₁) (by simpa using h₂)

/-- Cartesian monoidal structure on `LinEuc`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory LinEuc :=
  .ofChosenFiniteProducts ⟨_, isTerminalZero⟩ fun E F ↦ ⟨_, isLimitProd E F⟩
/-- Braided monoidal structure on `LinEuc`. -/
instance instBraidedCategory : BraidedCategory LinEuc := .ofCartesianMonoidalCategory
@[simp] theorem tensorObj_eq (E F : LinEuc) : E ⊗ F = E.prod F := rfl
@[simp] theorem tensorUnit_eq : (𝟙_ LinEuc) = zero := rfl

/-- Construct a morphism `A.prod B ⟶ C.prod D` from its `2 × 2` block components. -/
def blockHom {A B C D : LinEuc} (f₁₁ : A ⟶ C) (f₁₂ : B ⟶ C) (f₂₁ : A ⟶ D) (f₂₂ : B ⟶ D) :
    A.prod B ⟶ C.prod D :=
  prodLift (prodFst A B ≫ f₁₁ + prodSnd A B ≫ f₁₂) (prodFst A B ≫ f₂₁ + prodSnd A B ≫ f₂₂)
theorem blockHom_def {A B C D : LinEuc} (f₁₁ : A ⟶ C) (f₁₂ : B ⟶ C) (f₂₁ : A ⟶ D) (f₂₂ : B ⟶ D) :
    blockHom f₁₁ f₁₂ f₂₁ f₂₂ =
      prodLift (prodFst A B ≫ f₁₁ + prodSnd A B ≫ f₁₂)
        (prodFst A B ≫ f₂₁ + prodSnd A B ≫ f₂₂) := rfl

@[reassoc (attr := simp)] theorem blockHom_comp_fst {A B C D : LinEuc} (f₁₁ : A ⟶ C) (f₁₂ : B ⟶ C)
    (f₂₁ : A ⟶ D) (f₂₂ : B ⟶ D) :
    blockHom f₁₁ f₁₂ f₂₁ f₂₂ ≫ prodFst C D = prodFst A B ≫ f₁₁ + prodSnd A B ≫ f₁₂ :=
  prodLift_fst _ _
@[reassoc (attr := simp)] theorem blockHom_comp_snd {A B C D : LinEuc} (f₁₁ : A ⟶ C) (f₁₂ : B ⟶ C)
    (f₂₁ : A ⟶ D) (f₂₂ : B ⟶ D) :
    blockHom f₁₁ f₁₂ f₂₁ f₂₂ ≫ prodSnd C D = prodFst A B ≫ f₂₁ + prodSnd A B ≫ f₂₂ :=
  prodLift_snd _ _
@[reassoc] theorem prodInl_comp_blockHom_comp_fst {A B C D : LinEuc} (f₁₁ : A ⟶ C)
    (f₁₂ : B ⟶ C) (f₂₁ : A ⟶ D) (f₂₂ : B ⟶ D) :
    prodInl A B ≫ blockHom f₁₁ f₁₂ f₂₁ f₂₂ ≫ prodFst C D = f₁₁ := by simp
@[reassoc] theorem prodInr_comp_blockHom_comp_fst {A B C D : LinEuc} (f₁₁ : A ⟶ C)
    (f₁₂ : B ⟶ C) (f₂₁ : A ⟶ D) (f₂₂ : B ⟶ D) :
    prodInr A B ≫ blockHom f₁₁ f₁₂ f₂₁ f₂₂ ≫ prodFst C D = f₁₂ := by simp
@[reassoc] theorem prodInl_comp_blockHom_comp_snd {A B C D : LinEuc} (f₁₁ : A ⟶ C)
    (f₁₂ : B ⟶ C) (f₂₁ : A ⟶ D) (f₂₂ : B ⟶ D) :
    prodInl A B ≫ blockHom f₁₁ f₁₂ f₂₁ f₂₂ ≫ prodSnd C D = f₂₁ := by simp
@[reassoc] theorem prodInr_comp_blockHom_comp_snd {A B C D : LinEuc} (f₁₁ : A ⟶ C)
    (f₁₂ : B ⟶ C) (f₂₁ : A ⟶ D) (f₂₂ : B ⟶ D) :
    prodInr A B ≫ blockHom f₁₁ f₁₂ f₂₁ f₂₂ ≫ prodSnd C D = f₂₂ := by simp

@[simp] theorem blockHom_comp {A B C D E F : LinEuc} (f₁₁ : A ⟶ C) (f₁₂ : B ⟶ C)
    (f₂₁ : A ⟶ D) (f₂₂ : B ⟶ D) (g₁₁ : C ⟶ E) (g₁₂ : D ⟶ E) (g₂₁ : C ⟶ F) (g₂₂ : D ⟶ F) :
    blockHom f₁₁ f₁₂ f₂₁ f₂₂ ≫ blockHom g₁₁ g₁₂ g₂₁ g₂₂ =
      blockHom (f₁₁ ≫ g₁₁ + f₂₁ ≫ g₁₂) (f₁₂ ≫ g₁₁ + f₂₂ ≫ g₁₂)
        (f₁₁ ≫ g₂₁ + f₂₁ ≫ g₂₂) (f₁₂ ≫ g₂₁ + f₂₂ ≫ g₂₂) := by
  apply prod_hom_ext <;> simp [Preadditive.add_comp, Preadditive.comp_add]; all_goals abel
@[simp] theorem blockHom_add {A B C D : LinEuc} (f₁₁ g₁₁ : A ⟶ C) (f₁₂ g₁₂ : B ⟶ C)
    (f₂₁ g₂₁ : A ⟶ D) (f₂₂ g₂₂ : B ⟶ D) :
    blockHom f₁₁ f₁₂ f₂₁ f₂₂ + blockHom g₁₁ g₁₂ g₂₁ g₂₂ =
      blockHom (f₁₁ + g₁₁) (f₁₂ + g₁₂) (f₂₁ + g₂₁) (f₂₂ + g₂₂) := by
  apply prod_hom_ext <;> simp [Preadditive.add_comp, Preadditive.comp_add]; all_goals abel
theorem blockHom_id (A B : LinEuc) : blockHom (𝟙 A) 0 0 (𝟙 B) = 𝟙 (A.prod B) := by
  apply prod_hom_ext <;> simp
@[simp] theorem blockHom_prodMap {A B C D : LinEuc} (f : A ⟶ C) (g : B ⟶ D) :
    blockHom f 0 0 g = prodMap f g := by apply prod_hom_ext <;> simp

theorem eq_blockHom {A B C D : LinEuc} (h : A.prod B ⟶ C.prod D) :
    h = blockHom (prodInl A B ≫ h ≫ prodFst C D) (prodInr A B ≫ h ≫ prodFst C D)
      (prodInl A B ≫ h ≫ prodSnd C D) (prodInr A B ≫ h ≫ prodSnd C D) := by
  apply prod_hom_ext
  · calc h ≫ prodFst C D
        = 𝟙 (A.prod B) ≫ (h ≫ prodFst C D) := (Category.id_comp _).symm
      _ = (prodFst A B ≫ prodInl A B + prodSnd A B ≫ prodInr A B) ≫ (h ≫ prodFst C D) := by
          rw [prodFst_comp_inl_add_snd_comp_inr]
      _ = _ := by rw [Preadditive.add_comp]; simp [Category.assoc]
  · calc h ≫ prodSnd C D
        = 𝟙 (A.prod B) ≫ (h ≫ prodSnd C D) := (Category.id_comp _).symm
      _ = (prodFst A B ≫ prodInl A B + prodSnd A B ≫ prodInr A B) ≫ (h ≫ prodSnd C D) := by
          rw [prodFst_comp_inl_add_snd_comp_inr]
      _ = _ := by rw [Preadditive.add_comp]; simp [Category.assoc]

/-! ### Finite indexed products -/

/-- Finite product of a family of Euclidean spaces `ℝ^{∑ dim (E i)}`. -/
def pi {I : Type} [Fintype I] (E : I → LinEuc) : LinEuc := ⟨∑ i, (E i).dim⟩
/-- Index bijection `(i : I) × Fin (E i).dim ≃ Fin (pi E).dim`. -/
def piIndexEquiv {I : Type} [Fintype I] (E : I → LinEuc) :
    (i : I) × Fin (E i).dim ≃ Fin (pi E).dim :=
  let eI := Fintype.equivFin I
  (Equiv.sigmaCongrLeft eI.symm).symm.trans <|
    finSigmaFinEquiv.trans <| finCongr (Equiv.sum_comp eI.symm (fun i ↦ (E i).dim))
/-- Linear currying equivalence `(((i : I) × α i) → ℝ) ≃ₗ[ℝ] (∀ i, α i → ℝ)`. -/
def curryLinearEquiv {I : Type} (α : I → Type) : (((i : I) × α i) → ℝ) ≃ₗ[ℝ] (∀ i, α i → ℝ) :=
  { toFun := fun f i k ↦ f ⟨i, k⟩, invFun := fun g p ↦ g p.1 p.2
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- The canonical linear equivalence `(LinEuc.pi E).space ≃ₗ[ℝ] ∀ i, (E i).space`. -/
def piEquiv {I : Type} [Fintype I] (E : I → LinEuc) : (pi E).space ≃ₗ[ℝ] ∀ i, (E i).space :=
  ((EuclideanSpace.equiv (Fin (pi E).dim) ℝ).toLinearEquiv).trans <|
    (LinearEquiv.funCongrLeft ℝ ℝ (piIndexEquiv E)).trans <|
      (curryLinearEquiv (fun i ↦ Fin (E i).dim)).trans <|
        LinearEquiv.piCongrRight fun i ↦
          (EuclideanSpace.equiv (Fin (E i).dim) ℝ).toLinearEquiv.symm
/-- Projection from `LinEuc.pi E` to `E i`. -/
def piProj {I : Type} [Fintype I] (E : I → LinEuc) (i : I) : pi E ⟶ E i :=
  ⟨(LinearMap.proj i).comp (piEquiv E).toLinearMap⟩
/-- Universal map into `LinEuc.pi E`. -/
def piLift {I : Type} [Fintype I] {T : LinEuc} {E : I → LinEuc} (f : ∀ i, T ⟶ E i) :
    T ⟶ pi E := ⟨(piEquiv E).symm.toLinearMap.comp (LinearMap.pi fun i ↦ (f i).toLinearMap)⟩
/-- Indexed product of morphisms in `LinEuc`. -/
def piMap {I : Type} [Fintype I] {E F : I → LinEuc} (f : ∀ i, E i ⟶ F i) : pi E ⟶ pi F :=
  piLift fun i ↦ piProj E i ≫ f i
@[simp] theorem piProj_apply {I : Type} [Fintype I] (E : I → LinEuc) (i : I) (x : (pi E).space) :
    (piProj E i).toLinearMap x = piEquiv E x i := rfl
@[simp] theorem piLift_apply {I : Type} [Fintype I] {T : LinEuc} {E : I → LinEuc}
    (f : ∀ i, T ⟶ E i) (x : T.space) :
    (piLift f).toLinearMap x = (piEquiv E).symm (fun i ↦ (f i).toLinearMap x) := rfl
@[reassoc (attr := simp)] theorem piLift_comp_piProj {I : Type} [Fintype I] {T : LinEuc}
    {E : I → LinEuc} (f : ∀ i, T ⟶ E i) (i : I) :
    piLift f ≫ piProj E i = f i := by apply Hom.ext; ext x; simp
@[reassoc (attr := simp)] theorem piMap_comp_piProj {I : Type} [Fintype I] {E F : I → LinEuc}
    (f : ∀ i, E i ⟶ F i) (i : I) : piMap f ≫ piProj F i = piProj E i ≫ f i :=
  piLift_comp_piProj _ i

/-- Two morphisms into `LinEuc.pi E` agree iff all their projections agree. -/
theorem pi_hom_ext {I : Type} [Fintype I] {T : LinEuc} {E : I → LinEuc}
    {f g : T ⟶ pi E} (h : ∀ i, f ≫ piProj E i = g ≫ piProj E i) : f = g := by
  apply Hom.ext; apply LinearMap.ext; intro x
  apply (piEquiv E).injective; funext i
  exact DFunLike.congr_fun (congrArg Hom.toLinearMap (h i)) x

/-- The fan `(pi E, piProj E)` is a limit cone in `LinEuc`. -/
def isLimitPi {I : Type} [Fintype I] (E : I → LinEuc) : IsLimit (Fan.mk (pi E) (piProj E)) :=
  Fan.IsLimit.mk _ (fun s ↦ piLift fun i ↦ s.proj i) (fun _ _ ↦ piLift_comp_piProj _ _)
    fun _ _ w ↦ pi_hom_ext fun i ↦ by simpa using w i
/-- Canonical isomorphism `(∏ᶜ E) ≅ LinEuc.pi E`. -/
def piIso {I : Type} [Fintype I] (E : I → LinEuc) : (∏ᶜ E) ≅ pi E :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (isLimitPi E)
@[reassoc (attr := simp)] theorem piIso_hom_comp_piProj {I : Type} [Fintype I] (E : I → LinEuc)
    (i : I) : (piIso E).hom ≫ piProj E i = Limits.Pi.π E i :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (isLimitPi E) ⟨i⟩
@[reassoc (attr := simp)] theorem piIso_inv_comp_π {I : Type} [Fintype I] (E : I → LinEuc)
    (i : I) : (piIso E).inv ≫ Limits.Pi.π E i = piProj E i :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _) (isLimitPi E) ⟨i⟩
theorem piIso_inv_eq_lift {I : Type} [Fintype I] (E : I → LinEuc) :
    (piIso E).inv = Limits.Pi.lift (piProj E) := by ext i; simp

end LinEuc

/-! ### Faithful finite-product-preserving inclusion `LinEuc ⥤ SmoothMan` -/

/-- The canonical faithful inclusion of `LinEuc` into `SmoothMan`, sending `ℝ^n` to
`SmoothMan.ofEuclid n` and linear maps to smooth maps. -/
def linToMan : LinEuc ⥤ SmoothMan :=
  { obj := fun E ↦ SmoothMan.ofEuclid E.dim
    map := fun f ↦ ⟨f.toLinearMap, f.toLinearMap.toContinuousLinearMap.contMDiff⟩
    map_id := fun _ ↦ by ext _; rfl, map_comp := fun _ _ ↦ by ext _; rfl }
theorem linToMan_obj (E : LinEuc) : linToMan.obj E = SmoothMan.ofEuclid E.dim := rfl
@[simp] theorem linToMan_map_toFun {E F : LinEuc} (f : E ⟶ F) :
    (linToMan.map f).toFun = f.toLinearMap := rfl

/-- `linToMan` is faithful: linear maps are determined by their underlying functions. -/
instance instFaithfulLinToMan : linToMan.Faithful :=
  ⟨fun h ↦ LinEuc.hom_ext (LinearMap.ext fun x ↦ congr_fun (congrArg SmoothMan.Hom.toFun h) x)⟩

/-- Canonical diffeomorphism `linToMan.obj LinEuc.zero ≅ SmoothMan.punit`. -/
def linToManZeroIso : linToMan.obj LinEuc.zero ≅ SmoothMan.punit :=
  { hom := SmoothMan.toPUnit _, inv := ⟨fun _ ↦ (0 : LinEuc.zero.space), contMDiff_const⟩
    hom_inv_id := SmoothMan.hom_ext (funext fun _ ↦ Subsingleton.elim (α := LinEuc.zero.space) _ _)
    inv_hom_id := SmoothMan.hom_ext (funext fun ⟨⟩ ↦ rfl) }

/-- Canonical diffeomorphism `linToMan.obj (E.prod F) ≅ (linToMan.obj E).prod (linToMan.obj F)`. -/
def linToManProdIso (E F : LinEuc) :
    linToMan.obj (E.prod F) ≅ (linToMan.obj E).prod (linToMan.obj F) where
  hom := ⟨LinEuc.prodEquiv E F, by
    change ContMDiff (𝓡 (E.prod F).dim) ((𝓡 E.dim).prod (𝓡 F.dim)) ∞ (LinEuc.prodEquiv E F)
    exact (contMDiff_prod_iff (LinEuc.prodEquiv E F : (E.prod F).space → E.space × F.space)).2
      ⟨((ContinuousLinearMap.fst ℝ E.space F.space).comp
          (LinEuc.prodEquiv E F).toContinuousLinearMap).contMDiff,
       ((ContinuousLinearMap.snd ℝ E.space F.space).comp
          (LinEuc.prodEquiv E F).toContinuousLinearMap).contMDiff⟩⟩
  inv := ⟨fun p : E.space × F.space ↦ (LinEuc.prodEquiv E F).symm p, by
    change ContMDiff ((𝓡 E.dim).prod (𝓡 F.dim)) (𝓡 (E.prod F).dim) ∞
      (fun p : E.space × F.space ↦ (LinEuc.prodEquiv E F).symm p)
    exact (LinEuc.prodEquiv E F).symm.toContinuousLinearMap.contMDiff.comp
      ((contMDiff_fst (I := 𝓡 E.dim) (J := 𝓡 F.dim) (M := E.space) (N := F.space)).prodMk_space
        (contMDiff_snd (I := 𝓡 E.dim) (J := 𝓡 F.dim) (M := E.space) (N := F.space)))⟩
  hom_inv_id := by ext x; exact (LinEuc.prodEquiv E F).symm_apply_apply x
  inv_hom_id := by ext p; exact (LinEuc.prodEquiv E F).apply_symm_apply p

@[simp] theorem linToManProdIso_hom_toFun (E F : LinEuc) :
    (linToManProdIso E F).hom.toFun = LinEuc.prodEquiv E F := rfl
@[simp] theorem linToManProdIso_inv_toFun (E F : LinEuc) :
    (linToManProdIso E F).inv.toFun = (LinEuc.prodEquiv E F).symm := rfl
@[reassoc (attr := simp)] theorem linToManProdIso_hom_comp_fst (E F : LinEuc) :
    (linToManProdIso E F).hom ≫ SmoothMan.prodFst (linToMan.obj E) (linToMan.obj F) =
      linToMan.map (LinEuc.prodFst E F) := rfl
@[reassoc (attr := simp)] theorem linToManProdIso_hom_comp_snd (E F : LinEuc) :
    (linToManProdIso E F).hom ≫ SmoothMan.prodSnd (linToMan.obj E) (linToMan.obj F) =
      linToMan.map (LinEuc.prodSnd E F) := rfl

/-- Canonical diffeomorphism `linToMan.obj (LinEuc.pi E) ≅ SmoothMan.pi (linToMan.obj ∘ E)`. -/
def linToManPiIso {I : Type} [Fintype I] (E : I → LinEuc) :
    linToMan.obj (LinEuc.pi E) ≅ SmoothMan.pi (fun i ↦ linToMan.obj (E i)) where
  hom := ⟨LinEuc.piEquiv E, by
    change ContMDiff (𝓡 (LinEuc.pi E).dim) (ModelWithCorners.pi fun i ↦ 𝓡 (E i).dim) ∞
      (LinEuc.piEquiv E)
    exact contMDiff_pi_iff.2 fun i ↦
      (LinEuc.piProj E i).toLinearMap.toContinuousLinearMap.contMDiff⟩
  inv := ⟨(LinEuc.piEquiv E).symm, by
    change ContMDiff (ModelWithCorners.pi fun i ↦ 𝓡 (E i).dim) (𝓡 (LinEuc.pi E).dim) ∞
      (LinEuc.piEquiv E).symm
    exact (LinEuc.piEquiv E).symm.toLinearMap.toContinuousLinearMap.contMDiff.comp
      (contMDiff_pi_module_iff.2 fun i ↦ contMDiff_apply)⟩
  hom_inv_id := by ext x; exact (LinEuc.piEquiv E).symm_apply_apply x
  inv_hom_id := by ext p; exact (LinEuc.piEquiv E).apply_symm_apply p

@[reassoc (attr := simp)] theorem linToManPiIso_hom_comp_piProj {I : Type} [Fintype I]
    (E : I → LinEuc) (i : I) :
    (linToManPiIso E).hom ≫ SmoothMan.piProj (fun j ↦ linToMan.obj (E j)) i =
      linToMan.map (LinEuc.piProj E i) := rfl

/-- `linToMan` preserves all finite products. -/
instance instPreservesFiniteProductsLinToMan : PreservesFiniteProducts linToMan := by
  have : PreservesLimit (Functor.empty.{0} LinEuc) linToMan :=
    preservesTerminal_of_iso linToMan
      (linToMan.mapIso (terminalIsoIsTerminal LinEuc.isTerminalZero) ≪≫
        linToManZeroIso ≪≫ (terminalIsoIsTerminal SmoothMan.isTerminalPUnit).symm)
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) linToMan :=
    preservesLimitsOfShape_pempty_of_preservesTerminal linToMan
  have hprod : ∀ E F : LinEuc,
      IsIso (CartesianMonoidalCategory.prodComparison linToMan E F) := by
    intro E F
    have heq : CartesianMonoidalCategory.prodComparison linToMan E F =
        (linToManProdIso E F).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.prodComparison_fst]
        exact (linToManProdIso_hom_comp_fst E F).symm
      · rw [CartesianMonoidalCategory.prodComparison_snd]
        exact (linToManProdIso_hom_comp_snd E F).symm
    rw [heq]; exact Iso.isIso_hom (linToManProdIso E F)
  have : PreservesLimitsOfShape (Discrete WalkingPair) linToMan :=
    CartesianMonoidalCategory.preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison
      linToMan
  exact Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal linToMan

/-- `linToMan` is a braided (hence monoidal) functor for the Cartesian products. -/
instance instBraidedLinToMan : linToMan.Braided := .ofChosenFiniteProducts _

end Papers.arxiv_1408_1598
