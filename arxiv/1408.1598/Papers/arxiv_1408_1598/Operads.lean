module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.Operad.Multicategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Monoidal Operads, Lax Monoidal Operad Functors, and Set-Valued Algebras

This module formalizes the operadic preliminaries for open dynamical systems on wiring diagrams:
the colored symmetric operad underlying a symmetric monoidal category, lax monoidal and lax
braided functors as operad functors, the operad of sets together with its equivalence to the
canonical coordinate-free `CategoryTheory.SymmetricMulticategory` structure on `Type u`, and
set-valued algebras over symmetric monoidal categories and operads.

## Main declarations

* `Papers.arxiv_1408_1598.tensorList`, `Papers.arxiv_1408_1598.tensorListAppendIso`:
  iterated right-associated tensor products of object lists and their concatenation isomorphism.
* `Papers.arxiv_1408_1598.MonoidalOperad.Hom`, `Papers.arxiv_1408_1598.MonoidalOperad.id`,
  `Papers.arxiv_1408_1598.MonoidalOperad.HomList`,
  `Papers.arxiv_1408_1598.MonoidalOperad.comp`,
  `Papers.arxiv_1408_1598.MonoidalOperad.swap`: the operad underlying a monoidal category,
  unary identities, simultaneous operadic composition, and symmetric input transposition.
* `Papers.arxiv_1408_1598.MonoidalOperad.μList`,
  `Papers.arxiv_1408_1598.MonoidalOperad.mapFunctor`,
  `Papers.arxiv_1408_1598.MonoidalOperad.mapFunctor_id`,
  `Papers.arxiv_1408_1598.MonoidalOperad.μList_append`,
  `Papers.arxiv_1408_1598.MonoidalOperad.mapFunctor_comp`,
  `Papers.arxiv_1408_1598.MonoidalOperad.mapFunctor_swap`: iterated lax-monoidal coherence
  maps and preservation of identities, composition, and symmetric transpositions.
* `Papers.arxiv_1408_1598.tensorListEquivPi`, `Papers.arxiv_1408_1598.SetsOperad.Hom`,
  `Papers.arxiv_1408_1598.SetsOperad.natAdd`,
  `Papers.arxiv_1408_1598.SetsOperad.equivTypeMultihom`: the operad of sets, an explicit
  binary addition witness, and the evaluation-preserving bridge to
  `CategoryTheory.SymmetricMulticategory.Multihom` on `Type u`.
* `Papers.arxiv_1408_1598.SMCAlgebra`, `Papers.arxiv_1408_1598.SMCAlgebra.eval`,
  `Papers.arxiv_1408_1598.OperadAlgebra`: set-valued algebras over monoidal categories and
  coordinate-free operads, together with their operadic evaluation laws.

## Source correspondence

Corresponds to Section 2.1 of `main.tex` (`arXiv:1408.1598`):

* Definition 2.1: `Papers.arxiv_1408_1598.tensorList`,
  `Papers.arxiv_1408_1598.tensorListAppendIso`,
  `Papers.arxiv_1408_1598.MonoidalOperad.Hom`, `Papers.arxiv_1408_1598.MonoidalOperad.id`,
  `Papers.arxiv_1408_1598.MonoidalOperad.comp`,
  `Papers.arxiv_1408_1598.MonoidalOperad.swap`,
  `Papers.arxiv_1408_1598.MonoidalOperad.μList`,
  `Papers.arxiv_1408_1598.MonoidalOperad.mapFunctor`,
  `Papers.arxiv_1408_1598.MonoidalOperad.mapFunctor_id`,
  `Papers.arxiv_1408_1598.MonoidalOperad.μList_append`,
  `Papers.arxiv_1408_1598.MonoidalOperad.mapFunctor_comp`,
  `Papers.arxiv_1408_1598.MonoidalOperad.mapFunctor_swap`.
* Example 2.2: `Papers.arxiv_1408_1598.tensorListEquivPi`,
  `Papers.arxiv_1408_1598.SetsOperad.Hom`, `Papers.arxiv_1408_1598.SetsOperad.natAdd`,
  `Papers.arxiv_1408_1598.SetsOperad.equivTypeMultihom`.
* Definition 2.3: `Papers.arxiv_1408_1598.SMCAlgebra`,
  `Papers.arxiv_1408_1598.SMCAlgebra.eval`, `Papers.arxiv_1408_1598.OperadAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_1408_1598

open CategoryTheory MonoidalCategory BraidedCategory

universe u u₁ u₂ v v₁ v₂ w

/-! ### Iterated monoidal products of object lists -/

section MonoidalOperad

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The right-associated monoidal product of a finite list of objects, sending `[]` to `𝟙_ C` and
`X :: Xs` to `X ⊗ tensorList Xs`. -/
@[reducible]
def tensorList : List C → C
  | [] => 𝟙_ C
  | X :: Xs => X ⊗ tensorList Xs

/-- `tensorList` evaluates on the empty list to the monoidal unit. -/
lemma tensorList_nil : tensorList ([] : List C) = 𝟙_ C := rfl

/-- `tensorList` evaluates on `X :: Xs` to `X ⊗ tensorList Xs`. -/
lemma tensorList_cons (X : C) (Xs : List C) : tensorList (X :: Xs) = X ⊗ tensorList Xs := rfl

/-- The canonical associativity and unit isomorphism
`tensorList (L₁ ++ L₂) ≅ tensorList L₁ ⊗ tensorList L₂`. -/
def tensorListAppendIso :
    (L₁ L₂ : List C) → tensorList (L₁ ++ L₂) ≅ tensorList L₁ ⊗ tensorList L₂
  | [], L₂ => (λ_ (tensorList L₂)).symm
  | X :: Xs, L₂ =>
      whiskerLeftIso X (tensorListAppendIso Xs L₂) ≪≫
        (α_ X (tensorList Xs) (tensorList L₂)).symm

/-- Forward map of `tensorListAppendIso` on an empty left list. -/
@[simp] lemma tensorListAppendIso_nil_hom (L₂ : List C) :
    (tensorListAppendIso ([] : List C) L₂).hom = (λ_ (tensorList L₂)).inv := rfl

/-- Inverse map of `tensorListAppendIso` on an empty left list. -/
@[simp] lemma tensorListAppendIso_nil_inv (L₂ : List C) :
    (tensorListAppendIso ([] : List C) L₂).inv = (λ_ (tensorList L₂)).hom := rfl

/-- Forward map of `tensorListAppendIso` on a nonempty left list `X :: Xs`. -/
@[simp] lemma tensorListAppendIso_cons_hom (X : C) (Xs L₂ : List C) :
    (tensorListAppendIso (X :: Xs) L₂).hom =
      X ◁ (tensorListAppendIso Xs L₂).hom ≫ (α_ X (tensorList Xs) (tensorList L₂)).inv := rfl

/-- Inverse map of `tensorListAppendIso` on a nonempty left list `X :: Xs`. -/
@[simp] lemma tensorListAppendIso_cons_inv (X : C) (Xs L₂ : List C) :
    (tensorListAppendIso (X :: Xs) L₂).inv =
      (α_ X (tensorList Xs) (tensorList L₂)).hom ≫ X ◁ (tensorListAppendIso Xs L₂).inv := rfl

private lemma whiskerLeft_eqToHom_tensorList (X : C) {L₁ L₂ : List C} (h : L₁ = L₂) :
    X ◁ eqToHom (congrArg tensorList h) =
      eqToHom (congrArg tensorList (congrArg (X :: ·) h)) := by
  subst h; simp

private lemma tensorListAppendIso_hom_comp_whiskerLeft_eqToHom
    (L₁ : List C) {L₂ L₂' : List C} (h : L₂ = L₂') :
    eqToHom (congrArg tensorList (congrArg (L₁ ++ ·) h)) ≫ (tensorListAppendIso L₁ L₂').hom =
      (tensorListAppendIso L₁ L₂).hom ≫ (tensorList L₁ ◁ eqToHom (congrArg tensorList h)) := by
  subst h; simp

private lemma tensorListAppendIso_nil_right_hom (L : List C) :
    (tensorListAppendIso L []).hom ≫ (ρ_ (tensorList L)).hom =
      eqToHom (congrArg tensorList L.append_nil) := by
  induction L with
  | nil =>
    dsimp only [List.nil_append, tensorListAppendIso_nil_hom, tensorList_nil]
    rw [eqToHom_refl]; monoidal
  | cons X Xs ih =>
    dsimp only [List.cons_append, tensorListAppendIso_cons_hom, tensorList_cons]
    have htri : (α_ X (tensorList Xs) (tensorList ([] : List C))).inv ≫
        (ρ_ (X ⊗ tensorList Xs)).hom = X ◁ (ρ_ (tensorList Xs)).hom := by
      dsimp only [tensorList]; monoidal
    rw [Category.assoc, htri, ← MonoidalCategory.whiskerLeft_comp, ih]
    exact whiskerLeft_eqToHom_tensorList X Xs.append_nil

/-! ### The operad underlying a monoidal category -/

namespace MonoidalOperad

/-- Multimorphisms `(X₁, ..., Xₙ) → Y` in the operad underlying a monoidal category `C`, defined
as morphisms `X₁ ⊗ ... ⊗ Xₙ ⟶ Y` in `C`. -/
abbrev Hom (L : List C) (Y : C) : Type v₁ := tensorList L ⟶ Y

/-- The unary identity multimorphism `[X] → X` in the operad underlying `C`. -/
def id (X : C) : Hom [X] X := (ρ_ X).hom

/-- Definitional characterization of `MonoidalOperad.id`. -/
lemma id_def (X : C) : id X = (ρ_ X).hom := rfl

/-- An inductive family of inner multimorphisms matching the input slots of a list `L : List C`,
with corresponding input lists `Ls : List (List C)`. -/
inductive HomList : List (List C) → List C → Type (max u₁ v₁)
  /-- Empty list of inner multimorphisms. -/
  | nil : HomList [] []
  /-- Prepend an inner multimorphism `ψ : Hom L₁ X` to a list `ψs : HomList Ls Xs`. -/
  | cons {L₁ : List C} {X : C} {Ls : List (List C)} {Xs : List C}
      (ψ : Hom L₁ X) (ψs : HomList Ls Xs) : HomList (L₁ :: Ls) (X :: Xs)

/-- The morphism `tensorList Ls.flatten ⟶ tensorList L` induced by tensoring a list of inner
multimorphisms `ψs : HomList Ls L`. -/
def HomList.tensor :
    {Ls : List (List C)} → {L : List C} → HomList Ls L → (tensorList Ls.flatten ⟶ tensorList L)
  | _, _, .nil => 𝟙 (𝟙_ C)
  | _, _, .cons (L₁ := L₁) (Ls := Ls) ψ ψs =>
      (tensorListAppendIso L₁ Ls.flatten).hom ≫ (ψ ⊗ₘ ψs.tensor)

/-- Evaluation of `HomList.tensor` on the empty list. -/
@[simp] lemma HomList.tensor_nil :
    (HomList.nil : HomList ([] : List (List C)) []).tensor = 𝟙 (𝟙_ C) := rfl

/-- Evaluation of `HomList.tensor` on `HomList.cons ψ ψs`. -/
@[simp] lemma HomList.tensor_cons {L₁ : List C} {X : C} {Ls : List (List C)} {Xs : List C}
    (ψ : Hom L₁ X) (ψs : HomList Ls Xs) :
    (HomList.cons ψ ψs).tensor = (tensorListAppendIso L₁ Ls.flatten).hom ≫ (ψ ⊗ₘ ψs.tensor) := rfl

/-- The list of unary identity multimorphisms matching `L : List C`. -/
def HomList.ids : (L : List C) → HomList (L.map fun X ↦ [X]) L
  | [] => .nil
  | X :: Xs => .cons (id X) (HomList.ids Xs)

/-- Operadic composition substituting a matching list of inner multimorphisms `ψs : HomList Ls L`
into an outer multimorphism `Φ : Hom L Z`. -/
def comp {Ls : List (List C)} {L : List C} {Z : C}
    (Φ : Hom L Z) (ψs : HomList Ls L) : Hom Ls.flatten Z :=
  ψs.tensor ≫ Φ

/-- Definitional characterization of `MonoidalOperad.comp`. -/
lemma comp_def {Ls : List (List C)} {L : List C} {Z : C}
    (Φ : Hom L Z) (ψs : HomList Ls L) : comp Φ ψs = ψs.tensor ≫ Φ := rfl

/-- Composing a 0-ary multimorphism with the empty list of inner morphisms is the identity. -/
@[simp] lemma comp_nil {Z : C} (Φ : Hom ([] : List C) Z) : comp Φ .nil = Φ := by
  dsimp only [comp, HomList.tensor, List.flatten_nil, tensorList]
  exact Category.id_comp Φ

/-- Left unitality of operadic composition with `MonoidalOperad.id`. -/
lemma comp_id_left {L : List C} {Y : C} (Φ : Hom L Y) :
    comp (id Y) (.cons Φ .nil) =
      eqToHom (congrArg tensorList L.append_nil) ≫ Φ := by
  dsimp only [comp, HomList.tensor_cons, HomList.tensor_nil, id, List.flatten_cons,
    List.flatten_nil, tensorList]
  rw [Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality,
    ← Category.assoc]
  exact congrArg (· ≫ Φ) (tensorListAppendIso_nil_right_hom L)

/-- Right unitality of operadic composition with `HomList.ids`. -/
lemma comp_id_right {L : List C} {Z : C} (Φ : Hom L Z) :
    comp Φ (HomList.ids L) = eqToHom (congrArg tensorList
      (show (L.map fun X ↦ [X]).flatten = L by
        clear Φ; induction L with | nil => rfl | cons _ _ ih => simp [ih])) ≫ Φ := by
  suffices h : ∀ (M : List C) (hm : (M.map fun X ↦ [X]).flatten = M),
      (HomList.ids M).tensor = eqToHom (congrArg tensorList hm) by
    have hm : (L.map fun X ↦ [X]).flatten = L := by
      clear Φ; induction L with | nil => rfl | cons _ _ ih => simp [ih]
    exact congrArg (· ≫ Φ) (h L hm)
  intro M
  induction M with
  | nil => intro hm; rfl
  | cons X Xs ih =>
    intro hm
    have hxs : (Xs.map fun X ↦ [X]).flatten = Xs := by simpa using hm
    dsimp only [HomList.ids, HomList.tensor_cons, id, List.map_cons, List.flatten_cons,
      tensorList]
    rw [ih hxs]
    have hsw :
        (tensorListAppendIso [X] (Xs.map fun X ↦ [X]).flatten).hom ≫
          ((ρ_ X).hom ⊗ₘ eqToHom (congrArg tensorList hxs)) =
        (tensorListAppendIso [X] (Xs.map fun X ↦ [X]).flatten).hom ≫
          ((X ⊗ 𝟙_ C) ◁ eqToHom (congrArg tensorList hxs)) ≫
          ((ρ_ X).hom ▷ tensorList Xs) := by
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    rw [hsw, ← Category.assoc]
    have hleft := tensorListAppendIso_hom_comp_whiskerLeft_eqToHom [X] hxs
    dsimp only [tensorList] at hleft
    rw [← hleft, Category.assoc]
    have hunit : (tensorListAppendIso [X] Xs).hom ≫ ((ρ_ X).hom ▷ tensorList Xs) =
        𝟙 (X ⊗ tensorList Xs) := by
      dsimp only [tensorListAppendIso_cons_hom, tensorListAppendIso_nil_hom, tensorList]; monoidal
    rw [hunit]
    exact Category.comp_id _

/-- Swapping the first two inputs of a multimorphism via the braiding in a symmetric monoidal
category. -/
def swap [SymmetricCategory C] {X Y : C} {Xs : List C} {Z : C}
    (Φ : Hom (X :: Y :: Xs) Z) : Hom (Y :: X :: Xs) Z :=
  (α_ Y X (tensorList Xs)).inv ≫ (β_ Y X).hom ▷ tensorList Xs ≫
    (α_ X Y (tensorList Xs)).hom ≫ Φ

/-- Definitional characterization of `MonoidalOperad.swap`. -/
lemma swap_def [SymmetricCategory C] {X Y : C} {Xs : List C} {Z : C}
    (Φ : Hom (X :: Y :: Xs) Z) :
    swap Φ = (α_ Y X (tensorList Xs)).inv ≫ (β_ Y X).hom ▷ tensorList Xs ≫
      (α_ X Y (tensorList Xs)).hom ≫ Φ := rfl

/-- Applying `swap` twice recovers the original multimorphism. -/
@[simp] lemma swap_swap [SymmetricCategory C] {X Y : C} {Xs : List C} {Z : C}
    (Φ : Hom (X :: Y :: Xs) Z) : swap (swap Φ) = Φ := by
  dsimp only [swap, tensorList]
  have hcancel :
      (α_ X Y (tensorList Xs)).inv ≫ (β_ X Y).hom ▷ tensorList Xs ≫
        (α_ Y X (tensorList Xs)).hom ≫ (α_ Y X (tensorList Xs)).inv ≫
        (β_ Y X).hom ▷ tensorList Xs ≫ (α_ X Y (tensorList Xs)).hom =
      𝟙 (X ⊗ Y ⊗ tensorList Xs) := by
    simp [← MonoidalCategory.comp_whiskerRight_assoc]
  simpa [Category.assoc] using congrArg (· ≫ Φ) hcancel

/-! ### Lax monoidal and lax braided functors on underlying operads -/

section Functor

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

open Functor.LaxMonoidal (ε μ)

/-- The iterated coherence morphism `F X₁ ⊗ ... ⊗ F Xₙ ⟶ F (X₁ ⊗ ... ⊗ Xₙ)` of a lax monoidal
functor `F` on a list of objects. -/
def μList (F : C ⥤ D) [F.LaxMonoidal] :
    (L : List C) → tensorList (L.map F.obj) ⟶ F.obj (tensorList L)
  | [] => ε F
  | X :: Xs => (𝟙 (F.obj X) ⊗ₘ μList F Xs) ≫ μ F X (tensorList Xs)

/-- Evaluation of `μList` on the empty list. -/
@[simp] lemma μList_nil (F : C ⥤ D) [F.LaxMonoidal] : μList F ([] : List C) = ε F := rfl

/-- Definitional formula for `μList` on `X :: Xs`. -/
lemma μList_cons_def (F : C ⥤ D) [F.LaxMonoidal] (X : C) (Xs : List C) :
    μList F (X :: Xs) = (𝟙 (F.obj X) ⊗ₘ μList F Xs) ≫ μ F X (tensorList Xs) := rfl

/-- Evaluation of `μList` on `X :: Xs` in whiskered normal form. -/
@[simp] lemma μList_cons (F : C ⥤ D) [F.LaxMonoidal] (X : C) (Xs : List C) :
    μList F (X :: Xs) = F.obj X ◁ μList F Xs ≫ μ F X (tensorList Xs) := by
  rw [μList_cons_def, MonoidalCategory.id_tensorHom]

/-- The action of a lax monoidal functor `F : C ⥤ D` on multimorphisms of the underlying operads,
sending `Φ : tensorList L ⟶ Y` to `μList F L ≫ F.map Φ`. -/
def mapFunctor (F : C ⥤ D) [F.LaxMonoidal] {L : List C} {Y : C}
    (Φ : Hom L Y) : Hom (L.map F.obj) (F.obj Y) :=
  μList F L ≫ F.map Φ

/-- Definitional characterization of `MonoidalOperad.mapFunctor`. -/
lemma mapFunctor_def (F : C ⥤ D) [F.LaxMonoidal] {L : List C} {Y : C} (Φ : Hom L Y) :
    mapFunctor F Φ = μList F L ≫ F.map Φ := rfl

/-- Functorial action on a list of inner multimorphisms `HomList`. -/
def HomList.mapFunctor (F : C ⥤ D) [F.LaxMonoidal] :
    {Ls : List (List C)} → {L : List C} → HomList Ls L →
      HomList (Ls.map (List.map F.obj)) (L.map F.obj)
  | _, _, .nil => .nil
  | _, _, .cons ψ ψs => .cons (MonoidalOperad.mapFunctor F ψ) (ψs.mapFunctor F)

/-- A lax monoidal functor sends the unary operad identity at `X` to the unary operad identity
at `F.obj X`. -/
@[simp] theorem mapFunctor_id (F : C ⥤ D) [F.LaxMonoidal] (X : C) :
    mapFunctor F (id X) = id (F.obj X) := by
  dsimp only [mapFunctor, id, List.map_cons, List.map_nil]
  rw [μList_cons, μList_nil, Category.assoc, ← Functor.LaxMonoidal.right_unitality]

/-- Coherence of `μList` with list concatenation. -/
theorem μList_append (F : C ⥤ D) [F.LaxMonoidal] (L₁ L₂ : List C) :
    μList F (L₁ ++ L₂) ≫ F.map (tensorListAppendIso L₁ L₂).hom =
      eqToHom (congrArg tensorList List.map_append) ≫
        (tensorListAppendIso (L₁.map F.obj) (L₂.map F.obj)).hom ≫
          (μList F L₁ ⊗ₘ μList F L₂) ≫ μ F (tensorList L₁) (tensorList L₂) := by
  induction L₁ with
  | nil =>
    dsimp only [List.nil_append, List.map_nil, tensorListAppendIso_nil_hom, tensorList]
    rw [μList_nil, eqToHom_refl, Category.id_comp, ← Functor.LaxMonoidal.left_unitality_inv]
    slice_lhs 1 2 => rw [MonoidalCategory.leftUnitor_inv_naturality]
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.tensorHom_def'_assoc]; rfl
  | cons X Xs ih =>
    dsimp only [List.cons_append, List.map_cons, tensorListAppendIso_cons_hom, tensorList]
    rw [μList_cons, Functor.map_comp, Category.assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc]
    slice_lhs 1 2 => rw [← MonoidalCategory.whiskerLeft_comp, ih]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whiskerLeft_eqToHom_tensorList (F.obj X) List.map_append]
    congr 1
    slice_lhs 3 5 => rw [Functor.LaxMonoidal.associativity_inv]
    simp only [← Category.assoc]
    congr 1
    have hrhs :
        (tensorListAppendIso (List.map F.obj (X :: Xs)) (List.map F.obj L₂)).hom ≫
          (μList F (X :: Xs) ⊗ₘ μList F L₂) =
        F.obj X ◁ (tensorListAppendIso (List.map F.obj Xs) (List.map F.obj L₂)).hom ≫
          (α_ (F.obj X) (tensorList (List.map F.obj Xs)) (tensorList (List.map F.obj L₂))).inv ≫
            ((F.obj X ◁ μList F Xs ≫ μ F X (tensorList Xs)) ⊗ₘ μList F L₂) := by
      rw [μList_cons]; exact Category.assoc _ _ _
    rw [Category.assoc, Category.assoc, hrhs]
    refine congrArg (F.obj X ◁ (tensorListAppendIso (Xs.map F.obj) (L₂.map F.obj)).hom ≫ ·) ?_
    rw [← MonoidalCategory.id_tensorHom (F.obj X) (μList F Xs ⊗ₘ μList F L₂),
      MonoidalCategory.associator_inv_naturality_assoc, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, MonoidalCategory.id_tensorHom]

private lemma μList_homList_tensor (F : C ⥤ D) [F.LaxMonoidal]
    {Ls : List (List C)} {L : List C} (ψs : HomList Ls L) :
    μList F Ls.flatten ≫ F.map ψs.tensor =
      eqToHom (congrArg tensorList List.map_flatten) ≫
        (ψs.mapFunctor F).tensor ≫ μList F L := by
  induction ψs with
  | nil =>
    dsimp only [List.flatten_nil, List.map_nil, HomList.mapFunctor, HomList.tensor_nil,
      tensorList]
    rw [μList_nil, F.map_id, Category.comp_id, eqToHom_refl, Category.id_comp]
    exact (Category.id_comp _).symm
  | @cons L₁ X Ls Xs ψ ψs ih =>
    dsimp only [List.flatten_cons, List.map_cons, HomList.mapFunctor, HomList.tensor_cons,
      tensorList]
    rw [μList_cons, Functor.map_comp, Category.assoc]
    slice_lhs 1 2 => rw [μList_append]
    simp only [Category.assoc]
    slice_lhs 4 5 => rw [← Functor.LaxMonoidal.μ_natural]
    slice_lhs 3 4 => rw [MonoidalCategory.tensorHom_comp_tensorHom, ih]
    have hsplit :
        ((mapFunctor F ψ) ⊗ₘ
          (eqToHom (congrArg tensorList List.map_flatten) ≫
            (ψs.mapFunctor F).tensor ≫ μList F Xs)) =
        (tensorList (L₁.map F.obj) ◁ eqToHom (congrArg tensorList List.map_flatten)) ≫
          ((mapFunctor F ψ ⊗ₘ (ψs.mapFunctor F).tensor) ≫ (F.obj X ◁ μList F Xs)) := by
      rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    dsimp only [mapFunctor] at hsplit
    rw [hsplit]; simp only [← Category.assoc]; congr 1
    rw [Category.assoc, Category.assoc]
    slice_lhs 2 3 =>
      rw [← tensorListAppendIso_hom_comp_whiskerLeft_eqToHom (L₁.map F.obj) List.map_flatten]
    simp only [← Category.assoc, eqToHom_trans]; rfl

/-- A lax monoidal functor preserves simultaneous operadic composition. -/
theorem mapFunctor_comp (F : C ⥤ D) [F.LaxMonoidal]
    {Ls : List (List C)} {L : List C} {Z : C} (Φ : Hom L Z) (ψs : HomList Ls L) :
    mapFunctor F (comp Φ ψs) =
      eqToHom (congrArg tensorList List.map_flatten) ≫
        comp (mapFunctor F Φ) (ψs.mapFunctor F) := by
  simp only [mapFunctor, comp, Functor.map_comp, ← Category.assoc]
  rw [μList_homList_tensor]
  simp [Category.assoc]

/-- A lax braided functor between symmetric monoidal categories commutes with swapping the first
two inputs of a multimorphism. -/
theorem mapFunctor_swap [SymmetricCategory C] [SymmetricCategory D]
    (F : C ⥤ D) [F.LaxBraided] {X Y : C} {Xs : List C} {Z : C}
    (Φ : Hom (X :: Y :: Xs) Z) :
    mapFunctor F (swap Φ) = swap (mapFunctor F Φ) := by
  dsimp only [mapFunctor, swap, List.map_cons, tensorList]
  rw [μList_cons, μList_cons, μList_cons, μList_cons]
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 2 4 => rw [Functor.LaxMonoidal.associativity_inv]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [← Functor.LaxMonoidal.μ_natural_left]
  slice_lhs 3 4 =>
    rw [← MonoidalCategory.comp_whiskerRight, Functor.LaxBraided.braided,
      MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  slice_lhs 4 6 => rw [Functor.LaxMonoidal.associativity]
  slice_lhs 1 2 => rw [MonoidalCategory.associator_inv_naturality_right]
  slice_lhs 2 3 => rw [MonoidalCategory.whisker_exchange]
  slice_lhs 3 4 => rw [MonoidalCategory.associator_naturality_right]
  simp only [Category.assoc]

end Functor

end MonoidalOperad

end MonoidalOperad

/-! ### The operad of sets and bridge to coordinate-free symmetric multicategories -/

/-- Canonical equivalence between the right-associated Cartesian product `tensorList L` of a list
of types `L : List (Type u)` and the dependent product `∀ i : Fin L.length, L[i]`. -/
def tensorListEquivPi : (L : List (Type u)) → tensorList L ≃ ∀ i : Fin L.length, L[i]
  | [] =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun ⟨⟩ ↦ rfl
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  | _ :: Xs =>
    { toFun := fun p ↦ Fin.cases p.1 (tensorListEquivPi Xs p.2)
      invFun := fun f ↦ (f 0, (tensorListEquivPi Xs).symm fun j ↦ f j.succ)
      left_inv := fun p ↦ Prod.ext rfl ((tensorListEquivPi Xs).left_inv p.2)
      right_inv := fun f ↦ funext fun i ↦
        Fin.cases rfl (fun j ↦ congrFun ((tensorListEquivPi Xs).right_inv fun k ↦ f k.succ) j) i }

/-- Inverse of `tensorListEquivPi` on the empty list evaluates to `PUnit.unit`. -/
lemma tensorListEquivPi_nil_symm (f : ∀ i : Fin ([] : List (Type u)).length, [][i]) :
    (tensorListEquivPi []).symm f = PUnit.unit := rfl

/-- Evaluation of `tensorListEquivPi (X :: Xs)` at index `0` projects the head coordinate. -/
lemma tensorListEquivPi_cons_zero (X : Type u) (Xs : List (Type u))
    (p : tensorList (X :: Xs)) : tensorListEquivPi (X :: Xs) p 0 = p.1 := rfl

/-- Evaluation of `tensorListEquivPi (X :: Xs)` at `j.succ` recurses on the tail coordinate. -/
lemma tensorListEquivPi_cons_succ (X : Type u) (Xs : List (Type u))
    (p : tensorList (X :: Xs)) (j : Fin Xs.length) :
    tensorListEquivPi (X :: Xs) p j.succ = tensorListEquivPi Xs p.2 j := rfl

/-- Evaluation of `(tensorListEquivPi (X :: Xs)).symm` splits into `f 0` and the tail tuple. -/
lemma tensorListEquivPi_cons_symm (X : Type u) (Xs : List (Type u))
    (f : ∀ i : Fin (X :: Xs).length, (X :: Xs)[i]) :
    (tensorListEquivPi (X :: Xs)).symm f =
      (f 0, (tensorListEquivPi Xs).symm fun j ↦ f j.succ) := rfl

namespace SetsOperad

/-- Multimorphisms in the operad `Sets` associated to `(Type u, ×, PUnit)`. -/
abbrev Hom (L : List (Type u)) (Y : Type u) : Type u := MonoidalOperad.Hom L Y

/-- Addition on `ℕ` packaged as a binary multimorphism `[ℕ, ℕ] → ℕ` in `Sets`. -/
def natAdd : SetsOperad.Hom [ℕ, ℕ] ℕ :=
  TypeCat.ofHom fun p : ℕ × (ℕ × PUnit) ↦ p.1 + p.2.1

/-- Evaluation of `SetsOperad.natAdd` on an ordered pair padded with `PUnit.unit`. -/
@[simp] lemma natAdd_apply (a b : ℕ) : natAdd (a, b, PUnit.unit) = a + b := rfl

/-- Witness of operadic composition in `Sets`: substituting `natAdd` and the unary identity into
`natAdd` computes ternary addition `(a + b) + c`. -/
lemma comp_natAdd_id_apply (a b c : ℕ) :
    MonoidalOperad.comp natAdd (.cons natAdd (.cons (MonoidalOperad.id ℕ) .nil))
      (a, b, c, PUnit.unit) = (a + b) + c := rfl

/-- Equivalence between list-indexed multimorphisms `SetsOperad.Hom L Y` in the operad of sets and
finite-family multimorphisms `SymmetricMulticategory.Multihom (fun i : Fin L.length ↦ L[i]) Y` in
the canonical coordinate-free symmetric multicategory structure on `Type u`. -/
def equivTypeMultihom (L : List (Type u)) (Y : Type u) :
    SetsOperad.Hom L Y ≃ SymmetricMulticategory.Multihom (fun i : Fin L.length ↦ L[i]) Y where
  toFun Φ x := Φ ((tensorListEquivPi L).symm x)
  invFun θ := TypeCat.ofHom fun p ↦ θ (tensorListEquivPi L p)
  left_inv Φ := by ext p; exact congrArg Φ ((tensorListEquivPi L).symm_apply_apply p)
  right_inv θ := funext fun x ↦ congrArg θ ((tensorListEquivPi L).apply_symm_apply x)

/-- Evaluation of `equivTypeMultihom L Y Φ` on a dependent tuple `x` evaluates `Φ` on
`(tensorListEquivPi L).symm x`. -/
@[simp] lemma equivTypeMultihom_apply (L : List (Type u)) (Y : Type u)
    (Φ : SetsOperad.Hom L Y) (x : ∀ i : Fin L.length, L[i]) :
    equivTypeMultihom L Y Φ x = Φ ((tensorListEquivPi L).symm x) := rfl

/-- Evaluation of `equivTypeMultihom L Y Φ` on `tensorListEquivPi L p` recovers `Φ p`. -/
lemma equivTypeMultihom_apply_tensorListEquivPi (L : List (Type u)) (Y : Type u)
    (Φ : SetsOperad.Hom L Y) (p : tensorList L) :
    equivTypeMultihom L Y Φ (tensorListEquivPi L p) = Φ p := by simp

/-- Evaluation of `(equivTypeMultihom L Y).symm θ` on `p : tensorList L` evaluates `θ` on
`tensorListEquivPi L p`. -/
@[simp] lemma equivTypeMultihom_symm_apply (L : List (Type u)) (Y : Type u)
    (θ : SymmetricMulticategory.Multihom (fun i : Fin L.length ↦ L[i]) Y) (p : tensorList L) :
    (equivTypeMultihom L Y).symm θ p = θ (tensorListEquivPi L p) := rfl

/-- Evaluation of `(equivTypeMultihom L Y).symm θ` on `(tensorListEquivPi L).symm x` recovers
`θ x`. -/
lemma equivTypeMultihom_symm_apply_symm (L : List (Type u)) (Y : Type u)
    (θ : SymmetricMulticategory.Multihom (fun i : Fin L.length ↦ L[i]) Y)
    (x : ∀ i : Fin L.length, L[i]) :
    (equivTypeMultihom L Y).symm θ ((tensorListEquivPi L).symm x) = θ x := by simp

/-- Concrete evaluation witness: under `equivTypeMultihom`, `SetsOperad.natAdd` evaluates on the
dependent tuple associated to `(a, b, PUnit.unit)` to `a + b`. -/
lemma equivTypeMultihom_natAdd_apply (a b : ℕ) :
    equivTypeMultihom [ℕ, ℕ] ℕ natAdd (tensorListEquivPi [ℕ, ℕ] (a, b, PUnit.unit)) = a + b := rfl

end SetsOperad

/-! ### Algebras over monoidal categories and operads -/

section Algebra

/-- A `C`-algebra for a monoidal category `C` is a lax monoidal functor `C ⥤ Type w`. -/
abbrev SMCAlgebra (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    Type (max u₁ v₁ (w + 1)) :=
  LaxMonoidalFunctor C (Type w)

/-- A `D`-algebra for a symmetric colored operad `D` is a multifunctor `D → Type w`. -/
abbrev OperadAlgebra (D : Type u₁) [SymmetricMulticategory.{v₁, u₁} D] :
    Type (max u₁ v₁ (w + 1)) :=
  Multifunctor D (Type w)

namespace SMCAlgebra

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The underlying operad algebra action of a `C`-algebra `A`, sending an operad morphism
`Φ : X₁, ..., Xₙ → Y` to a function `A(X₁) × ... × A(Xₙ) → A(Y)`. -/
def eval (A : SMCAlgebra.{u₁, v₁, w} C) {L : List C} {Y : C} (Φ : MonoidalOperad.Hom L Y) :
    SetsOperad.Hom (L.map A.obj) (A.obj Y) :=
  MonoidalOperad.mapFunctor A.toFunctor Φ

/-- Definitional characterization of `SMCAlgebra.eval`. -/
lemma eval_def (A : SMCAlgebra.{u₁, v₁, w} C) {L : List C} {Y : C} (Φ : MonoidalOperad.Hom L Y) :
    eval A Φ = MonoidalOperad.mapFunctor A.toFunctor Φ := rfl

/-- Evaluation of `SMCAlgebra.eval` on the unary operad identity yields the unary operad
identity in `Sets`. -/
@[simp] theorem eval_id (A : SMCAlgebra.{u₁, v₁, w} C) (X : C) :
    eval A (MonoidalOperad.id X) = MonoidalOperad.id (A.obj X) :=
  MonoidalOperad.mapFunctor_id A.toFunctor X

/-- Evaluation of `SMCAlgebra.eval` preserves operadic composition. -/
theorem eval_comp (A : SMCAlgebra.{u₁, v₁, w} C)
    {Ls : List (List C)} {L : List C} {Z : C}
    (Φ : MonoidalOperad.Hom L Z) (ψs : MonoidalOperad.HomList Ls L) :
    eval A (MonoidalOperad.comp Φ ψs) =
      eqToHom (congrArg tensorList List.map_flatten) ≫
        MonoidalOperad.comp (eval A Φ) (ψs.mapFunctor A.toFunctor) :=
  MonoidalOperad.mapFunctor_comp A.toFunctor Φ ψs

/-- Evaluation of `SMCAlgebra.eval` for a symmetric lax braided algebra commutes with swapping the
first two inputs of a multimorphism. -/
theorem eval_swap [SymmetricCategory C] (A : LaxBraidedFunctor C (Type w))
    {X Y : C} {Xs : List C} {Z : C} (Φ : MonoidalOperad.Hom (X :: Y :: Xs) Z) :
    eval A.toLaxMonoidalFunctor (MonoidalOperad.swap Φ) =
      MonoidalOperad.swap (eval A.toLaxMonoidalFunctor Φ) :=
  MonoidalOperad.mapFunctor_swap A.toFunctor Φ

end SMCAlgebra

end Algebra

end Papers.arxiv_1408_1598
