module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Papers.arxiv_1408_1598.TypedFinSet

/-!
# Dependent Products of Typed Finite Sets

This module formalizes the contravariant dependent product functor
`TypedFinSet.depProdFunctor : (TypedFinSet C)ᵒᵖ ⥤ C` sending each `C`-typed finite set `(A, τ)` to
the finite product `∏_{a ∈ A} τ(a)` in `C` and each typed function `q : (A, τ) ⟶ (A', τ')` to the
induced coordinate-reindexing map `∏_{a' ∈ A'} τ'(a') ⟶ ∏_{a ∈ A} τ(a)`. When `C` has finite
products, dependent products distribute canonically over indexed finite coproducts; when `C` is a
Cartesian monoidal category, `depProdFunctor` is strong monoidal (and strong braided monoidal
whenever `C` is braided).

## Main declarations

* `Papers.arxiv_1408_1598.TypedFinSet.depProdObj`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdMap`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdFunctor`: dependent product objects, contravariant
  action on typed functions, and the dependent product functor `(TypedFinSet C)ᵒᵖ ⥤ C`.
* `Papers.arxiv_1408_1598.TypedFinSet.depProdSigmaIso`: canonical distributivity isomorphism
  `depProdObj (sigma A) ≅ ∏ᶜ fun i ↦ depProdObj (A i)` over indexed finite coproducts.
* `Papers.arxiv_1408_1598.TypedFinSet.depProdEmptyIso`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdSumIso`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdMap_codiag_comp_inv`: canonical monoidal unit and
  binary sum isomorphisms and compatibility of codiagonals with Cartesian diagonals.
* `Papers.arxiv_1408_1598.TypedFinSet.depProdCoreMonoidal`,
  `Papers.arxiv_1408_1598.TypedFinSet.instMonoidalDepProdFunctor`,
  `Papers.arxiv_1408_1598.TypedFinSet.instBraidedDepProdFunctor`: strong monoidal and strong
  braided monoidal structures on `depProdFunctor`.

## Source correspondence

Corresponds to Section 2.2 (part 2) of `main.tex`
(`arXiv:1408.1598`):

* Definition 2.5: `Papers.arxiv_1408_1598.TypedFinSet.depProdObj`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdMap`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdMap_comp_π`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdFunctor`.
* Lemma 2.6 (strong monoidality of dependent products):
  `Papers.arxiv_1408_1598.TypedFinSet.depProdEmptyIso`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdSumIso`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdCoreMonoidal`,
  `Papers.arxiv_1408_1598.TypedFinSet.instMonoidalDepProdFunctor`,
  `Papers.arxiv_1408_1598.TypedFinSet.instBraidedDepProdFunctor`,
  `Papers.arxiv_1408_1598.TypedFinSet.depProdSigmaIso`.
-/

@[expose] public section

namespace Papers.arxiv_1408_1598

open CategoryTheory MonoidalCategory BraidedCategory Limits Opposite

universe u v

namespace TypedFinSet

section DepProd

variable {C : Type u} [Category.{v} C]

section HasFiniteProducts

variable [HasFiniteProducts C]

/-- The dependent product `∏_{a ∈ A} τ(a)` in `C` of a `C`-typed finite set `(A, τ)`. -/
noncomputable abbrev depProdObj (X : TypedFinSet C) : C :=
  ∏ᶜ X.typing

/-- The contravariant morphism `depProdObj Y ⟶ depProdObj X` induced by a `C`-typed function
`q : X ⟶ Y`. -/
noncomputable def depProdMap {X Y : TypedFinSet C} (q : X ⟶ Y) :
    depProdObj Y ⟶ depProdObj X :=
  Pi.lift fun a ↦ Pi.π Y.typing (q.toFun a) ≫ eqToHom (q.typing_comp a)

/-- Composing `depProdMap q` with the coordinate projection at `a` yields the projection at
`q.toFun a` up to `eqToHom (q.typing_comp a)`. -/
@[reassoc (attr := simp)]
theorem depProdMap_comp_π {X Y : TypedFinSet C} (q : X ⟶ Y) (a : X.carrier) :
    depProdMap q ≫ Pi.π X.typing a =
      Pi.π Y.typing (q.toFun a) ≫ eqToHom (q.typing_comp a) :=
  Pi.lift_comp_π _ a

/-- `depProdMap` sends the identity morphism to the identity. -/
@[simp]
theorem depProdMap_id (X : TypedFinSet C) :
    depProdMap (𝟙 X) = 𝟙 (depProdObj X) := by
  ext a
  simp

/-- `depProdMap` reverses composition of typed functions. -/
@[simp]
theorem depProdMap_comp {X Y Z : TypedFinSet C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    depProdMap (f ≫ g) = depProdMap g ≫ depProdMap f := by
  ext a
  simp

/-- The contravariant dependent product functor `(TypedFinSet C)ᵒᵖ ⥤ C`. -/
noncomputable def depProdFunctor : (TypedFinSet C)ᵒᵖ ⥤ C where
  obj X := depProdObj X.unop
  map q := depProdMap q.unop

/-- Evaluation of `depProdFunctor` on an object `X : (TypedFinSet C)ᵒᵖ`. -/
@[simp]
lemma depProdFunctor_obj (X : (TypedFinSet C)ᵒᵖ) :
    (depProdFunctor (C := C)).obj X = depProdObj X.unop := rfl

/-- Evaluation of `depProdFunctor` on a morphism `q : X ⟶ Y`. -/
@[simp]
lemma depProdFunctor_map {X Y : (TypedFinSet C)ᵒᵖ} (q : X ⟶ Y) :
    (depProdFunctor (C := C)).map q = depProdMap q.unop := rfl

/-- Composing `depProdMap (inl X Y)` with `Pi.π X.typing a` cancels the trivial `eqToHom`. -/
@[reassoc]
lemma depProdMap_inl_comp_π (X Y : TypedFinSet C) (a : X.carrier) :
    depProdMap (inl X Y) ≫ Pi.π X.typing a = Pi.π (sum X Y).typing (Sum.inl a) := by
  rw [depProdMap_comp_π]
  have heq : eqToHom ((inl X Y).typing_comp a) = 𝟙 (X.typing a) := eqToHom_refl _ _
  dsimp only [inl_toFun] at heq ⊢
  rw [heq]
  exact Category.comp_id _

/-- Composing `depProdMap (inr X Y)` with `Pi.π Y.typing b` cancels the trivial `eqToHom`. -/
@[reassoc]
lemma depProdMap_inr_comp_π (X Y : TypedFinSet C) (b : Y.carrier) :
    depProdMap (inr X Y) ≫ Pi.π Y.typing b = Pi.π (sum X Y).typing (Sum.inr b) := by
  rw [depProdMap_comp_π]
  have heq : eqToHom ((inr X Y).typing_comp b) = 𝟙 (Y.typing b) := eqToHom_refl _ _
  dsimp only [inr_toFun] at heq ⊢
  rw [heq]
  exact Category.comp_id _

/-- Composing `depProdMap (sigmaIn A i)` with `Pi.π (A i).typing a` cancels `eqToHom`. -/
@[reassoc]
lemma depProdMap_sigmaIn_comp_π {I : Type} [Fintype I] (A : I → TypedFinSet C)
    (i : I) (a : (A i).carrier) :
    depProdMap (sigmaIn A i) ≫ Pi.π (A i).typing a = Pi.π (sigma A).typing ⟨i, a⟩ := by
  rw [depProdMap_comp_π]
  have heq : eqToHom ((sigmaIn A i).typing_comp a) = 𝟙 ((A i).typing a) := eqToHom_refl _ _
  dsimp only [sigmaIn_toFun] at heq ⊢
  rw [heq]
  exact Category.comp_id _

/-- Canonical isomorphism `depProdObj (sigma A) ≅ ∏ᶜ fun i ↦ depProdObj (A i)` for any finite
family of `C`-typed finite sets `A : I → TypedFinSet C`. -/
noncomputable def depProdSigmaIso {I : Type} [Fintype I] (A : I → TypedFinSet C) :
    depProdObj (sigma A) ≅ ∏ᶜ fun i ↦ depProdObj (A i) where
  hom := Pi.lift fun i ↦ depProdMap (sigmaIn A i)
  inv := Pi.lift fun p ↦ Pi.π (fun i ↦ depProdObj (A i)) p.1 ≫ Pi.π (A p.1).typing p.2
  hom_inv_id := by
    ext ⟨i, a⟩
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, depProdMap_sigmaIn_comp_π,
      Category.id_comp]
  inv_hom_id := by
    ext i a
    simp only [Category.assoc, Pi.lift_comp_π, depProdMap_sigmaIn_comp_π, Category.id_comp]

/-- Composing `(depProdSigmaIso A).hom` with the `i`-th outer projection gives `depProdMap` of the
`i`-th coproduct inclusion. -/
@[reassoc (attr := simp)]
theorem depProdSigmaIso_hom_π {I : Type} [Fintype I] (A : I → TypedFinSet C) (i : I) :
    (depProdSigmaIso A).hom ≫ Pi.π (fun j ↦ depProdObj (A j)) i = depProdMap (sigmaIn A i) :=
  Pi.lift_comp_π _ i

/-- Composing `(depProdSigmaIso A).hom` with outer projection `i` and inner projection `a` yields
the projection at `⟨i, a⟩`. -/
@[reassoc]
theorem depProdSigmaIso_hom_π_π {I : Type} [Fintype I] (A : I → TypedFinSet C)
    (i : I) (a : (A i).carrier) :
    (depProdSigmaIso A).hom ≫ Pi.π (fun j ↦ depProdObj (A j)) i ≫ Pi.π (A i).typing a =
      Pi.π (sigma A).typing ⟨i, a⟩ := by
  rw [depProdSigmaIso_hom_π_assoc, depProdMap_sigmaIn_comp_π]

/-- Composing `(depProdSigmaIso A).inv` with the projection at `p : Σ i, (A i).carrier` yields
the iterated projection `Pi.π _ p.1 ≫ Pi.π _ p.2`. -/
@[reassoc (attr := simp)]
theorem depProdSigmaIso_inv_π {I : Type} [Fintype I] (A : I → TypedFinSet C)
    (p : (sigma A).carrier) :
    (depProdSigmaIso A).inv ≫ Pi.π (sigma A).typing p =
      Pi.π (fun i ↦ depProdObj (A i)) p.1 ≫ Pi.π (A p.1).typing p.2 :=
  Pi.lift_comp_π _ p

end HasFiniteProducts

section CartesianMonoidal

variable [CartesianMonoidalCategory C]

/-- Canonical isomorphism `𝟙_ C ≅ depProdObj empty` in a Cartesian monoidal category. -/
noncomputable def depProdEmptyIso : 𝟙_ C ≅ depProdObj (empty (C := C)) where
  hom := Pi.lift fun a ↦ a.elim
  inv := CartesianMonoidalCategory.toUnit _
  hom_inv_id := CartesianMonoidalCategory.toUnit_unique _ _
  inv_hom_id := by
    ext a
    exact a.elim

/-- Inverse map of `depProdEmptyIso` is the terminal morphism `toUnit`. -/
@[simp]
lemma depProdEmptyIso_inv :
    (depProdEmptyIso (C := C)).inv = CartesianMonoidalCategory.toUnit _ := rfl

/-- Canonical isomorphism `depProdObj X ⊗ depProdObj Y ≅ depProdObj (sum X Y)` in a Cartesian
monoidal category. -/
noncomputable def depProdSumIso (X Y : TypedFinSet C) :
    depProdObj X ⊗ depProdObj Y ≅ depProdObj (sum X Y) where
  hom := Pi.lift fun p ↦ match p with
    | .inl a => CartesianMonoidalCategory.fst _ _ ≫ Pi.π X.typing a
    | .inr b => CartesianMonoidalCategory.snd _ _ ≫ Pi.π Y.typing b
  inv := CartesianMonoidalCategory.lift (depProdMap (inl X Y)) (depProdMap (inr X Y))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · ext a
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc,
        depProdMap_inl_comp_π, Category.id_comp, Pi.lift_comp_π]
    · ext b
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd_assoc,
        depProdMap_inr_comp_π, Category.id_comp, Pi.lift_comp_π]
  inv_hom_id := by
    ext (a | b)
    · rw [Category.assoc, Pi.lift_comp_π, CartesianMonoidalCategory.lift_fst_assoc,
        depProdMap_inl_comp_π, Category.id_comp]
    · rw [Category.assoc, Pi.lift_comp_π, CartesianMonoidalCategory.lift_snd_assoc,
        depProdMap_inr_comp_π, Category.id_comp]

/-- Composing `(depProdSumIso X Y).hom` with the projection at `Sum.inl a`. -/
@[reassoc (attr := simp)]
theorem depProdSumIso_hom_π_inl (X Y : TypedFinSet C) (a : X.carrier) :
    (depProdSumIso X Y).hom ≫ Pi.π (sum X Y).typing (Sum.inl a) =
      CartesianMonoidalCategory.fst _ _ ≫ Pi.π X.typing a :=
  Pi.lift_comp_π _ (Sum.inl a)

/-- Composing `(depProdSumIso X Y).hom` with the projection at `Sum.inr b`. -/
@[reassoc (attr := simp)]
theorem depProdSumIso_hom_π_inr (X Y : TypedFinSet C) (b : Y.carrier) :
    (depProdSumIso X Y).hom ≫ Pi.π (sum X Y).typing (Sum.inr b) =
      CartesianMonoidalCategory.snd _ _ ≫ Pi.π Y.typing b :=
  Pi.lift_comp_π _ (Sum.inr b)

/-- Composing `(depProdSumIso X Y).inv` with the first Cartesian projection. -/
@[reassoc (attr := simp)]
theorem depProdSumIso_inv_fst (X Y : TypedFinSet C) :
    (depProdSumIso X Y).inv ≫ CartesianMonoidalCategory.fst _ _ = depProdMap (inl X Y) :=
  CartesianMonoidalCategory.lift_fst _ _

/-- Composing `(depProdSumIso X Y).inv` with the second Cartesian projection. -/
@[reassoc (attr := simp)]
theorem depProdSumIso_inv_snd (X Y : TypedFinSet C) :
    (depProdSumIso X Y).inv ≫ CartesianMonoidalCategory.snd _ _ = depProdMap (inr X Y) :=
  CartesianMonoidalCategory.lift_snd _ _

/-- The dependent product sends the codiagonal `sum X X ⟶ X` to the Cartesian diagonal
`lift (𝟙 _) (𝟙 _)` up to `depProdSumIso`. -/
theorem depProdMap_codiag_comp_inv (X : TypedFinSet C) :
    depProdMap (codiag X) ≫ (depProdSumIso X X).inv =
      CartesianMonoidalCategory.lift (𝟙 (depProdObj X)) (𝟙 (depProdObj X)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [← depProdMap_comp]
  · simp [← depProdMap_comp]

private lemma depProdMap_leftUnitor_inv_comp_π (X : TypedFinSet C) (a : X.carrier) :
    depProdMap (λ_ X).inv ≫ Pi.π X.typing a =
      Pi.π (sum empty X).typing (Sum.inr a) := by
  dsimp only [← tensorUnit_eq, ← tensorObj_eq]
  rw [depProdMap_comp_π]
  have heq : eqToHom ((λ_ X).inv.typing_comp a) = 𝟙 (X.typing a) := eqToHom_refl _ _
  dsimp only [leftUnitor_inv_toFun] at heq ⊢
  rw [heq]
  exact Category.comp_id _

private lemma depProdMap_rightUnitor_inv_comp_π (X : TypedFinSet C) (a : X.carrier) :
    depProdMap (ρ_ X).inv ≫ Pi.π X.typing a =
      Pi.π (sum X empty).typing (Sum.inl a) := by
  dsimp only [← tensorUnit_eq, ← tensorObj_eq]
  rw [depProdMap_comp_π]
  have heq : eqToHom ((ρ_ X).inv.typing_comp a) = 𝟙 (X.typing a) := eqToHom_refl _ _
  dsimp only [rightUnitor_inv_toFun] at heq ⊢
  rw [heq]
  exact Category.comp_id _

private lemma depProdMap_associator_inv_inl (X Y Z : TypedFinSet C) (a : X.carrier) :
    depProdMap (α_ X Y Z).inv ≫ Pi.π (sum X (sum Y Z)).typing (Sum.inl a) =
      Pi.π (sum (sum X Y) Z).typing (Sum.inl (Sum.inl a)) :=
  (depProdMap_comp_π (α_ X Y Z).inv (Sum.inl a)).trans (Category.comp_id _)

private lemma depProdMap_associator_inv_inr_inl (X Y Z : TypedFinSet C) (b : Y.carrier) :
    depProdMap (α_ X Y Z).inv ≫
        Pi.π (sum X (sum Y Z)).typing (Sum.inr (Sum.inl b)) =
      Pi.π (sum (sum X Y) Z).typing (Sum.inl (Sum.inr b)) :=
  (depProdMap_comp_π (α_ X Y Z).inv (Sum.inr (Sum.inl b))).trans (Category.comp_id _)

private lemma depProdMap_associator_inv_inr_inr (X Y Z : TypedFinSet C) (c : Z.carrier) :
    depProdMap (α_ X Y Z).inv ≫
        Pi.π (sum X (sum Y Z)).typing (Sum.inr (Sum.inr c)) =
      Pi.π (sum (sum X Y) Z).typing (Sum.inr c) :=
  (depProdMap_comp_π (α_ X Y Z).inv (Sum.inr (Sum.inr c))).trans (Category.comp_id _)

private lemma depProdMap_braiding_hom_inl (X Y : TypedFinSet C) (b : Y.carrier) :
    depProdMap (β_ Y X).hom ≫ Pi.π (sum Y X).typing (Sum.inl b) =
      Pi.π (sum X Y).typing (Sum.inr b) :=
  (depProdMap_comp_π (β_ Y X).hom (Sum.inl b)).trans (Category.comp_id _)

private lemma depProdMap_braiding_hom_inr (X Y : TypedFinSet C) (a : X.carrier) :
    depProdMap (β_ Y X).hom ≫ Pi.π (sum Y X).typing (Sum.inr a) =
      Pi.π (sum X Y).typing (Sum.inl a) :=
  (depProdMap_comp_π (β_ Y X).hom (Sum.inr a)).trans (Category.comp_id _)

/-- Explicit `CoreMonoidal` structure on `depProdFunctor : (TypedFinSet C)ᵒᵖ ⥤ C`. -/
noncomputable def depProdCoreMonoidal : (depProdFunctor (C := C)).CoreMonoidal where
  εIso := depProdEmptyIso
  μIso X Y := depProdSumIso X.unop Y.unop
  μIso_hom_natural_left f X' := by
    dsimp only [depProdFunctor_obj, depProdFunctor_map, unop_tensorObj, unop_whiskerRight,
      tensorObj_eq]
    ext (a | b)
    · rw [Category.assoc, depProdSumIso_hom_π_inl,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, depProdMap_comp_π, Category.assoc]
      have hrhs := depProdMap_comp_π (f.unop ▷ X'.unop) (Sum.inl a)
      dsimp only [whiskerRight_toFun, Sum.map_inl, tensorObj_eq] at hrhs
      rw [hrhs, depProdSumIso_hom_π_inl_assoc]
    · rw [Category.assoc, depProdSumIso_hom_π_inr,
        CartesianMonoidalCategory.whiskerRight_snd_assoc, Category.assoc]
      have hrhs :
          depProdMap (f.unop ▷ X'.unop) ≫
              Pi.π (sum _ X'.unop).typing (Sum.inr b) =
            Pi.π (sum _ X'.unop).typing (Sum.inr b) :=
        (depProdMap_comp_π (f.unop ▷ X'.unop) (Sum.inr b)).trans (Category.comp_id _)
      rw [hrhs, depProdSumIso_hom_π_inr]
  μIso_hom_natural_right X f := by
    dsimp only [depProdFunctor_obj, depProdFunctor_map, unop_tensorObj, unop_whiskerLeft,
      tensorObj_eq]
    ext (a | b)
    · rw [Category.assoc, depProdSumIso_hom_π_inl,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc, Category.assoc]
      have hrhs :
          depProdMap (X.unop ◁ f.unop) ≫
              Pi.π (sum X.unop _).typing (Sum.inl a) =
            Pi.π (sum X.unop _).typing (Sum.inl a) :=
        (depProdMap_comp_π (X.unop ◁ f.unop) (Sum.inl a)).trans (Category.comp_id _)
      rw [hrhs, depProdSumIso_hom_π_inl]
    · rw [Category.assoc, depProdSumIso_hom_π_inr,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc, depProdMap_comp_π, Category.assoc]
      have hrhs := depProdMap_comp_π (X.unop ◁ f.unop) (Sum.inr b)
      dsimp only [whiskerLeft_toFun, Sum.map_inr, tensorObj_eq] at hrhs
      rw [hrhs, depProdSumIso_hom_π_inr_assoc]
  associativity X Y Z := by
    dsimp only [depProdFunctor_obj, depProdFunctor_map, unop_tensorObj, tensorObj_eq,
      unop_hom_associator]
    ext (a | (b | c))
    · rw [Category.assoc, Category.assoc, depProdMap_associator_inv_inl,
        depProdSumIso_hom_π_inl, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        depProdSumIso_hom_π_inl, Category.assoc, Category.assoc,
        depProdSumIso_hom_π_inl, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
        CartesianMonoidalCategory.associator_hom_fst_assoc]
    · rw [Category.assoc, Category.assoc, depProdMap_associator_inv_inr_inl,
        depProdSumIso_hom_π_inl, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        depProdSumIso_hom_π_inr, Category.assoc, Category.assoc,
        depProdSumIso_hom_π_inr, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
        depProdSumIso_hom_π_inl, CartesianMonoidalCategory.associator_hom_snd_fst_assoc]
    · rw [Category.assoc, Category.assoc, depProdMap_associator_inv_inr_inr,
        depProdSumIso_hom_π_inr, CartesianMonoidalCategory.whiskerRight_snd_assoc,
        Category.assoc, Category.assoc, depProdSumIso_hom_π_inr,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc, depProdSumIso_hom_π_inr,
        CartesianMonoidalCategory.associator_hom_snd_snd_assoc]
  left_unitality X := by
    dsimp only [depProdFunctor_obj, depProdFunctor_map, unop_tensorObj, unop_tensorUnit,
      tensorObj_eq, tensorUnit_eq, unop_hom_leftUnitor]
    ext a
    rw [Category.assoc, Category.assoc, depProdMap_leftUnitor_inv_comp_π,
      depProdSumIso_hom_π_inr, CartesianMonoidalCategory.whiskerRight_snd_assoc,
      CartesianMonoidalCategory.leftUnitor_hom]
  right_unitality X := by
    dsimp only [depProdFunctor_obj, depProdFunctor_map, unop_tensorObj, unop_tensorUnit,
      tensorObj_eq, tensorUnit_eq, unop_hom_rightUnitor]
    ext a
    rw [Category.assoc, Category.assoc, depProdMap_rightUnitor_inv_comp_π,
      depProdSumIso_hom_π_inl, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
      CartesianMonoidalCategory.rightUnitor_hom]

/-- Strong monoidal structure on the dependent product functor `depProdFunctor`. -/
noncomputable instance instMonoidalDepProdFunctor : (depProdFunctor (C := C)).Monoidal :=
  (depProdCoreMonoidal (C := C)).toMonoidal

/-- Unit coherence morphism `ε` of `depProdFunctor` equals `depProdEmptyIso.hom`. -/
@[simp]
lemma depProdFunctor_ε :
    Functor.LaxMonoidal.ε (depProdFunctor (C := C)) = depProdEmptyIso.hom := rfl

/-- Counit coherence morphism `η` of `depProdFunctor` equals `depProdEmptyIso.inv`. -/
@[simp]
lemma depProdFunctor_η :
    Functor.OplaxMonoidal.η (depProdFunctor (C := C)) = depProdEmptyIso.inv := rfl

/-- Tensorator `μ` of `depProdFunctor` equals `(depProdSumIso X.unop Y.unop).hom`. -/
@[simp]
lemma depProdFunctor_μ (X Y : (TypedFinSet C)ᵒᵖ) :
    Functor.LaxMonoidal.μ (depProdFunctor (C := C)) X Y =
      (depProdSumIso X.unop Y.unop).hom := rfl

/-- Cotensorator `δ` of `depProdFunctor` equals `(depProdSumIso X.unop Y.unop).inv`. -/
@[simp]
lemma depProdFunctor_δ (X Y : (TypedFinSet C)ᵒᵖ) :
    Functor.OplaxMonoidal.δ (depProdFunctor (C := C)) X Y =
      (depProdSumIso X.unop Y.unop).inv := rfl

/-- Strong braided monoidal structure on the dependent product functor `depProdFunctor`. -/
noncomputable instance instBraidedDepProdFunctor [BraidedCategory C] :
    (depProdFunctor (C := C)).Braided where
  braided X Y := by
    dsimp only [depProdFunctor_obj, depProdFunctor_map, depProdFunctor_μ, unop_tensorObj,
      tensorObj_eq, unop_hom_braiding]
    ext (b | a)
    · rw [Category.assoc, depProdMap_braiding_hom_inl, depProdSumIso_hom_π_inr, Category.assoc,
        depProdSumIso_hom_π_inl, CartesianMonoidalCategory.braiding_hom_fst_assoc]
    · rw [Category.assoc, depProdMap_braiding_hom_inr, depProdSumIso_hom_π_inl, Category.assoc,
        depProdSumIso_hom_π_inr, CartesianMonoidalCategory.braiding_hom_snd_assoc]

end CartesianMonoidal

end DepProd

end TypedFinSet

end Papers.arxiv_1408_1598

end
