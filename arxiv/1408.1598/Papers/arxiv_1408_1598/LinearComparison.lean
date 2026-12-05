module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.GeneralAlgebra
public import Papers.arxiv_1408_1598.LinearAlgebra

/-!
# Comparison Between the Linear and General Wiring-Diagram Algebras

This module formalizes Remark 5.6 (Eq. (16)) of `arXiv:1408.1598` under standard Lean
axioms, constructing the monoidal natural transformation
`linearToGeneral : linearFunctor ⟶ linToManWiringFunctor ⋙ generalFunctor` comparing the linear
`W_L`-algebra `linearAlgebra` with the general `W`-algebra `generalAlgebra` along the faithful
strong symmetric monoidal inclusion `linToManWiringFunctor : WiringBox LinEuc ⥤ WiringBox SmoothMan`
(`W_i`).

## Main declarations

* `Papers.arxiv_1408_1598.depProdLinToManIso`,
  `Papers.arxiv_1408_1598.depProdLinToManIso_hom_comp_π`,
  `Papers.arxiv_1408_1598.depProdLinToManIso_hom_naturality`,
  `Papers.arxiv_1408_1598.depProdLinToManIso_empty`,
  `Papers.arxiv_1408_1598.depProdLinToManIso_sum`,
  `Papers.arxiv_1408_1598.depProdLinToManIso_depProdOut`,
  `Papers.arxiv_1408_1598.depProdLinToManIso_depProdIn`: canonical diffeomorphism commuting
  `linToMan` with dependent products, empty/sum products, and wiring-diagram maps.
* `Papers.arxiv_1408_1598.rawLinToRaw`,
  `Papers.arxiv_1408_1598.rawLinToRawIso`,
  `Papers.arxiv_1408_1598.rawLinToRaw_respects_stateIso`,
  `Papers.arxiv_1408_1598.rawLinToRaw_rawLinMap`,
  `Papers.arxiv_1408_1598.rawLinToRaw_rawLinEps_stateIso`,
  `Papers.arxiv_1408_1598.rawLinToRaw_rawLinMu_stateIso`: raw translation of linear open
  dynamical systems to smooth open dynamical systems, preserving `StateIso`, strictly intertwining
  wiring-diagram actions, and respecting the lax monoidal unit and multiplication up to `StateIso`.
* `Papers.arxiv_1408_1598.linearToGeneral`,
  `Papers.arxiv_1408_1598.instIsMonoidalLinearToGeneral`,
  `Papers.arxiv_1408_1598.linearToGeneralList`,
  `Papers.arxiv_1408_1598.linearToGeneral_eval`,
  `Papers.arxiv_1408_1598.linearToGeneral_eval_list`: the monoidal natural transformation
  `ε : L ⟶ G ∘ W_i` (Eq. (16)) and operadic evaluation compatibility.

## Source correspondence

Corresponds to Remark 5.6 (Eq. (16)) of `main.tex`
(`arXiv:1408.1598`).
-/

public section
noncomputable section

namespace Papers.arxiv_1408_1598

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite

/-! ### Dependent-product comparison diffeomorphism for `linToMan` -/

/-- Canonical diffeomorphism commuting `linToMan : LinEuc ⥤ SmoothMan` with dependent products of
`LinEuc`-typed finite sets. -/
def depProdLinToManIso (A : TypedFinSet LinEuc) :
    linToMan.obj A.depProdObj ≅ ((TypedFinSet.mapFunctor linToMan).obj A).depProdObj :=
  linToMan.mapIso (LinEuc.piIso A.typing) ≪≫
    linToManPiIso A.typing ≪≫
    (SmoothMan.piIso ((TypedFinSet.mapFunctor linToMan).obj A).typing).symm

/-- Composing `(depProdLinToManIso A).hom` with a coordinate projection recovers the image of the
linear coordinate projection under `linToMan`. -/
@[reassoc (attr := simp)]
theorem depProdLinToManIso_hom_comp_π (A : TypedFinSet LinEuc) (a : A.carrier) :
    (depProdLinToManIso A).hom ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj A).typing a =
      linToMan.map (Pi.π A.typing a) := by
  change (linToMan.map (LinEuc.piIso A.typing).hom ≫ (linToManPiIso A.typing).hom ≫
      (SmoothMan.piIso (fun x : A.carrier ↦ linToMan.obj (A.typing x))).inv) ≫
      Pi.π (fun x : A.carrier ↦ linToMan.obj (A.typing x)) a = _
  rw [Category.assoc, Category.assoc, SmoothMan.piIso_inv_comp_π,
    linToManPiIso_hom_comp_piProj, ← linToMan.map_comp, LinEuc.piIso_hom_comp_piProj]

/-- Naturality of `(depProdLinToManIso _).hom` with respect to `TypedFinSet.depProdMap`. -/
@[reassoc]
theorem depProdLinToManIso_hom_naturality {A B : TypedFinSet LinEuc} (q : A ⟶ B) :
    linToMan.map (TypedFinSet.depProdMap q) ≫ (depProdLinToManIso A).hom =
      (depProdLinToManIso B).hom ≫
        TypedFinSet.depProdMap ((TypedFinSet.mapFunctor linToMan).map q) := by
  apply Limits.Pi.hom_ext
  intro a
  let a₀ : A.carrier := a
  have hL : (linToMan.map (TypedFinSet.depProdMap q) ≫ (depProdLinToManIso A).hom) ≫
      Pi.π ((TypedFinSet.mapFunctor linToMan).obj A).typing a =
      linToMan.map (Pi.π B.typing (q.toFun a₀)) ≫
        eqToHom (congrArg linToMan.obj (q.typing_comp a₀)) := by
    have h1 : (linToMan.map (TypedFinSet.depProdMap q) ≫ (depProdLinToManIso A).hom) ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj A).typing a =
        linToMan.map (TypedFinSet.depProdMap q) ≫ linToMan.map (Pi.π A.typing a₀) :=
      (Category.assoc _ _ _).trans
        (congrArg (linToMan.map (TypedFinSet.depProdMap q) ≫ ·)
          (depProdLinToManIso_hom_comp_π A a₀))
    have h2 : linToMan.map (TypedFinSet.depProdMap q) ≫ linToMan.map (Pi.π A.typing a₀) =
        linToMan.map (Pi.π B.typing (q.toFun a₀)) ≫
          eqToHom (congrArg linToMan.obj (q.typing_comp a₀)) := by
      rw [← linToMan.map_comp, TypedFinSet.depProdMap_comp_π, linToMan.map_comp, eqToHom_map]
    exact h1.trans h2
  have hR : ((depProdLinToManIso B).hom ≫
      TypedFinSet.depProdMap ((TypedFinSet.mapFunctor linToMan).map q)) ≫
      Pi.π ((TypedFinSet.mapFunctor linToMan).obj A).typing a =
      linToMan.map (Pi.π B.typing (q.toFun a₀)) ≫
        eqToHom (congrArg linToMan.obj (q.typing_comp a₀)) := by
    rw [Category.assoc, TypedFinSet.depProdMap_comp_π]
    exact congrArg (· ≫ eqToHom (congrArg linToMan.obj (q.typing_comp a₀)))
      (depProdLinToManIso_hom_comp_π B (q.toFun a₀))
  exact hL.trans hR.symm

/-- Naturality of `(depProdLinToManIso _).inv` with respect to `TypedFinSet.depProdMap`. -/
@[reassoc]
theorem depProdLinToManIso_inv_naturality {A B : TypedFinSet LinEuc} (q : A ⟶ B) :
    TypedFinSet.depProdMap ((TypedFinSet.mapFunctor linToMan).map q) ≫
        (depProdLinToManIso A).inv =
      (depProdLinToManIso B).inv ≫ linToMan.map (TypedFinSet.depProdMap q) := by
  rw [Iso.comp_inv_eq, Category.assoc, depProdLinToManIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- Compatibility of `depProdLinToManIso` with `TypedFinSet.depProdEmptyIso`. -/
@[reassoc]
theorem depProdLinToManIso_empty :
    linToMan.map (TypedFinSet.depProdEmptyIso (C := LinEuc)).hom ≫
        (depProdLinToManIso TypedFinSet.empty).hom =
      linToManZeroIso.hom ≫ (TypedFinSet.depProdEmptyIso (C := SmoothMan)).hom ≫
        TypedFinSet.depProdMap (Functor.OplaxMonoidal.η (TypedFinSet.mapFunctor linToMan)) := by
  apply Limits.Pi.hom_ext
  intro a
  exact a.elim

private lemma linToManProdIso_inv_comp_map_fst (E F : LinEuc) :
    (linToManProdIso E F).inv ≫ linToMan.map (LinEuc.prodFst E F) =
      SmoothMan.prodFst (linToMan.obj E) (linToMan.obj F) := by
  rw [← linToManProdIso_hom_comp_fst, Iso.inv_hom_id_assoc]

private lemma linToManProdIso_inv_comp_map_snd (E F : LinEuc) :
    (linToManProdIso E F).inv ≫ linToMan.map (LinEuc.prodSnd E F) =
      SmoothMan.prodSnd (linToMan.obj E) (linToMan.obj F) := by
  rw [← linToManProdIso_hom_comp_snd, Iso.inv_hom_id_assoc]

private lemma depProdMap_δ_comp_π_inl (A B : TypedFinSet LinEuc) (a : A.carrier) :
    TypedFinSet.depProdMap (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) A B) ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inl a) =
      Pi.π (((TypedFinSet.mapFunctor linToMan).obj A).sum
        ((TypedFinSet.mapFunctor linToMan).obj B)).typing (Sum.inl a) := by
  let p : ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).carrier := Sum.inl a
  have h := TypedFinSet.depProdMap_comp_π
    (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) A B) p
  have heq : eqToHom ((Functor.OplaxMonoidal.δ
      (TypedFinSet.mapFunctor linToMan) A B).typing_comp p) =
      𝟙 (linToMan.obj (A.typing a)) := eqToHom_refl _ _
  exact h.trans ((congrArg (_ ≫ ·) heq).trans (Category.comp_id _))

private lemma depProdMap_δ_comp_π_inr (A B : TypedFinSet LinEuc) (b : B.carrier) :
    TypedFinSet.depProdMap (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) A B) ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inr b) =
      Pi.π (((TypedFinSet.mapFunctor linToMan).obj A).sum
        ((TypedFinSet.mapFunctor linToMan).obj B)).typing (Sum.inr b) := by
  let p : ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).carrier := Sum.inr b
  have h := TypedFinSet.depProdMap_comp_π
    (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) A B) p
  have heq : eqToHom ((Functor.OplaxMonoidal.δ
      (TypedFinSet.mapFunctor linToMan) A B).typing_comp p) =
      𝟙 (linToMan.obj (B.typing b)) := eqToHom_refl _ _
  exact h.trans ((congrArg (_ ≫ ·) heq).trans (Category.comp_id _))

/-- Compatibility of `depProdLinToManIso` with `TypedFinSet.depProdSumIso`. -/
@[reassoc]
theorem depProdLinToManIso_sum (A B : TypedFinSet LinEuc) :
    linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
        (depProdLinToManIso (A.sum B)).hom =
      (linToManProdIso A.depProdObj B.depProdObj).hom ≫
        SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
        (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
          ((TypedFinSet.mapFunctor linToMan).obj B)).hom ≫
        TypedFinSet.depProdMap
          (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) A B) := by
  apply Limits.Pi.hom_ext
  rintro (a | b)
  · have hL : (linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
        (depProdLinToManIso (A.sum B)).hom) ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inl a) =
        linToMan.map (LinEuc.prodFst A.depProdObj B.depProdObj ≫ Pi.π A.typing a) := by
      have h1 : (linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
          (depProdLinToManIso (A.sum B)).hom) ≫
          Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inl a) =
          linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
            linToMan.map (Pi.π (A.sum B).typing (Sum.inl a)) :=
        (Category.assoc _ _ _).trans
          (congrArg (linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫ ·)
            (depProdLinToManIso_hom_comp_π (A.sum B) (Sum.inl a)))
      have h2 : linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
          linToMan.map (Pi.π (A.sum B).typing (Sum.inl a)) =
          linToMan.map (LinEuc.prodFst A.depProdObj B.depProdObj ≫ Pi.π A.typing a) := by
        rw [← linToMan.map_comp, TypedFinSet.depProdSumIso_hom_π_inl]; rfl
      exact h1.trans h2
    have hR : ((linToManProdIso A.depProdObj B.depProdObj).hom ≫
        SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
        (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
          ((TypedFinSet.mapFunctor linToMan).obj B)).hom ≫
        TypedFinSet.depProdMap
          (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) A B)) ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inl a) =
        linToMan.map (LinEuc.prodFst A.depProdObj B.depProdObj ≫ Pi.π A.typing a) := by
      let aM : ((TypedFinSet.mapFunctor linToMan).obj A).carrier := a
      have h1 : ((linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
          (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
            ((TypedFinSet.mapFunctor linToMan).obj B)).hom ≫
          TypedFinSet.depProdMap
            (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) A B)) ≫
          Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inl a) =
          (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
          (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
            ((TypedFinSet.mapFunctor linToMan).obj B)).hom ≫
          Pi.π (((TypedFinSet.mapFunctor linToMan).obj A).sum
            ((TypedFinSet.mapFunctor linToMan).obj B)).typing (Sum.inl aM) := by
        rw [Category.assoc, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ _ ≫ _ ≫ ·) (depProdMap_δ_comp_π_inl A B a)
      have h2 : (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
          (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
            ((TypedFinSet.mapFunctor linToMan).obj B)).hom ≫
          Pi.π (((TypedFinSet.mapFunctor linToMan).obj A).sum
            ((TypedFinSet.mapFunctor linToMan).obj B)).typing (Sum.inl aM) =
          (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodFst _ _ ≫
          (depProdLinToManIso A).hom ≫
          Pi.π ((TypedFinSet.mapFunctor linToMan).obj A).typing aM := by
        rw [TypedFinSet.depProdSumIso_hom_π_inl]
        exact congrArg (_ ≫ ·) (SmoothMan.prodMap_fst_assoc _ _ _)
      have h3 : (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodFst _ _ ≫
          (depProdLinToManIso A).hom ≫
          Pi.π ((TypedFinSet.mapFunctor linToMan).obj A).typing aM =
          (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodFst _ _ ≫ linToMan.map (Pi.π A.typing a) :=
        congrArg (_ ≫ _ ≫ ·) (depProdLinToManIso_hom_comp_π A a)
      have h4 : (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodFst _ _ ≫ linToMan.map (Pi.π A.typing a) =
          linToMan.map (LinEuc.prodFst A.depProdObj B.depProdObj ≫ Pi.π A.typing a) := by
        rw [linToManProdIso_hom_comp_fst_assoc, ← linToMan.map_comp]
      exact ((h1.trans h2).trans h3).trans h4
    exact hL.trans hR.symm
  · have hL : (linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
        (depProdLinToManIso (A.sum B)).hom) ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inr b) =
        linToMan.map (LinEuc.prodSnd A.depProdObj B.depProdObj ≫ Pi.π B.typing b) := by
      have h1 : (linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
          (depProdLinToManIso (A.sum B)).hom) ≫
          Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inr b) =
          linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
            linToMan.map (Pi.π (A.sum B).typing (Sum.inr b)) :=
        (Category.assoc _ _ _).trans
          (congrArg (linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫ ·)
            (depProdLinToManIso_hom_comp_π (A.sum B) (Sum.inr b)))
      have h2 : linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
          linToMan.map (Pi.π (A.sum B).typing (Sum.inr b)) =
          linToMan.map (LinEuc.prodSnd A.depProdObj B.depProdObj ≫ Pi.π B.typing b) := by
        rw [← linToMan.map_comp, TypedFinSet.depProdSumIso_hom_π_inr]; rfl
      exact h1.trans h2
    have hR : ((linToManProdIso A.depProdObj B.depProdObj).hom ≫
        SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
        (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
          ((TypedFinSet.mapFunctor linToMan).obj B)).hom ≫
        TypedFinSet.depProdMap
          (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) A B)) ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inr b) =
        linToMan.map (LinEuc.prodSnd A.depProdObj B.depProdObj ≫ Pi.π B.typing b) := by
      let bM : ((TypedFinSet.mapFunctor linToMan).obj B).carrier := b
      have h1 : ((linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
          (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
            ((TypedFinSet.mapFunctor linToMan).obj B)).hom ≫
          TypedFinSet.depProdMap
            (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) A B)) ≫
          Pi.π ((TypedFinSet.mapFunctor linToMan).obj (A.sum B)).typing (Sum.inr b) =
          (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
          (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
            ((TypedFinSet.mapFunctor linToMan).obj B)).hom ≫
          Pi.π (((TypedFinSet.mapFunctor linToMan).obj A).sum
            ((TypedFinSet.mapFunctor linToMan).obj B)).typing (Sum.inr bM) := by
        rw [Category.assoc, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ _ ≫ _ ≫ ·) (depProdMap_δ_comp_π_inr A B b)
      have h2 : (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
          (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
            ((TypedFinSet.mapFunctor linToMan).obj B)).hom ≫
          Pi.π (((TypedFinSet.mapFunctor linToMan).obj A).sum
            ((TypedFinSet.mapFunctor linToMan).obj B)).typing (Sum.inr bM) =
          (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodSnd _ _ ≫
          (depProdLinToManIso B).hom ≫
          Pi.π ((TypedFinSet.mapFunctor linToMan).obj B).typing bM := by
        rw [TypedFinSet.depProdSumIso_hom_π_inr]
        exact congrArg (_ ≫ ·) (SmoothMan.prodMap_snd_assoc _ _ _)
      have h3 : (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodSnd _ _ ≫
          (depProdLinToManIso B).hom ≫
          Pi.π ((TypedFinSet.mapFunctor linToMan).obj B).typing bM =
          (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodSnd _ _ ≫ linToMan.map (Pi.π B.typing b) :=
        congrArg (_ ≫ _ ≫ ·) (depProdLinToManIso_hom_comp_π B b)
      have h4 : (linToManProdIso A.depProdObj B.depProdObj).hom ≫
          SmoothMan.prodSnd _ _ ≫ linToMan.map (Pi.π B.typing b) =
          linToMan.map (LinEuc.prodSnd A.depProdObj B.depProdObj ≫ Pi.π B.typing b) := by
        rw [linToManProdIso_hom_comp_snd_assoc, ← linToMan.map_comp]
      exact ((h1.trans h2).trans h3).trans h4
    exact hL.trans hR.symm

/-- Inverse-sum form of `depProdLinToManIso_sum`, factoring through
`TypedFinSet.depProdMap (μ (TypedFinSet.mapFunctor linToMan) A B)`. -/
@[reassoc]
theorem depProdLinToManIso_sum_inv (A B : TypedFinSet LinEuc) :
    (depProdLinToManIso (A.sum B)).inv ≫
        linToMan.map (TypedFinSet.depProdSumIso A B).inv ≫
        (linToManProdIso A.depProdObj B.depProdObj).hom ≫
        SmoothMan.prodMap (depProdLinToManIso A).hom (depProdLinToManIso B).hom ≫
        (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj A)
          ((TypedFinSet.mapFunctor linToMan).obj B)).hom =
      TypedFinSet.depProdMap
        (Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor linToMan) A B) := by
  have h1 := congrArg (fun f ↦
    (depProdLinToManIso (A.sum B)).inv ≫ linToMan.map (TypedFinSet.depProdSumIso A B).inv ≫
      f ≫ TypedFinSet.depProdMap
        (Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor linToMan) A B))
    (depProdLinToManIso_sum A B)
  have hlhs :
      (depProdLinToManIso (A.sum B)).inv ≫ linToMan.map (TypedFinSet.depProdSumIso A B).inv ≫
        (linToMan.map (TypedFinSet.depProdSumIso A B).hom ≫
          (depProdLinToManIso (A.sum B)).hom) ≫
        TypedFinSet.depProdMap (Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor linToMan) A B) =
      TypedFinSet.depProdMap (Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor linToMan) A B) := by
    rw [Category.assoc, ← linToMan.map_comp_assoc, Iso.inv_hom_id, linToMan.map_id,
      Category.id_comp, Iso.inv_hom_id_assoc]
  rw [hlhs] at h1
  simp only [Category.assoc] at h1
  rw [← TypedFinSet.depProdMap_comp, Functor.Monoidal.μ_δ, TypedFinSet.depProdMap_id] at h1
  dsimp only [TypedFinSet.tensorObj_eq] at h1
  rw [Category.comp_id] at h1
  exact h1.symm

/-- Compatibility of `depProdLinToManIso` with `WiringDiagram.depProdOut`. -/
@[reassoc]
theorem depProdLinToManIso_depProdOut {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    linToMan.map Φ.depProdOut ≫ (depProdLinToManIso Y.output).hom =
      (depProdLinToManIso X.output).hom ≫ (linToManWiringFunctor.map Φ).depProdOut := by
  change linToMan.map (TypedFinSet.depProdMap Φ.outMap) ≫ (depProdLinToManIso Y.output).hom =
    (depProdLinToManIso X.output).hom ≫
      TypedFinSet.depProdMap (linToManWiringFunctor.map Φ).outMap
  rw [WiringBox.mapFunctor_map_outMap]
  exact depProdLinToManIso_hom_naturality Φ.outMap

/-- Compatibility of `depProdLinToManIso` with `WiringDiagram.depProdIn`. -/
@[reassoc]
theorem depProdLinToManIso_depProdIn {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) :
    linToMan.map Φ.depProdIn ≫ (depProdLinToManIso X.input).hom =
      (linToManProdIso X.output.depProdObj Y.input.depProdObj).hom ≫
        SmoothMan.prodMap (depProdLinToManIso X.output).hom (depProdLinToManIso Y.input).hom ≫
        (linToManWiringFunctor.map Φ).depProdIn := by
  have hcomp :
      TypedFinSet.depProdMap (linToManWiringFunctor.map Φ).inMap =
        TypedFinSet.depProdMap
            (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.output Y.input) ≫
          TypedFinSet.depProdMap ((TypedFinSet.mapFunctor linToMan).map Φ.inMap) := by
    have hin : (linToManWiringFunctor.map Φ).inMap =
        (TypedFinSet.mapFunctor linToMan).map Φ.inMap ≫
          Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.output Y.input :=
      WiringBox.mapFunctor_map_inMap linToMan Φ
    change TypedFinSet.depProdMap (linToManWiringFunctor.map Φ).inMap = _
    rw [hin]
    exact TypedFinSet.depProdMap_comp
      ((TypedFinSet.mapFunctor linToMan).map Φ.inMap)
      (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.output Y.input)
  change linToMan.map ((TypedFinSet.depProdSumIso X.output Y.input).hom ≫
      TypedFinSet.depProdMap Φ.inMap) ≫ (depProdLinToManIso X.input).hom =
    (linToManProdIso X.output.depProdObj Y.input.depProdObj).hom ≫
      SmoothMan.prodMap (depProdLinToManIso X.output).hom (depProdLinToManIso Y.input).hom ≫
      (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj X.output)
        ((TypedFinSet.mapFunctor linToMan).obj Y.input)).hom ≫
      TypedFinSet.depProdMap (linToManWiringFunctor.map Φ).inMap
  rw [linToMan.map_comp, Category.assoc, depProdLinToManIso_hom_naturality Φ.inMap,
    depProdLinToManIso_sum_assoc]
  exact congrArg (fun f ↦
    (linToManProdIso X.output.depProdObj Y.input.depProdObj).hom ≫
      SmoothMan.prodMap (depProdLinToManIso X.output).hom (depProdLinToManIso Y.input).hom ≫
      (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj X.output)
        ((TypedFinSet.mapFunctor linToMan).obj Y.input)).hom ≫ f) hcomp.symm

/-! ### Raw translation `rawLinToRaw` from linear to general open dynamical systems -/

/-- Translate a raw linear open dynamical system `(S, f)` on `X` to a raw smooth open dynamical
system on `linToManWiringFunctor.obj X` by transporting
`linOpenToOpenFunctor.obj sys.toLinOpenDynSys` along `depProdLinToManIso`. -/
@[expose] def rawLinToRaw {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    RawOpenSystem (linToManWiringFunctor.obj X) :=
  let S' := openDynSysTransport (linOpenToOpenFunctor.obj sys.toLinOpenDynSys)
    (depProdLinToManIso sys.stateVars)
    (depProdLinToManIso X.input)
    (depProdLinToManIso X.output)
  ⟨(TypedFinSet.mapFunctor linToMan).obj sys.stateVars, S'.dyn, S'.dyn_proj, S'.readout⟩

/-- State-variable set of `rawLinToRaw sys`. -/
@[simp] lemma rawLinToRaw_stateVars {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    (rawLinToRaw sys).stateVars = (TypedFinSet.mapFunctor linToMan).obj sys.stateVars := rfl

/-- Readout map of `rawLinToRaw sys`. -/
@[simp] lemma rawLinToRaw_readout {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    (rawLinToRaw sys).readout =
      (depProdLinToManIso sys.stateVars).inv ≫ linToMan.map sys.readout ≫
        (depProdLinToManIso X.output).hom := rfl

/-- Dynamics map of `rawLinToRaw sys`. -/
@[simp] lemma rawLinToRaw_dyn {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    (rawLinToRaw sys).dyn =
      SmoothMan.prodMap (depProdLinToManIso sys.stateVars).inv (depProdLinToManIso X.input).inv ≫
        (linOpenToOpenFunctor.obj sys.toLinOpenDynSys).dyn ≫
        SmoothMan.tangentMap (depProdLinToManIso sys.stateVars).hom := rfl

/-- Canonical isomorphism
`linOpenToOpenFunctor.obj sys.toLinOpenDynSys ≅ (rawLinToRaw sys).toOpenDynSys` in `OpenDynSys`. -/
@[expose] def rawLinToRawIso {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    linOpenToOpenFunctor.obj sys.toLinOpenDynSys ≅ (rawLinToRaw sys).toOpenDynSys :=
  openDynSysTransportIso (linOpenToOpenFunctor.obj sys.toLinOpenDynSys)
    (depProdLinToManIso sys.stateVars)
    (depProdLinToManIso X.input)
    (depProdLinToManIso X.output)

@[simp] lemma rawLinToRawIso_hom_stateHom {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    (rawLinToRawIso sys).hom.stateHom = (depProdLinToManIso sys.stateVars).hom := rfl
@[simp] lemma rawLinToRawIso_hom_inHom {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    (rawLinToRawIso sys).hom.inHom = (depProdLinToManIso X.input).hom := rfl
@[simp] lemma rawLinToRawIso_hom_outHom {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    (rawLinToRawIso sys).hom.outHom = (depProdLinToManIso X.output).hom := rfl
@[simp] lemma rawLinToRawIso_inv_stateHom {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    (rawLinToRawIso sys).inv.stateHom = (depProdLinToManIso sys.stateVars).inv := rfl
@[simp] lemma rawLinToRawIso_inv_inHom {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    (rawLinToRawIso sys).inv.inHom = (depProdLinToManIso X.input).inv := rfl
@[simp] lemma rawLinToRawIso_inv_outHom {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    (rawLinToRawIso sys).inv.outHom = (depProdLinToManIso X.output).inv := rfl

private lemma stateIso_of_openDynSysHom {X : WiringBox SmoothMan} {x y : RawOpenSystem X}
    (e : x.stateVars ≅ y.stateVars) (φ : x.toOpenDynSys ⟶ y.toOpenDynSys)
    (hstate : φ.stateHom = TypedFinSet.depProdMap e.inv)
    (hin : φ.inHom = 𝟙 X.input.depProdObj) (hout : φ.outHom = 𝟙 X.output.depProdObj) :
    StateIso x y :=
  ⟨e, by simpa [hstate, hin] using φ.dyn_comm, by simpa [hstate, hout] using φ.readout_comm⟩

/-- `rawLinToRaw` respects state-variable isomorphism: `LinStateIso` maps to `StateIso`. -/
theorem rawLinToRaw_respects_stateIso {X : WiringBox LinEuc} {x y : RawLinOpenSystem X}
    (h : LinStateIso x y) : StateIso (rawLinToRaw x) (rawLinToRaw y) := by
  rcases h with ⟨e, hd, hr⟩
  let φ₀ : x.toLinOpenDynSys ⟶ y.toLinOpenDynSys :=
    ⟨TypedFinSet.depProdMap e.inv, 𝟙 X.input.depProdObj, 𝟙 X.output.depProdObj, hd,
      (Category.comp_id _).trans hr⟩
  let φ : (rawLinToRaw x).toOpenDynSys ⟶ (rawLinToRaw y).toOpenDynSys :=
    (rawLinToRawIso x).inv ≫ linOpenToOpenFunctor.map φ₀ ≫ (rawLinToRawIso y).hom
  refine stateIso_of_openDynSysHom ((TypedFinSet.mapFunctor linToMan).mapIso e) φ ?_ ?_ ?_
  · change (depProdLinToManIso x.stateVars).inv ≫
      linToMan.map (TypedFinSet.depProdMap e.inv) ≫ (depProdLinToManIso y.stateVars).hom = _
    rw [depProdLinToManIso_hom_naturality e.inv, Iso.inv_hom_id_assoc]
    rfl
  · change (depProdLinToManIso X.input).inv ≫
      linToMan.map (𝟙 X.input.depProdObj) ≫ (depProdLinToManIso X.input).hom = _
    rw [linToMan.map_id, Category.id_comp, Iso.inv_hom_id]
    rfl
  · change (depProdLinToManIso X.output).inv ≫
      linToMan.map (𝟙 X.output.depProdObj) ≫ (depProdLinToManIso X.output).hom = _
    rw [linToMan.map_id, Category.id_comp, Iso.inv_hom_id]
    rfl

private lemma rawOpenSystem_ext_same_state {X : WiringBox SmoothMan} {S : TypedFinSet SmoothMan}
    {d₁ d₂ : S.depProdObj.prod X.input.depProdObj ⟶ S.depProdObj.tangentObj}
    {dp₁ dp₂} {r₁ r₂ : S.depProdObj ⟶ X.output.depProdObj} (hd : d₁ = d₂) (hr : r₁ = r₂) :
    (⟨S, d₁, dp₁, r₁⟩ : RawOpenSystem X) = ⟨S, d₂, dp₂, r₂⟩ := by subst hd; subst hr; rfl

private lemma linToMan_map_prodLift_comp_prodIso {T E F : LinEuc} (f : T ⟶ E) (g : T ⟶ F) :
    linToMan.map (LinEuc.prodLift f g) ≫ (linToManProdIso E F).hom =
      SmoothMan.prodLift (linToMan.map f) (linToMan.map g) := by
  apply SmoothMan.prod_hom_ext
  · rw [Category.assoc, linToManProdIso_hom_comp_fst, ← linToMan.map_comp,
      LinEuc.prodLift_fst, SmoothMan.prodLift_fst]
  · rw [Category.assoc, linToManProdIso_hom_comp_snd, ← linToMan.map_comp,
      LinEuc.prodLift_snd, SmoothMan.prodLift_snd]

private lemma smoothMan_prodLift_comp_prodMap {T M₁ M₂ N₁ N₂ : SmoothMan}
    (a : T ⟶ M₁) (b : T ⟶ N₁) (c : M₁ ⟶ M₂) (d : N₁ ⟶ N₂) :
    SmoothMan.prodLift a b ≫ SmoothMan.prodMap c d = SmoothMan.prodLift (a ≫ c) (b ≫ d) := by
  apply SmoothMan.prod_hom_ext <;> simp

private lemma smoothMan_comp_prodLift {T₁ T₂ M N : SmoothMan}
    (h : T₁ ⟶ T₂) (a : T₂ ⟶ M) (b : T₂ ⟶ N) :
    h ≫ SmoothMan.prodLift a b = SmoothMan.prodLift (h ≫ a) (h ≫ b) := by
  apply SmoothMan.prod_hom_ext <;> simp

/-- Strict naturality of `rawLinToRaw` with respect to wiring diagrams: translating after
`rawLinMap Φ` equals applying `rawMap (linToManWiringFunctor.map Φ)` after translating. -/
theorem rawLinToRaw_rawLinMap {X Y : WiringBox LinEuc} (Φ : X ⟶ Y) (sys : RawLinOpenSystem X) :
    rawLinToRaw (rawLinMap Φ sys) = rawMap (linToManWiringFunctor.map Φ) (rawLinToRaw sys) := by
  refine rawOpenSystem_ext_same_state ?_ ?_
  · let eS := depProdLinToManIso sys.stateVars
    let eXi := depProdLinToManIso X.input
    let eXo := depProdLinToManIso X.output
    let eYi := depProdLinToManIso Y.input
    let ΦM := linToManWiringFunctor.map Φ
    let S₀ := sys.stateVars.depProdObj
    let S_M := ((TypedFinSet.mapFunctor linToMan).obj sys.stateVars).depProdObj
    let Y_in := ((TypedFinSet.mapFunctor linToMan).obj Y.input).depProdObj
    let tail : (linToMan.obj S₀).prod (linToMan.obj S₀) ⟶ S_M.tangentObj :=
      (SmoothMan.tangentEuclidIso S₀.dim).inv ≫ SmoothMan.tangentMap eS.hom
    let L₀ : S_M.prod Y_in ⟶ (linToMan.obj S₀).prod (linToMan.obj S₀) :=
      SmoothMan.prodMap eS.inv eYi.inv ≫
        SmoothMan.prodLift (SmoothMan.prodFst (linToMan.obj S₀) (linToMan.obj Y.input.depProdObj))
          ((linToManProdIso S₀ Y.input.depProdObj).inv ≫ linToMan.map (rawLinMap Φ sys).dyn)
    let R₀ : S_M.prod Y_in ⟶ (linToMan.obj S₀).prod (linToMan.obj S₀) :=
      SmoothMan.prodLift (SmoothMan.prodFst S_M Y_in)
          (SmoothMan.prodLift (SmoothMan.prodFst S_M Y_in ≫ (rawLinToRaw sys).readout)
            (SmoothMan.prodSnd S_M Y_in) ≫ ΦM.depProdIn) ≫
        SmoothMan.prodMap eS.inv eXi.inv ≫
        SmoothMan.prodLift (SmoothMan.prodFst (linToMan.obj S₀) (linToMan.obj X.input.depProdObj))
          ((linToManProdIso S₀ X.input.depProdObj).inv ≫ linToMan.map sys.dyn)
    have hEq : L₀ = R₀ := by
      apply SmoothMan.prod_hom_ext
      · dsimp only [L₀, R₀]
        have hL : (SmoothMan.prodMap eS.inv eYi.inv ≫ SmoothMan.prodLift
            (SmoothMan.prodFst (linToMan.obj S₀) (linToMan.obj Y.input.depProdObj))
            ((linToManProdIso S₀ Y.input.depProdObj).inv ≫
              linToMan.map (rawLinMap Φ sys).dyn)) ≫
            SmoothMan.prodFst (linToMan.obj S₀) (linToMan.obj S₀) =
            SmoothMan.prodFst S_M Y_in ≫ eS.inv :=
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SmoothMan.prodLift_fst _ _))).trans
            (SmoothMan.prodMap_fst _ _)
        have hR1 : (SmoothMan.prodMap eS.inv eXi.inv ≫ SmoothMan.prodLift
            (SmoothMan.prodFst (linToMan.obj S₀) (linToMan.obj X.input.depProdObj))
            ((linToManProdIso S₀ X.input.depProdObj).inv ≫ linToMan.map sys.dyn)) ≫
            SmoothMan.prodFst (linToMan.obj S₀) (linToMan.obj S₀) =
            SmoothMan.prodFst S_M _ ≫ eS.inv := by
          rw [Category.assoc, SmoothMan.prodLift_fst, SmoothMan.prodMap_fst]
        have hR : (SmoothMan.prodLift (SmoothMan.prodFst S_M Y_in)
            (SmoothMan.prodLift (SmoothMan.prodFst S_M Y_in ≫ (rawLinToRaw sys).readout)
              (SmoothMan.prodSnd S_M Y_in) ≫ ΦM.depProdIn) ≫
            SmoothMan.prodMap eS.inv eXi.inv ≫ SmoothMan.prodLift
              (SmoothMan.prodFst (linToMan.obj S₀) (linToMan.obj X.input.depProdObj))
              ((linToManProdIso S₀ X.input.depProdObj).inv ≫ linToMan.map sys.dyn)) ≫
            SmoothMan.prodFst (linToMan.obj S₀) (linToMan.obj S₀) =
            SmoothMan.prodFst S_M Y_in ≫ eS.inv :=
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hR1)).trans
            (SmoothMan.prodLift_fst_assoc _ _ _)
        exact hL.trans hR.symm
      · dsimp only [L₀, R₀]
        simp only [Category.assoc, SmoothMan.prodLift_snd]
        have hmap : linToMan.map (rawLinMap Φ sys).dyn =
            linToMan.map (LinEuc.prodLift (LinEuc.prodFst S₀ Y.input.depProdObj)
              (LinEuc.prodLift (LinEuc.prodFst S₀ Y.input.depProdObj ≫ sys.readout)
                (LinEuc.prodSnd S₀ Y.input.depProdObj) ≫ Φ.depProdIn)) ≫
              linToMan.map sys.dyn :=
          (congrArg linToMan.map (rawLinMap_dyn_eq_prodLift Φ sys)).trans (linToMan.map_comp _ _)
        refine (congrArg
          (SmoothMan.prodMap eS.inv eYi.inv ≫
            (linToManProdIso S₀ Y.input.depProdObj).inv ≫ ·) hmap).trans ?_
        refine ((congrArg (SmoothMan.prodMap eS.inv eYi.inv ≫ ·) (Category.assoc _ _ _).symm).trans
          (Category.assoc _ _ _).symm).trans ?_
        simp only [← Category.assoc]
        refine congrArg (· ≫ linToMan.map sys.dyn) ?_
        apply (cancel_mono (linToManProdIso S₀ X.input.depProdObj).hom).1
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          linToMan_map_prodLift_comp_prodIso, smoothMan_comp_prodLift]
        apply SmoothMan.prod_hom_ext
        · simp only [SmoothMan.prodLift_fst, Category.assoc, linToManProdIso_inv_comp_map_fst,
            SmoothMan.prodMap_fst]
          exact (SmoothMan.prodLift_fst_assoc _ _ _).symm.trans
            (congrArg (_ ≫ ·) (SmoothMan.prodMap_fst eS.inv eXi.inv).symm)
        · simp only [SmoothMan.prodLift_snd, Category.assoc, linToMan.map_comp]
          have hIn : ΦM.depProdIn ≫ eXi.inv =
              SmoothMan.prodMap eXo.inv eYi.inv ≫
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv ≫
                linToMan.map Φ.depProdIn := by
            have h := congrArg (fun f ↦
              SmoothMan.prodMap eXo.inv eYi.inv ≫
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv ≫ f ≫ eXi.inv)
              (depProdLinToManIso_depProdIn Φ)
            have hL : SmoothMan.prodMap eXo.inv eYi.inv ≫
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv ≫
                (linToMan.map Φ.depProdIn ≫ eXi.hom) ≫ eXi.inv =
                SmoothMan.prodMap eXo.inv eYi.inv ≫
                  (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv ≫
                  linToMan.map Φ.depProdIn := by
              rw [Category.assoc, eXi.hom_inv_id, Category.comp_id]
            have hProdId : SmoothMan.prodMap eXo.inv eYi.inv ≫
                SmoothMan.prodMap eXo.hom eYi.hom = 𝟙 _ := by
              rw [SmoothMan.prodMap_comp, eXo.inv_hom_id, eYi.inv_hom_id, SmoothMan.prodMap_id]
            have hR1 : ((linToManProdIso X.output.depProdObj Y.input.depProdObj).hom ≫
                SmoothMan.prodMap eXo.hom eYi.hom ≫ ΦM.depProdIn) ≫ eXi.inv =
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).hom ≫
                  SmoothMan.prodMap eXo.hom eYi.hom ≫ ΦM.depProdIn ≫ eXi.inv :=
              (Category.assoc _ _ _).trans
                (congrArg (_ ≫ ·) (Category.assoc _ _ _))
            have hR : SmoothMan.prodMap eXo.inv eYi.inv ≫
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv ≫
                ((linToManProdIso X.output.depProdObj Y.input.depProdObj).hom ≫
                  SmoothMan.prodMap eXo.hom eYi.hom ≫ ΦM.depProdIn) ≫ eXi.inv =
                ΦM.depProdIn ≫ eXi.inv := by
              have h2 := congrArg (SmoothMan.prodMap eXo.inv eYi.inv ≫
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv ≫ ·) hR1
              have h3 := congrArg (SmoothMan.prodMap eXo.inv eYi.inv ≫ ·)
                (Iso.inv_hom_id_assoc (linToManProdIso X.output.depProdObj Y.input.depProdObj)
                  (SmoothMan.prodMap eXo.hom eYi.hom ≫ ΦM.depProdIn ≫ eXi.inv))
              have h4 : SmoothMan.prodMap eXo.inv eYi.inv ≫
                  SmoothMan.prodMap eXo.hom eYi.hom ≫ ΦM.depProdIn ≫ eXi.inv =
                  ΦM.depProdIn ≫ eXi.inv :=
                ((Category.assoc _ _ _).symm.trans
                  (congrArg (· ≫ (ΦM.depProdIn ≫ eXi.inv)) hProdId)).trans (Category.id_comp _)
              exact (h2.trans h3).trans h4
            exact hR.symm.trans (h.symm.trans hL)
          let P := SmoothMan.prodLift (S_M.prodFst Y_in ≫ (rawLinToRaw sys).readout)
            (S_M.prodSnd Y_in)
          have hReadout : (rawLinToRaw sys).readout ≫ eXo.inv =
              eS.inv ≫ linToMan.map sys.readout :=
            (Category.assoc _ _ _).trans
              ((congrArg (eS.inv ≫ ·)
                ((Category.assoc _ _ _).trans
                  ((congrArg (linToMan.map sys.readout ≫ ·) eXo.hom_inv_id).trans
                    (Category.comp_id _)))))
          have hP : P ≫ SmoothMan.prodMap eXo.inv eYi.inv =
              SmoothMan.prodLift (S_M.prodFst Y_in ≫ eS.inv ≫ linToMan.map sys.readout)
                (S_M.prodSnd Y_in ≫ eYi.inv) := by
            have h1 := smoothMan_prodLift_comp_prodMap
              (S_M.prodFst Y_in ≫ (rawLinToRaw sys).readout) (S_M.prodSnd Y_in) eXo.inv eYi.inv
            have h2 : (S_M.prodFst Y_in ≫ (rawLinToRaw sys).readout) ≫ eXo.inv =
                S_M.prodFst Y_in ≫ eS.inv ≫ linToMan.map sys.readout :=
              (Category.assoc _ _ _).trans (congrArg (S_M.prodFst Y_in ≫ ·) hReadout)
            exact h1.trans (congrArg (SmoothMan.prodLift · (S_M.prodSnd Y_in ≫ eYi.inv)) h2)
          have hRHS : SmoothMan.prodLift (S_M.prodFst Y_in) (P ≫ ΦM.depProdIn) ≫
              SmoothMan.prodMap eS.inv eXi.inv ≫
              (linToMan.obj S₀).prodSnd (linToMan.obj X.input.depProdObj) =
              (SmoothMan.prodLift (S_M.prodFst Y_in ≫ eS.inv ≫ linToMan.map sys.readout)
                (S_M.prodSnd Y_in ≫ eYi.inv) ≫
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv) ≫
              linToMan.map Φ.depProdIn := by
            have h1 : SmoothMan.prodLift (S_M.prodFst Y_in) (P ≫ ΦM.depProdIn) ≫
                SmoothMan.prodMap eS.inv eXi.inv ≫
                (linToMan.obj S₀).prodSnd (linToMan.obj X.input.depProdObj) =
                (P ≫ ΦM.depProdIn) ≫ eXi.inv :=
              (congrArg (_ ≫ ·) (SmoothMan.prodMap_snd eS.inv eXi.inv)).trans
                (SmoothMan.prodLift_snd_assoc _ _ _)
            have h2 : (P ≫ ΦM.depProdIn) ≫ eXi.inv =
                (P ≫ SmoothMan.prodMap eXo.inv eYi.inv) ≫
                  (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv ≫
                  linToMan.map Φ.depProdIn :=
              ((Category.assoc _ _ _).trans (congrArg (P ≫ ·) hIn)).trans
                (Category.assoc _ _ _).symm
            have h3 : (P ≫ SmoothMan.prodMap eXo.inv eYi.inv) ≫
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv ≫
                linToMan.map Φ.depProdIn =
                (SmoothMan.prodLift (S_M.prodFst Y_in ≫ eS.inv ≫ linToMan.map sys.readout)
                  (S_M.prodSnd Y_in ≫ eYi.inv) ≫
                  (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv) ≫
                linToMan.map Φ.depProdIn :=
              (congrArg (· ≫ _) hP).trans (Category.assoc _ _ _).symm
            exact (h1.trans h2).trans h3
          have hLHS_mid :
              SmoothMan.prodMap eS.inv eYi.inv ≫
                (linToManProdIso S₀ Y.input.depProdObj).inv ≫
                linToMan.map (LinEuc.prodLift (S₀.prodFst Y.input.depProdObj ≫ sys.readout)
                  (S₀.prodSnd Y.input.depProdObj)) =
              SmoothMan.prodLift (S_M.prodFst Y_in ≫ eS.inv ≫ linToMan.map sys.readout)
                (S_M.prodSnd Y_in ≫ eYi.inv) ≫
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv := by
            apply (cancel_mono (linToManProdIso X.output.depProdObj Y.input.depProdObj).hom).1
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
              linToMan_map_prodLift_comp_prodIso, smoothMan_comp_prodLift]
            apply SmoothMan.prod_hom_ext
            · simp only [SmoothMan.prodLift_fst, linToMan.map_comp]
              rw [← Category.assoc (linToManProdIso S₀ Y.input.depProdObj).inv,
                linToManProdIso_inv_comp_map_fst, SmoothMan.prodMap_fst_assoc]
            · simp only [SmoothMan.prodLift_snd, linToManProdIso_inv_comp_map_snd]
              exact SmoothMan.prodMap_snd eS.inv eYi.inv
          have hLHS :
              SmoothMan.prodMap eS.inv eYi.inv ≫
                (linToManProdIso S₀ Y.input.depProdObj).inv ≫
                linToMan.map (LinEuc.prodLift (S₀.prodFst Y.input.depProdObj ≫ sys.readout)
                  (S₀.prodSnd Y.input.depProdObj)) ≫
                linToMan.map Φ.depProdIn =
              (SmoothMan.prodLift (S_M.prodFst Y_in ≫ eS.inv ≫ linToMan.map sys.readout)
                (S_M.prodSnd Y_in ≫ eYi.inv) ≫
                (linToManProdIso X.output.depProdObj Y.input.depProdObj).inv) ≫
                linToMan.map Φ.depProdIn :=
            ((congrArg (SmoothMan.prodMap eS.inv eYi.inv ≫ ·) (Category.assoc _ _ _).symm).trans
              (Category.assoc _ _ _).symm).trans (congrArg (· ≫ linToMan.map Φ.depProdIn) hLHS_mid)
          exact hLHS.trans hRHS.symm
    have hL_eq : (rawLinToRaw (rawLinMap Φ sys)).dyn = L₀ ≫ tail :=
      (congrArg (SmoothMan.prodMap eS.inv eYi.inv ≫ ·) (Category.assoc _ _ _)).trans
        (Category.assoc _ _ _).symm
    have hR_inner : (rawLinToRaw sys).dyn =
        (SmoothMan.prodMap eS.inv eXi.inv ≫
          SmoothMan.prodLift (SmoothMan.prodFst (linToMan.obj S₀) (linToMan.obj X.input.depProdObj))
            ((linToManProdIso S₀ X.input.depProdObj).inv ≫ linToMan.map sys.dyn)) ≫ tail :=
      (congrArg (SmoothMan.prodMap eS.inv eXi.inv ≫ ·) (Category.assoc _ _ _)).trans
        (Category.assoc _ _ _).symm
    have hR_eq : (rawMap (linToManWiringFunctor.map Φ) (rawLinToRaw sys)).dyn = R₀ ≫ tail :=
      (congrArg (SmoothMan.prodLift (SmoothMan.prodFst S_M Y_in)
          (SmoothMan.prodLift (SmoothMan.prodFst S_M Y_in ≫ (rawLinToRaw sys).readout)
            (SmoothMan.prodSnd S_M Y_in) ≫ ΦM.depProdIn) ≫ ·) hR_inner).trans
        (Category.assoc _ _ _).symm
    exact hL_eq.trans ((congrArg (· ≫ tail) hEq).trans hR_eq.symm)
  · have h1 : (rawLinToRaw (rawLinMap Φ sys)).readout =
        (depProdLinToManIso sys.stateVars).inv ≫
          linToMan.map (sys.readout ≫ Φ.depProdOut) ≫
          (depProdLinToManIso Y.output).hom := by
      rw [rawLinToRaw_readout, rawLinMap_readout, linPhiYX_def]; rfl
    have h2 : (depProdLinToManIso sys.stateVars).inv ≫
          linToMan.map (sys.readout ≫ Φ.depProdOut) ≫
          (depProdLinToManIso Y.output).hom =
        (depProdLinToManIso sys.stateVars).inv ≫ linToMan.map sys.readout ≫
          (linToMan.map Φ.depProdOut ≫ (depProdLinToManIso Y.output).hom) := by
      rw [linToMan.map_comp, Category.assoc]
    have h3 : (depProdLinToManIso sys.stateVars).inv ≫ linToMan.map sys.readout ≫
          (linToMan.map Φ.depProdOut ≫ (depProdLinToManIso Y.output).hom) =
        (depProdLinToManIso sys.stateVars).inv ≫ linToMan.map sys.readout ≫
          ((depProdLinToManIso X.output).hom ≫ (linToManWiringFunctor.map Φ).depProdOut) :=
      congrArg ((depProdLinToManIso sys.stateVars).inv ≫ linToMan.map sys.readout ≫ ·)
        (depProdLinToManIso_depProdOut Φ)
    have h4 : (depProdLinToManIso sys.stateVars).inv ≫ linToMan.map sys.readout ≫
          ((depProdLinToManIso X.output).hom ≫ (linToManWiringFunctor.map Φ).depProdOut) =
        (rawMap (linToManWiringFunctor.map Φ) (rawLinToRaw sys)).readout :=
      (congrArg ((depProdLinToManIso sys.stateVars).inv ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm
    exact ((h1.trans h2).trans h3).trans h4

/-- Corollary: `rawLinToRaw (rawLinMap Φ sys)` and
`rawMap (linToManWiringFunctor.map Φ) (rawLinToRaw sys)` are `StateIso`-equivalent. -/
theorem rawLinToRaw_rawLinMap_stateIso {X Y : WiringBox LinEuc} (Φ : X ⟶ Y)
    (sys : RawLinOpenSystem X) :
    StateIso (rawLinToRaw (rawLinMap Φ sys))
      (rawMap (linToManWiringFunctor.map Φ) (rawLinToRaw sys)) := by
  rw [rawLinToRaw_rawLinMap]; exact stateIso_refl _

/-! ### Lax monoidal coherence compatibility for `rawLinToRaw` -/

private def openDynSysProdMap {S₁ S₂ T₁ T₂ : OpenDynSys} (f : S₁ ⟶ T₁) (g : S₂ ⟶ T₂) :
    OpenDynSys.prod S₁ S₂ ⟶ OpenDynSys.prod T₁ T₂ :=
  OpenDynSys.prodLift (OpenDynSys.prodFst S₁ S₂ ≫ f) (OpenDynSys.prodSnd S₁ S₂ ≫ g)

private lemma openDynSysProdMap_stateHom {S₁ S₂ T₁ T₂ : OpenDynSys} (f : S₁ ⟶ T₁) (g : S₂ ⟶ T₂) :
    (openDynSysProdMap f g).stateHom = SmoothMan.prodMap f.stateHom g.stateHom := rfl

private lemma openDynSysProdMap_inHom {S₁ S₂ T₁ T₂ : OpenDynSys} (f : S₁ ⟶ T₁) (g : S₂ ⟶ T₂) :
    (openDynSysProdMap f g).inHom = SmoothMan.prodMap f.inHom g.inHom := rfl

private lemma openDynSysProdMap_outHom {S₁ S₂ T₁ T₂ : OpenDynSys} (f : S₁ ⟶ T₁) (g : S₂ ⟶ T₂) :
    (openDynSysProdMap f g).outHom = SmoothMan.prodMap f.outHom g.outHom := rfl

/-- Unit compatibility of `rawLinToRaw`: translating `rawLinEps u` agrees up to `StateIso` with
mapping `rawEps u` along `ε linToManWiringFunctor`. -/
theorem rawLinToRaw_rawLinEps_stateIso (u : PUnit.{2}) :
    StateIso (rawLinToRaw (rawLinEps u))
      (rawMap (Functor.LaxMonoidal.ε linToManWiringFunctor) (rawEps u)) := by
  let Φε := Functor.LaxMonoidal.ε linToManWiringFunctor
  let s1 : (rawLinToRaw (rawLinEps u)).toOpenDynSys ⟶
      linOpenToOpenFunctor.obj (rawLinEps u).toLinOpenDynSys := (rawLinToRawIso _).inv
  let s2 : linOpenToOpenFunctor.obj (rawLinEps u).toLinOpenDynSys ⟶
      linOpenToOpenFunctor.obj LinOpenDynSys.zero :=
    linOpenToOpenFunctor.map (linOpenDynSysTransportIso LinOpenDynSys.zero
      TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso).inv
  let s3 : linOpenToOpenFunctor.obj LinOpenDynSys.zero ⟶ OpenDynSys.punit :=
    linOpenToOpenZeroIso.hom
  let s4 : OpenDynSys.punit ⟶ (rawEps u).toOpenDynSys :=
    (openDynSysTransportIso OpenDynSys.punit
      TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso TypedFinSet.depProdEmptyIso).hom
  let s5 : (rawEps u).toOpenDynSys ⟶ (rawMap Φε (rawEps u)).toOpenDynSys :=
    { stateHom := 𝟙 _
      inHom := TypedFinSet.depProdMap
        (Functor.OplaxMonoidal.η (TypedFinSet.mapFunctor linToMan))
      outHom := TypedFinSet.depProdMap
        (Functor.OplaxMonoidal.η (TypedFinSet.mapFunctor linToMan))
      dyn_comm := by
        change (rawEps u).dyn ≫ SmoothMan.tangentMap (𝟙 (rawEps u).stateSpace) =
          SmoothMan.prodMap (𝟙 _) _ ≫
            SmoothMan.prodLift (SmoothMan.prodFst _ _)
              (SmoothMan.prodLift _ _ ≫ Φε.depProdIn) ≫ (rawEps u).dyn
        rw [SmoothMan.tangentMap_id, Category.comp_id, ← Category.assoc]
        refine (Category.id_comp _).symm.trans (congrArg (· ≫ (rawEps u).dyn) ?_)
        symm
        apply SmoothMan.prod_hom_ext
        · simp
        · apply Limits.Pi.hom_ext; intro a; exact a.elim
      readout_comm := by apply Limits.Pi.hom_ext; intro a; exact a.elim }
  let φ := s1 ≫ s2 ≫ s3 ≫ s4 ≫ s5
  refine stateIso_of_openDynSysHom
    (Functor.Monoidal.εIso (TypedFinSet.mapFunctor linToMan)).symm φ ?_ ?_ ?_
  · apply Limits.Pi.hom_ext; intro a; exact a.elim
  · apply Limits.Pi.hom_ext; intro a; exact a.elim
  · apply Limits.Pi.hom_ext; intro a; exact a.elim

private lemma mapFunctorμHom_depProdIn (X Y : WiringBox LinEuc) :
    (Functor.LaxMonoidal.μ linToManWiringFunctor X Y).depProdIn =
      SmoothMan.prodSnd _ _ ≫
        TypedFinSet.depProdMap
          (Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor linToMan) X.input Y.input) := by
  let Φμ := Functor.LaxMonoidal.μ linToManWiringFunctor X Y
  let outObj := (linToManWiringFunctor.obj X ⊗ linToManWiringFunctor.obj Y).output.depProdObj
  apply Limits.Pi.hom_ext
  intro p
  let p₁ : ((TypedFinSet.mapFunctor linToMan).obj X.input ⊗
      (TypedFinSet.mapFunctor linToMan).obj Y.input).carrier := p
  let p₂ : (linToManWiringFunctor.obj (X ⊗ Y)).input.carrier := p
  have hR : (SmoothMan.prodSnd outObj _ ≫
      TypedFinSet.depProdMap
        (Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor linToMan) X.input Y.input)) ≫
      Pi.π ((TypedFinSet.mapFunctor linToMan).obj X.input ⊗
        (TypedFinSet.mapFunctor linToMan).obj Y.input).typing p₁ =
      SmoothMan.prodSnd outObj _ ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj (X.input ⊗ Y.input)).typing p₂ ≫
        eqToHom ((Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor linToMan)
          X.input Y.input).typing_comp p₁) := by
    rw [Category.assoc, TypedFinSet.depProdMap_comp_π]; rfl
  have hL : ((TypedFinSet.depProdSumIso _ _).hom ≫ TypedFinSet.depProdMap Φμ.inMap) ≫
      Pi.π (linToManWiringFunctor.obj X ⊗ linToManWiringFunctor.obj Y).input.typing p =
      SmoothMan.prodSnd outObj _ ≫
        Pi.π ((TypedFinSet.mapFunctor linToMan).obj (X.input ⊗ Y.input)).typing p₂ ≫
        eqToHom ((Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor linToMan)
          X.input Y.input).typing_comp p₁) := by
    rw [Category.assoc, TypedFinSet.depProdMap_comp_π, ← Category.assoc]
    have hπ : ((linToManWiringFunctor.obj X ⊗ linToManWiringFunctor.obj Y).output.depProdSumIso
        (linToManWiringFunctor.obj (X ⊗ Y)).input).hom ≫
        Pi.π ((linToManWiringFunctor.obj X ⊗ linToManWiringFunctor.obj Y).output.sum
          (linToManWiringFunctor.obj (X ⊗ Y)).input).typing (Sum.inr p₂) =
        SmoothMan.prodSnd outObj _ ≫
          Pi.π (linToManWiringFunctor.obj (X ⊗ Y)).input.typing p₂ :=
      TypedFinSet.depProdSumIso_hom_π_inr _ _ p₂
    exact (congrArg (· ≫ eqToHom (Φμ.inMap.typing_comp p)) hπ).trans (Category.assoc _ _ _)
  exact hL.trans hR.symm

private lemma mapFunctorμHom_depProdOut (X Y : WiringBox LinEuc) :
    (Functor.LaxMonoidal.μ linToManWiringFunctor X Y).depProdOut =
      TypedFinSet.depProdMap
        (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.output Y.output) := by
  let Φμ := Functor.LaxMonoidal.μ linToManWiringFunctor X Y
  have hout : Φμ.outMap =
      Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.output Y.output := by
    ext (x | y)
    · exact WiringDiagram.outMap_toFun_eq_of_eq_inl Φμ (x := Sum.inl x) rfl
    · exact WiringDiagram.outMap_toFun_eq_of_eq_inl Φμ (x := Sum.inr y) rfl
  change TypedFinSet.depProdMap Φμ.outMap = _
  rw [hout]
  rfl

/-- Multiplicative compatibility of `rawLinToRaw`: translating `rawLinMu X Y (x, y)` agrees up to
`StateIso` with applying `rawMap (μ linToManWiringFunctor X Y)` to
`rawMu _ _ (rawLinToRaw x, rawLinToRaw y)`. -/
theorem rawLinToRaw_rawLinMu_stateIso (X Y : WiringBox LinEuc) (x : RawLinOpenSystem X)
    (y : RawLinOpenSystem Y) :
    StateIso (rawLinToRaw (rawLinMu X Y (x, y)))
      (rawMap (Functor.LaxMonoidal.μ linToManWiringFunctor X Y)
        (rawMu (linToManWiringFunctor.obj X) (linToManWiringFunctor.obj Y)
          (rawLinToRaw x, rawLinToRaw y))) := by
  let Φμ := Functor.LaxMonoidal.μ linToManWiringFunctor X Y
  let z := rawMu (linToManWiringFunctor.obj X) (linToManWiringFunctor.obj Y)
    (rawLinToRaw x, rawLinToRaw y)
  let s1 : (rawLinToRaw (rawLinMu X Y (x, y))).toOpenDynSys ⟶
      linOpenToOpenFunctor.obj (rawLinMu X Y (x, y)).toLinOpenDynSys := (rawLinToRawIso _).inv
  let s2 : linOpenToOpenFunctor.obj (rawLinMu X Y (x, y)).toLinOpenDynSys ⟶
      linOpenToOpenFunctor.obj (LinOpenDynSys.prod x.toLinOpenDynSys y.toLinOpenDynSys) :=
    linOpenToOpenFunctor.map
      (linOpenDynSysTransportIso (LinOpenDynSys.prod x.toLinOpenDynSys y.toLinOpenDynSys)
        (TypedFinSet.depProdSumIso x.stateVars y.stateVars)
        (TypedFinSet.depProdSumIso X.input Y.input)
        (TypedFinSet.depProdSumIso X.output Y.output)).inv
  let s3 : linOpenToOpenFunctor.obj (LinOpenDynSys.prod x.toLinOpenDynSys y.toLinOpenDynSys) ⟶
      OpenDynSys.prod (linOpenToOpenFunctor.obj x.toLinOpenDynSys)
        (linOpenToOpenFunctor.obj y.toLinOpenDynSys) :=
    (linOpenToOpenProdIso x.toLinOpenDynSys y.toLinOpenDynSys).hom
  let s4 : OpenDynSys.prod (linOpenToOpenFunctor.obj x.toLinOpenDynSys)
        (linOpenToOpenFunctor.obj y.toLinOpenDynSys) ⟶
      OpenDynSys.prod (rawLinToRaw x).toOpenDynSys (rawLinToRaw y).toOpenDynSys :=
    openDynSysProdMap (rawLinToRawIso x).hom (rawLinToRawIso y).hom
  let s5 : OpenDynSys.prod (rawLinToRaw x).toOpenDynSys (rawLinToRaw y).toOpenDynSys ⟶
      z.toOpenDynSys :=
    (openDynSysTransportIso
      (OpenDynSys.prod (rawLinToRaw x).toOpenDynSys (rawLinToRaw y).toOpenDynSys)
      (TypedFinSet.depProdSumIso (rawLinToRaw x).stateVars (rawLinToRaw y).stateVars)
      (TypedFinSet.depProdSumIso (linToManWiringFunctor.obj X).input
        (linToManWiringFunctor.obj Y).input)
      (TypedFinSet.depProdSumIso (linToManWiringFunctor.obj X).output
        (linToManWiringFunctor.obj Y).output)).hom
  let s6 : z.toOpenDynSys ⟶ (rawMap Φμ z).toOpenDynSys :=
    { stateHom := 𝟙 _
      inHom := TypedFinSet.depProdMap
        (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.input Y.input)
      outHom := TypedFinSet.depProdMap
        (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.output Y.output)
      dyn_comm := by
        change z.dyn ≫ SmoothMan.tangentMap (𝟙 z.stateSpace) =
          SmoothMan.prodMap (𝟙 _) _ ≫
            SmoothMan.prodLift (SmoothMan.prodFst _ _)
              (SmoothMan.prodLift _ _ ≫ Φμ.depProdIn) ≫ z.dyn
        rw [SmoothMan.tangentMap_id, Category.comp_id, mapFunctorμHom_depProdIn X Y,
          ← Category.assoc]
        refine (Category.id_comp _).symm.trans (congrArg (· ≫ z.dyn) ?_)
        symm
        apply SmoothMan.prod_hom_ext
        · simp
        · simp only [Category.assoc, SmoothMan.prodLift_snd, Category.id_comp]
          have hμδ :
              TypedFinSet.depProdMap
                  (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.input Y.input) ≫
                TypedFinSet.depProdMap
                  (Functor.LaxMonoidal.μ (TypedFinSet.mapFunctor linToMan) X.input Y.input) =
                𝟙 _ := by
            rw [← TypedFinSet.depProdMap_comp, Functor.Monoidal.μ_δ, TypedFinSet.depProdMap_id]
          exact (congrArg (SmoothMan.prodSnd z.stateSpace _ ≫ ·) hμδ).trans (Category.comp_id _)
      readout_comm := by
        change z.readout ≫ _ = 𝟙 _ ≫ z.readout ≫ Φμ.depProdOut
        rw [Category.id_comp, mapFunctorμHom_depProdOut X Y]
        rfl }
  let φ := s1 ≫ s2 ≫ s3 ≫ s4 ≫ s5 ≫ s6
  refine stateIso_of_openDynSysHom
    (Functor.Monoidal.μIso (TypedFinSet.mapFunctor linToMan) x.stateVars y.stateVars).symm φ
    ?_ ?_ ?_
  · have hs2 : s2.stateHom =
        linToMan.map (TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv :=
      (linOpenToOpenFunctor_map_stateHom _).trans
        (congrArg linToMan.map (LinOpenDynSys.isoTransport_inv_stateHom _ _ _ _))
    have hs3 : s3.stateHom = (linToManProdIso x.stateSpace y.stateSpace).hom :=
      linOpenToOpenProdIso_hom_stateHom _ _
    have h56 : s5.stateHom ≫ s6.stateHom = s5.stateHom := Category.comp_id _
    have hcomp : φ.stateHom =
        (depProdLinToManIso (x.stateVars.sum y.stateVars)).inv ≫
          linToMan.map (TypedFinSet.depProdSumIso x.stateVars y.stateVars).inv ≫
          (linToManProdIso x.stateSpace y.stateSpace).hom ≫
          SmoothMan.prodMap (depProdLinToManIso x.stateVars).hom
            (depProdLinToManIso y.stateVars).hom ≫
          (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj x.stateVars)
            ((TypedFinSet.mapFunctor linToMan).obj y.stateVars)).hom := by
      dsimp only [φ]
      simp only [OpenDynSys.comp_stateHom]
      rw [h56, hs2, hs3]
      rfl
    rw [hcomp, depProdLinToManIso_sum_inv]
    rfl
  · have hs2 : s2.inHom =
        linToMan.map (TypedFinSet.depProdSumIso X.input Y.input).inv :=
      (linOpenToOpenFunctor_map_inHom _).trans
        (congrArg linToMan.map (LinOpenDynSys.isoTransport_inv_inHom _ _ _ _))
    have hs3 : s3.inHom = (linToManProdIso X.input.depProdObj Y.input.depProdObj).hom :=
      linOpenToOpenProdIso_hom_inHom _ _
    have hcomp : φ.inHom =
        (depProdLinToManIso (X.input.sum Y.input)).inv ≫
          linToMan.map (TypedFinSet.depProdSumIso X.input Y.input).inv ≫
          (linToManProdIso X.input.depProdObj Y.input.depProdObj).hom ≫
          SmoothMan.prodMap (depProdLinToManIso X.input).hom
            (depProdLinToManIso Y.input).hom ≫
          (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj X.input)
            ((TypedFinSet.mapFunctor linToMan).obj Y.input)).hom ≫
          TypedFinSet.depProdMap
            (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.input Y.input) := by
      dsimp only [φ]
      simp only [OpenDynSys.comp_inHom]
      rw [hs2, hs3]
      rfl
    rw [hcomp, depProdLinToManIso_sum_inv_assoc, ← TypedFinSet.depProdMap_comp,
      Functor.Monoidal.δ_μ, TypedFinSet.depProdMap_id]
    rfl
  · have hs2 : s2.outHom =
        linToMan.map (TypedFinSet.depProdSumIso X.output Y.output).inv :=
      (linOpenToOpenFunctor_map_outHom _).trans
        (congrArg linToMan.map (LinOpenDynSys.isoTransport_inv_outHom _ _ _ _))
    have hs3 : s3.outHom = (linToManProdIso X.output.depProdObj Y.output.depProdObj).hom :=
      linOpenToOpenProdIso_hom_outHom _ _
    have hcomp : φ.outHom =
        (depProdLinToManIso (X.output.sum Y.output)).inv ≫
          linToMan.map (TypedFinSet.depProdSumIso X.output Y.output).inv ≫
          (linToManProdIso X.output.depProdObj Y.output.depProdObj).hom ≫
          SmoothMan.prodMap (depProdLinToManIso X.output).hom
            (depProdLinToManIso Y.output).hom ≫
          (TypedFinSet.depProdSumIso ((TypedFinSet.mapFunctor linToMan).obj X.output)
            ((TypedFinSet.mapFunctor linToMan).obj Y.output)).hom ≫
          TypedFinSet.depProdMap
            (Functor.OplaxMonoidal.δ (TypedFinSet.mapFunctor linToMan) X.output Y.output) := by
      dsimp only [φ]
      simp only [OpenDynSys.comp_outHom]
      rw [hs2, hs3]
      rfl
    rw [hcomp, depProdLinToManIso_sum_inv_assoc, ← TypedFinSet.depProdMap_comp,
      Functor.Monoidal.δ_μ, TypedFinSet.depProdMap_id]
    rfl

/-! ### Monoidal natural transformation `linearToGeneral` and operadic evaluation -/

/-- The canonical natural transformation `ε : L ⟶ G ∘ W_i` (Remark 5.6, Eq. (16) of
`arXiv:1408.1598`) sending each equivalence class of linear open systems `(S, f)` on `X` to the
corresponding equivalence class of smooth open systems `(TFS_i(S), i(f))` on `W_i(X)`. -/
@[expose] def linearToGeneral : linearFunctor ⟶ linToManWiringFunctor ⋙ generalFunctor where
  app X := TypeCat.ofHom (Quotient.map rawLinToRaw fun _ _ h ↦ rawLinToRaw_respects_stateIso h)
  naturality {X Y} Φ := by
    ext q
    exact Quotient.inductionOn q fun sys ↦
      congrArg (Quotient.mk (rawSetoid (linToManWiringFunctor.obj Y)))
        (rawLinToRaw_rawLinMap Φ sys)

/-- Evaluation of `linearToGeneral.app X` on a quotient class `⟦sys⟧`. -/
theorem linearToGeneral_app_mk {X : WiringBox LinEuc} (sys : RawLinOpenSystem X) :
    linearToGeneral.app X (Quotient.mk (rawLinSetoid X) sys) =
      Quotient.mk (rawSetoid (linToManWiringFunctor.obj X)) (rawLinToRaw sys) := rfl

/-- `linearToGeneral` is a monoidal natural transformation between lax monoidal functors
`linearFunctor ⟶ linToManWiringFunctor ⋙ generalFunctor`. -/
instance instIsMonoidalLinearToGeneral : NatTrans.IsMonoidal linearToGeneral where
  unit := by
    ext ⟨⟩
    exact Quotient.sound (rawLinToRaw_rawLinEps_stateIso PUnit.unit)
  tensor X Y := by
    ext ⟨q₁, q₂⟩
    exact Quotient.inductionOn₂ q₁ q₂ fun x y ↦
      Quotient.sound (rawLinToRaw_rawLinMu_stateIso X Y x y)

/-- Componentwise application of `linearToGeneral` to a right-associated list of linear open
systems. -/
@[expose] def linearToGeneralList : (L : List (WiringBox LinEuc)) →
    tensorList (L.map linearFunctor.obj) ⟶
      tensorList ((L.map linToManWiringFunctor.obj).map generalFunctor.obj)
  | [] => 𝟙 (𝟙_ (Type 1))
  | X :: Xs => linearToGeneral.app X ⊗ₘ linearToGeneralList Xs

@[simp] lemma linearToGeneralList_nil :
    linearToGeneralList [] = 𝟙 (𝟙_ (Type 1)) := rfl

@[simp] lemma linearToGeneralList_cons (X : WiringBox LinEuc) (Xs : List (WiringBox LinEuc)) :
    linearToGeneralList (X :: Xs) = linearToGeneral.app X ⊗ₘ linearToGeneralList Xs := rfl

/-- Componentwise raw translation `rawLinToRaw` on a right-associated list of raw linear open
systems. -/
@[expose] def rawLinToRawList : (L : List (WiringBox LinEuc)) →
    tensorList (L.map RawLinOpenSystem) →
    tensorList ((L.map linToManWiringFunctor.obj).map RawOpenSystem)
  | [], u => u
  | _ :: Xs, (x, xs) => (rawLinToRaw x, rawLinToRawList Xs xs)

@[simp] lemma rawLinToRawList_nil (u : PUnit.{2}) : rawLinToRawList [] u = u := rfl

@[simp] lemma rawLinToRawList_cons (X : WiringBox LinEuc) (Xs : List (WiringBox LinEuc))
    (x : RawLinOpenSystem X) (xs : tensorList (Xs.map RawLinOpenSystem)) :
    rawLinToRawList (X :: Xs) (x, xs) = (rawLinToRaw x, rawLinToRawList Xs xs) := rfl

/-- Applying `linearToGeneralList` to a list of quotient classes `linQuotList L xs` yields the
quotient classes of `rawLinToRawList L xs`. -/
theorem linearToGeneralList_linQuotList :
    ∀ (L : List (WiringBox LinEuc)) (xs : tensorList (L.map RawLinOpenSystem)),
      linearToGeneralList L (linQuotList L xs) =
        quotList (L.map linToManWiringFunctor.obj) (rawLinToRawList L xs)
  | [], _ => rfl
  | _ :: Xs, (_, xs) => Prod.ext rfl (linearToGeneralList_linQuotList Xs xs)

private lemma μList_linearToGeneral :
    ∀ L : List (WiringBox LinEuc),
      MonoidalOperad.μList linearFunctor L ≫ linearToGeneral.app (tensorList L) =
        linearToGeneralList L ≫
          MonoidalOperad.μList generalFunctor (L.map linToManWiringFunctor.obj) ≫
          generalFunctor.map (MonoidalOperad.μList linToManWiringFunctor L)
  | [] => by
      change MonoidalOperad.μList linearFunctor [] ≫ linearToGeneral.app (𝟙_ (WiringBox LinEuc)) =
        𝟙 (𝟙_ (Type 1)) ≫ MonoidalOperad.μList generalFunctor [] ≫
          generalFunctor.map (MonoidalOperad.μList linToManWiringFunctor [])
      rw [MonoidalOperad.μList_nil, MonoidalOperad.μList_nil, MonoidalOperad.μList_nil,
        Category.id_comp, NatTrans.IsMonoidal.unit (τ := linearToGeneral),
        Functor.LaxMonoidal.comp_ε]
  | X :: Xs => by
      change MonoidalOperad.μList linearFunctor (X :: Xs) ≫
          linearToGeneral.app (X ⊗ tensorList Xs) =
        (linearToGeneral.app X ⊗ₘ linearToGeneralList Xs) ≫
          MonoidalOperad.μList generalFunctor
            (linToManWiringFunctor.obj X :: Xs.map linToManWiringFunctor.obj) ≫
          generalFunctor.map (MonoidalOperad.μList linToManWiringFunctor (X :: Xs))
      rw [MonoidalOperad.μList_cons, MonoidalOperad.μList_cons, MonoidalOperad.μList_cons,
        Category.assoc, NatTrans.IsMonoidal.tensor (τ := linearToGeneral) X (tensorList Xs),
        Functor.LaxMonoidal.comp_μ, ← Category.assoc, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
        μList_linearToGeneral Xs]
      have hsplit :
          linearToGeneral.app X ⊗ₘ (linearToGeneralList Xs ≫
              MonoidalOperad.μList generalFunctor (Xs.map linToManWiringFunctor.obj) ≫
              generalFunctor.map (MonoidalOperad.μList linToManWiringFunctor Xs)) =
            (linearToGeneral.app X ⊗ₘ linearToGeneralList Xs) ≫
              ((linToManWiringFunctor ⋙ generalFunctor).obj X ◁
                MonoidalOperad.μList generalFunctor (Xs.map linToManWiringFunctor.obj)) ≫
              ((linToManWiringFunctor ⋙ generalFunctor).obj X ◁
                generalFunctor.map (MonoidalOperad.μList linToManWiringFunctor Xs)) := by
        simp only [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.comp_id]
      rw [hsplit, Category.assoc, Category.assoc]
      refine congrArg ((linearToGeneral.app X ⊗ₘ linearToGeneralList Xs) ≫ ·) ?_
      rw [Category.assoc]
      refine congrArg ((generalFunctor.obj (linToManWiringFunctor.obj X) ◁
        MonoidalOperad.μList generalFunctor (Xs.map linToManWiringFunctor.obj)) ≫ ·) ?_
      rw [generalFunctor.map_comp, ← Functor.LaxMonoidal.μ_natural_right_assoc]
      rfl

/-- Operadic evaluation compatibility (point-free form): evaluating `linearAlgebra` on a
multi-box wiring diagram `Φ` and translating via `linearToGeneral` equals translating inputs
componentwise and evaluating `generalAlgebra` on the image of `Φ` under `linToManWiringFunctor`. -/
theorem linearToGeneral_eval {L : List (WiringBox LinEuc)} {Y : WiringBox LinEuc}
    (Φ : MonoidalOperad.Hom L Y) :
    SMCAlgebra.eval linearAlgebra Φ ≫ linearToGeneral.app Y =
      linearToGeneralList L ≫
        SMCAlgebra.eval generalAlgebra (MonoidalOperad.mapFunctor linToManWiringFunctor Φ) := by
  change MonoidalOperad.mapFunctor linearFunctor Φ ≫ linearToGeneral.app Y =
    linearToGeneralList L ≫
      MonoidalOperad.mapFunctor generalFunctor
        (MonoidalOperad.mapFunctor linToManWiringFunctor Φ)
  rw [MonoidalOperad.mapFunctor_def, MonoidalOperad.mapFunctor_def, MonoidalOperad.mapFunctor_def,
    Category.assoc, linearToGeneral.naturality Φ, ← Category.assoc, μList_linearToGeneral L]
  simp only [Category.assoc, Functor.comp_map, ← generalFunctor.map_comp]

/-- Operadic evaluation compatibility (pointwise form): for any tuple `xs` of linear open systems,
applying `linearToGeneral.app Y` after `SMCAlgebra.eval linearAlgebra Φ` equals evaluating
`generalAlgebra` on `MonoidalOperad.mapFunctor linToManWiringFunctor Φ` at
`linearToGeneralList L xs`. -/
theorem linearToGeneral_eval_list {L : List (WiringBox LinEuc)} {Y : WiringBox LinEuc}
    (Φ : MonoidalOperad.Hom L Y) (xs : tensorList (L.map linearFunctor.obj)) :
    linearToGeneral.app Y (SMCAlgebra.eval linearAlgebra Φ xs) =
      SMCAlgebra.eval generalAlgebra (MonoidalOperad.mapFunctor linToManWiringFunctor Φ)
        (linearToGeneralList L xs) :=
  congrArg (fun f ↦ f xs) (linearToGeneral_eval Φ)

end Papers.arxiv_1408_1598

end
