module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brian T. Chan, "Congruence Lattices of Certain
Finite Algebras with Three Commutative Binary Operations", arXiv:1409.5920 (v1, 2014-09-20),
https://arxiv.org/abs/1409.5920. Original paper copyright (c) 2014 Brian T. Chan, licensed under
Creative Commons Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/),
provided without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/
public import PaperLib.ModelTheory.UniversalAlgebra.Congruence
public import PaperLib.Order.BooleanAlgebra.Atomic
public import Mathlib.Order.Birkhoff

/-!
# Algebraic Signature, Maximal-Element Operator, and Concrete `(2, 2, 2)`-Algebras

This module formalizes the foundational order-theoretic and universal-algebraic constructions for
Brian T. Chan, *Congruence Lattices of Certain Finite Algebras with Three Commutative Binary
Operations* (`arXiv:1409.5920v1`):

1. **First-order `(2, 2, 2)`-signature (`TernaryBinFunc`, `ternaryBinLanguage`)**: algebraic
   language with three binary operation symbols (`sharp`, `dollar`, `join`), operation extractors
   `algSharp`, `algDollar`, `algJoin`, constructors for structures, homomorphisms, equivalences,
   and congruences (`mkTernaryCongruence`, `mkTernaryCongruenceOfComm`), and induced congruence
   lattice order isomorphisms `congrOrderIso`.
2. **Maximal-element operator and Birkhoff representation (`maxSet`, `JoinIrred`,
   `birkhoffOrderIso`)**: the maximal-element subset $S^M$ of a subset $S$ of a poset, its
   antichain and lower-closure properties, join-irreducible elements `JoinIrred D`, comparison with
   atoms (`isAtom_imp_supIrred`, `supIrred_two_fin3`, `not_isAtom_two_fin3`, `supIrred_iff_isAtom`,
   `joinIrredEquivAtoms`), the decidability-free Birkhoff order isomorphism `birkhoffOrderIso`, and
   characterizations of complemented finite distributive lattices
   (`complementedLattice_lowerSet_iff`, `complementedLattice_iff_forall_joinIrred_le_imp_eq`,
   `complementedLattice_iff_natCard_eq_two_pow`).
3. **Concrete operations and `(2, 2, 2)`-algebras $F'$, $F$, $E$, $E'$**:
   - Powerset operations `powersetSharp` ($(\#)$), `powersetDollar` ($(\$)$) and algebra
     `PowersetAlg P` ($F'$).
   - Lower-set operations `lowerSetSharp` ($\#$), `lowerSetDollar` ($\$$), `lowerClosure_union_eq`,
     `lowerClosure_sup_eq_lowerClosure_maxSet_union`, algebra `LowerSetAlg P` ($F$), and surjective
     homomorphism `lowerClosureHom`.
   - Intrinsic lattice operations `sharpOp`, `dollarOp`, algebra `DistribAlg D` ($E$), and
     isomorphism `birkhoffAlgEquiv`.
   - Transported Boolean operations `boolSharpOp`, `boolDollarOp` along `atomSetOrderIso`, algebra
     `BoolAtomAlg m` ($E'$), isomorphism `atomSetAlgEquiv`, and surjective homomorphism
     `quotientHom`.

## Main declarations

- `TernaryBinFunc`, `ternaryBinLanguage`, `mkTernaryBinStructure`, `algSharp`, `algDollar`,
  `algJoin`, `congrOrderIso`, `mkTernaryCongruenceOfComm`: `(2, 2, 2)` universal-algebraic API.
- `maxSet`, `JoinIrred`, `birkhoffOrderIso`, `complementedLattice_iff_forall_joinIrred_le_imp_eq`,
  `complementedLattice_iff_natCard_eq_two_pow`: poset maximality and Birkhoff bridge.
- `powersetSharp`, `powersetDollar`, `PowersetAlg`, `lowerSetSharp`, `lowerSetDollar`,
  `LowerSetAlg`, `lowerClosureHom`: set-theoretic `(2, 2, 2)`-algebras $F'$ and $F$.
- `sharpOp`, `dollarOp`, `DistribAlg`, `birkhoffAlgEquiv`: intrinsic `(2, 2, 2)`-algebra $E$ on $D$.
- `atomSetOrderIso`, `boolSharpOp`, `boolDollarOp`, `BoolAtomAlg`, `atomSetAlgEquiv`,
  `quotientHom`: Boolean `(2, 2, 2)`-algebra $E'$ on $B$ and surjective homomorphism $E' \to E$.

## Source correspondence

- Section 1 (`arXiv:1409.5920v1`, lines 56–72): `isAtom_imp_supIrred`, `supIrred_two_fin3`,
  `not_isAtom_two_fin3`, `supIrred_iff_isAtom`, `joinIrredEquivAtoms`,
  `natCard_joinIrred_eq_natCard_atoms`, `maxSet`, `birkhoffOrderIso`,
  `complementedLattice_lowerSet_iff`, `complementedLattice_iff_forall_joinIrred_le_imp_eq`,
  `complementedLattice_iff_natCard_eq_two_pow`.
- Section 2 (`arXiv:1409.5920v1`, lines 76–108, 121): `TernaryBinFunc`, `ternaryBinLanguage`,
  `powersetSharp`, `powersetDollar`, `lowerSetSharp`, `lowerSetDollar`, `lowerClosure_union_eq`,
  `lowerClosure_sup_eq_lowerClosure_maxSet_union`, `PowersetAlg`, `LowerSetAlg`,
  `lowerClosureHom`, `sharpOp`, `dollarOp`, `DistribAlg`, `birkhoffAlgEquiv`, `BoolAtomAlg`,
  `atomSetAlgEquiv`, `quotientHom`, `mkTernaryCongruenceOfComm`.

## Formalization notes

None in the definitions and basic identities formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_1409_5920

open FirstOrder FirstOrder.Language

/-! ### First-order signature of `(2, 2, 2)`-algebras -/

/-- Function symbols of arity `n` for algebras with three binary operations (`sharp`, `dollar`,
and `join`), concentrated in arity `2`. -/
inductive TernaryBinFunc : ℕ → Type
  /-- First binary operation symbol (`#` / `(#)`). -/
  | sharp : TernaryBinFunc 2
  /-- Second binary operation symbol (`$` / `($)`). -/
  | dollar : TernaryBinFunc 2
  /-- Third binary operation symbol (join `∨` / `∪`). -/
  | join : TernaryBinFunc 2
  deriving DecidableEq

/-- `TernaryBinFunc n` is empty for every arity `n ≠ 2`. -/
theorem isEmpty_ternaryBinFunc_of_ne_two {n : ℕ} (hn : n ≠ 2) : IsEmpty (TernaryBinFunc n) :=
  ⟨fun f ↦ by cases f <;> exact hn rfl⟩

/-- Finite enumeration of `TernaryBinFunc n` at every arity `n`. -/
instance instFintypeTernaryBinFunc : ∀ n, Fintype (TernaryBinFunc n)
  | 2 => ⟨{.sharp, .dollar, .join}, fun f ↦ by cases f <;> simp⟩
  | 0 => ⟨∅, fun f ↦ nomatch f⟩
  | 1 => ⟨∅, fun f ↦ nomatch f⟩
  | _ + 3 => ⟨∅, fun f ↦ nomatch f⟩

/-- The algebraic first-order language of `(2, 2, 2)`-algebras, with three binary function symbols
and no relation symbols. -/
def ternaryBinLanguage : Language := { Functions := TernaryBinFunc, Relations := fun _ ↦ Empty }
theorem ternaryBinLanguage_def :
    ternaryBinLanguage = { Functions := TernaryBinFunc, Relations := fun _ ↦ Empty } := rfl
@[simp] theorem ternaryBinLanguage_functions :
    ternaryBinLanguage.Functions = TernaryBinFunc := rfl
@[simp] theorem ternaryBinLanguage_relations (n : ℕ) :
    ternaryBinLanguage.Relations n = Empty := rfl

/-- `ternaryBinLanguage` has no relation symbols at any arity `n`. -/
instance instIsEmptyRelationsTernaryBinLanguage (n : ℕ) :
    IsEmpty (ternaryBinLanguage.Relations n) := Empty.instIsEmpty

/-- `ternaryBinLanguage` is an algebraic first-order language. -/
instance isAlgebraic_ternaryBinLanguage : ternaryBinLanguage.IsAlgebraic :=
  fun _ ↦ Empty.instIsEmpty

/-- Decidable equality on function symbols of `ternaryBinLanguage`. -/
instance instDecidableEqFunctionsTernaryBinLanguage (n : ℕ) :
    DecidableEq (ternaryBinLanguage.Functions n) :=
  inferInstanceAs (DecidableEq (TernaryBinFunc n))

/-- Finite type instance on function symbols of `ternaryBinLanguage` at each arity `n`. -/
instance instFintypeFunctionsTernaryBinLanguage (n : ℕ) :
    Fintype (ternaryBinLanguage.Functions n) :=
  inferInstanceAs (Fintype (TernaryBinFunc n))

private lemma finTwo_eta {A : Type*} (v : Fin 2 → A) :
    Fin.cases (v 0) (fun _ ↦ v 1) = v := by
  ext ⟨i, hi⟩; rcases i with _ | _ | i <;> [rfl; rfl; omega]

private lemma finTwo_rel {A : Type*} (r : A → A → Prop) {x₁ y₁ x₂ y₂ : A}
    (h₁ : r x₁ y₁) (h₂ : r x₂ y₂) :
    ∀ i : Fin 2, r (Fin.cases x₁ (fun _ ↦ x₂) i) (Fin.cases y₁ (fun _ ↦ y₂) i) := by
  rintro ⟨i, hi⟩; rcases i with _ | _ | i <;> [exact h₁; exact h₂; omega]

/-- Constructs a `ternaryBinLanguage.Structure` on `A` from three binary operations interpreting
`sharp`, `dollar`, and `join`. -/
@[instance_reducible]
def mkTernaryBinStructure {A : Type*} (opSharp opDollar opJoin : A → A → A) :
    ternaryBinLanguage.Structure A where
  funMap {n} f v :=
    match n, f with
    | 2, .sharp => opSharp (v 0) (v 1)
    | 2, .dollar => opDollar (v 0) (v 1)
    | 2, .join => opJoin (v 0) (v 1)
  RelMap {_} r := Empty.elim r

section AlgOps
variable {A : Type*} [ternaryBinLanguage.Structure A]
/-- First binary operation (`sharp`) of a `ternaryBinLanguage`-structure. -/
def algSharp (x y : A) : A :=
  Language.Structure.funMap (L := ternaryBinLanguage) TernaryBinFunc.sharp (Fin.cases x (fun _ ↦ y))
/-- Second binary operation (`dollar`) of a `ternaryBinLanguage`-structure. -/
def algDollar (x y : A) : A :=
  Language.Structure.funMap (L := ternaryBinLanguage) TernaryBinFunc.dollar
    (Fin.cases x (fun _ ↦ y))
/-- Third binary operation (`join`) of a `ternaryBinLanguage`-structure. -/
def algJoin (x y : A) : A :=
  Language.Structure.funMap (L := ternaryBinLanguage) TernaryBinFunc.join (Fin.cases x (fun _ ↦ y))
theorem algSharp_def (x y : A) : algSharp x y =
    Language.Structure.funMap (L := ternaryBinLanguage) .sharp (Fin.cases x (fun _ ↦ y)) := rfl
theorem algDollar_def (x y : A) : algDollar x y =
    Language.Structure.funMap (L := ternaryBinLanguage) .dollar (Fin.cases x (fun _ ↦ y)) := rfl
theorem algJoin_def (x y : A) : algJoin x y =
    Language.Structure.funMap (L := ternaryBinLanguage) .join (Fin.cases x (fun _ ↦ y)) := rfl
@[simp, grind =] theorem funMap_sharp (v : Fin 2 → A) :
    Language.Structure.funMap (L := ternaryBinLanguage) .sharp v = algSharp (v 0) (v 1) := by
  rw [algSharp_def, finTwo_eta]
@[simp, grind =] theorem funMap_dollar (v : Fin 2 → A) :
    Language.Structure.funMap (L := ternaryBinLanguage) .dollar v = algDollar (v 0) (v 1) := by
  rw [algDollar_def, finTwo_eta]
@[simp, grind =] theorem funMap_join (v : Fin 2 → A) :
    Language.Structure.funMap (L := ternaryBinLanguage) .join v = algJoin (v 0) (v 1) := by
  rw [algJoin_def, finTwo_eta]
end AlgOps

@[simp] theorem algSharp_mk {A : Type*} (opSharp opDollar opJoin : A → A → A) (x y : A) :
    @algSharp A (mkTernaryBinStructure opSharp opDollar opJoin) x y = opSharp x y := rfl
@[simp] theorem algDollar_mk {A : Type*} (opSharp opDollar opJoin : A → A → A) (x y : A) :
    @algDollar A (mkTernaryBinStructure opSharp opDollar opJoin) x y = opDollar x y := rfl
@[simp] theorem algJoin_mk {A : Type*} (opSharp opDollar opJoin : A → A → A) (x y : A) :
    @algJoin A (mkTernaryBinStructure opSharp opDollar opJoin) x y = opJoin x y := rfl

section MorphismsAndCongruences

section HomAndEquiv

variable {A B : Type*} [ternaryBinLanguage.Structure A] [ternaryBinLanguage.Structure B]

section MkHom

variable (f : A → B)
  (hSharp : ∀ x y, f (algSharp x y) = algSharp (f x) (f y))
  (hDollar : ∀ x y, f (algDollar x y) = algDollar (f x) (f y))
  (hJoin : ∀ x y, f (algJoin x y) = algJoin (f x) (f y))

/-- Constructs a homomorphism of `(2, 2, 2)`-algebras from preservation of `algSharp`, `algDollar`,
and `algJoin`. -/
def mkTernaryHom : A →[ternaryBinLanguage] B where
  toFun := f
  map_fun' {_} fn v := by
    cases fn
    · simpa only [funMap_sharp, Function.comp_apply] using hSharp (v 0) (v 1)
    · simpa only [funMap_dollar, Function.comp_apply] using hDollar (v 0) (v 1)
    · simpa only [funMap_join, Function.comp_apply] using hJoin (v 0) (v 1)
  map_rel' {_} r := Empty.elim r
theorem mkTernaryHom_def : ⇑(mkTernaryHom f hSharp hDollar hJoin) = f := rfl
@[simp, grind =] theorem mkTernaryHom_apply (x : A) :
    mkTernaryHom f hSharp hDollar hJoin x = f x := rfl

end MkHom

/-- Any homomorphism of `(2, 2, 2)`-algebras preserves `algSharp`. -/
@[simp, grind =] theorem map_algSharp {F : Type*} [FunLike F A B]
    [Language.HomClass ternaryBinLanguage F A B] (φ : F) (x y : A) :
    φ (algSharp x y) = algSharp (φ x) (φ y) := by
  have h := Language.HomClass.map_fun φ (f := TernaryBinFunc.sharp) (Fin.cases x (fun _ ↦ y))
  rw [funMap_sharp, funMap_sharp] at h; exact h
/-- Any homomorphism of `(2, 2, 2)`-algebras preserves `algDollar`. -/
@[simp, grind =] theorem map_algDollar {F : Type*} [FunLike F A B]
    [Language.HomClass ternaryBinLanguage F A B] (φ : F) (x y : A) :
    φ (algDollar x y) = algDollar (φ x) (φ y) := by
  have h := Language.HomClass.map_fun φ (f := TernaryBinFunc.dollar) (Fin.cases x (fun _ ↦ y))
  rw [funMap_dollar, funMap_dollar] at h; exact h
/-- Any homomorphism of `(2, 2, 2)`-algebras preserves `algJoin`. -/
@[simp, grind =] theorem map_algJoin {F : Type*} [FunLike F A B]
    [Language.HomClass ternaryBinLanguage F A B] (φ : F) (x y : A) :
    φ (algJoin x y) = algJoin (φ x) (φ y) := by
  have h := Language.HomClass.map_fun φ (f := TernaryBinFunc.join) (Fin.cases x (fun _ ↦ y))
  rw [funMap_join, funMap_join] at h; exact h

/-- Extensionality for `(2, 2, 2)`-algebra homomorphisms. -/
theorem ternaryHom_ext {φ ψ : A →[ternaryBinLanguage] B} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  Language.Hom.ext h

section MkEquiv

variable (e : A ≃ B)
  (hSharp : ∀ x y, e (algSharp x y) = algSharp (e x) (e y))
  (hDollar : ∀ x y, e (algDollar x y) = algDollar (e x) (e y))
  (hJoin : ∀ x y, e (algJoin x y) = algJoin (e x) (e y))

/-- Constructs an isomorphism of `(2, 2, 2)`-algebras from a bijection preserving `algSharp`,
`algDollar`, and `algJoin`. -/
def mkTernaryEquiv : A ≃[ternaryBinLanguage] B where
  toEquiv := e
  map_fun' {_} fn v := by
    cases fn
    · simpa only [funMap_sharp, Function.comp_apply, Equiv.toFun_as_coe] using hSharp (v 0) (v 1)
    · simpa only [funMap_dollar, Function.comp_apply, Equiv.toFun_as_coe] using hDollar (v 0) (v 1)
    · simpa only [funMap_join, Function.comp_apply, Equiv.toFun_as_coe] using hJoin (v 0) (v 1)
  map_rel' {_} r := Empty.elim r
theorem mkTernaryEquiv_def : (mkTernaryEquiv e hSharp hDollar hJoin).toEquiv = e := rfl
@[simp, grind =] theorem mkTernaryEquiv_apply (x : A) :
    mkTernaryEquiv e hSharp hDollar hJoin x = e x := rfl
@[simp, grind =] theorem mkTernaryEquiv_symm_apply (y : B) :
    (mkTernaryEquiv e hSharp hDollar hJoin).symm y = e.symm y := rfl

end MkEquiv

/-- Order isomorphism between congruence lattices induced by an isomorphism of `(2, 2, 2)`-algebras
`e : A ≃[ternaryBinLanguage] B`. -/
def congrOrderIso (e : A ≃[ternaryBinLanguage] B) :
    ternaryBinLanguage.Congruence A ≃o ternaryBinLanguage.Congruence B where
  toFun θ := θ.comap e.symm.toHom
  invFun ψ := ψ.comap e.toHom
  left_inv θ := by ext x y; simp
  right_inv ψ := by ext x y; simp
  map_rel_iff' {θ₁ θ₂} :=
    ⟨fun h x y hxy ↦ by
      have h' : θ₁.comap e.symm.toHom (e x) (e y) := by simpa using hxy
      simpa using h h',
     fun h ↦ Language.Congruence.comap_mono e.symm.toHom h⟩
theorem congrOrderIso_def (e : A ≃[ternaryBinLanguage] B)
    (θ : ternaryBinLanguage.Congruence A) : congrOrderIso e θ = θ.comap e.symm.toHom := rfl
@[simp, grind =] theorem congrOrderIso_rel (e : A ≃[ternaryBinLanguage] B)
    (θ : ternaryBinLanguage.Congruence A) {x y : B} :
    congrOrderIso e θ x y ↔ θ (e.symm x) (e.symm y) := Iff.rfl
@[simp, grind =] theorem congrOrderIso_symm (e : A ≃[ternaryBinLanguage] B) :
    (congrOrderIso e).symm = congrOrderIso e.symm := rfl

end HomAndEquiv

@[simp] theorem congrOrderIso_refl {A : Type*} [ternaryBinLanguage.Structure A] :
    congrOrderIso (Language.Equiv.refl ternaryBinLanguage A) = OrderIso.refl _ := by ext; rfl
theorem congrOrderIso_comp {A B C : Type*} [ternaryBinLanguage.Structure A]
    [ternaryBinLanguage.Structure B] [ternaryBinLanguage.Structure C]
    (g : B ≃[ternaryBinLanguage] C) (f : A ≃[ternaryBinLanguage] B) :
    congrOrderIso (g.comp f) = (congrOrderIso f).trans (congrOrderIso g) := by ext; rfl

section Congr

variable {A : Type*} [ternaryBinLanguage.Structure A]

/-- Every `(2, 2, 2)`-congruence respects `algSharp` in both arguments. -/
theorem congr_algSharp (θ : ternaryBinLanguage.Congruence A) {x₁ y₁ x₂ y₂ : A}
    (h₁ : θ x₁ y₁) (h₂ : θ x₂ y₂) : θ (algSharp x₁ x₂) (algSharp y₁ y₂) :=
  θ.fun_equiv TernaryBinFunc.sharp (finTwo_rel θ h₁ h₂)
/-- Every `(2, 2, 2)`-congruence respects `algDollar` in both arguments. -/
theorem congr_algDollar (θ : ternaryBinLanguage.Congruence A) {x₁ y₁ x₂ y₂ : A}
    (h₁ : θ x₁ y₁) (h₂ : θ x₂ y₂) : θ (algDollar x₁ x₂) (algDollar y₁ y₂) :=
  θ.fun_equiv TernaryBinFunc.dollar (finTwo_rel θ h₁ h₂)
/-- Every `(2, 2, 2)`-congruence respects `algJoin` in both arguments. -/
theorem congr_algJoin (θ : ternaryBinLanguage.Congruence A) {x₁ y₁ x₂ y₂ : A}
    (h₁ : θ x₁ y₁) (h₂ : θ x₂ y₂) : θ (algJoin x₁ x₂) (algJoin y₁ y₂) :=
  θ.fun_equiv TernaryBinFunc.join (finTwo_rel θ h₁ h₂)

section MkCongr

variable (r : A → A → Prop) (hr : Equivalence r)
  (hSharp : ∀ {x₁ y₁ x₂ y₂}, r x₁ y₁ → r x₂ y₂ → r (algSharp x₁ x₂) (algSharp y₁ y₂))
  (hDollar : ∀ {x₁ y₁ x₂ y₂}, r x₁ y₁ → r x₂ y₂ → r (algDollar x₁ x₂) (algDollar y₁ y₂))
  (hJoin : ∀ {x₁ y₁ x₂ y₂}, r x₁ y₁ → r x₂ y₂ → r (algJoin x₁ x₂) (algJoin y₁ y₂))

/-- Constructs a congruence on a `(2, 2, 2)`-algebra from an equivalence relation compatible with
`algSharp`, `algDollar`, and `algJoin`. -/
def mkTernaryCongruence : ternaryBinLanguage.Congruence A where
  toSetoid := ⟨r, hr⟩
  fun_equiv' {_} fn {_ _} h := by
    cases fn
    · simpa only [funMap_sharp] using hSharp (h 0) (h 1)
    · simpa only [funMap_dollar] using hDollar (h 0) (h 1)
    · simpa only [funMap_join] using hJoin (h 0) (h 1)
theorem mkTernaryCongruence_def :
    (mkTernaryCongruence r hr hSharp hDollar hJoin).toSetoid = ⟨r, hr⟩ := rfl
@[simp, grind =] theorem mkTernaryCongruence_rel {x y : A} :
    mkTernaryCongruence r hr hSharp hDollar hJoin x y ↔ r x y := Iff.rfl

end MkCongr

section MkCongrComm

variable (hSharpComm : ∀ x y : A, algSharp x y = algSharp y x)
  (hDollarComm : ∀ x y : A, algDollar x y = algDollar y x)
  (hJoinComm : ∀ x y : A, algJoin x y = algJoin y x)
  (r : A → A → Prop) (hr : Equivalence r)
  (hSharp : ∀ (a : A) {x y : A}, r x y → r (algSharp a x) (algSharp a y))
  (hDollar : ∀ (a : A) {x y : A}, r x y → r (algDollar a x) (algDollar a y))
  (hJoin : ∀ (a : A) {x y : A}, r x y → r (algJoin a x) (algJoin a y))

/-- Constructs a congruence on a commutative `(2, 2, 2)`-algebra from an equivalence relation
preserved under left translation by each of the three operations. -/
def mkTernaryCongruenceOfComm : ternaryBinLanguage.Congruence A :=
  mkTernaryCongruence r hr
    (fun {_ _ x₂ y₂} h₁ h₂ ↦ hr.trans
      (by rw [hSharpComm _ x₂, hSharpComm _ x₂]; exact hSharp x₂ h₁) (hSharp _ h₂))
    (fun {_ _ x₂ y₂} h₁ h₂ ↦ hr.trans
      (by rw [hDollarComm _ x₂, hDollarComm _ x₂]; exact hDollar x₂ h₁) (hDollar _ h₂))
    (fun {_ _ x₂ y₂} h₁ h₂ ↦ hr.trans
      (by rw [hJoinComm _ x₂, hJoinComm _ x₂]; exact hJoin x₂ h₁) (hJoin _ h₂))
theorem mkTernaryCongruenceOfComm_def :
    (mkTernaryCongruenceOfComm hSharpComm hDollarComm hJoinComm r hr
      hSharp hDollar hJoin).toSetoid = ⟨r, hr⟩ := rfl
@[simp, grind =] theorem mkTernaryCongruenceOfComm_rel {x y : A} :
    mkTernaryCongruenceOfComm hSharpComm hDollarComm hJoinComm r hr
      hSharp hDollar hJoin x y ↔ r x y := Iff.rfl

end MkCongrComm

end Congr

end MorphismsAndCongruences

/-! ### Maximal-element operator $S^M$ and join-irreducible Birkhoff bridge -/

section MaxSet

section LE

variable {P : Type*} [LE P]

/-- The subset $S^M$ of maximal elements of $S \subseteq P$ with respect to the order on $P$. -/
def maxSet (S : Set P) : Set P := {x ∈ S | Maximal (· ∈ S) x}
theorem maxSet_def (S : Set P) : maxSet S = {x ∈ S | Maximal (· ∈ S) x} := rfl
@[simp, grind =] theorem mem_maxSet_iff {S : Set P} {x : P} :
    x ∈ maxSet S ↔ Maximal (· ∈ S) x := ⟨And.right, fun h ↦ ⟨h.prop, h⟩⟩
/-- Every maximal element of `S` belongs to `S`. -/
theorem maxSet_subset (S : Set P) : maxSet S ⊆ S := fun _ hx ↦ hx.1
@[simp, grind =] theorem maxSet_empty : maxSet (∅ : Set P) = ∅ := by ext; simp
@[simp, grind =] theorem maxSet_singleton (a : P) : maxSet ({a} : Set P) = {a} := by ext; simp

end LE

section Preorder

variable {P : Type*} [Preorder P]

/-- Characterization of `x ∈ maxSet S` in a preorder via absence of strictly larger elements in
`S`. -/
theorem mem_maxSet_iff_forall_gt {S : Set P} {x : P} :
    x ∈ maxSet S ↔ x ∈ S ∧ ∀ ⦃y⦄, x < y → y ∉ S := by rw [mem_maxSet_iff, maximal_iff_forall_gt]

/-- Symmetric difference of lower closures is contained in the lower closure of the symmetric
difference. -/
theorem symmDiff_coe_lowerClosure_subset (X Y : Set P) :
    symmDiff (lowerClosure X : Set P) (lowerClosure Y : Set P) ⊆
      (lowerClosure (symmDiff X Y) : Set P) := by
  rintro z (⟨⟨x, hxX, hzx⟩, hzY⟩ | ⟨⟨y, hyY, hzy⟩, hzX⟩)
  · exact mem_lowerClosure.mpr ⟨x,
      Or.inl ⟨hxX, fun hxY ↦ hzY ((lowerClosure Y).lower hzx (subset_lowerClosure hxY))⟩, hzx⟩
  · exact mem_lowerClosure.mpr ⟨y,
      Or.inr ⟨hyY, fun hyX ↦ hzX ((lowerClosure X).lower hzy (subset_lowerClosure hyX))⟩, hzy⟩

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- Characterization of `x ∈ maxSet S` in a partial order via `x ≤ y → x = y` on `S`. -/
theorem mem_maxSet_iff_forall_le {S : Set P} {x : P} :
    x ∈ maxSet S ↔ x ∈ S ∧ ∀ ⦃y⦄, y ∈ S → x ≤ y → x = y := by rw [mem_maxSet_iff, maximal_mem_iff]

/-- For any subset `S` of a partially ordered set, `maxSet S` is an antichain. -/
theorem isAntichain_maxSet (S : Set P) : IsAntichain (· ≤ ·) (maxSet S) := by
  convert setOfPred_maximal_antichain (· ∈ S) using 1; ext x; simp

/-- An antichain equals its own set of maximal elements. -/
theorem maxSet_eq_of_isAntichain {S : Set P} (hS : IsAntichain (· ≤ ·) S) : maxSet S = S :=
  Set.Subset.antisymm (maxSet_subset S) fun _ hx ↦ mem_maxSet_iff.mpr (hS.maximal_mem_iff.mpr hx)

@[simp] theorem maxSet_eq_self_iff {S : Set P} : maxSet S = S ↔ IsAntichain (· ≤ ·) S :=
  ⟨fun h ↦ h ▸ isAntichain_maxSet S, maxSet_eq_of_isAntichain⟩
@[simp, grind =] theorem maxSet_maxSet (S : Set P) : maxSet (maxSet S) = maxSet S :=
  maxSet_eq_of_isAntichain (isAntichain_maxSet S)
@[simp, grind =] theorem maxSet_Iic (a : P) : maxSet (Set.Iic a) = {a} := by ext x; simp
/-- Maximal elements of the principal lower set `LowerSet.Iic a` form the singleton `{a}`. -/
theorem maxSet_coe_Iic (a : P) : maxSet (LowerSet.Iic a : Set P) = {a} := maxSet_Iic a

/-- Taking maximal elements of the lower closure of `S` recovers `maxSet S`. -/
@[simp, grind =] theorem maxSet_lowerClosure (S : Set P) :
    maxSet (lowerClosure S : Set P) = maxSet S := by
  ext x
  simp only [mem_maxSet_iff_forall_le, SetLike.mem_coe, mem_lowerClosure]
  refine ⟨fun ⟨⟨a, haS, hxa⟩, hmax⟩ ↦ ?_, fun ⟨hxS, hmax⟩ ↦ ?_⟩
  · have hxa_eq : x = a := hmax ⟨a, haS, le_rfl⟩ hxa
    exact ⟨hxa_eq ▸ haS, fun y hyS hxy ↦ hmax ⟨y, hyS, le_rfl⟩ hxy⟩
  · refine ⟨⟨x, hxS, le_rfl⟩, fun y ⟨a, haS, hya⟩ hxy ↦ ?_⟩
    exact le_antisymm hxy (hmax haS (hxy.trans hya) ▸ hya)

variable [Finite P]

/-- Every element of a subset `S` of a finite poset lies below some maximal element of `S`. -/
theorem exists_le_mem_maxSet {S : Set P} {x : P} (hx : x ∈ S) : ∃ y ∈ maxSet S, x ≤ y := by
  obtain ⟨y, hxy, hmax⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ S) x hx
  exact ⟨y, mem_maxSet_iff.mpr hmax, hxy⟩

/-- In a finite poset, `lowerClosure (maxSet S)` equals `lowerClosure S`. -/
@[simp, grind =] theorem lowerClosure_maxSet (S : Set P) :
    lowerClosure (maxSet S) = lowerClosure S :=
  le_antisymm (lowerClosure_mono (maxSet_subset S))
    (lowerClosure_le.mpr fun _ hx ↦
      let ⟨y, hy, hxy⟩ := exists_le_mem_maxSet hx; mem_lowerClosure.mpr ⟨y, hy, hxy⟩)

/-- Every lower set `A` in a finite poset is the lower closure of its maximal elements. -/
theorem lowerSet_eq_lowerClosure_maxSet (A : LowerSet P) :
    lowerClosure (maxSet (A : Set P)) = A := (lowerClosure_maxSet (A : Set P)).trans A.lowerClosure

/-- Two lower sets in a finite poset are equal iff they have the same maximal elements. -/
theorem lowerSet_ext_maxSet {A B : LowerSet P} :
    A = B ↔ maxSet (A : Set P) = maxSet (B : Set P) :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by
    rw [← lowerSet_eq_lowerClosure_maxSet A, ← lowerSet_eq_lowerClosure_maxSet B, h]⟩

@[simp, grind =] theorem maxSet_nonempty_iff {S : Set P} : (maxSet S).Nonempty ↔ S.Nonempty :=
  ⟨fun h ↦ h.mono (maxSet_subset S), fun ⟨_, hx⟩ ↦
    let ⟨y, hy, _⟩ := exists_le_mem_maxSet hx; ⟨y, hy⟩⟩
@[simp] theorem maxSet_eq_empty_iff {S : Set P} : maxSet S = ∅ ↔ S = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, maxSet_nonempty_iff, Set.not_nonempty_iff_eq_empty]

/-- In a finite poset, the symmetric difference of `maxSet X` and `maxSet Y` lies in a lower set
`I` if and only if the symmetric difference of `lowerClosure X` and `lowerClosure Y` lies in `I`. -/
theorem symmDiff_maxSet_subset_iff {I : LowerSet P} {X Y : Set P} :
    symmDiff (maxSet X) (maxSet Y) ⊆ (I : Set P) ↔
      symmDiff (lowerClosure X : Set P) (lowerClosure Y : Set P) ⊆ (I : Set P) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← lowerClosure_maxSet X, ← lowerClosure_maxSet Y]
    exact (symmDiff_coe_lowerClosure_subset _ _).trans
      (LowerSet.coe_subset_coe.mpr (lowerClosure_le.mpr h))
  · have haux : ∀ {U V : Set P},
        symmDiff (lowerClosure U : Set P) (lowerClosure V : Set P) ⊆ (I : Set P) →
        maxSet U \ maxSet V ⊆ (I : Set P) := by
      intro U V hUV z ⟨hzU, hzV⟩
      have hzU_mem : z ∈ (lowerClosure U : Set P) := subset_lowerClosure (maxSet_subset U hzU)
      by_cases hzV_cl : z ∈ (lowerClosure V : Set P)
      · obtain ⟨w, hwV, hzw⟩ := mem_lowerClosure.mp hzV_cl
        obtain ⟨y, hyV, hwy⟩ := exists_le_mem_maxSet hwV
        have hzy : z ≤ y := hzw.trans hwy
        have hy_not : y ∉ (lowerClosure U : Set P) := fun hyU ↦ by
          obtain ⟨u, huU, hyu⟩ := mem_lowerClosure.mp hyU
          have hzu : z = u := (mem_maxSet_iff_forall_le.mp hzU).2 huU (hzy.trans hyu)
          exact hzV (le_antisymm hzy (hzu ▸ hyu) ▸ hyV)
        exact I.lower hzy (hUV (Or.inr ⟨subset_lowerClosure (maxSet_subset V hyV), hy_not⟩))
      · exact hUV (Or.inl ⟨hzU_mem, hzV_cl⟩)
    exact Set.union_subset (haux h) (haux (symmDiff_comm (lowerClosure X : Set P) _ ▸ h))

end PartialOrder

end MaxSet

section JoinIrredAndBirkhoff

/-- The subtype $J(D)$ of join-irreducible elements of a join-semilattice $D$, inheriting the
induced partial order. -/
abbrev JoinIrred (D : Type*) [SemilatticeSup D] : Type _ := {d : D // SupIrred d}

/-- Every atom in a join-semilattice with bottom is join-irreducible. -/
theorem isAtom_imp_supIrred {L : Type*} [SemilatticeSup L] [OrderBot L] {a : L}
    (ha : IsAtom a) : SupIrred a := by
  refine ⟨fun hmin ↦ ha.1 (le_bot_iff.mp (hmin bot_le)), fun b c hbc ↦ ?_⟩
  rcases ha.le_iff.mp (hbc ▸ le_sup_left) with rfl | rfl
  · rcases ha.le_iff.mp (hbc ▸ le_sup_right) with rfl | rfl
    · rw [bot_sup_eq] at hbc; exact absurd hbc.symm ha.1
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- On the three-element chain `Fin 3`, the top element `2` is join-irreducible. -/
theorem supIrred_two_fin3 : SupIrred (2 : Fin 3) := by
  rw [supIrred_iff_not_isMin]; intro h; have h0 := h (Fin.zero_le 2); revert h0; decide

/-- On the three-element chain `Fin 3`, the join-irreducible element `2` is not an atom. -/
theorem not_isAtom_two_fin3 : ¬ IsAtom (2 : Fin 3) := by
  intro h; have h1 : (1 : Fin 3) = ⊥ := h.2 1 (by decide); revert h1; decide

/-- In any Boolean algebra, an element is join-irreducible if and only if it is an atom. -/
@[simp, grind =] theorem supIrred_iff_isAtom {B : Type*} [BooleanAlgebra B] {b : B} :
    SupIrred b ↔ IsAtom b := by
  refine ⟨fun hb ↦ BooleanAlgebra.isAtom_iff_le_or_le_compl.mpr ⟨hb.ne_bot, fun x ↦ ?_⟩,
    isAtom_imp_supIrred⟩
  have hsup : (b ⊓ x) ⊔ (b ⊓ xᶜ) = b := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  exact (hb.2 hsup).imp inf_eq_left.mp inf_eq_left.mp

/-- Canonical bijection between join-irreducible elements and atoms of a Boolean algebra `B`. -/
def joinIrredEquivAtoms (B : Type*) [BooleanAlgebra B] : JoinIrred B ≃ {b : B // IsAtom b} :=
  ⟨fun x ↦ ⟨x.1, supIrred_iff_isAtom.mp x.2⟩, fun a ↦ ⟨a.1, supIrred_iff_isAtom.mpr a.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem joinIrredEquivAtoms_def (B : Type*) [BooleanAlgebra B] (x : JoinIrred B) :
    joinIrredEquivAtoms B x = ⟨x.1, supIrred_iff_isAtom.mp x.2⟩ := rfl
@[simp, grind =] theorem coe_joinIrredEquivAtoms (B : Type*) [BooleanAlgebra B]
    (x : JoinIrred B) : (joinIrredEquivAtoms B x : B) = x.1 := rfl
@[simp, grind =] theorem coe_joinIrredEquivAtoms_symm (B : Type*) [BooleanAlgebra B]
    (a : {b : B // IsAtom b}) : ((joinIrredEquivAtoms B).symm a : B) = a.1 := rfl
/-- The cardinality of `JoinIrred B` equals the cardinality of atoms of `B` for any Boolean
algebra `B`. -/
theorem natCard_joinIrred_eq_natCard_atoms (B : Type*) [BooleanAlgebra B] :
    Nat.card (JoinIrred B) = Nat.card {b : B // IsAtom b} :=
  Nat.card_congr (joinIrredEquivAtoms B)

/-- Constructs an equivalence `{b : B // IsAtom b} ≃ JoinIrred D` from equality of `Nat.card`
between the atoms of a finite Boolean algebra `B` and the join-irreducibles of a finite
distributive lattice `D`. -/
noncomputable def atomEquivJoinIrredOfNatCardEq {B D : Type*} [BooleanAlgebra B] [Finite B]
    [DistribLattice D] [Finite D]
    (h : Nat.card {b : B // IsAtom b} = Nat.card (JoinIrred D)) :
    {b : B // IsAtom b} ≃ JoinIrred D := by
  let _ : Fintype {b : B // IsAtom b} := Fintype.ofFinite _
  let _ : Fintype (JoinIrred D) := Fintype.ofFinite _
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

/-- **Birkhoff representation order isomorphism** (decidability-free): any finite bounded
distributive lattice `D` is order-isomorphic to `LowerSet (JoinIrred D)` via
`a ↦ {x : JoinIrred D | (x : D) ≤ a}` with inverse `A ↦ sup A`. -/
noncomputable def birkhoffOrderIso (D : Type*) [DistribLattice D] [BoundedOrder D] [Finite D] :
    D ≃o LowerSet (JoinIrred D) :=
  Equiv.toOrderIso
    { toFun := fun a ↦ ⟨{x : JoinIrred D | (x : D) ≤ a},
        fun _ _ hle hx ↦ (Subtype.coe_le_coe.mpr hle).trans hx⟩
      invFun := fun A ↦ (A : Set (JoinIrred D)).toFinite.toFinset.sup Subtype.val
      left_inv := fun a ↦ by
        refine le_antisymm (Finset.sup_le fun x hx ↦ (Set.Finite.mem_toFinset _).mp hx) ?_
        obtain ⟨s, rfl, hs⟩ := exists_supIrred_decomposition a
        refine Finset.sup_le fun b hb ↦ Finset.le_sup (f := Subtype.val)
          (b := (⟨b, hs hb⟩ : JoinIrred D))
          ((Set.Finite.mem_toFinset _).mpr (Finset.le_sup (f := id) hb))
      right_inv := fun A ↦ by
        ext x
        change (x : D) ≤ (A : Set (JoinIrred D)).toFinite.toFinset.sup Subtype.val ↔ x ∈ A
        rw [x.2.supPrime.le_finset_sup]
        exact ⟨fun ⟨y, hy, hxy⟩ ↦ A.lower hxy ((Set.Finite.mem_toFinset _).mp hy),
          fun hx ↦ ⟨x, (Set.Finite.mem_toFinset _).mpr hx, le_rfl⟩⟩ }
    (fun _ _ hab _ hx ↦ hx.trans hab)
    (fun _ _ hAB ↦ Finset.sup_mono fun _ hx ↦
      (Set.Finite.mem_toFinset _).mpr (hAB ((Set.Finite.mem_toFinset _).mp hx)))

section BirkhoffAPI

variable {D : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]

theorem birkhoffOrderIso_def (a : D) :
    (birkhoffOrderIso D a : Set (JoinIrred D)) = {x : JoinIrred D | (x : D) ≤ a} := rfl
@[simp, grind =] theorem mem_birkhoffOrderIso_iff {a : D} {x : JoinIrred D} :
    x ∈ birkhoffOrderIso D a ↔ (x : D) ≤ a := Iff.rfl
theorem birkhoffOrderIso_symm_apply (A : LowerSet (JoinIrred D)) :
    (birkhoffOrderIso D).symm A = (A : Set (JoinIrred D)).toFinite.toFinset.sup Subtype.val := rfl
/-- `birkhoffOrderIso D` maps `⊥` to `⊥`. -/
theorem birkhoffOrderIso_bot : birkhoffOrderIso D ⊥ = ⊥ := (birkhoffOrderIso D).map_bot
/-- `birkhoffOrderIso D` maps `⊤` to `⊤`. -/
theorem birkhoffOrderIso_top : birkhoffOrderIso D ⊤ = ⊤ := (birkhoffOrderIso D).map_top
/-- `birkhoffOrderIso D` maps `a ⊔ b` to `birkhoffOrderIso D a ⊔ birkhoffOrderIso D b`. -/
@[grind =] theorem birkhoffOrderIso_sup (a b : D) :
    birkhoffOrderIso D (a ⊔ b) = birkhoffOrderIso D a ⊔ birkhoffOrderIso D b :=
  (birkhoffOrderIso D).map_sup a b
/-- `birkhoffOrderIso D` maps `a ⊓ b` to `birkhoffOrderIso D a ⊓ birkhoffOrderIso D b`. -/
@[grind =] theorem birkhoffOrderIso_inf (a b : D) :
    birkhoffOrderIso D (a ⊓ b) = birkhoffOrderIso D a ⊓ birkhoffOrderIso D b :=
  (birkhoffOrderIso D).map_inf a b
@[simp, grind =] theorem birkhoffOrderIso_coe_joinIrred (x : JoinIrred D) :
    birkhoffOrderIso D (x : D) = LowerSet.Iic x := by ext y; rfl
@[simp, grind =] theorem birkhoffOrderIso_symm_Iic (x : JoinIrred D) :
    (birkhoffOrderIso D).symm (LowerSet.Iic x) = (x : D) :=
  (birkhoffOrderIso D).symm_apply_eq.mpr (birkhoffOrderIso_coe_joinIrred x).symm

@[simp, grind =] theorem birkhoffOrderIso_symm_lowerClosure_finset (s : Finset (JoinIrred D)) :
    (birkhoffOrderIso D).symm (lowerClosure (s : Set (JoinIrred D))) = s.sup Subtype.val := by
  apply (birkhoffOrderIso D).symm_apply_eq.mpr
  ext x
  simp only [SetLike.mem_coe, mem_lowerClosure, mem_birkhoffOrderIso_iff,
    x.2.supPrime.le_finset_sup, Subtype.coe_le_coe]

end BirkhoffAPI

/-- For any partially ordered set `P`, the lattice of lower sets `LowerSet P` is complemented if
and only if the partial order on `P` is discrete (`x ≤ y → x = y`). -/
theorem complementedLattice_lowerSet_iff {P : Type*} [PartialOrder P] :
    ComplementedLattice (LowerSet P) ↔ ∀ x y : P, x ≤ y → x = y := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ ⟨fun A ↦ ?_⟩⟩
  · obtain ⟨C, hdisj, hcodisj⟩ := @exists_isCompl (LowerSet P) _ _ h (LowerSet.Iic x)
    have hy : y ∈ LowerSet.Iic x ⊔ C := hcodisj.eq_top.symm ▸ LowerSet.mem_top
    rcases LowerSet.mem_sup_iff.mp hy with hyx | hyC
    · exact le_antisymm hxy (LowerSet.mem_Iic_iff.mp hyx)
    · have hxbot : x ∈ (⊥ : LowerSet P) := hdisj.eq_bot ▸
        LowerSet.mem_inf_iff.mpr ⟨LowerSet.mem_Iic_iff.mpr le_rfl, C.lower hxy hyC⟩
      exact False.elim (LowerSet.notMem_bot hxbot)
  · exact ⟨⟨(A : Set P)ᶜ, fun a b hab ha ↦ h b a hab ▸ ha⟩,
      disjoint_iff.mpr (LowerSet.ext (Set.inter_compl_self _)),
      codisjoint_iff.mpr (LowerSet.ext (Set.union_compl_self _))⟩

/-- A finite bounded distributive lattice `D` is complemented (hence Boolean) if and only if
`JoinIrred D` is an antichain (`∀ x y : JoinIrred D, x ≤ y → x = y`). -/
theorem complementedLattice_iff_forall_joinIrred_le_imp_eq {D : Type*} [DistribLattice D]
    [BoundedOrder D] [Finite D] :
    ComplementedLattice D ↔ ∀ x y : JoinIrred D, x ≤ y → x = y :=
  (birkhoffOrderIso D).complementedLattice_iff.trans complementedLattice_lowerSet_iff

/-- A finite bounded distributive lattice `D` is complemented if and only if
`Nat.card D = 2 ^ Nat.card (JoinIrred D)`. -/
theorem complementedLattice_iff_natCard_eq_two_pow {D : Type*} [DistribLattice D]
    [BoundedOrder D] [Finite D] :
    ComplementedLattice D ↔ Nat.card D = 2 ^ Nat.card (JoinIrred D) := by
  refine ⟨fun h ↦ ?_, fun hcard ↦ ?_⟩
  · let _ : BooleanAlgebra D := DistribLattice.booleanAlgebraOfComplemented D
    rw [BooleanAlgebra.natCard_eq_two_pow_natCard_atoms D, ← natCard_joinIrred_eq_natCard_atoms D]
  · rw [complementedLattice_iff_forall_joinIrred_le_imp_eq]
    classical
    let _ : Fintype (JoinIrred D) := Fintype.ofFinite (JoinIrred D)
    have _ : Finite (LowerSet (JoinIrred D)) :=
      Finite.of_injective (SetLike.coe : LowerSet (JoinIrred D) → Set (JoinIrred D))
        SetLike.coe_injective
    let _ : Fintype (LowerSet (JoinIrred D)) := Fintype.ofFinite (LowerSet (JoinIrred D))
    have hcardL : Fintype.card (LowerSet (JoinIrred D)) = Fintype.card (Set (JoinIrred D)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (birkhoffOrderIso D).toEquiv, hcard,
        Fintype.card_set, Nat.card_eq_fintype_card]
    have hsurj : Function.Surjective (SetLike.coe : LowerSet (JoinIrred D) → Set (JoinIrred D)) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨SetLike.coe_injective, hcardL⟩).2
    intro x y hxy
    obtain ⟨A, hA⟩ := hsurj {y}
    have hyA : y ∈ A := by rw [← SetLike.mem_coe, hA]; exact Set.mem_singleton y
    have hxA : x ∈ A := A.lower hxy hyA
    rwa [← SetLike.mem_coe, hA, Set.mem_singleton_iff] at hxA

end JoinIrredAndBirkhoff

/-! ### Concrete operations on `Set P` and `LowerSet P` -/

section ConcreteOperations

variable {P : Type*} [PartialOrder P]

/-- Set-level binary operation $X\ (\#)\ Y = X^M \cap Y^M$ on subsets of a poset $P$. -/
def powersetSharp (X Y : Set P) : Set P := maxSet X ∩ maxSet Y
theorem powersetSharp_def (X Y : Set P) : powersetSharp X Y = maxSet X ∩ maxSet Y := rfl
@[simp, grind =] theorem mem_powersetSharp_iff {X Y : Set P} {x : P} :
    x ∈ powersetSharp X Y ↔ x ∈ maxSet X ∧ x ∈ maxSet Y := Iff.rfl

/-- Set-level binary operation $X\ (\$)\ Y = (X^M \cap \downarrow Y) \cup (\downarrow X \cap Y^M)$
on subsets of a poset $P$. -/
def powersetDollar (X Y : Set P) : Set P :=
  (maxSet X ∩ (lowerClosure Y : Set P)) ∪ ((lowerClosure X : Set P) ∩ maxSet Y)
theorem powersetDollar_def (X Y : Set P) :
    powersetDollar X Y =
      (maxSet X ∩ (lowerClosure Y : Set P)) ∪ ((lowerClosure X : Set P) ∩ maxSet Y) := rfl
@[simp, grind =] theorem mem_powersetDollar_iff {X Y : Set P} {x : P} :
    x ∈ powersetDollar X Y ↔
      (x ∈ maxSet X ∧ x ∈ lowerClosure Y) ∨ (x ∈ lowerClosure X ∧ x ∈ maxSet Y) := Iff.rfl

@[simp, grind =] theorem powersetSharp_empty_left (Y : Set P) : powersetSharp ∅ Y = ∅ := by
  simp [powersetSharp_def]
@[simp, grind =] theorem powersetSharp_empty_right (X : Set P) : powersetSharp X ∅ = ∅ := by
  simp [powersetSharp_def]
@[simp, grind =] theorem powersetDollar_empty_left (Y : Set P) : powersetDollar ∅ Y = ∅ := by
  simp [powersetDollar_def]
@[simp, grind =] theorem powersetDollar_empty_right (X : Set P) : powersetDollar X ∅ = ∅ := by
  simp [powersetDollar_def]

/-- Commutativity of `powersetSharp`. -/
theorem powersetSharp_comm (X Y : Set P) : powersetSharp X Y = powersetSharp Y X :=
  Set.inter_comm _ _
/-- Commutativity of `powersetDollar`. -/
theorem powersetDollar_comm (X Y : Set P) : powersetDollar X Y = powersetDollar Y X := by
  rw [powersetDollar_def, powersetDollar_def, Set.inter_comm (maxSet X),
    Set.inter_comm _ (maxSet Y), Set.union_comm]

/-- `powersetSharp X Y` is always an antichain in `P`. -/
theorem isAntichain_powersetSharp (X Y : Set P) : IsAntichain (· ≤ ·) (powersetSharp X Y) :=
  (isAntichain_maxSet X).subset Set.inter_subset_left
@[simp, grind =] theorem maxSet_powersetSharp (X Y : Set P) :
    maxSet (powersetSharp X Y) = powersetSharp X Y :=
  maxSet_eq_of_isAntichain (isAntichain_powersetSharp X Y)

/-- Associativity of `powersetSharp`. -/
theorem powersetSharp_assoc (X Y Z : Set P) :
    powersetSharp (powersetSharp X Y) Z = powersetSharp X (powersetSharp Y Z) := by
  rw [powersetSharp_def (powersetSharp X Y) Z, maxSet_powersetSharp,
    powersetSharp_def X (powersetSharp Y Z), maxSet_powersetSharp,
    powersetSharp_def, powersetSharp_def, Set.inter_assoc]

@[simp, grind =] theorem powersetSharp_self (X : Set P) : powersetSharp X X = maxSet X :=
  Set.inter_self (maxSet X)
@[simp, grind =] theorem powersetDollar_self_eq_maxSet (X : Set P) :
    powersetDollar X X = maxSet X := by
  have hsub : maxSet X ⊆ (lowerClosure X : Set P) := (maxSet_subset X).trans subset_lowerClosure
  rw [powersetDollar_def, Set.inter_eq_self_of_subset_left hsub,
    Set.inter_eq_self_of_subset_right hsub, Set.union_self]

/-- Set-level diagonal identity $(X\ (\#)\ X)\ (\#)\ X = X\ (\#)\ X = X\ (\$)\ X =
(X\ (\$)\ X)\ (\$)\ X$. -/
theorem powersetSharp_dollar_chain (X : Set P) :
    powersetSharp (powersetSharp X X) X = powersetSharp X X ∧
      powersetSharp X X = powersetDollar X X ∧
      powersetDollar X X = powersetDollar (powersetDollar X X) X := by
  have hsub1 : maxSet X ⊆ (lowerClosure X : Set P) := (maxSet_subset X).trans subset_lowerClosure
  have hsub2 : maxSet X ⊆ (lowerClosure (maxSet X) : Set P) := subset_lowerClosure
  refine ⟨by rw [powersetSharp_self, powersetSharp_def, maxSet_maxSet, Set.inter_self],
    by rw [powersetSharp_self, powersetDollar_self_eq_maxSet], ?_⟩
  rw [powersetDollar_self_eq_maxSet, powersetDollar_def, maxSet_maxSet,
    Set.inter_eq_self_of_subset_left hsub1, Set.inter_eq_self_of_subset_right hsub2,
    Set.union_self]

/-- Governing inclusion $X\ (\#)\ Y \subseteq X\ (\$)\ Y$ on subsets of $P$. -/
theorem powersetSharp_subset_powersetDollar (X Y : Set P) :
    powersetSharp X Y ⊆ powersetDollar X Y :=
  fun _ ⟨hzX, hzY⟩ ↦ Or.inl ⟨hzX, subset_lowerClosure (maxSet_subset Y hzY)⟩
/-- Governing inclusion $X\ (\$)\ Y \subseteq X \cup Y$ on subsets of $P$. -/
theorem powersetDollar_subset_union (X Y : Set P) : powersetDollar X Y ⊆ X ∪ Y := by
  rintro _ (⟨hzX, _⟩ | ⟨_, hzY⟩) <;>
    [exact Or.inl (maxSet_subset X hzX); exact Or.inr (maxSet_subset Y hzY)]
/-- Governing inclusion $X\ (\#)\ Y \subseteq X \cap Y$ on subsets of $P$. -/
theorem powersetSharp_subset_inter (X Y : Set P) : powersetSharp X Y ⊆ X ∩ Y :=
  Set.inter_subset_inter (maxSet_subset X) (maxSet_subset Y)

/-- Absorptive singleton law: if `a ∈ lowerClosure X`, then `powersetDollar X {a} = {a}`. -/
theorem powersetDollar_singleton_right_of_mem_lowerClosure {X : Set P} {a : P}
    (ha : a ∈ lowerClosure X) : powersetDollar X {a} = {a} := by
  refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro z (⟨hzX, hza⟩ | ⟨_, hza⟩)
    · rw [lowerClosure_singleton, LowerSet.coe_Iic, Set.mem_Iic] at hza
      obtain ⟨y, hyX, hay⟩ := mem_lowerClosure.mp ha
      exact Set.mem_singleton_iff.mpr
        (le_antisymm hza (((mem_maxSet_iff_forall_le.mp hzX).2 hyX (hza.trans hay)).symm ▸ hay))
    · rwa [maxSet_singleton] at hza
  · rw [Set.mem_singleton_iff] at hz; subst hz; exact Or.inr ⟨ha, by simp⟩

/-- Absorptive singleton law: if `a ∈ X`, then `powersetDollar X {a} = {a}`. -/
theorem powersetDollar_singleton_right_of_mem {X : Set P} {a : P} (ha : a ∈ X) :
    powersetDollar X {a} = {a} :=
  powersetDollar_singleton_right_of_mem_lowerClosure (subset_lowerClosure ha)

/-- Lower-set binary operation $A\ \#\ B = \downarrow(A\ (\#)\ B)$ on $\mathcal{O}(P)$. -/
def lowerSetSharp (A B : LowerSet P) : LowerSet P :=
  lowerClosure (powersetSharp (A : Set P) (B : Set P))
theorem lowerSetSharp_def (A B : LowerSet P) :
    lowerSetSharp A B = lowerClosure (powersetSharp (A : Set P) (B : Set P)) := rfl
/-- Lower-set binary operation $A\ \$\ B = \downarrow(A\ (\$)\ B)$ on $\mathcal{O}(P)$. -/
def lowerSetDollar (A B : LowerSet P) : LowerSet P :=
  lowerClosure (powersetDollar (A : Set P) (B : Set P))
theorem lowerSetDollar_def (A B : LowerSet P) :
    lowerSetDollar A B = lowerClosure (powersetDollar (A : Set P) (B : Set P)) := rfl

/-- Explicit simplified formula $A\ \$\ B = \downarrow((A^M \cap B) \cup (A \cap B^M))$ for lower
sets $A, B \in \mathcal{O}(P)$. -/
theorem lowerSetDollar_eq (A B : LowerSet P) :
    lowerSetDollar A B =
      lowerClosure ((maxSet (A : Set P) ∩ (B : Set P)) ∪ ((A : Set P) ∩ maxSet (B : Set P))) := by
  simp only [lowerSetDollar_def, powersetDollar_def, LowerSet.lowerClosure]

/-- Union identity $\downarrow(X \cup Y) = \downarrow X \sqcup \downarrow Y$. -/
theorem lowerClosure_union_eq (X Y : Set P) :
    lowerClosure (X ∪ Y) = lowerClosure X ⊔ lowerClosure Y := lowerClosure_union X Y
/-- Finite-poset maximal-element union identity
$\downarrow X \sqcup \downarrow Y = \downarrow((\downarrow X)^M \cup (\downarrow Y)^M)$. -/
theorem lowerClosure_sup_eq_lowerClosure_maxSet_union [Finite P] (X Y : Set P) :
    lowerClosure X ⊔ lowerClosure Y =
      lowerClosure (maxSet (lowerClosure X : Set P) ∪ maxSet (lowerClosure Y : Set P)) := by
  rw [lowerClosure_union, lowerSet_eq_lowerClosure_maxSet, lowerSet_eq_lowerClosure_maxSet]
@[simp, grind =] theorem maxSet_lowerSetSharp (A B : LowerSet P) :
    maxSet (lowerSetSharp A B : Set P) = maxSet (A : Set P) ∩ maxSet (B : Set P) := by
  rw [lowerSetSharp_def, maxSet_lowerClosure, maxSet_powersetSharp, powersetSharp_def]
/-- Maximal elements of `lowerSetDollar A B` equal the maximal elements of
`(maxSet A ∩ B) ∪ (A ∩ maxSet B)`. -/
theorem maxSet_lowerSetDollar (A B : LowerSet P) :
    maxSet (lowerSetDollar A B : Set P) =
      maxSet ((maxSet (A : Set P) ∩ (B : Set P)) ∪ ((A : Set P) ∩ maxSet (B : Set P))) := by
  rw [lowerSetDollar_eq, maxSet_lowerClosure]
@[simp, grind =] theorem lowerClosure_powersetSharp (X Y : Set P) :
    lowerClosure (powersetSharp X Y) = lowerSetSharp (lowerClosure X) (lowerClosure Y) := by
  rw [lowerSetSharp_def, powersetSharp_def, powersetSharp_def, maxSet_lowerClosure,
    maxSet_lowerClosure]
@[simp, grind =] theorem lowerClosure_powersetDollar (X Y : Set P) :
    lowerClosure (powersetDollar X Y) = lowerSetDollar (lowerClosure X) (lowerClosure Y) := by
  rw [lowerSetDollar_def, powersetDollar_def, powersetDollar_def, maxSet_lowerClosure,
    maxSet_lowerClosure, LowerSet.lowerClosure, LowerSet.lowerClosure]

/-- Commutativity of `lowerSetSharp`. -/
theorem lowerSetSharp_comm (A B : LowerSet P) : lowerSetSharp A B = lowerSetSharp B A := by
  rw [lowerSetSharp_def, powersetSharp_comm, ← lowerSetSharp_def]
/-- Commutativity of `lowerSetDollar`. -/
theorem lowerSetDollar_comm (A B : LowerSet P) : lowerSetDollar A B = lowerSetDollar B A := by
  rw [lowerSetDollar_def, powersetDollar_comm, ← lowerSetDollar_def]
/-- Associativity of `lowerSetSharp`. -/
theorem lowerSetSharp_assoc (A B C : LowerSet P) :
    lowerSetSharp (lowerSetSharp A B) C = lowerSetSharp A (lowerSetSharp B C) := by
  rw [← A.lowerClosure, ← B.lowerClosure, ← C.lowerClosure, ← lowerClosure_powersetSharp,
    ← lowerClosure_powersetSharp, powersetSharp_assoc, lowerClosure_powersetSharp,
    lowerClosure_powersetSharp]

@[simp, grind =] theorem lowerSetSharp_bot_left (B : LowerSet P) : lowerSetSharp ⊥ B = ⊥ := by
  simp [lowerSetSharp_def]
@[simp, grind =] theorem lowerSetSharp_bot_right (A : LowerSet P) : lowerSetSharp A ⊥ = ⊥ := by
  simp [lowerSetSharp_def]
@[simp, grind =] theorem lowerSetDollar_bot_left (B : LowerSet P) : lowerSetDollar ⊥ B = ⊥ := by
  simp [lowerSetDollar_def]
@[simp, grind =] theorem lowerSetDollar_bot_right (A : LowerSet P) : lowerSetDollar A ⊥ = ⊥ := by
  simp [lowerSetDollar_def]

/-- Idempotence of `lowerSetSharp` on `LowerSet P` when `P` is finite. -/
@[simp, grind =] theorem lowerSetSharp_idem [Finite P] (A : LowerSet P) :
    lowerSetSharp A A = A := by
  rw [lowerSetSharp_def, powersetSharp_self, lowerSet_eq_lowerClosure_maxSet]
/-- Idempotence of `lowerSetDollar` on `LowerSet P` when `P` is finite. -/
@[simp, grind =] theorem lowerSetDollar_idem [Finite P] (A : LowerSet P) :
    lowerSetDollar A A = A := by
  rw [lowerSetDollar_def, powersetDollar_self_eq_maxSet, lowerSet_eq_lowerClosure_maxSet]

/-- Governing inequality $A\ \#\ B \le A\ \$\ B$ in $\mathcal{O}(P)$. -/
theorem lowerSetSharp_le_lowerSetDollar (A B : LowerSet P) :
    lowerSetSharp A B ≤ lowerSetDollar A B :=
  lowerClosure_mono (powersetSharp_subset_powersetDollar _ _)
/-- Governing inequality $A\ \$\ B \le A \sqcap B$ in $\mathcal{O}(P)$. -/
theorem lowerSetDollar_le_inf (A B : LowerSet P) : lowerSetDollar A B ≤ A ⊓ B := by
  rw [lowerSetDollar_eq, lowerClosure_le, LowerSet.coe_inf]
  exact Set.union_subset
    (Set.inter_subset_inter_left _ (maxSet_subset _))
    (Set.inter_subset_inter_right _ (maxSet_subset _))

@[simp, grind =] theorem lowerSetSharp_Iic_self (x : P) :
    lowerSetSharp (LowerSet.Iic x) (LowerSet.Iic x) = LowerSet.Iic x := by
  rw [lowerSetSharp_def, powersetSharp_self, LowerSet.coe_Iic, maxSet_Iic, lowerClosure_singleton]

/-- Distinct principal lower sets have `⊥` under `lowerSetSharp`. -/
theorem lowerSetSharp_Iic_of_ne {x y : P} (hxy : x ≠ y) :
    lowerSetSharp (LowerSet.Iic x) (LowerSet.Iic y) = ⊥ := by
  rw [lowerSetSharp_def, powersetSharp_def, LowerSet.coe_Iic, LowerSet.coe_Iic, maxSet_Iic,
    maxSet_Iic]
  have hdisj : ({x} : Set P) ∩ {y} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hzx, hzy⟩ ↦ hxy (hzx.symm.trans hzy)
  rw [hdisj, lowerClosure_empty]

/-- Absorptive principal lower-set law: if `a ∈ A`, then `lowerSetDollar A (LowerSet.Iic a) =
LowerSet.Iic a`. -/
theorem lowerSetDollar_Iic_right_of_mem {A : LowerSet P} {a : P} (ha : a ∈ A) :
    lowerSetDollar A (LowerSet.Iic a) = LowerSet.Iic a := by
  conv_lhs => rw [← A.lowerClosure, ← lowerClosure_singleton]
  rw [← lowerClosure_powersetDollar, powersetDollar_singleton_right_of_mem ha,
    lowerClosure_singleton]
/-- Absorptive principal lower-set law: if `a ∈ B`, then `lowerSetDollar (LowerSet.Iic a) B =
LowerSet.Iic a`. -/
theorem lowerSetDollar_Iic_left_of_mem {B : LowerSet P} {a : P} (ha : a ∈ B) :
    lowerSetDollar (LowerSet.Iic a) B = LowerSet.Iic a := by
  rw [lowerSetDollar_comm, lowerSetDollar_Iic_right_of_mem ha]
/-- Principal lower-set law under `x ≤ y`: `lowerSetDollar (Iic x) (Iic y) = Iic x`. -/
theorem lowerSetDollar_Iic_of_le {x y : P} (hxy : x ≤ y) :
    lowerSetDollar (LowerSet.Iic x) (LowerSet.Iic y) = LowerSet.Iic x :=
  lowerSetDollar_Iic_left_of_mem (LowerSet.mem_Iic_iff.mpr hxy)
/-- Principal lower-set law under `y ≤ x`: `lowerSetDollar (Iic x) (Iic y) = Iic y`. -/
theorem lowerSetDollar_Iic_of_ge {x y : P} (hyx : y ≤ x) :
    lowerSetDollar (LowerSet.Iic x) (LowerSet.Iic y) = LowerSet.Iic y :=
  lowerSetDollar_Iic_right_of_mem (LowerSet.mem_Iic_iff.mpr hyx)
/-- Principal lower-set law for incomparable elements: `lowerSetDollar (Iic x) (Iic y) = ⊥`. -/
theorem lowerSetDollar_Iic_of_not_le_of_not_ge {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    lowerSetDollar (LowerSet.Iic x) (LowerSet.Iic y) = ⊥ := by
  rw [lowerSetDollar_eq, LowerSet.coe_Iic, LowerSet.coe_Iic, maxSet_Iic, maxSet_Iic]
  have h1 : ({x} : Set P) ∩ Set.Iic y = ∅ := by ext z; simp [hxy]
  have h2 : Set.Iic x ∩ ({y} : Set P) = ∅ := by ext z; simp [hyx]
  rw [h1, h2, Set.empty_union, lowerClosure_empty]

end ConcreteOperations

/-! ### Concrete `(2, 2, 2)`-algebras $F'$ (`PowersetAlg`) and $F$ (`LowerSetAlg`) -/

/-- Wrapper carrier for the powerset `(2, 2, 2)`-algebra $F' = \langle \mathcal{P}(P); (\#), (\$),
\cup \rangle$. -/
@[ext]
structure PowersetAlg (P : Type*) where
  /-- Underlying subset of `P`. -/
  toSet : Set P

namespace PowersetAlg

/-- Boolean algebra structure on `PowersetAlg P` inherited from `Set P`. -/
instance instBooleanAlgebra (P : Type*) : BooleanAlgebra (PowersetAlg P) :=
  { le X Y := X.toSet ⊆ Y.toSet, lt X Y := X.toSet ⊂ Y.toSet
    le_refl _ := Set.Subset.rfl, le_trans _ _ _ := Set.Subset.trans
    lt_iff_le_not_ge X Y := lt_iff_le_not_ge (a := X.toSet) (b := Y.toSet)
    le_antisymm _ _ h₁ h₂ := PowersetAlg.ext (Set.Subset.antisymm h₁ h₂)
    sup X Y := ⟨X.toSet ∪ Y.toSet⟩, inf X Y := ⟨X.toSet ∩ Y.toSet⟩
    le_sup_left _ _ := Set.subset_union_left, le_sup_right _ _ := Set.subset_union_right
    sup_le _ _ _ := Set.union_subset, le_inf _ _ _ := Set.subset_inter
    inf_le_left _ _ := Set.inter_subset_left, inf_le_right _ _ := Set.inter_subset_right
    le_sup_inf X Y Z := @le_sup_inf (Set P) _ X.toSet Y.toSet Z.toSet
    compl X := ⟨X.toSetᶜ⟩, sdiff X Y := ⟨X.toSet \ Y.toSet⟩, himp X Y := ⟨X.toSet ⇨ Y.toSet⟩
    top := ⟨Set.univ⟩, bot := ⟨∅⟩
    inf_compl_le_bot X := (Set.inter_compl_self X.toSet).subset
    top_le_sup_compl X := (Set.union_compl_self X.toSet).symm.subset
    le_top _ := Set.subset_univ _, bot_le _ := Set.empty_subset _
    sdiff_eq _ _ := rfl, himp_eq _ _ := PowersetAlg.ext himp_eq }

/-- `PowersetAlg P` is inhabited by `⊥`. -/
instance instInhabited (P : Type*) : Inhabited (PowersetAlg P) := ⟨⊥⟩
/-- `PowersetAlg P` is finite whenever `P` is finite. -/
instance instFinite (P : Type*) [Finite P] : Finite (PowersetAlg P) :=
  Finite.of_injective toSet fun _ _ ↦ PowersetAlg.ext
/-- Canonical order isomorphism `PowersetAlg P ≃o Set P`. -/
def orderIso (P : Type*) : PowersetAlg P ≃o Set P :=
  ⟨⟨toSet, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

section Simp
variable {P : Type*}
@[simp, grind =] theorem orderIso_apply (X : PowersetAlg P) : orderIso P X = X.toSet := rfl
@[simp, grind =] theorem orderIso_symm_apply (S : Set P) : (orderIso P).symm S = ⟨S⟩ := rfl
@[simp] theorem toSet_bot : (⊥ : PowersetAlg P).toSet = ∅ := rfl
@[simp] theorem toSet_top : (⊤ : PowersetAlg P).toSet = Set.univ := rfl
@[simp] theorem toSet_sup (X Y : PowersetAlg P) : (X ⊔ Y).toSet = X.toSet ∪ Y.toSet := rfl
@[simp] theorem toSet_inf (X Y : PowersetAlg P) : (X ⊓ Y).toSet = X.toSet ∩ Y.toSet := rfl
@[simp] theorem toSet_compl (X : PowersetAlg P) : Xᶜ.toSet = X.toSetᶜ := rfl
@[simp] theorem toSet_sdiff (X Y : PowersetAlg P) : (X \ Y).toSet = X.toSet \ Y.toSet := rfl
theorem le_def {X Y : PowersetAlg P} : X ≤ Y ↔ X.toSet ⊆ Y.toSet := Iff.rfl
@[simp, grind =] theorem mk_le_mk {S T : Set P} : (⟨S⟩ : PowersetAlg P) ≤ ⟨T⟩ ↔ S ⊆ T := Iff.rfl
end Simp

section Structure

variable {P : Type*} [PartialOrder P]

/-- `(2, 2, 2)`-algebra structure on `PowersetAlg P` interpreting `sharp` as `powersetSharp`,
`dollar` as `powersetDollar`, and `join` as `∪`. -/
instance instStructure : ternaryBinLanguage.Structure (PowersetAlg P) :=
  mkTernaryBinStructure (fun X Y ↦ ⟨powersetSharp X.toSet Y.toSet⟩)
    (fun X Y ↦ ⟨powersetDollar X.toSet Y.toSet⟩) (fun X Y ↦ ⟨X.toSet ∪ Y.toSet⟩)
@[simp, grind =] theorem toSet_algSharp (X Y : PowersetAlg P) :
    (algSharp X Y).toSet = powersetSharp X.toSet Y.toSet := rfl
@[simp, grind =] theorem toSet_algDollar (X Y : PowersetAlg P) :
    (algDollar X Y).toSet = powersetDollar X.toSet Y.toSet := rfl
@[simp, grind =] theorem toSet_algJoin (X Y : PowersetAlg P) :
    (algJoin X Y).toSet = X.toSet ∪ Y.toSet := rfl
@[simp, grind =] theorem algSharp_mk (S T : Set P) :
    algSharp (⟨S⟩ : PowersetAlg P) ⟨T⟩ = ⟨powersetSharp S T⟩ := rfl
@[simp, grind =] theorem algDollar_mk (S T : Set P) :
    algDollar (⟨S⟩ : PowersetAlg P) ⟨T⟩ = ⟨powersetDollar S T⟩ := rfl
@[simp, grind =] theorem algJoin_mk (S T : Set P) :
    algJoin (⟨S⟩ : PowersetAlg P) ⟨T⟩ = ⟨S ∪ T⟩ := rfl
/-- On `PowersetAlg P`, `algJoin` agrees with `⊔`. -/
theorem algJoin_eq_sup (X Y : PowersetAlg P) : algJoin X Y = X ⊔ Y := rfl
end Structure
end PowersetAlg

/-- Wrapper carrier for the lower-set `(2, 2, 2)`-algebra $F = \langle \mathcal{O}(P); \#, \$, \cup
\rangle$. -/
@[ext] structure LowerSetAlg (P : Type*) [PartialOrder P] where
  /-- Underlying lower set of `P`. -/
  toLowerSet : LowerSet P

namespace LowerSetAlg
section Instances
variable {P : Type*} [PartialOrder P]

/-- Distributive lattice structure on `LowerSetAlg P` inherited from `LowerSet P`. -/
instance instDistribLattice : DistribLattice (LowerSetAlg P) :=
  { le A B := A.toLowerSet ≤ B.toLowerSet, lt A B := A.toLowerSet < B.toLowerSet
    le_refl A := le_refl A.toLowerSet, le_trans _ _ _ := le_trans
    lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
    le_antisymm _ _ h₁ h₂ := LowerSetAlg.ext (le_antisymm h₁ h₂)
    sup A B := ⟨A.toLowerSet ⊔ B.toLowerSet⟩, inf A B := ⟨A.toLowerSet ⊓ B.toLowerSet⟩
    le_sup_left A B := @le_sup_left (LowerSet P) _ A.toLowerSet B.toLowerSet
    le_sup_right A B := @le_sup_right (LowerSet P) _ A.toLowerSet B.toLowerSet
    sup_le _ _ _ := sup_le, le_inf _ _ _ := le_inf
    inf_le_left A B := @inf_le_left (LowerSet P) _ A.toLowerSet B.toLowerSet
    inf_le_right A B := @inf_le_right (LowerSet P) _ A.toLowerSet B.toLowerSet
    le_sup_inf A B C := @le_sup_inf (LowerSet P) _ A.toLowerSet B.toLowerSet C.toLowerSet }

/-- Bounded order structure on `LowerSetAlg P` inherited from `LowerSet P`. -/
instance instBoundedOrder : BoundedOrder (LowerSetAlg P) :=
  { top := ⟨⊤⟩, bot := ⟨⊥⟩, le_top A := le_top (a := A.toLowerSet)
    bot_le A := bot_le (a := A.toLowerSet) }

/-- `LowerSetAlg P` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (LowerSetAlg P) := ⟨⊥⟩
/-- `LowerSetAlg P` is finite whenever `P` is finite. -/
instance instFinite [Finite P] : Finite (LowerSetAlg P) :=
  Finite.of_injective (fun A : LowerSetAlg P ↦ (A.toLowerSet : Set P))
    fun _ _ h ↦ LowerSetAlg.ext (SetLike.coe_injective h)

variable (P) in
/-- Canonical order isomorphism `LowerSetAlg P ≃o LowerSet P`. -/
def orderIso : LowerSetAlg P ≃o LowerSet P :=
  ⟨⟨toLowerSet, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

@[simp, grind =] theorem orderIso_apply (A : LowerSetAlg P) : orderIso P A = A.toLowerSet := rfl
@[simp, grind =] theorem orderIso_symm_apply (A : LowerSet P) : (orderIso P).symm A = ⟨A⟩ := rfl
@[simp] theorem toLowerSet_bot : (⊥ : LowerSetAlg P).toLowerSet = ⊥ := rfl
@[simp] theorem toLowerSet_top : (⊤ : LowerSetAlg P).toLowerSet = ⊤ := rfl
@[simp] theorem toLowerSet_sup (A B : LowerSetAlg P) :
    (A ⊔ B).toLowerSet = A.toLowerSet ⊔ B.toLowerSet := rfl
@[simp] theorem toLowerSet_inf (A B : LowerSetAlg P) :
    (A ⊓ B).toLowerSet = A.toLowerSet ⊓ B.toLowerSet := rfl
theorem le_def {A B : LowerSetAlg P} : A ≤ B ↔ A.toLowerSet ≤ B.toLowerSet := Iff.rfl
@[simp, grind =] theorem mk_le_mk {A B : LowerSet P} :
    (⟨A⟩ : LowerSetAlg P) ≤ ⟨B⟩ ↔ A ≤ B := Iff.rfl

/-- `(2, 2, 2)`-algebra structure on `LowerSetAlg P` interpreting `sharp` as `lowerSetSharp`,
`dollar` as `lowerSetDollar`, and `join` as `⊔`. -/
instance instStructure : ternaryBinLanguage.Structure (LowerSetAlg P) :=
  mkTernaryBinStructure
    (fun A B ↦ ⟨lowerSetSharp A.toLowerSet B.toLowerSet⟩)
    (fun A B ↦ ⟨lowerSetDollar A.toLowerSet B.toLowerSet⟩)
    (fun A B ↦ ⟨A.toLowerSet ⊔ B.toLowerSet⟩)
@[simp, grind =] theorem toLowerSet_algSharp (A B : LowerSetAlg P) :
    (algSharp A B).toLowerSet = lowerSetSharp A.toLowerSet B.toLowerSet := rfl
@[simp, grind =] theorem toLowerSet_algDollar (A B : LowerSetAlg P) :
    (algDollar A B).toLowerSet = lowerSetDollar A.toLowerSet B.toLowerSet := rfl
@[simp, grind =] theorem toLowerSet_algJoin (A B : LowerSetAlg P) :
    (algJoin A B).toLowerSet = A.toLowerSet ⊔ B.toLowerSet := rfl
@[simp, grind =] theorem algSharp_mk (A B : LowerSet P) :
    algSharp (⟨A⟩ : LowerSetAlg P) ⟨B⟩ = ⟨lowerSetSharp A B⟩ := rfl
@[simp, grind =] theorem algDollar_mk (A B : LowerSet P) :
    algDollar (⟨A⟩ : LowerSetAlg P) ⟨B⟩ = ⟨lowerSetDollar A B⟩ := rfl
@[simp, grind =] theorem algJoin_mk (A B : LowerSet P) :
    algJoin (⟨A⟩ : LowerSetAlg P) ⟨B⟩ = ⟨A ⊔ B⟩ := rfl
/-- On `LowerSetAlg P`, `algJoin` agrees with `⊔`. -/
theorem algJoin_eq_sup (A B : LowerSetAlg P) : algJoin A B = A ⊔ B := rfl

end Instances

end LowerSetAlg

/-- Canonical surjective `(2, 2, 2)`-algebra homomorphism `PowersetAlg P → LowerSetAlg P` sending
`⟨X⟩ ↦ ⟨lowerClosure X⟩`. -/
def lowerClosureHom (P : Type*) [PartialOrder P] :
    PowersetAlg P →[ternaryBinLanguage] LowerSetAlg P :=
  mkTernaryHom (fun X ↦ ⟨lowerClosure X.toSet⟩)
    (fun X Y ↦ LowerSetAlg.ext (lowerClosure_powersetSharp X.toSet Y.toSet))
    (fun X Y ↦ LowerSetAlg.ext (lowerClosure_powersetDollar X.toSet Y.toSet))
    (fun X Y ↦ LowerSetAlg.ext (lowerClosure_union X.toSet Y.toSet))
theorem lowerClosureHom_def (P : Type*) [PartialOrder P] (X : PowersetAlg P) :
    lowerClosureHom P X = ⟨lowerClosure X.toSet⟩ := rfl
@[simp, grind =] theorem toLowerSet_lowerClosureHom {P : Type*} [PartialOrder P]
    (X : PowersetAlg P) : (lowerClosureHom P X).toLowerSet = lowerClosure X.toSet := rfl
@[simp, grind =] theorem lowerClosureHom_mk {P : Type*} [PartialOrder P] (S : Set P) :
    lowerClosureHom P ⟨S⟩ = ⟨lowerClosure S⟩ := rfl
/-- The lower-closure homomorphism `lowerClosureHom P : PowersetAlg P → LowerSetAlg P` is
surjective. -/
theorem lowerClosureHom_surjective (P : Type*) [PartialOrder P] :
    Function.Surjective (lowerClosureHom P) :=
  fun A ↦ ⟨⟨(A.toLowerSet : Set P)⟩, LowerSetAlg.ext A.toLowerSet.lowerClosure⟩

/-! ### Intrinsic operations & algebra $E$ on $D$ (`DistribAlg`) -/

section IntrinsicDistribAlg

variable {D : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]

/-- Intrinsic binary operation $c\ \#\ d$ on a finite bounded distributive lattice $D$, transported
from `lowerSetSharp` along `birkhoffOrderIso D`. -/
noncomputable def sharpOp (c d : D) : D :=
  (birkhoffOrderIso D).symm (lowerSetSharp (birkhoffOrderIso D c) (birkhoffOrderIso D d))
/-- Intrinsic binary operation $c\ \$\ d$ on a finite bounded distributive lattice $D$, transported
from `lowerSetDollar` along `birkhoffOrderIso D`. -/
noncomputable def dollarOp (c d : D) : D :=
  (birkhoffOrderIso D).symm (lowerSetDollar (birkhoffOrderIso D c) (birkhoffOrderIso D d))

theorem sharpOp_def (c d : D) :
    sharpOp c d =
      (birkhoffOrderIso D).symm (lowerSetSharp (birkhoffOrderIso D c) (birkhoffOrderIso D d)) := rfl
theorem dollarOp_def (c d : D) :
    dollarOp c d =
      (birkhoffOrderIso D).symm (lowerSetDollar (birkhoffOrderIso D c) (birkhoffOrderIso D d)) :=
  rfl
@[simp, grind =] theorem birkhoffOrderIso_sharpOp (c d : D) :
    birkhoffOrderIso D (sharpOp c d) =
      lowerSetSharp (birkhoffOrderIso D c) (birkhoffOrderIso D d) :=
  (birkhoffOrderIso D).apply_symm_apply _
@[simp, grind =] theorem birkhoffOrderIso_dollarOp (c d : D) :
    birkhoffOrderIso D (dollarOp c d) =
      lowerSetDollar (birkhoffOrderIso D c) (birkhoffOrderIso D d) :=
  (birkhoffOrderIso D).apply_symm_apply _

/-- Commutativity of `sharpOp` on `D`. -/
theorem sharpOp_comm (c d : D) : sharpOp c d = sharpOp d c := by
  rw [sharpOp_def, lowerSetSharp_comm, ← sharpOp_def]
/-- Commutativity of `dollarOp` on `D`. -/
theorem dollarOp_comm (c d : D) : dollarOp c d = dollarOp d c := by
  rw [dollarOp_def, lowerSetDollar_comm, ← dollarOp_def]
/-- Idempotence of `sharpOp` on `D`. -/
@[simp, grind =] theorem sharpOp_idem (c : D) : sharpOp c c = c := by
  rw [sharpOp_def, lowerSetSharp_idem, OrderIso.symm_apply_apply]
/-- Idempotence of `dollarOp` on `D`. -/
@[simp, grind =] theorem dollarOp_idem (c : D) : dollarOp c c = c := by
  rw [dollarOp_def, lowerSetDollar_idem, OrderIso.symm_apply_apply]
/-- Associativity of `sharpOp` on `D`. -/
theorem sharpOp_assoc (a b c : D) : sharpOp (sharpOp a b) c = sharpOp a (sharpOp b c) :=
  (birkhoffOrderIso D).injective (by simp [lowerSetSharp_assoc])
@[simp, grind =] theorem sharpOp_bot_left (d : D) : sharpOp ⊥ d = ⊥ :=
  (birkhoffOrderIso D).injective (by simp)
@[simp, grind =] theorem sharpOp_bot_right (c : D) : sharpOp c ⊥ = ⊥ :=
  (birkhoffOrderIso D).injective (by simp)
@[simp, grind =] theorem dollarOp_bot_left (d : D) : dollarOp ⊥ d = ⊥ :=
  (birkhoffOrderIso D).injective (by simp)
@[simp, grind =] theorem dollarOp_bot_right (c : D) : dollarOp c ⊥ = ⊥ :=
  (birkhoffOrderIso D).injective (by simp)
/-- Governing inequality $c\ \#\ d \le c\ \$\ d$ on $D$. -/
theorem sharpOp_le_dollarOp (c d : D) : sharpOp c d ≤ dollarOp c d := by
  rw [← (birkhoffOrderIso D).le_iff_le, birkhoffOrderIso_sharpOp, birkhoffOrderIso_dollarOp]
  exact lowerSetSharp_le_lowerSetDollar _ _
/-- Governing inequality $c\ \$\ d \le c \sqcap d$ on $D$. -/
theorem dollarOp_le_inf (c d : D) : dollarOp c d ≤ c ⊓ d := by
  rw [← (birkhoffOrderIso D).le_iff_le, birkhoffOrderIso_dollarOp, birkhoffOrderIso_inf]
  exact lowerSetDollar_le_inf _ _
end IntrinsicDistribAlg

/-- Wrapper carrier for the intrinsic `(2, 2, 2)`-algebra $E = \langle D; \#, \$, \vee \rangle$ on
a finite bounded distributive lattice $D$. -/
@[ext]
structure DistribAlg (D : Type*) where
  /-- Underlying element of `D`. -/
  val : D

namespace DistribAlg

/-- `DistribAlg D` is finite whenever `D` is finite. -/
instance instFinite {D : Type*} [Finite D] : Finite (DistribAlg D) :=
  Finite.of_injective val fun _ _ ↦ DistribAlg.ext

section Lattice

variable {D : Type*} [DistribLattice D]

/-- Distributive lattice structure on `DistribAlg D` inherited from `D`. -/
instance instDistribLattice : DistribLattice (DistribAlg D) :=
  { le x y := x.val ≤ y.val, lt x y := x.val < y.val
    le_refl x := le_refl x.val, le_trans _ _ _ := le_trans
    lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
    le_antisymm _ _ h₁ h₂ := DistribAlg.ext (le_antisymm h₁ h₂)
    sup x y := ⟨x.val ⊔ y.val⟩, inf x y := ⟨x.val ⊓ y.val⟩
    le_sup_left x y := @le_sup_left D _ x.val y.val
    le_sup_right x y := @le_sup_right D _ x.val y.val
    sup_le _ _ _ := sup_le, le_inf _ _ _ := le_inf
    inf_le_left x y := @inf_le_left D _ x.val y.val
    inf_le_right x y := @inf_le_right D _ x.val y.val
    le_sup_inf x y z := @le_sup_inf D _ x.val y.val z.val }

variable (D) in
/-- Canonical order isomorphism `DistribAlg D ≃o D`. -/
def orderIso : DistribAlg D ≃o D := ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

@[simp, grind =] theorem orderIso_apply (x : DistribAlg D) : orderIso D x = x.val := rfl
@[simp, grind =] theorem orderIso_symm_apply (d : D) : (orderIso D).symm d = ⟨d⟩ := rfl
@[simp] theorem val_sup (x y : DistribAlg D) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] theorem val_inf (x y : DistribAlg D) : (x ⊓ y).val = x.val ⊓ y.val := rfl
theorem le_def {x y : DistribAlg D} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
@[simp, grind =] theorem mk_le_mk {a b : D} : (⟨a⟩ : DistribAlg D) ≤ ⟨b⟩ ↔ a ≤ b := Iff.rfl

variable [BoundedOrder D]

/-- Bounded order structure on `DistribAlg D` inherited from `D`. -/
instance instBoundedOrder : BoundedOrder (DistribAlg D) :=
  { top := ⟨⊤⟩, bot := ⟨⊥⟩
    le_top x := @le_top D _ _ x.val, bot_le x := @bot_le D _ _ x.val }

/-- `DistribAlg D` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (DistribAlg D) := ⟨⊥⟩
@[simp] theorem val_bot : (⊥ : DistribAlg D).val = ⊥ := rfl
@[simp] theorem val_top : (⊤ : DistribAlg D).val = ⊤ := rfl

variable [Finite D]

/-- `(2, 2, 2)`-algebra structure on `DistribAlg D` interpreting `sharp` as `sharpOp`, `dollar` as
`dollarOp`, and `join` as `⊔`. -/
noncomputable instance instStructure : ternaryBinLanguage.Structure (DistribAlg D) :=
  mkTernaryBinStructure (fun x y ↦ ⟨sharpOp x.val y.val⟩)
    (fun x y ↦ ⟨dollarOp x.val y.val⟩) (fun x y ↦ ⟨x.val ⊔ y.val⟩)
@[simp, grind =] theorem val_algSharp (x y : DistribAlg D) :
    (algSharp x y).val = sharpOp x.val y.val := rfl
@[simp, grind =] theorem val_algDollar (x y : DistribAlg D) :
    (algDollar x y).val = dollarOp x.val y.val := rfl
@[simp, grind =] theorem val_algJoin (x y : DistribAlg D) :
    (algJoin x y).val = x.val ⊔ y.val := rfl
@[simp, grind =] theorem algSharp_mk (c d : D) :
    algSharp (⟨c⟩ : DistribAlg D) ⟨d⟩ = ⟨sharpOp c d⟩ := rfl
@[simp, grind =] theorem algDollar_mk (c d : D) :
    algDollar (⟨c⟩ : DistribAlg D) ⟨d⟩ = ⟨dollarOp c d⟩ := rfl
@[simp, grind =] theorem algJoin_mk (c d : D) : algJoin (⟨c⟩ : DistribAlg D) ⟨d⟩ = ⟨c ⊔ d⟩ := rfl
/-- On `DistribAlg D`, `algJoin` agrees with `⊔`. -/
theorem algJoin_eq_sup (x y : DistribAlg D) : algJoin x y = x ⊔ y := rfl
end Lattice
end DistribAlg

section BirkhoffAlgEquiv

variable {D : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]

variable (D) in
/-- Canonical `(2, 2, 2)`-algebra isomorphism $E \cong F$ (`DistribAlg D ≃ LowerSetAlg (JoinIrred
D)`) induced by Birkhoff representation. -/
noncomputable def birkhoffAlgEquiv :
    DistribAlg D ≃[ternaryBinLanguage] LowerSetAlg (JoinIrred D) :=
  mkTernaryEquiv
    ((DistribAlg.orderIso D).toEquiv.trans
      ((birkhoffOrderIso D).toEquiv.trans (LowerSetAlg.orderIso (JoinIrred D)).symm.toEquiv))
    (fun x y ↦ LowerSetAlg.ext (birkhoffOrderIso_sharpOp x.val y.val))
    (fun x y ↦ LowerSetAlg.ext (birkhoffOrderIso_dollarOp x.val y.val))
    (fun x y ↦ LowerSetAlg.ext (birkhoffOrderIso_sup x.val y.val))
variable (D) in
theorem birkhoffAlgEquiv_def (x : DistribAlg D) :
    birkhoffAlgEquiv D x = ⟨birkhoffOrderIso D x.val⟩ := rfl
@[simp, grind =] theorem toLowerSet_birkhoffAlgEquiv (x : DistribAlg D) :
    (birkhoffAlgEquiv D x).toLowerSet = birkhoffOrderIso D x.val := rfl
@[simp, grind =] theorem val_birkhoffAlgEquiv_symm (A : LowerSetAlg (JoinIrred D)) :
    ((birkhoffAlgEquiv D).symm A).val = (birkhoffOrderIso D).symm A.toLowerSet := rfl
@[simp, grind =] theorem birkhoffAlgEquiv_mk (d : D) :
    birkhoffAlgEquiv D ⟨d⟩ = ⟨birkhoffOrderIso D d⟩ := rfl
@[simp, grind =] theorem birkhoffAlgEquiv_symm_mk (A : LowerSet (JoinIrred D)) :
    (birkhoffAlgEquiv D).symm ⟨A⟩ = ⟨(birkhoffOrderIso D).symm A⟩ := rfl

end BirkhoffAlgEquiv

/-! ### Transported operations & algebra $E'$ on $B$ (`BoolAtomAlg`) -/

section BoolAtomOperations

variable {B D : Type*} [BooleanAlgebra B] [Finite B] [DistribLattice D]
  (m : {b : B // IsAtom b} ≃ JoinIrred D)

/-- Order isomorphism `B ≃o Set (JoinIrred D)` induced by a bijection `m` between the atoms of a
finite Boolean algebra `B` and `JoinIrred D`. -/
noncomputable def atomSetOrderIso : B ≃o Set (JoinIrred D) :=
  (BooleanAlgebra.setAtomOrderIso B).trans ⟨Equiv.setCongr m, m.image_subset _ _⟩
theorem atomSetOrderIso_def (b : B) :
    atomSetOrderIso m b = m '' BooleanAlgebra.setAtomOrderIso B b := rfl
@[simp, grind =] theorem mem_atomSetOrderIso_iff {b : B} {x : JoinIrred D} :
    x ∈ atomSetOrderIso m b ↔ (m.symm x : B) ≤ b := by simp [atomSetOrderIso_def]

@[simp, grind =] theorem atomSetOrderIso_coe_atom (a : {b : B // IsAtom b}) :
    atomSetOrderIso m (a : B) = {m a} := by
  ext x
  rw [mem_atomSetOrderIso_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ m.symm_apply_eq.mp (Subtype.ext ((a.2.le_iff_eq (m.symm x).2.ne_bot).mp h)),
    fun h ↦ by subst h; simp⟩
@[simp, grind =] theorem atomSetOrderIso_symm_singleton (x : JoinIrred D) :
    (atomSetOrderIso m).symm {x} = (m.symm x : B) := by
  apply (atomSetOrderIso m).symm_apply_eq.mpr
  rw [atomSetOrderIso_coe_atom, Equiv.apply_symm_apply]

/-- Transported binary operation $a\ (\#)\ b$ on `B` along `atomSetOrderIso m`. -/
noncomputable def boolSharpOp (a b : B) : B :=
  (atomSetOrderIso m).symm (powersetSharp (atomSetOrderIso m a) (atomSetOrderIso m b))
/-- Transported binary operation $a\ (\$)\ b$ on `B` along `atomSetOrderIso m`. -/
noncomputable def boolDollarOp (a b : B) : B :=
  (atomSetOrderIso m).symm (powersetDollar (atomSetOrderIso m a) (atomSetOrderIso m b))

theorem boolSharpOp_def (a b : B) :
    boolSharpOp m a b =
      (atomSetOrderIso m).symm (powersetSharp (atomSetOrderIso m a) (atomSetOrderIso m b)) := rfl
theorem boolDollarOp_def (a b : B) :
    boolDollarOp m a b =
      (atomSetOrderIso m).symm (powersetDollar (atomSetOrderIso m a) (atomSetOrderIso m b)) := rfl
@[simp, grind =] theorem atomSetOrderIso_boolSharpOp (a b : B) :
    atomSetOrderIso m (boolSharpOp m a b) =
      powersetSharp (atomSetOrderIso m a) (atomSetOrderIso m b) :=
  (atomSetOrderIso m).apply_symm_apply _
@[simp, grind =] theorem atomSetOrderIso_boolDollarOp (a b : B) :
    atomSetOrderIso m (boolDollarOp m a b) =
      powersetDollar (atomSetOrderIso m a) (atomSetOrderIso m b) :=
  (atomSetOrderIso m).apply_symm_apply _

/-- Commutativity of `boolSharpOp m` on `B`. -/
theorem boolSharpOp_comm (a b : B) : boolSharpOp m a b = boolSharpOp m b a := by
  rw [boolSharpOp_def, powersetSharp_comm, ← boolSharpOp_def]
/-- Commutativity of `boolDollarOp m` on `B`. -/
theorem boolDollarOp_comm (a b : B) : boolDollarOp m a b = boolDollarOp m b a := by
  rw [boolDollarOp_def, powersetDollar_comm, ← boolDollarOp_def]
/-- Associativity of `boolSharpOp m` on `B`. -/
theorem boolSharpOp_assoc (a b c : B) :
    boolSharpOp m (boolSharpOp m a b) c = boolSharpOp m a (boolSharpOp m b c) :=
  (atomSetOrderIso m).injective (by simp [powersetSharp_assoc])

@[simp, grind =] theorem boolSharpOp_bot_left (b : B) : boolSharpOp m ⊥ b = ⊥ :=
  (atomSetOrderIso m).injective (by simp)
@[simp, grind =] theorem boolSharpOp_bot_right (a : B) : boolSharpOp m a ⊥ = ⊥ :=
  (atomSetOrderIso m).injective (by simp)
@[simp, grind =] theorem boolDollarOp_bot_left (b : B) : boolDollarOp m ⊥ b = ⊥ :=
  (atomSetOrderIso m).injective (by simp)
@[simp, grind =] theorem boolDollarOp_bot_right (a : B) : boolDollarOp m a ⊥ = ⊥ :=
  (atomSetOrderIso m).injective (by simp)

/-- Diagonal chain $(a\ (\#)\ a)\ (\#)\ a = a\ (\#)\ a = a\ (\$)\ a = (a\ (\$)\ a)\ (\$)\ a$ on
$B$. -/
theorem boolSharpOp_dollarOp_chain (a : B) :
    boolSharpOp m (boolSharpOp m a a) a = boolSharpOp m a a ∧
      boolSharpOp m a a = boolDollarOp m a a ∧
      boolDollarOp m a a = boolDollarOp m (boolDollarOp m a a) a := by
  obtain ⟨h₁, h₂, h₃⟩ := powersetSharp_dollar_chain (atomSetOrderIso m a)
  exact ⟨(atomSetOrderIso m).injective (by simpa only [atomSetOrderIso_boolSharpOp] using h₁),
    (atomSetOrderIso m).injective
      (by simpa only [atomSetOrderIso_boolSharpOp, atomSetOrderIso_boolDollarOp] using h₂),
    (atomSetOrderIso m).injective (by simpa only [atomSetOrderIso_boolDollarOp] using h₃)⟩

/-- Governing inequality $a\ (\#)\ b \preceq a\ (\$)\ b$ on $B$. -/
theorem boolSharpOp_le_boolDollarOp (a b : B) : boolSharpOp m a b ≤ boolDollarOp m a b := by
  rw [← (atomSetOrderIso m).le_iff_le, atomSetOrderIso_boolSharpOp, atomSetOrderIso_boolDollarOp]
  exact powersetSharp_subset_powersetDollar _ _
/-- Governing inequality $a\ (\$)\ b \preceq a \curlyvee b$ on $B$. -/
theorem boolDollarOp_le_sup (a b : B) : boolDollarOp m a b ≤ a ⊔ b := by
  rw [← (atomSetOrderIso m).le_iff_le, atomSetOrderIso_boolDollarOp, (atomSetOrderIso m).map_sup]
  exact powersetDollar_subset_union _ _
/-- Governing inequality $a\ (\#)\ b \preceq a \curlywedge b$ on $B$. -/
theorem boolSharpOp_le_inf (a b : B) : boolSharpOp m a b ≤ a ⊓ b := by
  rw [← (atomSetOrderIso m).le_iff_le, atomSetOrderIso_boolSharpOp, (atomSetOrderIso m).map_inf]
  exact powersetSharp_subset_inter _ _

end BoolAtomOperations

/-- Wrapper carrier for the Boolean `(2, 2, 2)`-algebra $E' = \langle B; (\#), (\$), \curlyvee
\rangle$ parameterized by an atom-to-join-irreducible bijection `m : {b : B // IsAtom b} ≃
JoinIrred D`. -/
@[ext]
structure BoolAtomAlg {B D : Type*} [BooleanAlgebra B] [DistribLattice D]
    (m : {b : B // IsAtom b} ≃ JoinIrred D) where
  /-- Underlying element of `B`. -/
  val : B

namespace BoolAtomAlg

section Instances

variable {B D : Type*} [BooleanAlgebra B] [DistribLattice D]
  (m : {b : B // IsAtom b} ≃ JoinIrred D)

/-- Boolean algebra structure on `BoolAtomAlg m` inherited from `B`. -/
instance instBooleanAlgebra : BooleanAlgebra (BoolAtomAlg m) :=
  { le x y := x.val ≤ y.val, lt x y := x.val < y.val
    le_refl x := le_refl x.val, le_trans _ _ _ := le_trans
    lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
    le_antisymm _ _ h₁ h₂ := BoolAtomAlg.ext (le_antisymm h₁ h₂)
    sup x y := ⟨x.val ⊔ y.val⟩, inf x y := ⟨x.val ⊓ y.val⟩
    le_sup_left x y := @le_sup_left B _ x.val y.val
    le_sup_right x y := @le_sup_right B _ x.val y.val
    sup_le _ _ _ := sup_le, le_inf _ _ _ := le_inf
    inf_le_left x y := @inf_le_left B _ x.val y.val
    inf_le_right x y := @inf_le_right B _ x.val y.val
    le_sup_inf x y z := @le_sup_inf B _ x.val y.val z.val
    compl x := ⟨x.valᶜ⟩, sdiff x y := ⟨x.val \ y.val⟩, himp x y := ⟨x.val ⇨ y.val⟩
    top := ⟨⊤⟩, bot := ⟨⊥⟩
    inf_compl_le_bot x := @BooleanAlgebra.inf_compl_le_bot B _ x.val
    top_le_sup_compl x := @BooleanAlgebra.top_le_sup_compl B _ x.val
    le_top x := @le_top B _ _ x.val, bot_le x := @bot_le B _ _ x.val
    sdiff_eq _ _ := BoolAtomAlg.ext sdiff_eq, himp_eq _ _ := BoolAtomAlg.ext himp_eq }

/-- `BoolAtomAlg m` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (BoolAtomAlg m) := ⟨⊥⟩
/-- `BoolAtomAlg m` is finite whenever `B` is finite. -/
instance instFinite [Finite B] : Finite (BoolAtomAlg m) :=
  Finite.of_injective val fun _ _ ↦ BoolAtomAlg.ext
/-- Canonical order isomorphism `BoolAtomAlg m ≃o B`. -/
def orderIso : BoolAtomAlg m ≃o B := ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

@[simp, grind =] theorem orderIso_apply (x : BoolAtomAlg m) : orderIso m x = x.val := rfl
@[simp, grind =] theorem orderIso_symm_apply (b : B) : (orderIso m).symm b = ⟨b⟩ := rfl
@[simp] theorem val_bot : (⊥ : BoolAtomAlg m).val = ⊥ := rfl
@[simp] theorem val_top : (⊤ : BoolAtomAlg m).val = ⊤ := rfl
@[simp] theorem val_sup (x y : BoolAtomAlg m) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] theorem val_inf (x y : BoolAtomAlg m) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] theorem val_compl (x : BoolAtomAlg m) : xᶜ.val = x.valᶜ := rfl
@[simp] theorem val_sdiff (x y : BoolAtomAlg m) : (x \ y).val = x.val \ y.val := rfl
theorem le_def {x y : BoolAtomAlg m} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
@[simp, grind =] theorem mk_le_mk {a b : B} : (⟨a⟩ : BoolAtomAlg m) ≤ ⟨b⟩ ↔ a ≤ b := Iff.rfl

/-- `(2, 2, 2)`-algebra structure on `BoolAtomAlg m` interpreting `sharp` as `boolSharpOp m`,
`dollar` as `boolDollarOp m`, and `join` as `⊔`. -/
noncomputable instance instStructure [Finite B] : ternaryBinLanguage.Structure (BoolAtomAlg m) :=
  mkTernaryBinStructure (fun x y ↦ ⟨boolSharpOp m x.val y.val⟩)
    (fun x y ↦ ⟨boolDollarOp m x.val y.val⟩) (fun x y ↦ ⟨x.val ⊔ y.val⟩)

variable [Finite B]
@[simp, grind =] theorem val_algSharp (x y : BoolAtomAlg m) :
    (algSharp x y).val = boolSharpOp m x.val y.val := rfl
@[simp, grind =] theorem val_algDollar (x y : BoolAtomAlg m) :
    (algDollar x y).val = boolDollarOp m x.val y.val := rfl
@[simp, grind =] theorem val_algJoin (x y : BoolAtomAlg m) :
    (algJoin x y).val = x.val ⊔ y.val := rfl
@[simp, grind =] theorem algSharp_mk (a b : B) :
    algSharp (⟨a⟩ : BoolAtomAlg m) ⟨b⟩ = ⟨boolSharpOp m a b⟩ := rfl
@[simp, grind =] theorem algDollar_mk (a b : B) :
    algDollar (⟨a⟩ : BoolAtomAlg m) ⟨b⟩ = ⟨boolDollarOp m a b⟩ := rfl
@[simp, grind =] theorem algJoin_mk (a b : B) : algJoin (⟨a⟩ : BoolAtomAlg m) ⟨b⟩ = ⟨a ⊔ b⟩ := rfl
/-- On `BoolAtomAlg m`, `algJoin` agrees with `⊔`. -/
theorem algJoin_eq_sup (x y : BoolAtomAlg m) : algJoin x y = x ⊔ y := rfl
end Instances
end BoolAtomAlg

section AtomSetAlgEquiv

variable {B D : Type*} [BooleanAlgebra B] [Finite B] [DistribLattice D]
  (m : {b : B // IsAtom b} ≃ JoinIrred D)

/-- Canonical `(2, 2, 2)`-algebra isomorphism $E' \cong F'$ (`BoolAtomAlg m ≃ PowersetAlg
(JoinIrred D)`) induced by `atomSetOrderIso m`. -/
noncomputable def atomSetAlgEquiv :
    BoolAtomAlg m ≃[ternaryBinLanguage] PowersetAlg (JoinIrred D) :=
  mkTernaryEquiv
    ((BoolAtomAlg.orderIso m).toEquiv.trans
      ((atomSetOrderIso m).toEquiv.trans (PowersetAlg.orderIso (JoinIrred D)).symm.toEquiv))
    (fun x y ↦ PowersetAlg.ext (atomSetOrderIso_boolSharpOp m x.val y.val))
    (fun x y ↦ PowersetAlg.ext (atomSetOrderIso_boolDollarOp m x.val y.val))
    (fun x y ↦ PowersetAlg.ext ((atomSetOrderIso m).map_sup x.val y.val))
theorem atomSetAlgEquiv_def (x : BoolAtomAlg m) :
    atomSetAlgEquiv m x = ⟨atomSetOrderIso m x.val⟩ := rfl
@[simp, grind =] theorem toSet_atomSetAlgEquiv (x : BoolAtomAlg m) :
    (atomSetAlgEquiv m x).toSet = atomSetOrderIso m x.val := rfl
@[simp, grind =] theorem val_atomSetAlgEquiv_symm (X : PowersetAlg (JoinIrred D)) :
    ((atomSetAlgEquiv m).symm X).val = (atomSetOrderIso m).symm X.toSet := rfl
@[simp, grind =] theorem atomSetAlgEquiv_mk (b : B) :
    atomSetAlgEquiv m ⟨b⟩ = ⟨atomSetOrderIso m b⟩ := rfl
@[simp, grind =] theorem atomSetAlgEquiv_symm_mk (S : Set (JoinIrred D)) :
    (atomSetAlgEquiv m).symm ⟨S⟩ = ⟨(atomSetOrderIso m).symm S⟩ := rfl

end AtomSetAlgEquiv

section QuotientHom

variable {B D : Type*} [BooleanAlgebra B] [Finite B] [DistribLattice D] [BoundedOrder D] [Finite D]
  (m : {b : B // IsAtom b} ≃ JoinIrred D)

/-- Surjective `(2, 2, 2)`-algebra homomorphism $E' \to E$ (`BoolAtomAlg m → DistribAlg D`)
transporting `lowerClosureHom (JoinIrred D)` across `atomSetAlgEquiv m` and `birkhoffAlgEquiv D`. -/
noncomputable def quotientHom : BoolAtomAlg m →[ternaryBinLanguage] DistribAlg D :=
  (birkhoffAlgEquiv D).symm.toHom.comp
    ((lowerClosureHom (JoinIrred D)).comp (atomSetAlgEquiv m).toHom)
theorem quotientHom_def (x : BoolAtomAlg m) :
    (quotientHom m x).val = (birkhoffOrderIso D).symm (lowerClosure (atomSetOrderIso m x.val)) :=
  rfl
@[simp, grind =] theorem birkhoffAlgEquiv_quotientHom (x : BoolAtomAlg m) :
    birkhoffAlgEquiv D (quotientHom m x) = lowerClosureHom (JoinIrred D) (atomSetAlgEquiv m x) :=
  (birkhoffAlgEquiv D).apply_symm_apply _
@[simp, grind =] theorem birkhoffOrderIso_val_quotientHom (x : BoolAtomAlg m) :
    birkhoffOrderIso D (quotientHom m x).val = lowerClosure (atomSetOrderIso m x.val) :=
  (birkhoffOrderIso D).apply_symm_apply _

/-- The homomorphism `quotientHom m : BoolAtomAlg m → DistribAlg D` is surjective. -/
theorem quotientHom_surjective : Function.Surjective (quotientHom m) :=
  (birkhoffAlgEquiv D).symm.surjective.comp
    ((lowerClosureHom_surjective (JoinIrred D)).comp (atomSetAlgEquiv m).surjective)

end QuotientHom

end Papers.arxiv_1409_5920
