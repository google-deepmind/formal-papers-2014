module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brian T. Chan, "Congruence Lattices of Certain
Finite Algebras with Three Commutative Binary Operations", arXiv:1409.5920 (v1, 2014-09-20),
https://arxiv.org/abs/1409.5920. Original paper copyright (c) 2014 Brian T. Chan, licensed under
Creative Commons Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/),
provided without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/
public import PaperLib.Algebra.Universal.Polynomial
public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_1409_5920.Defs

/-!
# Congruence Representation, Partition Classification, and Boolean Boundary

This module formalizes the congruence lattice representation and congruence partition classification
from Section 2 of Brian T. Chan, *Congruence Lattices of Certain Finite Algebras with Three
Commutative Binary Operations* (`arXiv:1409.5920v1`), together with the repaired upper-interval
and Boolean-boundary theorems on the Boolean carrier $E'$ and explicit three-element chain
counterexamples:

1. **Symmetric-difference congruences and classification on `LowerSetAlg P` ($F$)**:
   - Construction of `lowerSetCongruence I` (`symmDiff (maxSet A) (maxSet B) ⊆ I`) via
     `mkTernaryCongruenceOfComm` and equivalence with `A ⊔ I = B ⊔ I`
     (`symmDiff_maxSet_subset_iff_sup_eq`, `lowerSetCongruence_iff_sup_eq`).
   - Congruence elimination and zero-block ideal classification (`congr_bot_of_maxSet_disjoint`,
     `congr_iff_maxSet_diff`, `congr_Iic_bot_of_congr_bot`, `zeroIdeal`,
     `congr_bot_iff_le_zeroIdeal`, `lowerSetCongruence_zeroIdeal`,
     `zeroIdeal_lowerSetCongruence`), yielding the canonical order isomorphism
     `lowerSetAlgCongrOrderIso : LowerSet P ≃o ternaryBinLanguage.Congruence (LowerSetAlg P)`.
2. **Intrinsic congruence representation $D \cong \mathrm{Con}\, E$ and partitions $\theta_a$**:
   - Transported order isomorphism
     `distribAlgCongrOrderIso : D ≃o ternaryBinLanguage.Congruence (DistribAlg D)` characterized
     by `(distribAlgCongrOrderIso D a) ⟨x⟩ ⟨y⟩ ↔ x ⊔ a = y ⊔ a`.
   - Exact equivalence-class partition formula `thetaPartition a`, proved equal to
     `(distribAlgCongrOrderIso D a).toSetoid.classes` (`classes_distribAlgCongrOrderIso`),
     injectivity `thetaPartition_injective`, and full classification of congruence partitions on
     `DistribAlg D` (`congruence_classes_distribAlg_eq_range_thetaPartition`), packaged in
     `congruence_representation_of_atomEquiv` and `congruence_representation`.
3. **Upper-interval representation, Boolean equivalence, and concrete disproofs on $E'$**:
   - Construction of `powersetCongruence I` on `PowersetAlg P` ($F'$), identification of
     `powersetCongruence ⊥` with `Congruence.ker (lowerClosureHom P)`, and unconditional
     upper-interval order isomorphisms `powersetAlgUpperCongrOrderIso` and
     `boolAtomAlgUpperCongrOrderIso`.
   - Bijectivity of `quotientHom m`, isomorphism `boolAtomAlgEquivDistribAlgOfComplemented`,
     full congruence isomorphism `boolAtomAlgCongrOrderIsoOfComplemented`, and validity of the
     Boolean partition formula `boolThetaPartition` when `[ComplementedLattice D]`, alongside the
     sharp characterization `nonempty_congrOrderIso_boolAtomAlg_iff` (`D ≃o Con(BoolAtomAlg m)`
     exists if and only if `ComplementedLattice D`).
   - Explicit counterexamples on `D = Fin 3` and `B = Bool × Bool`: `fin3AtomEquiv`,
     `isEmpty_congrOrderIso_boolAtomAlg_fin3`, the operation-independent obstruction
     `not_exists_algebras_congrIso_fin3_boolProd`, and refutation of the Boolean partition formula
     on `BoolAtomAlg fin3AtomEquiv` (`boolThetaPartition_not_congruence_fin3`).

## Main declarations

- `lowerSetCongruence`, `zeroIdeal`, `lowerSetAlgCongrOrderIso`: symmetric-difference congruences
  and full congruence lattice classification on `LowerSetAlg P`.
- `distribAlgCongrOrderIso`, `thetaPartition`, `classes_distribAlgCongrOrderIso`,
  `congruence_representation`: congruence lattice representation $D \cong \mathrm{Con}\, E$ and
  congruence partition classification $\theta_a$.
- `powersetCongruence`, `powersetAlgUpperCongrOrderIso`, `boolAtomAlgUpperCongrOrderIso`:
  unconditional upper-interval congruence representations on `PowersetAlg P` and `BoolAtomAlg m`.
- `boolThetaPartition`, `boolAtomAlgEquivDistribAlgOfComplemented`,
  `boolAtomAlgCongrOrderIsoOfComplemented`, `nonempty_congrOrderIso_boolAtomAlg_iff`: repaired
  Boolean-case congruence theorem and sharp `ComplementedLattice D` boundary on `BoolAtomAlg m`.
- `fin3AtomEquiv`, `isEmpty_congrOrderIso_boolAtomAlg_fin3`,
  `not_exists_algebras_congrIso_fin3_boolProd`, `boolThetaPartition_not_congruence_fin3`: concrete
  three-element chain counterexamples on `Fin 3` and `Bool × Bool`.

## Source correspondence

- Section 2, first main theorem and proof on $E$ and $F$ (`arXiv:1409.5920v1`, lines 82–89,
  109–122): `symmDiff_maxSet_subset_iff_sup_eq`, `lowerSetCongruence`,
  `congr_bot_of_maxSet_disjoint`, `congr_iff_maxSet_diff`, `congr_Iic_bot_of_congr_bot`,
  `zeroIdeal`, `congr_bot_iff_le_zeroIdeal`, `lowerSetCongruence_zeroIdeal`,
  `zeroIdeal_lowerSetCongruence`, `lowerSetAlgCongrOrderIso`, `distribAlgCongrOrderIso`,
  `thetaPartition`, `classes_distribAlgCongrOrderIso`, `thetaPartition_injective`,
  `congruence_classes_distribAlg_eq_range_thetaPartition`,
  `congruence_representation_of_atomEquiv`, `congruence_representation`.
- Section 2, upper-interval and Boolean-case analysis on $E'$ and $F'$ (`arXiv:1409.5920v1`,
  lines 85, 89–90, 115–121): `powersetCongruence`, `powersetCongruence_bot`,
  `powersetAlgUpperCongrOrderIso`, `boolAtomAlgUpperCongrOrderIso`, `boolThetaPartition`,
  `boolAtomAlgEquivDistribAlgOfComplemented`, `boolAtomAlgCongrOrderIsoOfComplemented`,
  `congruence_classes_boolAtomAlg_eq_range_boolThetaPartition`,
  `nonempty_congrOrderIso_boolAtomAlg_iff`, `fin3AtomEquiv`,
  `isEmpty_congrOrderIso_boolAtomAlg_fin3`, `not_exists_algebras_congrIso_fin3_boolProd`,
  `boolThetaPartition_not_congruence_fin3`,
  `congruence_classes_boolAtomAlg_ne_range_boolThetaPartition_fin3`.

## Formalization notes

1. **Statement discrepancies on $E'$ (`BoolAtomAlg m`) and $\theta_A'$ (`arXiv:1409.5920v1`,
   lines 85, 89–90, 115–121)**:
   - On $F'$ (`PowersetAlg P`) and $E'$ (`BoolAtomAlg m`), the symmetric-difference congruences
     `X^M Δ Y^M ⊆ I` (`powersetCongruence I`) classify the upper interval above
     `Congruence.ker (lowerClosureHom P)` (`powersetAlgUpperCongrOrderIso`,
     `boolAtomAlgUpperCongrOrderIso`), rather than the full congruence lattice when `D` is not
     complemented (`nonempty_congrOrderIso_boolAtomAlg_iff`,
     `isEmpty_congrOrderIso_boolAtomAlg_fin3`, `not_exists_algebras_congrIso_fin3_boolProd`).
   - Likewise, the Boolean partition formula $\theta_A'$ (`boolThetaPartition`) describes all
     congruence partitions of `BoolAtomAlg m` when `[ComplementedLattice D]` holds
     (`congruence_classes_boolAtomAlg_eq_range_boolThetaPartition`), whereas for `D = Fin 3` the
     partition attached to the non-minimal join-irreducible `2 : Fin 3` is not induced by any
     congruence on `BoolAtomAlg fin3AtomEquiv` (`boolThetaPartition_not_congruence_fin3`).
2. **Proof-step formalization notes (`arXiv:1409.5920v1`, lines 113, 121)**:
   - In `congr_iff_maxSet_diff` (line 113), congruence reduction to `↓(A^M \ B^M)` and
     `↓(B^M \ A^M)` is obtained by multiplying directly by `↓(A^M \ B^M)` and `↓(B^M \ A^M)` under
     `algSharp` (since `A^M \ B^M ⊆ A^M` is an antichain, whereas `(A^M ∪ B^M) \ (A^M ∩ B^M)` need
     not be an antichain).
   - In compatibility of `lowerSetCongruence I` and `powersetCongruence I` with `$` / `($)`
     (line 121), inclusion in `I` is proved directly from `A \ B ⊆ I` and `A^M \ B^M ⊆ I`.
-/

@[expose] public section

namespace Papers.arxiv_1409_5920

open FirstOrder FirstOrder.Language

/-! ### Private set-theoretic and finite-cardinality helpers -/

private lemma symmDiff_subset_iff_union_eq {α : Type*} {S T U : Set α} :
    symmDiff S T ⊆ U ↔ S ∪ U = T ∪ U := by
  refine ⟨fun h ↦ Set.Subset.antisymm ?_ ?_, fun h x hx ↦ ?_⟩
  · rintro x (hxS | hxU)
    · by_cases hxT : x ∈ T
      · exact Or.inl hxT
      · exact Or.inr (h (Or.inl ⟨hxS, hxT⟩))
    · exact Or.inr hxU
  · rintro x (hxT | hxU)
    · by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr (h (Or.inr ⟨hxT, hxS⟩))
    · exact Or.inr hxU
  · rcases hx with ⟨hxS, hxT⟩ | ⟨hxT, hxS⟩
    · have hxTU : x ∈ T ∪ U := h ▸ Or.inl hxS
      exact hxTU.resolve_left hxT
    · have hxSU : x ∈ S ∪ U := h.symm ▸ Or.inl hxT
      exact hxSU.resolve_left hxS

private lemma symmDiff_union_left_subset {α : Type*} (C S T : Set α) :
    symmDiff (C ∪ S) (C ∪ T) ⊆ symmDiff S T := by
  rintro x (⟨hxCS, hxCT⟩ | ⟨hxCT, hxCS⟩)
  · exact Or.inl ⟨hxCS.resolve_left fun hxC ↦ hxCT (Or.inl hxC), fun hxT ↦ hxCT (Or.inr hxT)⟩
  · exact Or.inr ⟨hxCT.resolve_left fun hxC ↦ hxCS (Or.inl hxC), fun hxS ↦ hxCS (Or.inr hxS)⟩

private lemma symmDiff_inter_left_subset {α : Type*} (C S T : Set α) :
    symmDiff (C ∩ S) (C ∩ T) ⊆ symmDiff S T := by
  rintro x (⟨⟨hxC, hxS⟩, hxCT⟩ | ⟨⟨hxC, hxT⟩, hxCS⟩)
  · exact Or.inl ⟨hxS, fun hxT ↦ hxCT ⟨hxC, hxT⟩⟩
  · exact Or.inr ⟨hxT, fun hxS ↦ hxCS ⟨hxC, hxS⟩⟩

private lemma forall_of_natCard_subtype_eq {α : Type*} [Finite α] {p : α → Prop}
    (hcard : Nat.card {x : α // p x} = Nat.card α) (x : α) : p x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype {x : α // p x} := Fintype.ofFinite {x : α // p x}
  have hcardF : Fintype.card {x : α // p x} = Fintype.card α := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hsurj : Function.Surjective (Subtype.val : {x : α // p x} → α) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcardF⟩).2
  obtain ⟨y, rfl⟩ := hsurj x
  exact y.2

private lemma bijective_of_surjective_of_natCard_congr_eq {M N : Type*}
    [ternaryBinLanguage.Structure M] [ternaryBinLanguage.Structure N] [Finite M]
    {φ : M →[ternaryBinLanguage] N} (hφ : Function.Surjective φ)
    (hcard : Nat.card (ternaryBinLanguage.Congruence M) =
      Nat.card (ternaryBinLanguage.Congruence N)) :
    Function.Bijective φ := by
  have _ : Finite (ternaryBinLanguage.Congruence M) :=
    Finite.of_injective (DFunLike.coe : ternaryBinLanguage.Congruence M → M → M → Prop)
      DFunLike.coe_injective
  have hsub : Nat.card {c : ternaryBinLanguage.Congruence M // Congruence.ker φ ≤ c} =
      Nat.card (ternaryBinLanguage.Congruence M) :=
    (Nat.card_congr (Congruence.surjectiveOrderIso φ hφ).toEquiv).trans hcard.symm
  have hker_le_bot : Congruence.ker φ ≤ ⊥ :=
    forall_of_natCard_subtype_eq hsub ⊥
  exact ⟨(Congruence.ker_eq_bot_iff φ).mp (le_bot_iff.mp hker_le_bot), hφ⟩

/-! ### Symmetric-difference congruences and classification on `LowerSetAlg P` ($F$) -/

section LowerSetClassification

variable {P : Type*} [PartialOrder P]

private lemma lowerSetDollar_sdiff_subset_of_subset {C U V I : LowerSet P}
    (hmax : maxSet (U : Set P) \ maxSet (V : Set P) ⊆ (I : Set P))
    (hset : (U : Set P) \ (V : Set P) ⊆ (I : Set P)) :
    (lowerSetDollar C U : Set P) \ (lowerSetDollar C V : Set P) ⊆ (I : Set P) := by
  rintro u ⟨huU, huV⟩
  rw [lowerSetDollar_eq, SetLike.mem_coe, mem_lowerClosure] at huU huV
  obtain ⟨w, hw, huw⟩ := huU
  rcases hw with ⟨hwC, hwU⟩ | ⟨hwC, hwMaxU⟩
  · have hwV : w ∉ (V : Set P) := fun hwV ↦ huV ⟨w, Or.inl ⟨hwC, hwV⟩, huw⟩
    exact I.lower huw (hset ⟨hwU, hwV⟩)
  · have hwMaxV : w ∉ maxSet (V : Set P) := fun hwMaxV ↦ huV ⟨w, Or.inr ⟨hwC, hwMaxV⟩, huw⟩
    exact I.lower huw (hmax ⟨hwMaxU, hwMaxV⟩)

/-- If a congruence `θ` on `LowerSetAlg P` relates `A` to `⊥`, then `θ` relates every principal
lower set `⟨LowerSet.Iic a⟩` with `a ∈ A.toLowerSet` to `⊥`. -/
theorem congr_Iic_bot_of_congr_bot (θ : ternaryBinLanguage.Congruence (LowerSetAlg P))
    {A : LowerSetAlg P} (hA : θ A ⊥) {a : P} (ha : a ∈ A.toLowerSet) :
    θ ⟨LowerSet.Iic a⟩ ⊥ := by
  have hcongr := congr_algDollar θ hA (θ.refl ⟨LowerSet.Iic a⟩)
  have hL : algDollar A ⟨LowerSet.Iic a⟩ = ⟨LowerSet.Iic a⟩ :=
    LowerSetAlg.ext (by rw [LowerSetAlg.toLowerSet_algDollar, lowerSetDollar_Iic_right_of_mem ha])
  have hR : algDollar (⊥ : LowerSetAlg P) ⟨LowerSet.Iic a⟩ = ⊥ :=
    LowerSetAlg.ext (by
      rw [LowerSetAlg.toLowerSet_algDollar, LowerSetAlg.toLowerSet_bot, lowerSetDollar_bot_left])
  rwa [hL, hR] at hcongr

/-- The zero-block lower set $I(\theta) = \{a \in P \mid \downarrow\{a\} \equiv \varnothing\
(\theta)\}$ associated with a congruence $\theta$ on `LowerSetAlg P`. -/
def zeroIdeal (θ : ternaryBinLanguage.Congruence (LowerSetAlg P)) : LowerSet P where
  carrier := {a : P | θ ⟨LowerSet.Iic a⟩ ⊥}
  lower' _ _ hba ha := congr_Iic_bot_of_congr_bot θ ha (LowerSet.mem_Iic_iff.mpr hba)

theorem zeroIdeal_def (θ : ternaryBinLanguage.Congruence (LowerSetAlg P)) :
    (zeroIdeal θ : Set P) = {a : P | θ ⟨LowerSet.Iic a⟩ ⊥} := rfl

@[simp, grind =] theorem mem_zeroIdeal_iff
    {θ : ternaryBinLanguage.Congruence (LowerSetAlg P)} {a : P} :
    a ∈ zeroIdeal θ ↔ θ ⟨LowerSet.Iic a⟩ ⊥ := Iff.rfl

variable [Finite P]

private lemma symmDiff_lowerSetDollar_subset {C A B I : LowerSet P}
    (hAB : symmDiff (maxSet (A : Set P)) (maxSet (B : Set P)) ⊆ (I : Set P)) :
    symmDiff (lowerSetDollar C A : Set P) (lowerSetDollar C B : Set P) ⊆ (I : Set P) := by
  have hAB_set : symmDiff (A : Set P) (B : Set P) ⊆ (I : Set P) := by
    have hcl := symmDiff_maxSet_subset_iff.mp hAB
    rwa [A.lowerClosure, B.lowerClosure] at hcl
  exact Set.union_subset
    (lowerSetDollar_sdiff_subset_of_subset
      (Set.subset_union_left.trans hAB) (Set.subset_union_left.trans hAB_set))
    (lowerSetDollar_sdiff_subset_of_subset
      (Set.subset_union_right.trans hAB) (Set.subset_union_right.trans hAB_set))

private lemma symmDiff_maxSet_powersetDollar_subset {Z X Y : Set P} {I : LowerSet P}
    (hXY : symmDiff (maxSet X) (maxSet Y) ⊆ (I : Set P)) :
    symmDiff (maxSet (powersetDollar Z X)) (maxSet (powersetDollar Z Y)) ⊆ (I : Set P) := by
  rw [symmDiff_maxSet_subset_iff, lowerClosure_powersetDollar, lowerClosure_powersetDollar]
  refine symmDiff_lowerSetDollar_subset ?_
  rwa [maxSet_lowerClosure, maxSet_lowerClosure]

private lemma symmDiff_maxSet_union_subset {Z X Y : Set P} {I : LowerSet P}
    (hXY : symmDiff (maxSet X) (maxSet Y) ⊆ (I : Set P)) :
    symmDiff (maxSet (Z ∪ X)) (maxSet (Z ∪ Y)) ⊆ (I : Set P) := by
  rw [symmDiff_maxSet_subset_iff, lowerClosure_union_eq, lowerClosure_union_eq,
    LowerSet.coe_sup, LowerSet.coe_sup]
  exact (symmDiff_union_left_subset _ _ _).trans (symmDiff_maxSet_subset_iff.mp hXY)

/-- Join characterization of maximal-element symmetric-difference inclusion on `LowerSet P`:
`symmDiff (maxSet A) (maxSet B) ⊆ I` if and only if `A ⊔ I = B ⊔ I`. -/
theorem symmDiff_maxSet_subset_iff_sup_eq {A B I : LowerSet P} :
    symmDiff (maxSet (A : Set P)) (maxSet (B : Set P)) ⊆ (I : Set P) ↔ A ⊔ I = B ⊔ I := by
  rw [symmDiff_maxSet_subset_iff, A.lowerClosure, B.lowerClosure, symmDiff_subset_iff_union_eq,
    ← LowerSet.coe_sup, ← LowerSet.coe_sup, SetLike.coe_set_eq]

/-- The `(2, 2, 2)`-congruence on `LowerSetAlg P` attached to a lower set `I : LowerSet P`,
relating `A` and `B` iff `symmDiff (maxSet A) (maxSet B) ⊆ I`. -/
def lowerSetCongruence (I : LowerSet P) : ternaryBinLanguage.Congruence (LowerSetAlg P) :=
  mkTernaryCongruenceOfComm
    (fun A B ↦ LowerSetAlg.ext (lowerSetSharp_comm A.toLowerSet B.toLowerSet))
    (fun A B ↦ LowerSetAlg.ext (lowerSetDollar_comm A.toLowerSet B.toLowerSet))
    (fun A B ↦ LowerSetAlg.ext (sup_comm A.toLowerSet B.toLowerSet))
    (fun A B ↦ symmDiff (maxSet (A.toLowerSet : Set P)) (maxSet (B.toLowerSet : Set P)) ⊆
      (I : Set P))
    (by
      exact ⟨fun _ ↦ by simp, fun h ↦ by rwa [symmDiff_comm],
        fun h₁ h₂ ↦ (symmDiff_triangle _ _ _).trans (Set.union_subset h₁ h₂)⟩)
    (fun C {_ _} hXY ↦ by
      rw [LowerSetAlg.toLowerSet_algSharp, LowerSetAlg.toLowerSet_algSharp,
        maxSet_lowerSetSharp, maxSet_lowerSetSharp]
      exact (symmDiff_inter_left_subset _ _ _).trans hXY)
    (fun C {_ _} hXY ↦ by
      rw [LowerSetAlg.toLowerSet_algDollar, LowerSetAlg.toLowerSet_algDollar,
        symmDiff_maxSet_subset_iff, LowerSet.lowerClosure, LowerSet.lowerClosure]
      exact symmDiff_lowerSetDollar_subset hXY)
    (fun C {_ _} hXY ↦ by
      rw [LowerSetAlg.toLowerSet_algJoin, LowerSetAlg.toLowerSet_algJoin,
        LowerSet.coe_sup, LowerSet.coe_sup]
      exact symmDiff_maxSet_union_subset hXY)

theorem lowerSetCongruence_def (I : LowerSet P) {A B : LowerSetAlg P} :
    lowerSetCongruence I A B =
      (symmDiff (maxSet (A.toLowerSet : Set P)) (maxSet (B.toLowerSet : Set P)) ⊆
        (I : Set P)) := rfl

@[simp, grind =] theorem lowerSetCongruence_rel (I : LowerSet P) {A B : LowerSetAlg P} :
    lowerSetCongruence I A B ↔
      symmDiff (maxSet (A.toLowerSet : Set P)) (maxSet (B.toLowerSet : Set P)) ⊆
        (I : Set P) := Iff.rfl

/-- Join characterization of `lowerSetCongruence I`: `A` and `B` are related iff
`A.toLowerSet ⊔ I = B.toLowerSet ⊔ I`. -/
theorem lowerSetCongruence_iff_sup_eq (I : LowerSet P) {A B : LowerSetAlg P} :
    lowerSetCongruence I A B ↔ A.toLowerSet ⊔ I = B.toLowerSet ⊔ I :=
  symmDiff_maxSet_subset_iff_sup_eq

/-- `lowerSetCongruence I` relates `A` to `⊥` iff `A.toLowerSet ≤ I`. -/
theorem lowerSetCongruence_bot_right (I : LowerSet P) {A : LowerSetAlg P} :
    lowerSetCongruence I A ⊥ ↔ A.toLowerSet ≤ I := by
  rw [lowerSetCongruence_iff_sup_eq, LowerSetAlg.toLowerSet_bot, bot_sup_eq, sup_eq_right]

@[simp] theorem lowerSetCongruence_bot :
    lowerSetCongruence (⊥ : LowerSet P) = ⊥ := by
  ext A B
  rw [lowerSetCongruence_iff_sup_eq, sup_bot_eq, sup_bot_eq, Congruence.bot_rel,
    LowerSetAlg.ext_iff]

@[simp] theorem lowerSetCongruence_top :
    lowerSetCongruence (⊤ : LowerSet P) = ⊤ := by
  ext A B
  simp

/-- Disjoint-maximal elimination: if `θ A B` and `maxSet A` is disjoint from `maxSet B`, then
both `A` and `B` are `θ`-congruent to `⊥`. -/
theorem congr_bot_of_maxSet_disjoint (θ : ternaryBinLanguage.Congruence (LowerSetAlg P))
    {A B : LowerSetAlg P} (hAB : θ A B)
    (hdisj : Disjoint (maxSet (A.toLowerSet : Set P)) (maxSet (B.toLowerSet : Set P))) :
    θ A ⊥ ∧ θ B ⊥ := by
  have haux : ∀ {U V : LowerSetAlg P}, θ U V →
      Disjoint (maxSet (U.toLowerSet : Set P)) (maxSet (V.toLowerSet : Set P)) → θ U ⊥ := by
    intro U V hUV hUVdisj
    have hcongr := congr_algSharp θ (θ.refl U) hUV
    have hUU : algSharp U U = U :=
      LowerSetAlg.ext (by rw [LowerSetAlg.toLowerSet_algSharp, lowerSetSharp_idem])
    have hUV_bot : algSharp U V = ⊥ := by
      apply LowerSetAlg.ext
      rw [LowerSetAlg.toLowerSet_algSharp, LowerSetAlg.toLowerSet_bot, lowerSetSharp_def,
        powersetSharp_def, Set.disjoint_iff_inter_eq_empty.mp hUVdisj, lowerClosure_empty]
    rwa [hUU, hUV_bot] at hcongr
  exact ⟨haux hAB hdisj, haux (θ.symm hAB) hdisj.symm⟩

/-- Maximal-difference reduction: `θ A B` holds if and only if `θ` relates
`⟨lowerClosure (maxSet A \ maxSet B)⟩` and `⟨lowerClosure (maxSet B \ maxSet A)⟩`. -/
theorem congr_iff_maxSet_diff (θ : ternaryBinLanguage.Congruence (LowerSetAlg P))
    (A B : LowerSetAlg P) :
    θ A B ↔
      θ ⟨lowerClosure (maxSet (A.toLowerSet : Set P) \ maxSet (B.toLowerSet : Set P))⟩
        ⟨lowerClosure (maxSet (B.toLowerSet : Set P) \ maxSet (A.toLowerSet : Set P))⟩ := by
  let sA : Set P := maxSet (A.toLowerSet : Set P)
  let sB : Set P := maxSet (B.toLowerSet : Set P)
  refine ⟨fun hAB ↦ ?_, fun hdiff ↦ ?_⟩
  · have hside : ∀ {U V : LowerSetAlg P}, θ U V →
        θ ⟨lowerClosure (maxSet (U.toLowerSet : Set P) \ maxSet (V.toLowerSet : Set P))⟩ ⊥ := by
      intro U V hUV
      let D : LowerSetAlg P :=
        ⟨lowerClosure (maxSet (U.toLowerSet : Set P) \ maxSet (V.toLowerSet : Set P))⟩
      have hanti : IsAntichain (· ≤ ·)
          (maxSet (U.toLowerSet : Set P) \ maxSet (V.toLowerSet : Set P)) :=
        (isAntichain_maxSet _).subset Set.sdiff_subset
      have hmaxD : maxSet (D.toLowerSet : Set P) =
          maxSet (U.toLowerSet : Set P) \ maxSet (V.toLowerSet : Set P) := by
        rw [maxSet_lowerClosure, maxSet_eq_of_isAntichain hanti]
      have hUD : algSharp U D = D := by
        apply LowerSetAlg.ext
        rw [lowerSet_ext_maxSet, LowerSetAlg.toLowerSet_algSharp, maxSet_lowerSetSharp, hmaxD,
          Set.inter_eq_self_of_subset_right Set.sdiff_subset]
      have hVD : algSharp V D = ⊥ := by
        apply LowerSetAlg.ext
        rw [lowerSet_ext_maxSet, LowerSetAlg.toLowerSet_algSharp, maxSet_lowerSetSharp, hmaxD,
          LowerSetAlg.toLowerSet_bot, LowerSet.coe_bot, maxSet_empty]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxV, _, hxnotV⟩
        exact hxnotV hxV
      have hcongr := congr_algSharp θ hUV (θ.refl D)
      rwa [hUD, hVD] at hcongr
    exact θ.trans (hside hAB) (θ.symm (hside (θ.symm hAB)))
  · have hdecompA :
        algJoin ⟨lowerClosure (sA \ sB)⟩ (algSharp A B) = A := by
      apply LowerSetAlg.ext
      rw [LowerSetAlg.toLowerSet_algJoin, LowerSetAlg.toLowerSet_algSharp, lowerSetSharp_def,
        powersetSharp_def, ← lowerClosure_union_eq, Set.sdiff_union_inter,
        lowerSet_eq_lowerClosure_maxSet]
    have hdecompB :
        algJoin ⟨lowerClosure (sB \ sA)⟩ (algSharp A B) = B := by
      apply LowerSetAlg.ext
      rw [LowerSetAlg.toLowerSet_algJoin, LowerSetAlg.toLowerSet_algSharp, lowerSetSharp_def,
        powersetSharp_def, Set.inter_comm sA sB, ← lowerClosure_union_eq, Set.sdiff_union_inter,
        lowerSet_eq_lowerClosure_maxSet]
    have hcongr := congr_algJoin θ hdiff (θ.refl (algSharp A B))
    rwa [hdecompA, hdecompB] at hcongr

private lemma congr_lowerClosure_bot_of_subset_zeroIdeal
    (θ : ternaryBinLanguage.Congruence (LowerSetAlg P)) {S : Set P}
    (hS : S ⊆ (zeroIdeal θ : Set P)) : θ ⟨lowerClosure S⟩ ⊥ := by
  classical
  have hfin : ∀ t : Finset P, (t : Set P) ⊆ (zeroIdeal θ : Set P) →
      θ ⟨lowerClosure (t : Set P)⟩ ⊥ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      have hbot : (⟨lowerClosure ((∅ : Finset P) : Set P)⟩ : LowerSetAlg P) = ⊥ :=
        LowerSetAlg.ext (by rw [Finset.coe_empty, lowerClosure_empty]; rfl)
      rw [hbot]
      exact θ.refl ⊥
    | insert a s _ ih =>
      intro has
      have ha : θ ⟨LowerSet.Iic a⟩ ⊥ :=
        mem_zeroIdeal_iff.mp (has (Finset.mem_coe.mpr (Finset.mem_insert_self a s)))
      have hs : θ ⟨lowerClosure (s : Set P)⟩ ⊥ :=
        ih ((Finset.coe_subset.mpr (Finset.subset_insert a s)).trans has)
      have hins : (⟨lowerClosure ((insert a s : Finset P) : Set P)⟩ : LowerSetAlg P) =
          algJoin ⟨LowerSet.Iic a⟩ ⟨lowerClosure (s : Set P)⟩ := by
        apply LowerSetAlg.ext
        rw [Finset.coe_insert, Set.insert_eq, lowerClosure_union_eq, lowerClosure_singleton,
          LowerSetAlg.toLowerSet_algJoin]
      have hbot : algJoin (⊥ : LowerSetAlg P) ⊥ = ⊥ :=
        LowerSetAlg.ext (sup_idem (a := (⊥ : LowerSet P)))
      have hcongr := congr_algJoin θ ha hs
      rwa [← hins, hbot] at hcongr
  have hres := hfin S.toFinite.toFinset (by rwa [Set.Finite.coe_toFinset])
  rwa [Set.Finite.coe_toFinset] at hres

/-- Zero-block characterization ($I(\theta) = \mathcal{O}(I)$): `θ A ⊥` holds if and only if
`A.toLowerSet ≤ zeroIdeal θ`. -/
theorem congr_bot_iff_le_zeroIdeal (θ : ternaryBinLanguage.Congruence (LowerSetAlg P))
    (A : LowerSetAlg P) : θ A ⊥ ↔ A.toLowerSet ≤ zeroIdeal θ := by
  refine ⟨fun hA a ha ↦ mem_zeroIdeal_iff.mpr (congr_Iic_bot_of_congr_bot θ hA ha), fun hle ↦ ?_⟩
  have hcl := congr_lowerClosure_bot_of_subset_zeroIdeal θ (LowerSet.coe_subset_coe.mpr hle)
  have hAeq : (⟨lowerClosure (A.toLowerSet : Set P)⟩ : LowerSetAlg P) = A :=
    LowerSetAlg.ext A.toLowerSet.lowerClosure
  rwa [hAeq] at hcl

@[simp, grind =] theorem lowerSetCongruence_zeroIdeal
    (θ : ternaryBinLanguage.Congruence (LowerSetAlg P)) :
    lowerSetCongruence (zeroIdeal θ) = θ := by
  ext A B
  let sA : Set P := maxSet (A.toLowerSet : Set P)
  let sB : Set P := maxSet (B.toLowerSet : Set P)
  let DA : LowerSetAlg P := ⟨lowerClosure (sA \ sB)⟩
  let DB : LowerSetAlg P := ⟨lowerClosure (sB \ sA)⟩
  rw [lowerSetCongruence_rel, congr_iff_maxSet_diff]
  change symmDiff sA sB ⊆ (zeroIdeal θ : Set P) ↔ θ DA DB
  refine ⟨fun hsub ↦ ?_, fun hD ↦ ?_⟩
  · have hA : θ DA ⊥ := (congr_bot_iff_le_zeroIdeal θ DA).mpr
      (lowerClosure_le.mpr (Set.subset_union_left.trans hsub))
    have hB : θ DB ⊥ := (congr_bot_iff_le_zeroIdeal θ DB).mpr
      (lowerClosure_le.mpr (Set.subset_union_right.trans hsub))
    exact θ.trans hA (θ.symm hB)
  · have hantiA : IsAntichain (· ≤ ·) (sA \ sB) :=
      (isAntichain_maxSet _).subset Set.sdiff_subset
    have hantiB : IsAntichain (· ≤ ·) (sB \ sA) :=
      (isAntichain_maxSet _).subset Set.sdiff_subset
    have hdisj : Disjoint (maxSet (DA.toLowerSet : Set P)) (maxSet (DB.toLowerSet : Set P)) := by
      rw [maxSet_lowerClosure, maxSet_lowerClosure, maxSet_eq_of_isAntichain hantiA,
        maxSet_eq_of_isAntichain hantiB]
      exact disjoint_sdiff_sdiff
    obtain ⟨hDA, hDB⟩ := congr_bot_of_maxSet_disjoint θ hD hdisj
    exact Set.union_subset
      (lowerClosure_le.mp ((congr_bot_iff_le_zeroIdeal θ DA).mp hDA))
      (lowerClosure_le.mp ((congr_bot_iff_le_zeroIdeal θ DB).mp hDB))

@[simp, grind =] theorem zeroIdeal_lowerSetCongruence (I : LowerSet P) :
    zeroIdeal (lowerSetCongruence I) = I := by
  ext a
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_zeroIdeal_iff, lowerSetCongruence_bot_right]
  exact ⟨fun h ↦ h (LowerSet.mem_Iic_iff.mpr le_rfl),
    fun ha _ hx ↦ I.lower (LowerSet.mem_Iic_iff.mp hx) ha⟩

@[simp, grind =] theorem lowerSetCongruence_le_iff {I J : LowerSet P} :
    lowerSetCongruence I ≤ lowerSetCongruence J ↔ I ≤ J := by
  refine ⟨fun h a ha ↦ ?_, fun h _ _ hAB ↦ hAB.trans (LowerSet.coe_subset_coe.mpr h)⟩
  have hI : lowerSetCongruence I ⟨LowerSet.Iic a⟩ ⊥ := by
    rw [← mem_zeroIdeal_iff, zeroIdeal_lowerSetCongruence]
    exact ha
  have hJ : lowerSetCongruence J ⟨LowerSet.Iic a⟩ ⊥ := h hI
  rwa [← mem_zeroIdeal_iff, zeroIdeal_lowerSetCongruence] at hJ

variable (P) in
/-- **Congruence classification on `LowerSetAlg P`**: for any finite poset `P`, the lattice of
lower sets `LowerSet P` is canonically order-isomorphic to the congruence lattice of
`LowerSetAlg P` via `lowerSetCongruence` and `zeroIdeal`. -/
def lowerSetAlgCongrOrderIso :
    LowerSet P ≃o ternaryBinLanguage.Congruence (LowerSetAlg P) where
  toFun := lowerSetCongruence
  invFun := zeroIdeal
  left_inv := zeroIdeal_lowerSetCongruence
  right_inv := lowerSetCongruence_zeroIdeal
  map_rel_iff' := lowerSetCongruence_le_iff

theorem lowerSetAlgCongrOrderIso_def (I : LowerSet P) :
    lowerSetAlgCongrOrderIso P I = lowerSetCongruence I := rfl

@[simp, grind =] theorem lowerSetAlgCongrOrderIso_apply (I : LowerSet P) :
    lowerSetAlgCongrOrderIso P I = lowerSetCongruence I := rfl

@[simp, grind =] theorem lowerSetAlgCongrOrderIso_symm_apply
    (θ : ternaryBinLanguage.Congruence (LowerSetAlg P)) :
    (lowerSetAlgCongrOrderIso P).symm θ = zeroIdeal θ := rfl

end LowerSetClassification

/-! ### Intrinsic congruence representation $D \cong \mathrm{Con}\, E$ and partitions $\theta_a$ -/

section DistribAlgRepresentation

section PartitionDef

variable {D : Type*} [DistribLattice D] [BoundedOrder D]

/-- Explicit family of subsets $\theta_a$ of `DistribAlg D` attached to $a \in D$:
`{[0, a]} ∪ {x ⊔ [0, a] | x = sup s for nonempty s ⊆ J(D) with ∀ u ∈ s, ¬ u ≤ a}`. -/
def thetaPartition (a : D) : Set (Set (DistribAlg D)) :=
  {DistribAlg.mk '' Set.Iic a} ∪
    {C | ∃ s : Finset (JoinIrred D), s.Nonempty ∧ (∀ u ∈ s, ¬ (u : D) ≤ a) ∧
      C = (fun y ↦ (⟨s.sup Subtype.val ⊔ y⟩ : DistribAlg D)) '' Set.Iic a}

theorem thetaPartition_def (a : D) :
    thetaPartition a =
      {DistribAlg.mk '' Set.Iic a} ∪
        {C | ∃ s : Finset (JoinIrred D), s.Nonempty ∧ (∀ u ∈ s, ¬ (u : D) ≤ a) ∧
          C = (fun y ↦ (⟨s.sup Subtype.val ⊔ y⟩ : DistribAlg D)) '' Set.Iic a} := rfl

end PartitionDef

section FiniteDistribAlg

variable {D : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]

variable (D) in
/-- **Congruence representation $D \cong \mathrm{Con}(\mathrm{DistribAlg}\, D)$**: every finite
bounded distributive lattice `D` is canonically order-isomorphic to the congruence lattice of the
`(2, 2, 2)`-algebra `DistribAlg D` ($E$). -/
noncomputable def distribAlgCongrOrderIso :
    D ≃o ternaryBinLanguage.Congruence (DistribAlg D) :=
  (birkhoffOrderIso D).trans
    ((lowerSetAlgCongrOrderIso (JoinIrred D)).trans (congrOrderIso (birkhoffAlgEquiv D)).symm)

theorem distribAlgCongrOrderIso_def (a : D) :
    distribAlgCongrOrderIso D a =
      (congrOrderIso (birkhoffAlgEquiv D)).symm
        (lowerSetAlgCongrOrderIso (JoinIrred D) (birkhoffOrderIso D a)) := rfl

@[simp, grind =] theorem distribAlgCongrOrderIso_rel (a : D) {u v : DistribAlg D} :
    distribAlgCongrOrderIso D a u v ↔ u.val ⊔ a = v.val ⊔ a := by
  rw [distribAlgCongrOrderIso_def, congrOrderIso_symm, congrOrderIso_rel,
    Language.Equiv.symm_symm, lowerSetAlgCongrOrderIso_apply, lowerSetCongruence_iff_sup_eq,
    toLowerSet_birkhoffAlgEquiv, toLowerSet_birkhoffAlgEquiv, ← birkhoffOrderIso_sup,
    ← birkhoffOrderIso_sup, (birkhoffOrderIso D).injective.eq_iff]

/-- Two wrapped elements `⟨x⟩` and `⟨y⟩` of `DistribAlg D` are related by
`distribAlgCongrOrderIso D a` iff `x ⊔ a = y ⊔ a`. -/
@[grind =] theorem distribAlgCongrOrderIso_mk_rel (a x y : D) :
    distribAlgCongrOrderIso D a ⟨x⟩ ⟨y⟩ ↔ x ⊔ a = y ⊔ a :=
  distribAlgCongrOrderIso_rel a

/-- An element `u : DistribAlg D` lies in the zero block of `distribAlgCongrOrderIso D a` iff
`u.val ≤ a`. -/
@[grind =] theorem distribAlgCongrOrderIso_bot_right (a : D) {u : DistribAlg D} :
    distribAlgCongrOrderIso D a u ⊥ ↔ u.val ≤ a := by
  rw [distribAlgCongrOrderIso_rel, DistribAlg.val_bot, bot_sup_eq, sup_eq_right]

/-- A wrapped element `⟨x⟩ : DistribAlg D` lies in the zero block of `distribAlgCongrOrderIso D a`
iff `x ≤ a`. -/
@[grind =] theorem distribAlgCongrOrderIso_mk_bot_right (a x : D) :
    distribAlgCongrOrderIso D a ⟨x⟩ ⊥ ↔ x ≤ a :=
  distribAlgCongrOrderIso_bot_right a

private lemma class_distribAlgCongrOrderIso_of_finset (a : D) {s : Finset (JoinIrred D)}
    (hs_not_le : ∀ u ∈ s, ¬ (u : D) ≤ a) :
    {w : DistribAlg D | distribAlgCongrOrderIso D a w ⟨s.sup Subtype.val⟩} =
      (fun y ↦ (⟨s.sup Subtype.val ⊔ y⟩ : DistribAlg D)) '' Set.Iic a := by
  let x₀ : D := s.sup Subtype.val
  ext w
  simp only [Set.mem_ofPred_eq, distribAlgCongrOrderIso_rel, Set.mem_image, Set.mem_Iic]
  refine ⟨fun hw ↦ ?_, fun ⟨y, hya, hyw⟩ ↦ ?_⟩
  · have hx₀_le : x₀ ≤ w.val := by
      refine Finset.sup_le fun u hu ↦ ?_
      have hu_sup : (u : D) ≤ w.val ⊔ a :=
        (Finset.le_sup (f := Subtype.val) hu).trans (le_sup_left.trans hw.symm.le)
      exact (u.2.supPrime.le_sup.mp hu_sup).resolve_right (hs_not_le u hu)
    refine ⟨w.val ⊓ a, inf_le_right, DistribAlg.ext ?_⟩
    change x₀ ⊔ (w.val ⊓ a) = w.val
    rw [sup_inf_left, sup_of_le_right hx₀_le, ← hw, inf_sup_self]
  · rw [← hyw]
    change x₀ ⊔ y ⊔ a = x₀ ⊔ a
    rw [sup_assoc, sup_of_le_right hya]

/-- For every `a : D`, the equivalence classes of `distribAlgCongrOrderIso D a` are precisely the
cells of `thetaPartition a`. -/
theorem classes_distribAlgCongrOrderIso (a : D) :
    (distribAlgCongrOrderIso D a).toSetoid.classes = thetaPartition a := by
  ext C
  change (∃ z : DistribAlg D, C = {w : DistribAlg D | distribAlgCongrOrderIso D a w z}) ↔
    C ∈ thetaPartition a
  rw [thetaPartition_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun hC ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    by_cases hza : z.val ≤ a
    · left
      ext w
      simp only [Set.mem_ofPred_eq, distribAlgCongrOrderIso_rel, sup_of_le_right hza,
        sup_eq_right, Set.mem_image, Set.mem_Iic]
      exact ⟨fun hw ↦ ⟨w.val, hw, rfl⟩, fun ⟨y, hy, hyw⟩ ↦ hyw ▸ hy⟩
    · right
      classical
      let t : Finset (JoinIrred D) :=
        (birkhoffOrderIso D z.val : Set (JoinIrred D)).toFinite.toFinset
      have ht_sup : t.sup Subtype.val = z.val :=
        (birkhoffOrderIso_symm_apply (birkhoffOrderIso D z.val)).symm.trans
          ((birkhoffOrderIso D).symm_apply_apply z.val)
      let s : Finset (JoinIrred D) := t.filter fun u ↦ ¬ (u : D) ≤ a
      have hs_ne : s.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h_empty
        apply hza
        rw [← ht_sup]
        refine Finset.sup_le fun u hu ↦ ?_
        by_contra hu_not
        have hu_s : u ∈ s := Finset.mem_filter.mpr ⟨hu, hu_not⟩
        rw [h_empty] at hu_s
        exact Finset.notMem_empty u hu_s
      have hs_not_le : ∀ u ∈ s, ¬ (u : D) ≤ a := fun _ hu ↦ (Finset.mem_filter.mp hu).2
      have hsup_eq : s.sup Subtype.val ⊔ a = z.val ⊔ a := by
        refine le_antisymm ?_ (sup_le ?_ le_sup_right)
        · exact sup_le ((Finset.sup_mono (Finset.filter_subset _ t)).trans
            (ht_sup.le.trans le_sup_left)) le_sup_right
        · rw [← ht_sup]
          refine Finset.sup_le fun u hu ↦ ?_
          by_cases hua : (u : D) ≤ a
          · exact hua.trans le_sup_right
          · exact (Finset.le_sup (f := Subtype.val) (Finset.mem_filter.mpr ⟨hu, hua⟩)).trans
              le_sup_left
      refine ⟨s, hs_ne, hs_not_le, ?_⟩
      rw [← class_distribAlgCongrOrderIso_of_finset a hs_not_le]
      ext w
      simp [distribAlgCongrOrderIso_rel, hsup_eq]
  · rcases hC with rfl | ⟨s, _, hs_not_le, rfl⟩
    · refine ⟨⊥, ?_⟩
      ext w
      simp only [Set.mem_image, Set.mem_Iic, Set.mem_ofPred_eq, distribAlgCongrOrderIso_bot_right]
      exact ⟨fun ⟨y, hy, hyw⟩ ↦ hyw ▸ hy, fun hw ↦ ⟨w.val, hw, rfl⟩⟩
    · refine ⟨⟨s.sup Subtype.val⟩, ?_⟩
      rw [← class_distribAlgCongrOrderIso_of_finset a hs_not_le]

/-- The partition assignment `a ↦ thetaPartition a` on `D` is injective. -/
theorem thetaPartition_injective : Function.Injective (thetaPartition (D := D)) := by
  intro a b hab
  rw [← classes_distribAlgCongrOrderIso a, ← classes_distribAlgCongrOrderIso b] at hab
  exact (distribAlgCongrOrderIso D).injective
    (Congruence.toSetoid_injective (Setoid.classes_inj.mpr hab))

/-- The congruence partitions of `DistribAlg D` are precisely the partitions `thetaPartition a`
as `a` ranges over `D`. -/
theorem congruence_classes_distribAlg_eq_range_thetaPartition :
    {P_part | ∃ θ : ternaryBinLanguage.Congruence (DistribAlg D),
      P_part = θ.toSetoid.classes} = Set.range (thetaPartition (D := D)) := by
  ext P_part
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨(distribAlgCongrOrderIso D).symm θ, by
      rw [← classes_distribAlgCongrOrderIso, OrderIso.apply_symm_apply, hθ]⟩,
    fun ⟨a, ha⟩ ↦ ⟨distribAlgCongrOrderIso D a, by rw [← ha, classes_distribAlgCongrOrderIso]⟩⟩

end FiniteDistribAlg

section MainRepresentationPackage

variable {D B : Type*} [DistribLattice D] [BoundedOrder D] [Finite D]
  [BooleanAlgebra B] [Finite B]

/-- Full congruence representation and equational package on `(DistribAlg D, BoolAtomAlg m)` for a
given atom-to-join-irreducible bijection `m : {b : B // IsAtom b} ≃ JoinIrred D`. -/
theorem congruence_representation_of_atomEquiv (m : {b : B // IsAtom b} ≃ JoinIrred D) :
    Nonempty (D ≃o ternaryBinLanguage.Congruence (DistribAlg D)) ∧
      Function.Surjective (quotientHom m) ∧
      (∀ x y : DistribAlg D, algSharp x y = algSharp y x ∧
        algDollar x y = algDollar y x ∧ algJoin x y = algJoin y x) ∧
      (∀ x y : BoolAtomAlg m, algSharp x y = algSharp y x ∧
        algDollar x y = algDollar y x ∧ algJoin x y = algJoin y x) ∧
      (∀ x : DistribAlg D, algSharp x x = x ∧ algDollar x x = x) ∧
      (∀ x y z : DistribAlg D, algSharp (algSharp x y) z = algSharp x (algSharp y z)) ∧
      (∀ x y z : BoolAtomAlg m, algSharp (algSharp x y) z = algSharp x (algSharp y z)) ∧
      (∀ a : BoolAtomAlg m, algSharp (algSharp a a) a = algSharp a a ∧
        algSharp a a = algDollar a a ∧ algDollar a a = algDollar (algDollar a a) a) ∧
      {P_part | ∃ θ : ternaryBinLanguage.Congruence (DistribAlg D),
        P_part = θ.toSetoid.classes} = Set.range (thetaPartition (D := D)) := by
  refine ⟨⟨distribAlgCongrOrderIso D⟩, quotientHom_surjective m,
    fun x y ↦ ⟨DistribAlg.ext (sharpOp_comm x.val y.val),
      DistribAlg.ext (dollarOp_comm x.val y.val), DistribAlg.ext (sup_comm x.val y.val)⟩,
    fun x y ↦ ⟨BoolAtomAlg.ext (boolSharpOp_comm m x.val y.val),
      BoolAtomAlg.ext (boolDollarOp_comm m x.val y.val), BoolAtomAlg.ext (sup_comm x.val y.val)⟩,
    fun x ↦ ⟨DistribAlg.ext (sharpOp_idem x.val), DistribAlg.ext (dollarOp_idem x.val)⟩,
    fun x y z ↦ DistribAlg.ext (sharpOp_assoc x.val y.val z.val),
    fun x y z ↦ BoolAtomAlg.ext (boolSharpOp_assoc m x.val y.val z.val),
    fun a ↦ ?_,
    congruence_classes_distribAlg_eq_range_thetaPartition⟩
  obtain ⟨h₁, h₂, h₃⟩ := boolSharpOp_dollarOp_chain m a.val
  exact ⟨BoolAtomAlg.ext h₁, BoolAtomAlg.ext h₂, BoolAtomAlg.ext h₃⟩

/-- **First main congruence representation theorem** (parameterized solely by the cardinality
condition `Nat.card {b : B // IsAtom b} = Nat.card (JoinIrred D)`): constructs `m` and establishes
$D \cong \mathrm{Con}(\mathrm{DistribAlg}\, D)$, the surjective homomorphism
`quotientHom m : BoolAtomAlg m →[ternaryBinLanguage] DistribAlg D`, commutativity of all six binary
operations, idempotence of `#` and `$` on `DistribAlg D`, associativity of `(#)` and `#`, the
diagonal chain on `BoolAtomAlg m`, and the partition classification `thetaPartition` on
`DistribAlg D`. -/
theorem congruence_representation
    (hcard : Nat.card {b : B // IsAtom b} = Nat.card (JoinIrred D)) :
    ∃ m : {b : B // IsAtom b} ≃ JoinIrred D,
      Nonempty (D ≃o ternaryBinLanguage.Congruence (DistribAlg D)) ∧
        Function.Surjective (quotientHom m) ∧
        (∀ x y : DistribAlg D, algSharp x y = algSharp y x ∧
          algDollar x y = algDollar y x ∧ algJoin x y = algJoin y x) ∧
        (∀ x y : BoolAtomAlg m, algSharp x y = algSharp y x ∧
          algDollar x y = algDollar y x ∧ algJoin x y = algJoin y x) ∧
        (∀ x : DistribAlg D, algSharp x x = x ∧ algDollar x x = x) ∧
        (∀ x y z : DistribAlg D, algSharp (algSharp x y) z = algSharp x (algSharp y z)) ∧
        (∀ x y z : BoolAtomAlg m, algSharp (algSharp x y) z = algSharp x (algSharp y z)) ∧
        (∀ a : BoolAtomAlg m, algSharp (algSharp a a) a = algSharp a a ∧
          algSharp a a = algDollar a a ∧ algDollar a a = algDollar (algDollar a a) a) ∧
        {P_part | ∃ θ : ternaryBinLanguage.Congruence (DistribAlg D),
          P_part = θ.toSetoid.classes} = Set.range (thetaPartition (D := D)) :=
  ⟨atomEquivJoinIrredOfNatCardEq hcard,
    congruence_representation_of_atomEquiv (atomEquivJoinIrredOfNatCardEq hcard)⟩

end MainRepresentationPackage

end DistribAlgRepresentation

/-! ### Repaired congruence theorems on `PowersetAlg P` ($F'$) and `BoolAtomAlg m` ($E'$) -/

section PowersetAndBoolAtomCongruences

section PowersetAlgUpperInterval

variable {P : Type*} [PartialOrder P] [Finite P]

/-- The `(2, 2, 2)`-congruence on `PowersetAlg P` ($F'$) attached to a lower set `I : LowerSet P`,
relating `X` and `Y` iff `symmDiff (maxSet X.toSet) (maxSet Y.toSet) ⊆ I`. -/
def powersetCongruence (I : LowerSet P) : ternaryBinLanguage.Congruence (PowersetAlg P) :=
  mkTernaryCongruenceOfComm
    (fun X Y ↦ PowersetAlg.ext (powersetSharp_comm X.toSet Y.toSet))
    (fun X Y ↦ PowersetAlg.ext (powersetDollar_comm X.toSet Y.toSet))
    (fun X Y ↦ PowersetAlg.ext (Set.union_comm X.toSet Y.toSet))
    (fun X Y ↦ symmDiff (maxSet X.toSet) (maxSet Y.toSet) ⊆ (I : Set P))
    (by
      exact ⟨fun _ ↦ by simp, fun h ↦ by rwa [symmDiff_comm],
        fun h₁ h₂ ↦ (symmDiff_triangle _ _ _).trans (Set.union_subset h₁ h₂)⟩)
    (fun Z {_ _} hXY ↦ by
      rw [PowersetAlg.toSet_algSharp, PowersetAlg.toSet_algSharp,
        maxSet_powersetSharp, maxSet_powersetSharp, powersetSharp_def, powersetSharp_def]
      exact (symmDiff_inter_left_subset _ _ _).trans hXY)
    (fun Z {_ _} hXY ↦ by
      rw [PowersetAlg.toSet_algDollar, PowersetAlg.toSet_algDollar]
      exact symmDiff_maxSet_powersetDollar_subset hXY)
    (fun Z {_ _} hXY ↦ by
      rw [PowersetAlg.toSet_algJoin, PowersetAlg.toSet_algJoin]
      exact symmDiff_maxSet_union_subset hXY)

theorem powersetCongruence_def (I : LowerSet P) {X Y : PowersetAlg P} :
    powersetCongruence I X Y =
      (symmDiff (maxSet X.toSet) (maxSet Y.toSet) ⊆ (I : Set P)) := rfl

@[simp, grind =] theorem powersetCongruence_rel (I : LowerSet P) {X Y : PowersetAlg P} :
    powersetCongruence I X Y ↔
      symmDiff (maxSet X.toSet) (maxSet Y.toSet) ⊆ (I : Set P) := Iff.rfl

/-- `powersetCongruence I` equals the pullback of `lowerSetCongruence I` along
`lowerClosureHom P`. -/
theorem powersetCongruence_eq_comap (I : LowerSet P) :
    powersetCongruence I = (lowerSetCongruence I).comap (lowerClosureHom P) := by
  ext X Y
  simp [powersetCongruence_rel]

/-- At `⊥ : LowerSet P`, `powersetCongruence ⊥` is precisely the kernel congruence of
`lowerClosureHom P`. -/
@[simp, grind =] theorem powersetCongruence_bot :
    powersetCongruence (⊥ : LowerSet P) = Congruence.ker (lowerClosureHom P) := by
  rw [powersetCongruence_eq_comap, lowerSetCongruence_bot, Congruence.ker_def]

@[simp] theorem powersetCongruence_top :
    powersetCongruence (⊤ : LowerSet P) = ⊤ := by
  rw [powersetCongruence_eq_comap, lowerSetCongruence_top, Congruence.comap_top]

variable (P) in
/-- **Upper-interval congruence representation on `PowersetAlg P`**: the congruences on
`PowersetAlg P` lying above `Congruence.ker (lowerClosureHom P)` are canonically order-isomorphic
to `LowerSet P`. -/
def powersetAlgUpperCongrOrderIso :
    {θ : ternaryBinLanguage.Congruence (PowersetAlg P) //
      Congruence.ker (lowerClosureHom P) ≤ θ} ≃o LowerSet P :=
  (Congruence.surjectiveOrderIso (lowerClosureHom P) (lowerClosureHom_surjective P)).trans
    (lowerSetAlgCongrOrderIso P).symm

theorem powersetAlgUpperCongrOrderIso_def
    (θ : {θ : ternaryBinLanguage.Congruence (PowersetAlg P) //
      Congruence.ker (lowerClosureHom P) ≤ θ}) :
    powersetAlgUpperCongrOrderIso P θ =
      zeroIdeal (Congruence.surjectiveOrderIso (lowerClosureHom P)
        (lowerClosureHom_surjective P) θ) := rfl

@[simp, grind =] theorem powersetAlgUpperCongrOrderIso_symm_apply_coe (I : LowerSet P) :
    ((powersetAlgUpperCongrOrderIso P).symm I :
      ternaryBinLanguage.Congruence (PowersetAlg P)) = powersetCongruence I :=
  (powersetCongruence_eq_comap I).symm

end PowersetAlgUpperInterval

section BoolAtomAlgClassification

variable {B D : Type*} [BooleanAlgebra B] [Finite B] [DistribLattice D]

/-- Explicit family of subsets $\theta_A'$ of `BoolAtomAlg m` attached to a set of atoms
`A : Set {b : B // IsAtom b}`:
`{[0, sup A]} ∪ {x ⊔ [0, sup A] | ∃ S ⊆ Aᶜ, x = sup S}`. -/
noncomputable def boolThetaPartition (m : {b : B // IsAtom b} ≃ JoinIrred D)
    (A : Set {b : B // IsAtom b}) : Set (Set (BoolAtomAlg m)) :=
  {BoolAtomAlg.mk '' Set.Iic (A.toFinite.toFinset.sup Subtype.val)} ∪
    {C | ∃ S : Set {b : B // IsAtom b}, S ⊆ Aᶜ ∧
      C = (fun y ↦ (⟨S.toFinite.toFinset.sup Subtype.val ⊔ y⟩ : BoolAtomAlg m)) ''
        Set.Iic (A.toFinite.toFinset.sup Subtype.val)}

theorem boolThetaPartition_def (m : {b : B // IsAtom b} ≃ JoinIrred D)
    (A : Set {b : B // IsAtom b}) :
    boolThetaPartition m A =
      {BoolAtomAlg.mk '' Set.Iic (A.toFinite.toFinset.sup Subtype.val)} ∪
        {C | ∃ S : Set {b : B // IsAtom b}, S ⊆ Aᶜ ∧
          C = (fun y ↦ (⟨S.toFinite.toFinset.sup Subtype.val ⊔ y⟩ : BoolAtomAlg m)) ''
            Set.Iic (A.toFinite.toFinset.sup Subtype.val)} := rfl

private lemma boolThetaPartition_eq_classes_sup_setoid (m : {b : B // IsAtom b} ≃ JoinIrred D)
    (A : Set {b : B // IsAtom b}) :
    boolThetaPartition m A =
      (Setoid.ker fun u : BoolAtomAlg m ↦
        u.val ⊔ A.toFinite.toFinset.sup Subtype.val).classes := by
  let bA : B := A.toFinite.toFinset.sup Subtype.val
  have hbA_eq : (BooleanAlgebra.setAtomOrderIso B).symm A = bA :=
    BooleanAlgebra.setAtomOrderIso_symm_apply A
  have hsetA : BooleanAlgebra.setAtomOrderIso B bA = A := by
    rw [← hbA_eq, OrderIso.apply_symm_apply]
  have hcell : ∀ {S : Set {b : B // IsAtom b}}, S ⊆ Aᶜ →
      ((fun y ↦ (⟨S.toFinite.toFinset.sup Subtype.val ⊔ y⟩ : BoolAtomAlg m)) '' Set.Iic bA) =
        {w : BoolAtomAlg m | w.val ⊔ bA = S.toFinite.toFinset.sup Subtype.val ⊔ bA} := by
    intro S hSA
    let s₀ : B := S.toFinite.toFinset.sup Subtype.val
    have hs₀_eq : (BooleanAlgebra.setAtomOrderIso B).symm S = s₀ :=
      BooleanAlgebra.setAtomOrderIso_symm_apply S
    have hdisj : Disjoint s₀ bA := by
      rw [disjoint_iff, ← (BooleanAlgebra.setAtomOrderIso B).injective.eq_iff,
        (BooleanAlgebra.setAtomOrderIso B).map_inf, (BooleanAlgebra.setAtomOrderIso B).map_bot,
        ← hs₀_eq, OrderIso.apply_symm_apply, hsetA]
      exact Set.Subset.antisymm (fun x ⟨hxS, hxA⟩ ↦ False.elim (hSA hxS hxA)) (Set.empty_subset _)
    ext w
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_ofPred_eq]
    refine ⟨fun ⟨y, hy, hyw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [← hyw]
      change s₀ ⊔ y ⊔ bA = s₀ ⊔ bA
      rw [sup_assoc, sup_of_le_right hy]
    · have hs₀_le : s₀ ≤ w.val := by
        have h1 : s₀ ≤ w.val ⊔ bA := le_sup_left.trans hw.symm.le
        have h2 : s₀ ⊓ bAᶜ ≤ (w.val ⊔ bA) ⊓ bAᶜ := inf_le_inf_right bAᶜ h1
        rw [inf_eq_left.mpr (le_compl_iff_disjoint_right.mpr hdisj), inf_sup_right,
          inf_compl_eq_bot, sup_bot_eq] at h2
        exact h2.trans inf_le_left
      refine ⟨w.val ⊓ bA, inf_le_right, BoolAtomAlg.ext ?_⟩
      change s₀ ⊔ (w.val ⊓ bA) = w.val
      rw [sup_inf_left, sup_of_le_right hs₀_le, ← hw, inf_sup_self]
  ext C
  change C ∈ boolThetaPartition m A ↔
    ∃ z : BoolAtomAlg m, C = {w : BoolAtomAlg m | w.val ⊔ bA = z.val ⊔ bA}
  rw [boolThetaPartition_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  change (C = BoolAtomAlg.mk '' Set.Iic bA ∨
      ∃ S : Set {b : B // IsAtom b}, S ⊆ Aᶜ ∧
        C = (fun y ↦ (⟨S.toFinite.toFinset.sup Subtype.val ⊔ y⟩ : BoolAtomAlg m)) '' Set.Iic bA) ↔
    ∃ z : BoolAtomAlg m, C = {w : BoolAtomAlg m | w.val ⊔ bA = z.val ⊔ bA}
  refine ⟨fun hC ↦ ?_, ?_⟩
  · rcases hC with rfl | ⟨S, hSA, rfl⟩
    · refine ⟨⊥, ?_⟩
      ext w
      simp only [Set.mem_image, Set.mem_Iic, Set.mem_ofPred_eq, BoolAtomAlg.val_bot, bot_sup_eq,
        sup_eq_right]
      exact ⟨fun ⟨y, hy, hyw⟩ ↦ hyw ▸ hy, fun hw ↦ ⟨w.val, hw, rfl⟩⟩
    · exact ⟨⟨S.toFinite.toFinset.sup Subtype.val⟩, hcell hSA⟩
  · rintro ⟨z, rfl⟩
    right
    let S : Set {b : B // IsAtom b} := BooleanAlgebra.setAtomOrderIso B (z.val \ bA)
    have hSA : S ⊆ Aᶜ := by
      intro u hu
      have hu_le : (u : B) ≤ z.val \ bA := (BooleanAlgebra.mem_setAtomOrderIso_iff).mp hu
      intro huA
      have hu_bA : (u : B) ≤ bA := by
        rw [← hsetA, BooleanAlgebra.mem_setAtomOrderIso_iff] at huA
        exact huA
      have hu_compl : (u : B) ≤ bAᶜ := hu_le.trans (sdiff_eq.trans_le inf_le_right)
      exact u.2.ne_bot (le_bot_iff.mp ((le_inf hu_compl hu_bA).trans compl_inf_eq_bot.le))
    have hS_sup : S.toFinite.toFinset.sup Subtype.val = z.val \ bA := by
      rw [← BooleanAlgebra.setAtomOrderIso_symm_apply, OrderIso.symm_apply_apply]
    refine ⟨S, hSA, ?_⟩
    rw [hcell hSA, hS_sup, sdiff_sup_self]

variable [BoundedOrder D] [Finite D] (m : {b : B // IsAtom b} ≃ JoinIrred D)

/-- **Upper-interval congruence representation on `BoolAtomAlg m`**: for any finite bounded
distributive lattice `D` and atom bijection `m`, the congruences on `BoolAtomAlg m` ($E'$) above
`Congruence.ker (quotientHom m)` are canonically order-isomorphic to `D`. -/
noncomputable def boolAtomAlgUpperCongrOrderIso :
    {θ : ternaryBinLanguage.Congruence (BoolAtomAlg m) //
      Congruence.ker (quotientHom m) ≤ θ} ≃o D :=
  (Congruence.surjectiveOrderIso (quotientHom m) (quotientHom_surjective m)).trans
    (distribAlgCongrOrderIso D).symm

theorem boolAtomAlgUpperCongrOrderIso_def
    (θ : {θ : ternaryBinLanguage.Congruence (BoolAtomAlg m) //
      Congruence.ker (quotientHom m) ≤ θ}) :
    boolAtomAlgUpperCongrOrderIso m θ =
      (distribAlgCongrOrderIso D).symm
        (Congruence.surjectiveOrderIso (quotientHom m) (quotientHom_surjective m) θ) := rfl

/-- Inverse characterization of `boolAtomAlgUpperCongrOrderIso m`: the congruence attached to
`a : D` relates `u, v : BoolAtomAlg m` iff
`(quotientHom m u).val ⊔ a = (quotientHom m v).val ⊔ a`. -/
@[simp, grind =] theorem boolAtomAlgUpperCongrOrderIso_symm_rel (a : D) {u v : BoolAtomAlg m} :
    ((boolAtomAlgUpperCongrOrderIso m).symm a :
      ternaryBinLanguage.Congruence (BoolAtomAlg m)) u v ↔
      (quotientHom m u).val ⊔ a = (quotientHom m v).val ⊔ a := by
  change ((Congruence.surjectiveOrderIso (quotientHom m) (quotientHom_surjective m)).symm
      (distribAlgCongrOrderIso D a) : ternaryBinLanguage.Congruence (BoolAtomAlg m)) u v ↔ _
  rw [Congruence.surjectiveOrderIso_symm_apply_coe, Congruence.comap_rel,
    distribAlgCongrOrderIso_rel]

/-- When `D` is complemented, `quotientHom m : BoolAtomAlg m → DistribAlg D` is bijective. -/
theorem quotientHom_bijective_of_complemented [ComplementedLattice D] :
    Function.Bijective (quotientHom m) := by
  refine ⟨fun x y hxy ↦ ?_, quotientHom_surjective m⟩
  have hdisc := complementedLattice_iff_forall_joinIrred_le_imp_eq.mp ‹ComplementedLattice D›
  have hlower : ∀ S : Set (JoinIrred D), (lowerClosure S : Set (JoinIrred D)) = S := by
    intro S
    refine Set.Subset.antisymm (fun u hu ↦ ?_) subset_lowerClosure
    obtain ⟨v, hvS, huv⟩ := mem_lowerClosure.mp hu
    exact hdisc u v huv ▸ hvS
  have hcl : lowerClosure (atomSetOrderIso m x.val) = lowerClosure (atomSetOrderIso m y.val) := by
    rw [← birkhoffOrderIso_val_quotientHom, ← birkhoffOrderIso_val_quotientHom, hxy]
  have hset : atomSetOrderIso m x.val = atomSetOrderIso m y.val := by
    rw [← hlower (atomSetOrderIso m x.val), ← hlower (atomSetOrderIso m y.val), hcl]
  exact BoolAtomAlg.ext ((atomSetOrderIso m).injective hset)

/-- When `D` is complemented, `quotientHom m` upgrades to a `(2, 2, 2)`-algebra isomorphism
`BoolAtomAlg m ≃[ternaryBinLanguage] DistribAlg D`. -/
noncomputable def boolAtomAlgEquivDistribAlgOfComplemented [ComplementedLattice D] :
    BoolAtomAlg m ≃[ternaryBinLanguage] DistribAlg D :=
  mkTernaryEquiv (Equiv.ofBijective (quotientHom m) (quotientHom_bijective_of_complemented m))
    (map_algSharp (quotientHom m))
    (map_algDollar (quotientHom m))
    (map_algJoin (quotientHom m))

theorem boolAtomAlgEquivDistribAlgOfComplemented_def [ComplementedLattice D] :
    (boolAtomAlgEquivDistribAlgOfComplemented m).toEquiv =
      Equiv.ofBijective (quotientHom m) (quotientHom_bijective_of_complemented m) := rfl

@[simp, grind =] theorem boolAtomAlgEquivDistribAlgOfComplemented_apply [ComplementedLattice D]
    (x : BoolAtomAlg m) :
    boolAtomAlgEquivDistribAlgOfComplemented m x = quotientHom m x := rfl

/-- **Boolean-case congruence representation on `BoolAtomAlg m`**: when `[ComplementedLattice D]`
holds, `D` is canonically order-isomorphic to the full congruence lattice of `BoolAtomAlg m`. -/
noncomputable def boolAtomAlgCongrOrderIsoOfComplemented [ComplementedLattice D] :
    D ≃o ternaryBinLanguage.Congruence (BoolAtomAlg m) :=
  (distribAlgCongrOrderIso D).trans
    (congrOrderIso (boolAtomAlgEquivDistribAlgOfComplemented m)).symm

theorem boolAtomAlgCongrOrderIsoOfComplemented_def [ComplementedLattice D] (a : D) :
    boolAtomAlgCongrOrderIsoOfComplemented m a =
      (congrOrderIso (boolAtomAlgEquivDistribAlgOfComplemented m)).symm
        (distribAlgCongrOrderIso D a) := rfl

@[simp, grind =] theorem boolAtomAlgCongrOrderIsoOfComplemented_rel [ComplementedLattice D]
    (a : D) {u v : BoolAtomAlg m} :
    boolAtomAlgCongrOrderIsoOfComplemented m a u v ↔
      (quotientHom m u).val ⊔ a = (quotientHom m v).val ⊔ a := by
  rw [boolAtomAlgCongrOrderIsoOfComplemented_def, congrOrderIso_symm, congrOrderIso_rel,
    Language.Equiv.symm_symm, boolAtomAlgEquivDistribAlgOfComplemented_apply,
    boolAtomAlgEquivDistribAlgOfComplemented_apply, distribAlgCongrOrderIso_rel]

/-- **Repaired Boolean congruence partition theorem**: when `[ComplementedLattice D]` holds, the
congruence partitions of `BoolAtomAlg m` are precisely the partitions `boolThetaPartition m A` as
`A` ranges over `Set {b : B // IsAtom b}`. -/
theorem congruence_classes_boolAtomAlg_eq_range_boolThetaPartition [ComplementedLattice D] :
    {P_part | ∃ θ : ternaryBinLanguage.Congruence (BoolAtomAlg m),
      P_part = θ.toSetoid.classes} = Set.range (boolThetaPartition m) := by
  have hmap_sup : ∀ x y : BoolAtomAlg m,
      quotientHom m (x ⊔ y) = quotientHom m x ⊔ quotientHom m y :=
    fun x y ↦ by rw [← BoolAtomAlg.algJoin_eq_sup, map_algJoin, DistribAlg.algJoin_eq_sup]
  have hbij := quotientHom_bijective_of_complemented m
  have hrel_iff : ∀ u v b : BoolAtomAlg m,
      (u.val ⊔ b.val = v.val ⊔ b.val) ↔
        boolAtomAlgCongrOrderIsoOfComplemented m (quotientHom m b).val u v := by
    intro u v b
    rw [boolAtomAlgCongrOrderIsoOfComplemented_rel,
      ← DistribAlg.val_sup (quotientHom m u) (quotientHom m b),
      ← DistribAlg.val_sup (quotientHom m v) (quotientHom m b),
      ← hmap_sup, ← hmap_sup,
      ← DistribAlg.ext_iff (x := quotientHom m (u ⊔ b)),
      hbij.1.eq_iff, BoolAtomAlg.ext_iff, BoolAtomAlg.val_sup, BoolAtomAlg.val_sup]
  ext P_part
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun ⟨θ, hθ⟩ ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
  · let d : D := (boolAtomAlgCongrOrderIsoOfComplemented m).symm θ
    have hd : boolAtomAlgCongrOrderIsoOfComplemented m d = θ :=
      (boolAtomAlgCongrOrderIsoOfComplemented m).apply_symm_apply θ
    obtain ⟨b₀, hb₀⟩ := hbij.2 ⟨d⟩
    let A : Set {b : B // IsAtom b} := BooleanAlgebra.setAtomOrderIso B b₀.val
    have hA_sup : A.toFinite.toFinset.sup Subtype.val = b₀.val := by
      rw [← BooleanAlgebra.setAtomOrderIso_symm_apply, OrderIso.symm_apply_apply]
    have hval_d : (quotientHom m b₀).val = d := congrArg DistribAlg.val hb₀
    refine ⟨A, ?_⟩
    rw [hθ, boolThetaPartition_eq_classes_sup_setoid, hA_sup, ← hd, ← hval_d]
    congr 1
    ext u v
    exact hrel_iff u v b₀
  · let bA : B := A.toFinite.toFinset.sup Subtype.val
    refine ⟨boolAtomAlgCongrOrderIsoOfComplemented m (quotientHom m ⟨bA⟩).val, ?_⟩
    rw [← hA, boolThetaPartition_eq_classes_sup_setoid]
    congr 1
    ext u v
    exact hrel_iff u v ⟨bA⟩

/-- **Sharp Boolean boundary for `BoolAtomAlg m`**: the congruence lattice of `BoolAtomAlg m` is
order-isomorphic to `D` if and only if `D` is a complemented (hence Boolean) lattice. -/
theorem nonempty_congrOrderIso_boolAtomAlg_iff :
    Nonempty (D ≃o ternaryBinLanguage.Congruence (BoolAtomAlg m)) ↔ ComplementedLattice D := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun _ ↦ ⟨boolAtomAlgCongrOrderIsoOfComplemented m⟩⟩
  have hcard_congr :
      Nat.card (ternaryBinLanguage.Congruence (BoolAtomAlg m)) =
        Nat.card (ternaryBinLanguage.Congruence (DistribAlg D)) :=
    (Nat.card_congr e.symm.toEquiv).trans (Nat.card_congr (distribAlgCongrOrderIso D).toEquiv)
  have hbij : Function.Bijective (quotientHom m) :=
    bijective_of_surjective_of_natCard_congr_eq (quotientHom_surjective m) hcard_congr
  have hcardBD : Nat.card (BoolAtomAlg m) = Nat.card (DistribAlg D) :=
    Nat.card_congr (Equiv.ofBijective (quotientHom m) hbij)
  have hcardD : Nat.card D = 2 ^ Nat.card (JoinIrred D) := by
    calc
      Nat.card D = Nat.card (DistribAlg D) :=
        Nat.card_congr (DistribAlg.orderIso D).symm.toEquiv
      _ = Nat.card (BoolAtomAlg m) := hcardBD.symm
      _ = Nat.card B := Nat.card_congr (BoolAtomAlg.orderIso m).toEquiv
      _ = 2 ^ Nat.card {b : B // IsAtom b} := BooleanAlgebra.natCard_eq_two_pow_natCard_atoms B
      _ = 2 ^ Nat.card (JoinIrred D) := by rw [Nat.card_congr m]
  exact complementedLattice_iff_natCard_eq_two_pow.mpr hcardD

end BoolAtomAlgClassification

end PowersetAndBoolAtomCongruences

/-! ### Concrete counterexamples on `Fin 3` and `Bool × Bool` -/

section Fin3Counterexamples

private lemma not_supIrred_zero_fin3 : ¬ SupIrred (0 : Fin 3) := by
  rw [supIrred_iff_not_isMin, not_not]
  exact fun b _ ↦ Fin.zero_le b

/-- On the three-element chain `Fin 3`, the middle element `1` is join-irreducible. -/
theorem supIrred_one_fin3 : SupIrred (1 : Fin 3) := by
  rw [supIrred_iff_not_isMin]
  intro h
  have h0 := h (Fin.zero_le 1)
  revert h0
  decide

/-- `(true, false)` is an atom of the four-element Boolean algebra `Bool × Bool`. -/
theorem isAtom_true_false_boolProd : IsAtom ((true, false) : Bool × Bool) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_ | _, _ | _⟩ h
  · rfl
  · exact nomatch h.le.2
  · exact False.elim (lt_irrefl _ h)
  · exact nomatch h.le.2

/-- `(false, true)` is an atom of the four-element Boolean algebra `Bool × Bool`. -/
theorem isAtom_false_true_boolProd : IsAtom ((false, true) : Bool × Bool) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_ | _, _ | _⟩ h
  · rfl
  · exact False.elim (lt_irrefl _ h)
  · exact nomatch h.le.1
  · exact nomatch h.le.1

/-- First atom `(true, false)` of `Bool × Bool`, mapped by `fin3AtomEquiv` to `1 : Fin 3`. -/
def fin3AtomOne : {b : Bool × Bool // IsAtom b} := ⟨(true, false), isAtom_true_false_boolProd⟩

/-- Second atom `(false, true)` of `Bool × Bool`, mapped by `fin3AtomEquiv` to `2 : Fin 3`. -/
def fin3AtomTwo : {b : Bool × Bool // IsAtom b} := ⟨(false, true), isAtom_false_true_boolProd⟩

theorem fin3AtomOne_def : (fin3AtomOne : Bool × Bool) = (true, false) := rfl
theorem fin3AtomTwo_def : (fin3AtomTwo : Bool × Bool) = (false, true) := rfl

/-- Explicit bijection between the two atoms of `Bool × Bool` and the two join-irreducible elements
`1, 2` of `Fin 3`. -/
def fin3AtomEquiv : {b : Bool × Bool // IsAtom b} ≃ JoinIrred (Fin 3) where
  toFun a := if a.1.1 then ⟨1, supIrred_one_fin3⟩ else ⟨2, supIrred_two_fin3⟩
  invFun u := if u.1 = 1 then fin3AtomOne else fin3AtomTwo
  left_inv := by
    rintro ⟨⟨_ | _, _ | _⟩, ha⟩
    · exact False.elim (ha.1 rfl)
    · rfl
    · rfl
    · have hlt : ((true, false) : Bool × Bool) < (true, true) :=
        lt_of_le_of_ne ⟨le_rfl, Bool.false_le true⟩
          fun h ↦ by cases congrArg Prod.snd h
      cases congrArg Prod.fst (ha.2 (true, false) hlt)
  right_inv := by
    rintro ⟨⟨i, hi⟩, hu⟩
    rcases i with _ | _ | _ | i
    · exact False.elim (not_supIrred_zero_fin3 hu)
    · rfl
    · rfl
    · omega

theorem fin3AtomEquiv_def (a : {b : Bool × Bool // IsAtom b}) :
    fin3AtomEquiv a = if a.1.1 then ⟨1, supIrred_one_fin3⟩ else ⟨2, supIrred_two_fin3⟩ := rfl

@[simp, grind =] theorem fin3AtomEquiv_fin3AtomOne :
    fin3AtomEquiv fin3AtomOne = ⟨1, supIrred_one_fin3⟩ := rfl

@[simp, grind =] theorem fin3AtomEquiv_fin3AtomTwo :
    fin3AtomEquiv fin3AtomTwo = ⟨2, supIrred_two_fin3⟩ := rfl

/-- **Concrete refutation of $D \cong \mathrm{Con}\, E'$ on `Fin 3`**: there is no order
isomorphism between `Fin 3` and `ternaryBinLanguage.Congruence (BoolAtomAlg fin3AtomEquiv)`. -/
theorem isEmpty_congrOrderIso_boolAtomAlg_fin3 :
    IsEmpty (Fin 3 ≃o ternaryBinLanguage.Congruence (BoolAtomAlg fin3AtomEquiv)) := by
  refine ⟨fun e ↦ ?_⟩
  have hcompl : ComplementedLattice (Fin 3) :=
    (nonempty_congrOrderIso_boolAtomAlg_iff fin3AtomEquiv).mp ⟨e⟩
  have hdisc := complementedLattice_iff_forall_joinIrred_le_imp_eq.mp hcompl
  have h12 : (⟨1, supIrred_one_fin3⟩ : JoinIrred (Fin 3)) ≤ ⟨2, supIrred_two_fin3⟩ := by decide
  have heq : (1 : Fin 3) = 2 := congrArg Subtype.val (hdisc _ _ h12)
  revert heq
  decide

/-- **Operation-independent obstruction on `Fin 3` and `Bool × Bool`**: there do not exist any
`(2, 2, 2)`-algebra structures on `Fin 3` and `Bool × Bool` admitting a surjective homomorphism
`f : (Bool × Bool) →[ternaryBinLanguage] Fin 3` such that both congruence lattices are
order-isomorphic to `Fin 3`. -/
theorem not_exists_algebras_congrIso_fin3_boolProd :
    ¬ ∃ (_ : ternaryBinLanguage.Structure (Fin 3))
        (_ : ternaryBinLanguage.Structure (Bool × Bool))
        (f : (Bool × Bool) →[ternaryBinLanguage] Fin 3),
        Function.Surjective f ∧
          Nonempty (Fin 3 ≃o ternaryBinLanguage.Congruence (Fin 3)) ∧
          Nonempty (Fin 3 ≃o ternaryBinLanguage.Congruence (Bool × Bool)) := by
  rintro ⟨instD, instB, f, hf, ⟨eD⟩, ⟨eB⟩⟩
  have hcard_congr :
      Nat.card (ternaryBinLanguage.Congruence (Bool × Bool)) =
        Nat.card (ternaryBinLanguage.Congruence (Fin 3)) :=
    (Nat.card_congr eB.symm.toEquiv).trans (Nat.card_congr eD.toEquiv)
  have hbij : Function.Bijective f :=
    bijective_of_surjective_of_natCard_congr_eq hf hcard_congr
  have hcard : Nat.card (Bool × Bool) = Nat.card (Fin 3) :=
    Nat.card_congr (Equiv.ofBijective f hbij)
  have hB : Nat.card (Bool × Bool) = 4 := by simp
  have hD : Nat.card (Fin 3) = 3 := by simp
  omega

/-- **Concrete refutation of the Boolean partition formula on `BoolAtomAlg fin3AtomEquiv`**: for
the atom `fin3AtomTwo` corresponding to `2 : Fin 3`, `boolThetaPartition fin3AtomEquiv
{fin3AtomTwo}` is not the set of equivalence classes of any congruence on
`BoolAtomAlg fin3AtomEquiv`. -/
theorem boolThetaPartition_not_congruence_fin3
    (θ : ternaryBinLanguage.Congruence (BoolAtomAlg fin3AtomEquiv)) :
    boolThetaPartition fin3AtomEquiv {fin3AtomTwo} ≠ θ.toSetoid.classes := by
  intro hEq
  let s_sup := Setoid.ker fun u : BoolAtomAlg fin3AtomEquiv ↦
    u.val ⊔ ({fin3AtomTwo} : Set {b : Bool × Bool // IsAtom b}).toFinite.toFinset.sup Subtype.val
  have hsetoid : s_sup = θ.toSetoid :=
    Setoid.classes_inj.mpr ((boolThetaPartition_eq_classes_sup_setoid fin3AtomEquiv
      {fin3AtomTwo}).symm.trans hEq)
  have hbA :
      ({fin3AtomTwo} : Set {b : Bool × Bool // IsAtom b}).toFinite.toFinset.sup Subtype.val =
        fin3AtomTwo.1 := by
    rw [← BooleanAlgebra.setAtomOrderIso_symm_apply]
    apply (BooleanAlgebra.setAtomOrderIso (Bool × Bool)).injective
    rw [OrderIso.apply_symm_apply]
    ext a
    rw [Set.mem_singleton_iff, BooleanAlgebra.mem_setAtomOrderIso_iff]
    exact ⟨fun h ↦ h ▸ le_rfl,
      fun h ↦ Subtype.ext ((fin3AtomTwo.2.le_iff_eq a.2.ne_bot).mp h)⟩
  have htwo_bot : θ ⟨fin3AtomTwo.1⟩ ⊥ := by
    rw [← Congruence.toSetoid_rel, ← hsetoid]
    change fin3AtomTwo.1 ⊔ _ = (⊥ : Bool × Bool) ⊔ _
    rw [hbA, sup_idem, bot_sup_eq]
  have hdollar : algDollar (⟨fin3AtomTwo.1⟩ : BoolAtomAlg fin3AtomEquiv) ⟨fin3AtomOne.1⟩ =
      ⟨fin3AtomOne.1⟩ := by
    apply BoolAtomAlg.ext
    rw [BoolAtomAlg.val_algDollar]
    apply (atomSetOrderIso fin3AtomEquiv).injective
    rw [atomSetOrderIso_boolDollarOp, atomSetOrderIso_coe_atom, atomSetOrderIso_coe_atom,
      fin3AtomEquiv_fin3AtomTwo, fin3AtomEquiv_fin3AtomOne]
    apply powersetDollar_singleton_right_of_mem_lowerClosure
    rw [mem_lowerClosure]
    exact ⟨⟨2, supIrred_two_fin3⟩, Set.mem_singleton _, by decide⟩
  have hdollar_bot : algDollar (⊥ : BoolAtomAlg fin3AtomEquiv) ⟨fin3AtomOne.1⟩ = ⊥ :=
    BoolAtomAlg.ext (by rw [BoolAtomAlg.val_algDollar, BoolAtomAlg.val_bot, boolDollarOp_bot_left])
  have hone_bot : θ ⟨fin3AtomOne.1⟩ ⊥ := by
    have hcongr := congr_algDollar θ htwo_bot (θ.refl ⟨fin3AtomOne.1⟩)
    rwa [hdollar, hdollar_bot] at hcongr
  have hone_sup : s_sup ⟨fin3AtomOne.1⟩ ⊥ := by
    rw [hsetoid]
    exact hone_bot
  change fin3AtomOne.1 ⊔ _ = (⊥ : Bool × Bool) ⊔ _ at hone_sup
  rw [hbA, fin3AtomOne_def, fin3AtomTwo_def] at hone_sup
  revert hone_sup
  decide

/-- On `BoolAtomAlg fin3AtomEquiv`, the set of congruence partitions is strictly different from
`Set.range (boolThetaPartition fin3AtomEquiv)`. -/
theorem congruence_classes_boolAtomAlg_ne_range_boolThetaPartition_fin3 :
    {P_part | ∃ θ : ternaryBinLanguage.Congruence (BoolAtomAlg fin3AtomEquiv),
      P_part = θ.toSetoid.classes} ≠ Set.range (boolThetaPartition fin3AtomEquiv) := by
  intro hEq
  have hmem : boolThetaPartition fin3AtomEquiv {fin3AtomTwo} ∈
      Set.range (boolThetaPartition fin3AtomEquiv) := ⟨{fin3AtomTwo}, rfl⟩
  rw [← hEq, Set.mem_ofPred_eq] at hmem
  obtain ⟨θ, hθ⟩ := hmem
  exact boolThetaPartition_not_congruence_fin3 θ hθ

end Fin3Counterexamples

end Papers.arxiv_1409_5920
