module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Hom.Basic

public import Mathlib.Basic.Nontrivial.Defs

/-!
# Realizability Lattices, Push Maps, and Abstract Krivine Structures (`arXiv:1410.5034v1`)

This module formalizes Streicher's abstract Krivine realizability framework as presented in
Section 2 of Walter Ferrer Santos, Jonas Frey, Mauricio Guillermo, Octavio Malherbe, and Alexandre
Miquel, *Ordered combinatory algebras and realizability* (`main.tex`,
`arXiv:1410.5034v1`).

## Main declarations

- **Realizability lattices and orthogonality**: `RealizabilityLattice`,
  `RealizabilityLattice.orth`, `RealizabilityLattice.orthSet`, `RealizabilityLattice.rightOrth`,
  `RealizabilityLattice.leftOrth`, `RealizabilityLattice.ClosedTermSet`,
  `RealizabilityLattice.ClosedStackSet`, `RealizabilityLattice.closeTerm`,
  `RealizabilityLattice.closeStack`, `RealizabilityLattice.closedOrderIso`.
- **Push maps and binary operations**: `PushRealizabilityLattice`,
  `PushRealizabilityLattice.rightConductor`, `PushRealizabilityLattice.pushSet`,
  `PushRealizabilityLattice.pushSet_subset_iff`, `PushRealizabilityLattice.circRaw`,
  `PushRealizabilityLattice.circClosed`, `PushRealizabilityLattice.impRaw`,
  `PushRealizabilityLattice.impClosed`, `PushRealizabilityLattice.half_adjunction`,
  `PushRealizabilityLattice.le_circClosed_impClosed`.
- **Abstract Krivine structures and combinators**: `AbstractKrivineStructure`,
  `AbstractKrivineStructure.termImp`, `AbstractKrivineStructure.diamond`,
  `AbstractKrivineStructure.iComb`, `AbstractKrivineStructure.bComb`,
  `AbstractKrivineStructure.eComb`, `AbstractKrivineStructure.adjunctor`,
  `AbstractKrivineStructure.circClosed_le_diamond_iff`,
  `AbstractKrivineStructure.circClosed_le_diamond`, `AbstractKrivineStructure.SatisfiesSEta`,
  `AbstractKrivineStructure.adjunctionConverse`, `AbstractKrivineStructure.boolModel`.

## Source correspondence

- `main.tex` (`arXiv:1410.5034v1`), Section 2:
  - Subsection 2.1 (Definition 2.1, Remark 2.2): `RealizabilityLattice`,
    `RealizabilityLattice.orth`, `RealizabilityLattice.orthSet`, `RealizabilityLattice.rightOrth`,
    `RealizabilityLattice.leftOrth`, `RealizabilityLattice.ClosedTermSet`,
    `RealizabilityLattice.ClosedStackSet`, `RealizabilityLattice.closeTerm`,
    `RealizabilityLattice.closeStack`, `RealizabilityLattice.closedOrderIso`.
  - Subsection 2.2 (Definition 2.3, Remark 2.4, Definition 2.5, Theorem 2.6):
    `PushRealizabilityLattice`, `PushRealizabilityLattice.rightConductor`,
    `PushRealizabilityLattice.pushSet`, `PushRealizabilityLattice.pushSet_subset_iff`,
    `PushRealizabilityLattice.circRaw`, `PushRealizabilityLattice.circClosed`,
    `PushRealizabilityLattice.impRaw`, `PushRealizabilityLattice.impClosed`,
    `PushRealizabilityLattice.half_adjunction`,
    `PushRealizabilityLattice.le_circClosed_impClosed`.
  - Subsection 2.3 (Definition 2.7, Definition 2.8, Lemma 2.9, Lemma 2.10, Lemma 2.12,
    Theorem 2.13, Definition 2.14):
    `AbstractKrivineStructure`, `AbstractKrivineStructure.termImp`,
    `AbstractKrivineStructure.diamond`, `AbstractKrivineStructure.iComb`,
    `AbstractKrivineStructure.bComb`, `AbstractKrivineStructure.eComb`,
    `AbstractKrivineStructure.circClosed_le_diamond_iff`,
    `AbstractKrivineStructure.circClosed_le_diamond`, `AbstractKrivineStructure.SatisfiesSEta`,
    `AbstractKrivineStructure.adjunctionConverse`, `AbstractKrivineStructure.adjunctor`,
    `AbstractKrivineStructure.boolModel`.
-/

@[expose] public section

namespace Papers.arxiv_1410_5034

/-! ### Realizability lattices -/

/-- A realizability lattice consists of a type of terms, a type of stacks, and a pole relation
between terms and stacks. -/
structure RealizabilityLattice.{u, v} where
  /-- The type of terms. -/
  Term : Type u
  /-- The type of stacks. -/
  Stack : Type v
  /-- The pole relation on processes `Term × Stack`. -/
  pole : Set (Term × Stack)

namespace RealizabilityLattice

section Orthogonality

variable (R : RealizabilityLattice)

/-- The orthogonality relation `t ⊥ π` between a term and a stack, holding when `(t, π)` belongs
to the pole. -/
def orth (t : R.Term) (π : R.Stack) : Prop := (t, π) ∈ R.pole

theorem orth_def (t : R.Term) (π : R.Stack) : R.orth t π = ((t, π) ∈ R.pole) := rfl

theorem orth_iff_mem_pole (t : R.Term) (π : R.Stack) : R.orth t π ↔ (t, π) ∈ R.pole := Iff.rfl

/-- A term `t` realizes a set of stacks `P` (`t ⊥ P`) if it is orthogonal to every stack in `P`. -/
def orthSet (t : R.Term) (P : Set R.Stack) : Prop := ∀ π ∈ P, R.orth t π

theorem orthSet_def (t : R.Term) (P : Set R.Stack) :
    R.orthSet t P = (∀ π ∈ P, R.orth t π) := rfl

@[simp, grind =]
theorem orthSet_iff (t : R.Term) (P : Set R.Stack) :
    R.orthSet t P ↔ ∀ π ∈ P, R.orth t π := Iff.rfl

/-- The right orthogonal `L⊥` of a set of terms `L`, consisting of all stacks orthogonal to every
term in `L`. -/
def rightOrth (L : Set R.Term) : Set R.Stack := {π | ∀ t ∈ L, R.orth t π}

theorem rightOrth_def (L : Set R.Term) : R.rightOrth L = {π | ∀ t ∈ L, R.orth t π} := rfl

@[simp, grind =]
theorem mem_rightOrth_iff {L : Set R.Term} {π : R.Stack} :
    π ∈ R.rightOrth L ↔ ∀ t ∈ L, R.orth t π := Iff.rfl

/-- The left orthogonal `⊥P` of a set of stacks `P`, consisting of all terms orthogonal to every
stack in `P`. -/
def leftOrth (P : Set R.Stack) : Set R.Term := {t | ∀ π ∈ P, R.orth t π}

theorem leftOrth_def (P : Set R.Stack) : R.leftOrth P = {t | ∀ π ∈ P, R.orth t π} := rfl

@[simp, grind =]
theorem mem_leftOrth_iff {P : Set R.Stack} {t : R.Term} :
    t ∈ R.leftOrth P ↔ ∀ π ∈ P, R.orth t π := Iff.rfl

/-- A term `t` realizes `P` if and only if `t` belongs to the left orthogonal of `P`. -/
theorem orthSet_iff_mem_leftOrth {t : R.Term} {P : Set R.Stack} :
    R.orthSet t P ↔ t ∈ R.leftOrth P := Iff.rfl

/-- Galois connection equivalence between `P ⊆ L⊥` and `L ⊆ ⊥P`. -/
theorem subset_rightOrth_iff_subset_leftOrth {L : Set R.Term} {P : Set R.Stack} :
    P ⊆ R.rightOrth L ↔ L ⊆ R.leftOrth P :=
  ⟨fun h _ ht _ hπ ↦ h hπ _ ht, fun h _ hπ _ ht ↦ h ht _ hπ⟩

/-- If `t` realizes `Q` and `P ⊆ Q`, then `t` realizes `P`. -/
theorem orthSet_mono {t : R.Term} {P Q : Set R.Stack} (hPQ : P ⊆ Q) (ht : R.orthSet t Q) :
    R.orthSet t P :=
  fun _ hπ ↦ ht _ (hPQ hπ)

theorem orthSet_empty (t : R.Term) : R.orthSet t ∅ :=
  fun _ hπ ↦ False.elim hπ

theorem orthSet_singleton (t : R.Term) (π : R.Stack) : R.orthSet t {π} ↔ R.orth t π := by
  simp

@[simp]
theorem rightOrth_empty : R.rightOrth ∅ = Set.univ := by
  ext π
  simp

@[simp]
theorem leftOrth_empty : R.leftOrth ∅ = Set.univ := by
  ext t
  simp

theorem mem_rightOrth_singleton {t : R.Term} {π : R.Stack} :
    π ∈ R.rightOrth {t} ↔ R.orth t π := by
  simp

theorem mem_leftOrth_singleton {t : R.Term} {π : R.Stack} :
    t ∈ R.leftOrth {π} ↔ R.orth t π := by
  simp

/-- The right orthogonal map `L ↦ L⊥` is antitone with respect to set inclusion. -/
theorem rightOrth_anti : Antitone R.rightOrth :=
  fun _ _ h _ hπ _ ht ↦ hπ _ (h ht)

/-- The left orthogonal map `P ↦ ⊥P` is antitone with respect to set inclusion. -/
theorem leftOrth_anti : Antitone R.leftOrth :=
  fun _ _ h _ ht _ hπ ↦ ht _ (h hπ)

/-- The union of left orthogonals of a family of stack sets is contained in the left orthogonal
of their intersection. -/
theorem leftOrth_iInter_superset {ι : Sort*} (P : ι → Set R.Stack) :
    ⋃ i, R.leftOrth (P i) ⊆ R.leftOrth (⋂ i, P i) := by
  refine Set.iUnion_subset fun i ↦ R.leftOrth_anti ?_
  exact Set.iInter_subset P i

/-- The left orthogonal of an indexed union of stack sets equals the intersection of their left
orthogonals. -/
@[simp, grind =]
theorem leftOrth_iUnion {ι : Sort*} (P : ι → Set R.Stack) :
    R.leftOrth (⋃ i, P i) = ⋂ i, R.leftOrth (P i) := by
  ext t
  simp only [mem_leftOrth_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i π hπ ↦ h π i hπ, fun h π i hπ ↦ h i π hπ⟩

/-- The union of right orthogonals of a family of term sets is contained in the right orthogonal
of their intersection. -/
theorem rightOrth_iInter_superset {ι : Sort*} (L : ι → Set R.Term) :
    ⋃ i, R.rightOrth (L i) ⊆ R.rightOrth (⋂ i, L i) := by
  refine Set.iUnion_subset fun i ↦ R.rightOrth_anti ?_
  exact Set.iInter_subset L i

/-- The right orthogonal of an indexed union of term sets equals the intersection of their right
orthogonals. -/
@[simp, grind =]
theorem rightOrth_iUnion {ι : Sort*} (L : ι → Set R.Term) :
    R.rightOrth (⋃ i, L i) = ⋂ i, R.rightOrth (L i) := by
  ext π
  simp only [mem_rightOrth_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i t ht ↦ h t i ht, fun h t i ht ↦ h i t ht⟩

@[simp]
theorem leftOrth_union (P Q : Set R.Stack) :
    R.leftOrth (P ∪ Q) = R.leftOrth P ∩ R.leftOrth Q := by
  ext t
  simp only [mem_leftOrth_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun π hπ ↦ h π (.inl hπ), fun π hπ ↦ h π (.inr hπ)⟩,
    fun ⟨hP, hQ⟩ π hπ ↦ hπ.elim (hP π) (hQ π)⟩

@[simp]
theorem rightOrth_union (L M : Set R.Term) :
    R.rightOrth (L ∪ M) = R.rightOrth L ∩ R.rightOrth M := by
  ext π
  simp only [mem_rightOrth_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun t ht ↦ h t (.inl ht), fun t ht ↦ h t (.inr ht)⟩,
    fun ⟨hL, hM⟩ t ht ↦ ht.elim (hL t) (hM t)⟩

/-- Left orthogonal of a bounded union of stack sets equals the bounded intersection of their
left orthogonals. -/
theorem leftOrth_biUnion {ι : Type*} (s : Set ι) (P : ι → Set R.Stack) :
    R.leftOrth (⋃ i ∈ s, P i) = ⋂ i ∈ s, R.leftOrth (P i) := by
  ext t
  simp

/-- Right orthogonal of a bounded union of term sets equals the bounded intersection of their
right orthogonals. -/
theorem rightOrth_biUnion {ι : Type*} (s : Set ι) (L : ι → Set R.Term) :
    R.rightOrth (⋃ i ∈ s, L i) = ⋂ i ∈ s, R.rightOrth (L i) := by
  ext π
  simp

/-- Every set of terms is contained in its double orthogonal `⊥(L⊥)`. -/
theorem subset_leftOrth_rightOrth (L : Set R.Term) :
    L ⊆ R.leftOrth (R.rightOrth L) :=
  R.subset_rightOrth_iff_subset_leftOrth.1 Set.Subset.rfl

/-- Every set of stacks is contained in its double orthogonal `(⊥P)⊥`. -/
theorem subset_rightOrth_leftOrth (P : Set R.Stack) :
    P ⊆ R.rightOrth (R.leftOrth P) :=
  R.subset_rightOrth_iff_subset_leftOrth.2 Set.Subset.rfl

/-- Taking orthogonals three times on a set of terms agrees with taking the right orthogonal
once: `(⊥(L⊥))⊥ = L⊥`. -/
@[simp, grind =]
theorem rightOrth_leftOrth_rightOrth (L : Set R.Term) :
    R.rightOrth (R.leftOrth (R.rightOrth L)) = R.rightOrth L :=
  Set.Subset.antisymm (R.rightOrth_anti (R.subset_leftOrth_rightOrth L))
    (R.subset_rightOrth_leftOrth (R.rightOrth L))

/-- Taking orthogonals three times on a set of stacks agrees with taking the left orthogonal
once: `⊥((⊥P)⊥) = ⊥P`. -/
@[simp, grind =]
theorem leftOrth_rightOrth_leftOrth (P : Set R.Stack) :
    R.leftOrth (R.rightOrth (R.leftOrth P)) = R.leftOrth P :=
  Set.Subset.antisymm (R.leftOrth_anti (R.subset_rightOrth_leftOrth P))
    (R.subset_leftOrth_rightOrth (R.leftOrth P))

/-- The double orthogonal operator `L ↦ ⊥(L⊥)` on term sets is monotone. -/
theorem leftOrth_rightOrth_mono : Monotone (fun L ↦ R.leftOrth (R.rightOrth L)) :=
  fun _ _ h ↦ R.leftOrth_anti (R.rightOrth_anti h)

/-- The double orthogonal operator `P ↦ (⊥P)⊥` on stack sets is monotone. -/
theorem rightOrth_leftOrth_mono : Monotone (fun P ↦ R.rightOrth (R.leftOrth P)) :=
  fun _ _ h ↦ R.rightOrth_anti (R.leftOrth_anti h)

end Orthogonality

section ClosedSets

variable {R : RealizabilityLattice}

/-- A closed set of terms (`L ∈ P_⊥(Λ)`), i.e. a subset of `R.Term` equal to its double
orthogonal `⊥(L⊥)`. -/
@[ext]
structure ClosedTermSet (R : RealizabilityLattice) where
  /-- The underlying set of terms. -/
  carrier : Set R.Term
  /-- The double orthogonal of `carrier` equals `carrier`. -/
  biorth_eq : R.leftOrth (R.rightOrth carrier) = carrier

namespace ClosedTermSet

/-- `SetLike` instance viewing a `ClosedTermSet` as a subset of `R.Term`. -/
instance instSetLike : SetLike R.ClosedTermSet R.Term where
  coe := carrier
  coe_injective _ _ h := ClosedTermSet.ext h

/-- Inclusion order on `ClosedTermSet`. -/
instance instPartialOrder : PartialOrder R.ClosedTermSet := .ofSetLike R.ClosedTermSet

@[simp]
theorem mem_carrier {L : R.ClosedTermSet} {t : R.Term} :
    t ∈ L.carrier ↔ t ∈ (L : Set R.Term) := Iff.rfl

theorem le_iff_subset {L M : R.ClosedTermSet} : L ≤ M ↔ (L : Set R.Term) ⊆ M := Iff.rfl

@[simp, grind =]
theorem leftOrth_rightOrth_coe (L : R.ClosedTermSet) :
    R.leftOrth (R.rightOrth (L : Set R.Term)) = L := L.biorth_eq

/-- Closed sets of terms form a complete lattice under set inclusion, with meets given by
intersection and joins given by the double orthogonal of the union. -/
instance instCompleteLattice : CompleteLattice R.ClosedTermSet where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := le_refl
  le_trans := @le_trans _ _
  le_antisymm := @le_antisymm _ _
  lt_iff_le_not_ge := @lt_iff_le_not_ge _ _
  sup L M :=
    { carrier := R.leftOrth (R.rightOrth ((L : Set R.Term) ∪ M))
      biorth_eq := R.leftOrth_rightOrth_leftOrth _ }
  le_sup_left L M := Set.Subset.trans Set.subset_union_left (R.subset_leftOrth_rightOrth _)
  le_sup_right L M := Set.Subset.trans Set.subset_union_right (R.subset_leftOrth_rightOrth _)
  sup_le L M N hL hM := by
    rw [le_iff_subset]
    change R.leftOrth (R.rightOrth ((L : Set R.Term) ∪ M)) ⊆ N
    rw [← leftOrth_rightOrth_coe N]
    exact R.leftOrth_rightOrth_mono (Set.union_subset hL hM)
  inf L M :=
    { carrier := (L : Set R.Term) ∩ M
      biorth_eq := by
        have hEq : (L : Set R.Term) ∩ M = R.leftOrth (R.rightOrth L ∪ R.rightOrth M) := by
          rw [R.leftOrth_union, leftOrth_rightOrth_coe L, leftOrth_rightOrth_coe M]
        rw [hEq, R.leftOrth_rightOrth_leftOrth] }
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ hL hM := Set.subset_inter hL hM
  sSup S :=
    { carrier := R.leftOrth (R.rightOrth (⋃ L ∈ S, (L : Set R.Term)))
      biorth_eq := R.leftOrth_rightOrth_leftOrth _ }
  isLUB_sSup S :=
    ⟨fun L hL ↦ Set.Subset.trans (Set.subset_biUnion_of_mem hL) (R.subset_leftOrth_rightOrth _),
     fun M hM ↦ by
      rw [le_iff_subset]
      change R.leftOrth (R.rightOrth (⋃ L ∈ S, (L : Set R.Term))) ⊆ M
      rw [← leftOrth_rightOrth_coe M]
      exact R.leftOrth_rightOrth_mono (Set.iUnion₂_subset hM)⟩
  sInf S :=
    { carrier := ⋂ L ∈ S, (L : Set R.Term)
      biorth_eq := by
        have hEq : (⋂ L ∈ S, (L : Set R.Term)) =
            R.leftOrth (⋃ L ∈ S, R.rightOrth (L : Set R.Term)) := by
          rw [R.leftOrth_biUnion]
          refine Set.iInter₂_congr fun L _ ↦ (leftOrth_rightOrth_coe L).symm
        rw [hEq, R.leftOrth_rightOrth_leftOrth] }
  isGLB_sInf S := ⟨fun _ hL ↦ Set.biInter_subset_of_mem hL, fun _ hL ↦ Set.subset_iInter₂ hL⟩
  top :=
    { carrier := Set.univ
      biorth_eq := Set.eq_univ_of_univ_subset (R.subset_leftOrth_rightOrth Set.univ) }
  le_top _ _ _ := Set.mem_univ _
  bot :=
    { carrier := R.leftOrth Set.univ
      biorth_eq := R.leftOrth_rightOrth_leftOrth Set.univ }
  bot_le L := by
    rw [le_iff_subset]
    change R.leftOrth Set.univ ⊆ L
    rw [← leftOrth_rightOrth_coe L]
    exact R.leftOrth_anti (Set.subset_univ _)

/-- Carrier of the supremum in `ClosedTermSet`. -/
theorem sSup_carrier (S : Set R.ClosedTermSet) :
    (sSup S).carrier = R.leftOrth (R.rightOrth (⋃ L ∈ S, (L : Set R.Term))) := rfl

/-- Carrier of the infimum in `ClosedTermSet`. -/
theorem sInf_carrier (S : Set R.ClosedTermSet) :
    (sInf S).carrier = ⋂ L ∈ S, (L : Set R.Term) := rfl

/-- Carrier of the bottom element in `ClosedTermSet`. -/
theorem bot_carrier : (⊥ : R.ClosedTermSet).carrier = R.leftOrth Set.univ := rfl

/-- Carrier of the top element in `ClosedTermSet`. -/
theorem top_carrier : (⊤ : R.ClosedTermSet).carrier = Set.univ := rfl

@[simp, grind =]
theorem coe_sSup (S : Set R.ClosedTermSet) :
    ((sSup S : R.ClosedTermSet) : Set R.Term) =
      R.leftOrth (R.rightOrth (⋃ L ∈ S, (L : Set R.Term))) := rfl

@[simp, grind =]
theorem coe_sInf (S : Set R.ClosedTermSet) :
    ((sInf S : R.ClosedTermSet) : Set R.Term) = ⋂ L ∈ S, (L : Set R.Term) := rfl

@[simp, grind =]
theorem coe_bot : ((⊥ : R.ClosedTermSet) : Set R.Term) = R.leftOrth Set.univ := rfl

@[simp, grind =]
theorem coe_top : ((⊤ : R.ClosedTermSet) : Set R.Term) = Set.univ := rfl

@[simp, grind =]
theorem coe_inf (L M : R.ClosedTermSet) :
    ((L ⊓ M : R.ClosedTermSet) : Set R.Term) = (L : Set R.Term) ∩ M := rfl

@[simp, grind =]
theorem coe_sup (L M : R.ClosedTermSet) :
    ((L ⊔ M : R.ClosedTermSet) : Set R.Term) =
      R.leftOrth (R.rightOrth ((L : Set R.Term) ∪ M)) := rfl

end ClosedTermSet

/-- A closed set of stacks (`P ∈ P_⊥(Π)`), i.e. a subset of `R.Stack` equal to its double
orthogonal `(⊥P)⊥`. -/
@[ext]
structure ClosedStackSet (R : RealizabilityLattice) where
  /-- The underlying set of stacks. -/
  carrier : Set R.Stack
  /-- The double orthogonal of `carrier` equals `carrier`. -/
  biorth_eq : R.rightOrth (R.leftOrth carrier) = carrier

namespace ClosedStackSet

/-- `SetLike` instance viewing a `ClosedStackSet` as a subset of `R.Stack`. -/
instance instSetLike : SetLike R.ClosedStackSet R.Stack where
  coe := carrier
  coe_injective _ _ h := ClosedStackSet.ext h

/-- Inclusion order on `ClosedStackSet`. -/
instance instPartialOrder : PartialOrder R.ClosedStackSet := .ofSetLike R.ClosedStackSet

@[simp]
theorem mem_carrier {P : R.ClosedStackSet} {π : R.Stack} :
    π ∈ P.carrier ↔ π ∈ (P : Set R.Stack) := Iff.rfl

theorem le_iff_subset {P Q : R.ClosedStackSet} : P ≤ Q ↔ (P : Set R.Stack) ⊆ Q := Iff.rfl

@[simp, grind =]
theorem rightOrth_leftOrth_coe (P : R.ClosedStackSet) :
    R.rightOrth (R.leftOrth (P : Set R.Stack)) = P := P.biorth_eq

/-- Closed sets of stacks form a complete lattice under set inclusion, with meets given by
intersection and joins given by the double orthogonal of the union. -/
instance instCompleteLattice : CompleteLattice R.ClosedStackSet where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := le_refl
  le_trans := @le_trans _ _
  le_antisymm := @le_antisymm _ _
  lt_iff_le_not_ge := @lt_iff_le_not_ge _ _
  sup P Q :=
    { carrier := R.rightOrth (R.leftOrth ((P : Set R.Stack) ∪ Q))
      biorth_eq := R.rightOrth_leftOrth_rightOrth _ }
  le_sup_left P Q := Set.Subset.trans Set.subset_union_left (R.subset_rightOrth_leftOrth _)
  le_sup_right P Q := Set.Subset.trans Set.subset_union_right (R.subset_rightOrth_leftOrth _)
  sup_le P Q U hP hQ := by
    rw [le_iff_subset]
    change R.rightOrth (R.leftOrth ((P : Set R.Stack) ∪ Q)) ⊆ U
    rw [← rightOrth_leftOrth_coe U]
    exact R.rightOrth_leftOrth_mono (Set.union_subset hP hQ)
  inf P Q :=
    { carrier := (P : Set R.Stack) ∩ Q
      biorth_eq := by
        have hEq : (P : Set R.Stack) ∩ Q = R.rightOrth (R.leftOrth P ∪ R.leftOrth Q) := by
          rw [R.rightOrth_union, rightOrth_leftOrth_coe P, rightOrth_leftOrth_coe Q]
        rw [hEq, R.rightOrth_leftOrth_rightOrth] }
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ hP hQ := Set.subset_inter hP hQ
  sSup S :=
    { carrier := R.rightOrth (R.leftOrth (⋃ P ∈ S, (P : Set R.Stack)))
      biorth_eq := R.rightOrth_leftOrth_rightOrth _ }
  isLUB_sSup S :=
    ⟨fun P hP ↦ Set.Subset.trans (Set.subset_biUnion_of_mem hP) (R.subset_rightOrth_leftOrth _),
     fun U hU ↦ by
      rw [le_iff_subset]
      change R.rightOrth (R.leftOrth (⋃ P ∈ S, (P : Set R.Stack))) ⊆ U
      rw [← rightOrth_leftOrth_coe U]
      exact R.rightOrth_leftOrth_mono (Set.iUnion₂_subset hU)⟩
  sInf S :=
    { carrier := ⋂ P ∈ S, (P : Set R.Stack)
      biorth_eq := by
        have hEq : (⋂ P ∈ S, (P : Set R.Stack)) =
            R.rightOrth (⋃ P ∈ S, R.leftOrth (P : Set R.Stack)) := by
          rw [R.rightOrth_biUnion]
          refine Set.iInter₂_congr fun P _ ↦ (rightOrth_leftOrth_coe P).symm
        rw [hEq, R.rightOrth_leftOrth_rightOrth] }
  isGLB_sInf S := ⟨fun _ hP ↦ Set.biInter_subset_of_mem hP, fun _ hP ↦ Set.subset_iInter₂ hP⟩
  top :=
    { carrier := Set.univ
      biorth_eq := Set.eq_univ_of_univ_subset (R.subset_rightOrth_leftOrth Set.univ) }
  le_top _ _ _ := Set.mem_univ _
  bot :=
    { carrier := R.rightOrth Set.univ
      biorth_eq := R.rightOrth_leftOrth_rightOrth Set.univ }
  bot_le P := by
    rw [le_iff_subset]
    change R.rightOrth Set.univ ⊆ P
    rw [← rightOrth_leftOrth_coe P]
    exact R.rightOrth_anti (Set.subset_univ _)

/-- Carrier of the supremum in `ClosedStackSet`. -/
theorem sSup_carrier (S : Set R.ClosedStackSet) :
    (sSup S).carrier = R.rightOrth (R.leftOrth (⋃ P ∈ S, (P : Set R.Stack))) := rfl

/-- Carrier of the infimum in `ClosedStackSet`. -/
theorem sInf_carrier (S : Set R.ClosedStackSet) :
    (sInf S).carrier = ⋂ P ∈ S, (P : Set R.Stack) := rfl

/-- Carrier of the bottom element in `ClosedStackSet`. -/
theorem bot_carrier : (⊥ : R.ClosedStackSet).carrier = R.rightOrth Set.univ := rfl

/-- Carrier of the top element in `ClosedStackSet`. -/
theorem top_carrier : (⊤ : R.ClosedStackSet).carrier = Set.univ := rfl

@[simp, grind =]
theorem coe_sSup (S : Set R.ClosedStackSet) :
    ((sSup S : R.ClosedStackSet) : Set R.Stack) =
      R.rightOrth (R.leftOrth (⋃ P ∈ S, (P : Set R.Stack))) := rfl

@[simp, grind =]
theorem coe_sInf (S : Set R.ClosedStackSet) :
    ((sInf S : R.ClosedStackSet) : Set R.Stack) = ⋂ P ∈ S, (P : Set R.Stack) := rfl

@[simp, grind =]
theorem coe_bot : ((⊥ : R.ClosedStackSet) : Set R.Stack) = R.rightOrth Set.univ := rfl

@[simp, grind =]
theorem coe_top : ((⊤ : R.ClosedStackSet) : Set R.Stack) = Set.univ := rfl

@[simp, grind =]
theorem coe_inf (P Q : R.ClosedStackSet) :
    ((P ⊓ Q : R.ClosedStackSet) : Set R.Stack) = (P : Set R.Stack) ∩ Q := rfl

@[simp, grind =]
theorem coe_sup (P Q : R.ClosedStackSet) :
    ((P ⊔ Q : R.ClosedStackSet) : Set R.Stack) =
      R.rightOrth (R.leftOrth ((P : Set R.Stack) ∪ Q)) := rfl

end ClosedStackSet

end ClosedSets

section ClosureAndIso

variable (R : RealizabilityLattice)

/-- The biorthogonal closure `⊥(L⊥)` of a set of terms `L`, viewed as a `ClosedTermSet`. -/
def closeTerm (L : Set R.Term) : R.ClosedTermSet where
  carrier := R.leftOrth (R.rightOrth L)
  biorth_eq := R.leftOrth_rightOrth_leftOrth (R.rightOrth L)

theorem closeTerm_def (L : Set R.Term) :
    (R.closeTerm L).carrier = R.leftOrth (R.rightOrth L) :=
  rfl

@[simp, grind =]
theorem coe_closeTerm (L : Set R.Term) :
    ((R.closeTerm L : R.ClosedTermSet) : Set R.Term) = R.leftOrth (R.rightOrth L) :=
  rfl

/-- Every set of terms is contained in its biorthogonal closure `closeTerm`. -/
theorem subset_closeTerm (L : Set R.Term) : L ⊆ R.closeTerm L :=
  R.subset_leftOrth_rightOrth L

@[simp, grind =]
theorem closeTerm_le_iff {L : Set R.Term} {M : R.ClosedTermSet} :
    R.closeTerm L ≤ M ↔ L ⊆ M := by
  rw [ClosedTermSet.le_iff_subset, coe_closeTerm]
  refine ⟨fun h ↦ Set.Subset.trans (R.subset_leftOrth_rightOrth L) h, fun h ↦ ?_⟩
  rw [← ClosedTermSet.leftOrth_rightOrth_coe M]
  exact R.leftOrth_rightOrth_mono h

/-- `closeTerm` is monotone with respect to set inclusion. -/
theorem closeTerm_mono {L M : Set R.Term} (h : L ⊆ M) : R.closeTerm L ≤ R.closeTerm M :=
  R.closeTerm_le_iff.2 (Set.Subset.trans h (R.subset_closeTerm M))

@[simp]
theorem closeTerm_coe (L : R.ClosedTermSet) : R.closeTerm L = L :=
  ClosedTermSet.ext L.biorth_eq

@[grind =]
theorem rightOrth_closeTerm (L : Set R.Term) :
    R.rightOrth (R.closeTerm L) = R.rightOrth L :=
  R.rightOrth_leftOrth_rightOrth L

/-- The biorthogonal closure `(⊥P)⊥` of a set of stacks `P`, viewed as a `ClosedStackSet`. -/
def closeStack (P : Set R.Stack) : R.ClosedStackSet where
  carrier := R.rightOrth (R.leftOrth P)
  biorth_eq := R.rightOrth_leftOrth_rightOrth (R.leftOrth P)

theorem closeStack_def (P : Set R.Stack) :
    (R.closeStack P).carrier = R.rightOrth (R.leftOrth P) :=
  rfl

@[simp, grind =]
theorem coe_closeStack (P : Set R.Stack) :
    ((R.closeStack P : R.ClosedStackSet) : Set R.Stack) = R.rightOrth (R.leftOrth P) :=
  rfl

/-- Every set of stacks is contained in its biorthogonal closure `closeStack`. -/
theorem subset_closeStack (P : Set R.Stack) : P ⊆ R.closeStack P :=
  R.subset_rightOrth_leftOrth P

@[simp, grind =]
theorem closeStack_le_iff {P : Set R.Stack} {Q : R.ClosedStackSet} :
    R.closeStack P ≤ Q ↔ P ⊆ Q := by
  rw [ClosedStackSet.le_iff_subset, coe_closeStack]
  refine ⟨fun h ↦ Set.Subset.trans (R.subset_rightOrth_leftOrth P) h, fun h ↦ ?_⟩
  rw [← ClosedStackSet.rightOrth_leftOrth_coe Q]
  exact R.rightOrth_leftOrth_mono h

/-- `closeStack` is monotone with respect to set inclusion. -/
theorem closeStack_mono {P Q : Set R.Stack} (h : P ⊆ Q) : R.closeStack P ≤ R.closeStack Q :=
  R.closeStack_le_iff.2 (Set.Subset.trans h (R.subset_closeStack Q))

@[simp]
theorem closeStack_coe (P : R.ClosedStackSet) : R.closeStack P = P :=
  ClosedStackSet.ext P.biorth_eq

@[grind =]
theorem leftOrth_closeStack (P : Set R.Stack) :
    R.leftOrth (R.closeStack P) = R.leftOrth P :=
  R.leftOrth_rightOrth_leftOrth P

/-- Realizing the closure of `P` is equivalent to realizing `P`. -/
theorem orthSet_closeStack_iff {t : R.Term} {P : Set R.Stack} :
    R.orthSet t (R.closeStack P) ↔ R.orthSet t P := by
  simp only [orthSet_iff_mem_leftOrth, leftOrth_closeStack]

/-- The order-reversing isomorphism between closed sets of terms `R.ClosedTermSet` and closed
sets of stacks `R.ClosedStackSet` induced by `rightOrth` and `leftOrth`. -/
def closedOrderIso : R.ClosedTermSet ≃o (R.ClosedStackSet)ᵒᵈ where
  toFun L := OrderDual.toDual
    { carrier := R.rightOrth L
      biorth_eq := R.rightOrth_leftOrth_rightOrth (L : Set R.Term) }
  invFun P :=
    { carrier := R.leftOrth (OrderDual.ofDual P : R.ClosedStackSet)
      biorth_eq := R.leftOrth_rightOrth_leftOrth (OrderDual.ofDual P : R.ClosedStackSet) }
  left_inv L := ClosedTermSet.ext L.biorth_eq
  right_inv P := by
    let Q : R.ClosedStackSet := OrderDual.ofDual P
    exact congrArg OrderDual.toDual (ClosedStackSet.ext Q.biorth_eq)
  map_rel_iff' {L M} := by
    change ((⟨R.rightOrth M, R.rightOrth_leftOrth_rightOrth M⟩ : R.ClosedStackSet) :
        Set R.Stack) ⊆ R.rightOrth L ↔ ((L : Set R.Term) ⊆ M)
    refine ⟨fun h ↦ ?_, fun h ↦ R.rightOrth_anti h⟩
    rw [← ClosedTermSet.leftOrth_rightOrth_coe L, ← ClosedTermSet.leftOrth_rightOrth_coe M]
    exact R.leftOrth_anti h

theorem closedOrderIso_def (L : R.ClosedTermSet) :
    OrderDual.ofDual (R.closedOrderIso L) =
      ⟨R.rightOrth L, R.rightOrth_leftOrth_rightOrth L⟩ :=
  rfl

@[simp, grind =]
theorem coe_ofDual_closedOrderIso (L : R.ClosedTermSet) :
    ((OrderDual.ofDual (R.closedOrderIso L) : R.ClosedStackSet) : Set R.Stack) =
      R.rightOrth L :=
  rfl

@[simp, grind =]
theorem coe_closedOrderIso_symm (P : (R.ClosedStackSet)ᵒᵈ) :
    ((R.closedOrderIso.symm P : R.ClosedTermSet) : Set R.Term) =
      R.leftOrth (OrderDual.ofDual P : R.ClosedStackSet) :=
  rfl

end ClosureAndIso

end RealizabilityLattice

/-! ### Push maps and binary operations -/

/-- A realizability lattice equipped with a push operation `push : Term → Stack → Stack`. -/
structure PushRealizabilityLattice.{u, v} extends RealizabilityLattice.{u, v} where
  /-- The push operation attaching a term to a stack. -/
  push : Term → Stack → Stack

namespace PushRealizabilityLattice

section Operations

variable (R : PushRealizabilityLattice)

/-- The right conductor `L ⇝ P = {π | ∀ t ∈ L, push t π ∈ P}` of a term set `L` into a stack
set `P`. -/
def rightConductor (L : Set R.Term) (P : Set R.Stack) : Set R.Stack :=
  {π | ∀ t ∈ L, R.push t π ∈ P}

theorem rightConductor_def (L : Set R.Term) (P : Set R.Stack) :
    R.rightConductor L P = {π | ∀ t ∈ L, R.push t π ∈ P} := rfl

@[simp, grind =]
theorem mem_rightConductor_iff {L : Set R.Term} {P : Set R.Stack} {π : R.Stack} :
    π ∈ R.rightConductor L P ↔ ∀ t ∈ L, R.push t π ∈ P := Iff.rfl

/-- The pointwise push image `L · P = {push t π | t ∈ L, π ∈ P}`. -/
def pushSet (L : Set R.Term) (P : Set R.Stack) : Set R.Stack :=
  {σ | ∃ t ∈ L, ∃ π ∈ P, R.push t π = σ}

theorem pushSet_def (L : Set R.Term) (P : Set R.Stack) :
    R.pushSet L P = {σ | ∃ t ∈ L, ∃ π ∈ P, R.push t π = σ} := rfl

@[simp, grind =]
theorem mem_pushSet_iff {L : Set R.Term} {P : Set R.Stack} {σ : R.Stack} :
    σ ∈ R.pushSet L P ↔ ∃ t ∈ L, ∃ π ∈ P, R.push t π = σ := Iff.rfl

/-- If `t ∈ L` and `π ∈ P`, then `R.push t π ∈ R.pushSet L P`. -/
theorem push_mem_pushSet {L : Set R.Term} {P : Set R.Stack} {t : R.Term} {π : R.Stack}
    (ht : t ∈ L) (hπ : π ∈ P) : R.push t π ∈ R.pushSet L P :=
  ⟨t, ht, π, hπ, rfl⟩

/-- Adjunction between `pushSet` and `rightConductor`: `L · P ⊆ Q ↔ P ⊆ L ⇝ Q`. -/
theorem pushSet_subset_iff {L : Set R.Term} {P Q : Set R.Stack} :
    R.pushSet L P ⊆ Q ↔ P ⊆ R.rightConductor L Q := by
  refine ⟨fun h π hπ t ht ↦ h (R.push_mem_pushSet ht hπ), fun h σ hσ ↦ ?_⟩
  rcases hσ with ⟨t, ht, π, hπ, rfl⟩
  exact h hπ t ht

/-- `pushSet` is monotone in its first argument. -/
theorem pushSet_mono_left {L₁ L₂ : Set R.Term} (P : Set R.Stack) (h : L₁ ⊆ L₂) :
    R.pushSet L₁ P ⊆ R.pushSet L₂ P := by
  rintro σ ⟨t, ht, π, hπ, rfl⟩
  exact ⟨t, h ht, π, hπ, rfl⟩

/-- `pushSet` is monotone in its second argument. -/
theorem pushSet_mono_right (L : Set R.Term) {P₁ P₂ : Set R.Stack} (h : P₁ ⊆ P₂) :
    R.pushSet L P₁ ⊆ R.pushSet L P₂ := by
  rintro σ ⟨t, ht, π, hπ, rfl⟩
  exact ⟨t, ht, π, h hπ, rfl⟩

/-- `rightConductor` is antitone in its first argument. -/
theorem rightConductor_anti_left {L₁ L₂ : Set R.Term} (P : Set R.Stack) (h : L₁ ⊆ L₂) :
    R.rightConductor L₂ P ⊆ R.rightConductor L₁ P := fun _ hπ t ht ↦ hπ t (h ht)

/-- `rightConductor` is monotone in its second argument. -/
theorem rightConductor_mono_right (L : Set R.Term) {P₁ P₂ : Set R.Stack} (h : P₁ ⊆ P₂) :
    R.rightConductor L P₁ ⊆ R.rightConductor L P₂ := fun _ hπ t ht ↦ h (hπ t ht)

/-- The raw circle product `P ∘ Q = (⊥Q) ⇝ P`. -/
def circRaw (P Q : Set R.Stack) : Set R.Stack := R.rightConductor (R.leftOrth Q) P

theorem circRaw_def (P Q : Set R.Stack) :
    R.circRaw P Q = R.rightConductor (R.leftOrth Q) P := rfl

@[simp, grind =]
theorem mem_circRaw_iff {P Q : Set R.Stack} {π : R.Stack} :
    π ∈ R.circRaw P Q ↔ ∀ t ∈ R.leftOrth Q, R.push t π ∈ P := Iff.rfl

/-- The closed circle product `P ∘_⊥ Q = (⊥(⊥Q ⇝ P))⊥`. -/
def circClosed (P Q : Set R.Stack) : R.ClosedStackSet := R.closeStack (R.circRaw P Q)

theorem circClosed_def (P Q : Set R.Stack) :
    R.circClosed P Q = R.closeStack (R.circRaw P Q) := rfl

@[simp, grind =]
theorem coe_circClosed (P Q : Set R.Stack) :
    ((R.circClosed P Q : R.ClosedStackSet) : Set R.Stack) =
      R.rightOrth (R.leftOrth (R.circRaw P Q)) := rfl

/-- The raw circle product is contained in the closed circle product. -/
theorem circRaw_subset_circClosed (P Q : Set R.Stack) :
    R.circRaw P Q ⊆ R.circClosed P Q := R.subset_closeStack (R.circRaw P Q)

/-- `circRaw` is monotone in its first argument. -/
theorem circRaw_mono_left {P₁ P₂ : Set R.Stack} (Q : Set R.Stack) (h : P₁ ⊆ P₂) :
    R.circRaw P₁ Q ⊆ R.circRaw P₂ Q := R.rightConductor_mono_right (R.leftOrth Q) h

/-- `circRaw` is monotone in its second argument. -/
theorem circRaw_mono_right (P : Set R.Stack) {Q₁ Q₂ : Set R.Stack} (h : Q₁ ⊆ Q₂) :
    R.circRaw P Q₁ ⊆ R.circRaw P Q₂ := R.rightConductor_anti_left P (R.leftOrth_anti h)

/-- `circRaw` is monotone in both arguments. -/
theorem circRaw_mono {P₁ P₂ Q₁ Q₂ : Set R.Stack} (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) :
    R.circRaw P₁ Q₁ ⊆ R.circRaw P₂ Q₂ :=
  Set.Subset.trans (R.circRaw_mono_left Q₁ hP) (R.circRaw_mono_right P₂ hQ)

/-- `circClosed` is monotone in its first argument. -/
theorem circClosed_mono_left {P₁ P₂ : Set R.Stack} (Q : Set R.Stack) (h : P₁ ⊆ P₂) :
    R.circClosed P₁ Q ≤ R.circClosed P₂ Q := R.closeStack_mono (R.circRaw_mono_left Q h)

/-- `circClosed` is monotone in its second argument. -/
theorem circClosed_mono_right (P : Set R.Stack) {Q₁ Q₂ : Set R.Stack} (h : Q₁ ⊆ Q₂) :
    R.circClosed P Q₁ ≤ R.circClosed P Q₂ := R.closeStack_mono (R.circRaw_mono_right P h)

/-- `circClosed` is monotone in both arguments. -/
theorem circClosed_mono {P₁ P₂ Q₁ Q₂ : Set R.Stack} (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) :
    R.circClosed P₁ Q₁ ≤ R.circClosed P₂ Q₂ := R.closeStack_mono (R.circRaw_mono hP hQ)

/-- The raw implication `P ⇒ Q = (⊥P) · Q`. -/
def impRaw (P Q : Set R.Stack) : Set R.Stack := R.pushSet (R.leftOrth P) Q

theorem impRaw_def (P Q : Set R.Stack) : R.impRaw P Q = R.pushSet (R.leftOrth P) Q := rfl

@[simp, grind =]
theorem mem_impRaw_iff {P Q : Set R.Stack} {σ : R.Stack} :
    σ ∈ R.impRaw P Q ↔ ∃ t ∈ R.leftOrth P, ∃ π ∈ Q, R.push t π = σ := Iff.rfl

/-- The closed implication `P ⇒_⊥ Q = (⊥((⊥P) · Q))⊥`. -/
def impClosed (P Q : Set R.Stack) : R.ClosedStackSet := R.closeStack (R.impRaw P Q)

theorem impClosed_def (P Q : Set R.Stack) :
    R.impClosed P Q = R.closeStack (R.impRaw P Q) := rfl

@[simp, grind =]
theorem coe_impClosed (P Q : Set R.Stack) :
    ((R.impClosed P Q : R.ClosedStackSet) : Set R.Stack) =
      R.rightOrth (R.leftOrth (R.impRaw P Q)) := rfl

/-- The raw implication is contained in the closed implication. -/
theorem impRaw_subset_impClosed (P Q : Set R.Stack) :
    R.impRaw P Q ⊆ R.impClosed P Q := R.subset_closeStack (R.impRaw P Q)

/-- `impRaw` is antitone in its first argument. -/
theorem impRaw_anti_left {P₁ P₂ : Set R.Stack} (Q : Set R.Stack) (h : P₁ ⊆ P₂) :
    R.impRaw P₂ Q ⊆ R.impRaw P₁ Q := R.pushSet_mono_left Q (R.leftOrth_anti h)

/-- `impRaw` is monotone in its second argument. -/
theorem impRaw_mono_right (P : Set R.Stack) {Q₁ Q₂ : Set R.Stack} (h : Q₁ ⊆ Q₂) :
    R.impRaw P Q₁ ⊆ R.impRaw P Q₂ := R.pushSet_mono_right (R.leftOrth P) h

/-- `impClosed` is antitone in its first argument. -/
theorem impClosed_anti_left {P₁ P₂ : Set R.Stack} (Q : Set R.Stack) (h : P₁ ⊆ P₂) :
    R.impClosed P₂ Q ≤ R.impClosed P₁ Q := R.closeStack_mono (R.impRaw_anti_left Q h)

/-- `impClosed` is monotone in its second argument. -/
theorem impClosed_mono_right (P : Set R.Stack) {Q₁ Q₂ : Set R.Stack} (h : Q₁ ⊆ Q₂) :
    R.impClosed P Q₁ ≤ R.impClosed P Q₂ := R.closeStack_mono (R.impRaw_mono_right P h)

/-- The left orthogonal of `impClosed` coincides with the left orthogonal of `impRaw`. -/
@[grind =]
theorem leftOrth_impClosed (P Q : Set R.Stack) :
    R.leftOrth (R.impClosed P Q) = R.leftOrth (R.impRaw P Q) :=
  R.leftOrth_closeStack (R.impRaw P Q)

/-- Half adjunction property: for `P Q U : R.ClosedStackSet`, if `Q ⇒_⊥ U ≤ P`, then
`U ≤ P ∘_⊥ Q`. -/
theorem half_adjunction {P Q U : R.ClosedStackSet} (h : R.impClosed Q U ≤ P) :
    U ≤ R.circClosed P Q := by
  rw [RealizabilityLattice.ClosedStackSet.le_iff_subset] at h ⊢
  have hPush : R.pushSet (R.leftOrth Q) U ⊆ P :=
    Set.Subset.trans (R.impRaw_subset_impClosed Q U) h
  have hCond : (U : Set R.Stack) ⊆ R.circRaw P Q :=
    R.pushSet_subset_iff.1 hPush
  exact Set.Subset.trans hCond (R.circRaw_subset_circClosed P Q)

/-- Specialization of the half adjunction property: `P ≤ (Q ⇒_⊥ P) ∘_⊥ Q`. -/
theorem le_circClosed_impClosed (P Q : R.ClosedStackSet) :
    P ≤ R.circClosed (R.impClosed Q P) Q :=
  R.half_adjunction le_rfl

end Operations

end PushRealizabilityLattice

/-! ### Abstract Krivine structures -/

/-- An Abstract Krivine Structure (AKS) extends a push realizability lattice with term application,
a stack store map, a set of quasi-proofs closed under application, distinguished combinators
`kComb`, `sComb`, `ccComb`, and axioms (S1)–(S5). -/
structure AbstractKrivineStructure.{u, v} extends PushRealizabilityLattice.{u, v} where
  /-- Term application `(t, u) ↦ t u`. -/
  app : Term → Term → Term
  /-- Store map sending a stack `π` to a continuation term `k_π`. -/
  store : Stack → Term
  /-- The set of quasi-proofs (proof-like terms). -/
  qp : Set Term
  /-- Quasi-proofs are closed under term application. -/
  qp_app : ∀ {t u : Term}, t ∈ qp → u ∈ qp → app t u ∈ qp
  /-- The `K` combinator. -/
  kComb : Term
  /-- The `S` combinator. -/
  sComb : Term
  /-- The `cc` control combinator realizing Peirce's law. -/
  ccComb : Term
  /-- `kComb` is a quasi-proof. -/
  kComb_mem_qp : kComb ∈ qp
  /-- `sComb` is a quasi-proof. -/
  sComb_mem_qp : sComb ∈ qp
  /-- `ccComb` is a quasi-proof. -/
  ccComb_mem_qp : ccComb ∈ qp
  /-- Axiom (S1): if `t ⊥ s · π`, then `t s ⊥ π`. -/
  axS1 : ∀ {t s : Term} {π : Stack}, (t, push s π) ∈ pole → (app t s, π) ∈ pole
  /-- Axiom (S2): if `t ⊥ π`, then for all `s`, `K ⊥ t · s · π`. -/
  axS2 : ∀ {t s : Term} {π : Stack}, (t, π) ∈ pole → (kComb, push t (push s π)) ∈ pole
  /-- Axiom (S3): if `t u (s u) ⊥ π`, then `S ⊥ t · s · u · π`. -/
  axS3 : ∀ {t s u : Term} {π : Stack},
    (app (app t u) (app s u), π) ∈ pole → (sComb, push t (push s (push u π))) ∈ pole
  /-- Axiom (S4): if `t ⊥ store π · π`, then `cc ⊥ t · π`. -/
  axS4 : ∀ {t : Term} {π : Stack},
    (t, push (store π) π) ∈ pole → (ccComb, push t π) ∈ pole
  /-- Axiom (S5): if `t ⊥ π`, then for all `π'`, `store π ⊥ t · π'`. -/
  axS5 : ∀ {t : Term} {π π' : Stack},
    (t, π) ∈ pole → (store π, push t π') ∈ pole

namespace AbstractKrivineStructure

section AxiomsAndCombinators

variable (K : AbstractKrivineStructure)

/-- Axiom (S1) stated in terms of `orth`. -/
theorem orth_axS1 {t s : K.Term} {π : K.Stack} (h : K.orth t (K.push s π)) :
    K.orth (K.app t s) π := K.axS1 h

/-- Axiom (S2) stated in terms of `orth`. -/
theorem orth_axS2 {t : K.Term} (s : K.Term) {π : K.Stack} (h : K.orth t π) :
    K.orth K.kComb (K.push t (K.push s π)) := K.axS2 h

/-- Axiom (S3) stated in terms of `orth`. -/
theorem orth_axS3 {t s u : K.Term} {π : K.Stack}
    (h : K.orth (K.app (K.app t u) (K.app s u)) π) :
    K.orth K.sComb (K.push t (K.push s (K.push u π))) := K.axS3 h

/-- Axiom (S4) stated in terms of `orth`. -/
theorem orth_axS4 {t : K.Term} {π : K.Stack} (h : K.orth t (K.push (K.store π) π)) :
    K.orth K.ccComb (K.push t π) := K.axS4 h

/-- Axiom (S5) stated in terms of `orth`. -/
theorem orth_axS5 {t : K.Term} {π : K.Stack} (π' : K.Stack) (h : K.orth t π) :
    K.orth (K.store π) (K.push t π') := K.axS5 h

/-- Term-level implication `L ⇒ M = {t | ∀ s ∈ L, t s ∈ M}`. -/
def termImp (L M : Set K.Term) : Set K.Term := {t | ∀ s ∈ L, K.app t s ∈ M}

theorem termImp_def (L M : Set K.Term) :
    K.termImp L M = {t | ∀ s ∈ L, K.app t s ∈ M} := rfl

@[simp, grind =]
theorem mem_termImp_iff {L M : Set K.Term} {t : K.Term} :
    t ∈ K.termImp L M ↔ ∀ s ∈ L, K.app t s ∈ M := Iff.rfl

/-- The diamond operation `P ♢ Q = ((⊥P)(⊥Q))⊥` as a closed set of stacks. -/
def diamond (P Q : Set K.Stack) : K.ClosedStackSet where
  carrier := K.rightOrth {w | ∃ t ∈ K.leftOrth P, ∃ s ∈ K.leftOrth Q, K.app t s = w}
  biorth_eq := K.rightOrth_leftOrth_rightOrth _

theorem diamond_def (P Q : Set K.Stack) :
    (K.diamond P Q).carrier =
      K.rightOrth {w | ∃ t ∈ K.leftOrth P, ∃ s ∈ K.leftOrth Q, K.app t s = w} := rfl

@[simp, grind =]
theorem coe_diamond (P Q : Set K.Stack) :
    ((K.diamond P Q : K.ClosedStackSet) : Set K.Stack) =
      K.rightOrth {w | ∃ t ∈ K.leftOrth P, ∃ s ∈ K.leftOrth Q, K.app t s = w} := rfl

@[simp, grind =]
theorem mem_diamond_iff {P Q : Set K.Stack} {π : K.Stack} :
    π ∈ K.diamond P Q ↔ ∀ t ∈ K.leftOrth P, ∀ s ∈ K.leftOrth Q, K.orth (K.app t s) π := by
  change π ∈ (K.diamond P Q).carrier ↔ _
  rw [diamond_def, RealizabilityLattice.mem_rightOrth_iff]
  simp only [Set.mem_ofPred_eq, forall_exists_index, and_imp]
  exact ⟨fun h t ht s hs ↦ h _ t ht s hs rfl, fun h _ t ht s hs hw ↦ hw ▸ h t ht s hs⟩

/-- The identity combinator `I = S K K`. -/
def iComb : K.Term := K.app (K.app K.sComb K.kComb) K.kComb

theorem iComb_def : K.iComb = K.app (K.app K.sComb K.kComb) K.kComb := rfl

/-- `iComb` belongs to the quasi-proofs `K.qp`. -/
theorem iComb_mem_qp : K.iComb ∈ K.qp :=
  K.qp_app (K.qp_app K.sComb_mem_qp K.kComb_mem_qp) K.kComb_mem_qp

/-- The composition combinator `B = S (K S) K`. -/
def bComb : K.Term := K.app (K.app K.sComb (K.app K.kComb K.sComb)) K.kComb

theorem bComb_def : K.bComb = K.app (K.app K.sComb (K.app K.kComb K.sComb)) K.kComb := rfl

/-- `bComb` belongs to the quasi-proofs `K.qp`. -/
theorem bComb_mem_qp : K.bComb ∈ K.qp :=
  K.qp_app (K.qp_app K.sComb_mem_qp (K.qp_app K.kComb_mem_qp K.sComb_mem_qp)) K.kComb_mem_qp

/-- The `E` combinator `E = S (K I)`. -/
def eComb : K.Term := K.app K.sComb (K.app K.kComb K.iComb)

theorem eComb_def : K.eComb = K.app K.sComb (K.app K.kComb K.iComb) := rfl

/-- `eComb` belongs to the quasi-proofs `K.qp`. -/
theorem eComb_mem_qp : K.eComb ∈ K.qp :=
  K.qp_app K.sComb_mem_qp (K.qp_app K.kComb_mem_qp K.iComb_mem_qp)

/-- The adjunctor combinator `E E` in an abstract Krivine structure. -/
def adjunctor : K.Term := K.app K.eComb K.eComb

theorem adjunctor_def : K.adjunctor = K.app K.eComb K.eComb := rfl

/-- The adjunctor `E E` belongs to the quasi-proofs `K.qp`. -/
theorem adjunctor_mem_qp : K.adjunctor ∈ K.qp :=
  K.qp_app K.eComb_mem_qp K.eComb_mem_qp

end AxiomsAndCombinators

section MainResults

variable (K : AbstractKrivineStructure)

/-- Equivalence between `P ∘_⊥ Q ≤ P ♢ Q` and the closure of `circClosed` under term
application of realizers. -/
theorem circClosed_le_diamond_iff (P Q : Set K.Stack) :
    K.circClosed P Q ≤ K.diamond P Q ↔
      ∀ t s, K.orthSet t P → K.orthSet s Q → K.orthSet (K.app t s) (K.circClosed P Q) := by
  rw [RealizabilityLattice.ClosedStackSet.le_iff_subset]
  refine ⟨fun h t s ht hs π hπ ↦ ?_, fun h π hπ ↦ ?_⟩
  · exact (K.mem_diamond_iff.1 (h hπ)) t ht s hs
  · exact K.mem_diamond_iff.2 fun t ht s hs ↦ h t s ht hs π hπ

/-- Application of realizers preserves orthogonality to `P ∘_⊥ Q`. -/
theorem orthSet_app_circClosed {P Q : Set K.Stack} {t s : K.Term}
    (ht : K.orthSet t P) (hs : K.orthSet s Q) :
    K.orthSet (K.app t s) (K.circClosed P Q) := by
  rw [K.orthSet_iff_mem_leftOrth, PushRealizabilityLattice.circClosed_def,
    K.leftOrth_closeStack, RealizabilityLattice.mem_leftOrth_iff]
  intro π hπ
  rw [PushRealizabilityLattice.mem_circRaw_iff] at hπ
  exact K.orth_axS1 (ht (K.push s π) (hπ s hs))

/-- In any abstract Krivine structure, `P ∘_⊥ Q ≤ P ♢ Q`. -/
theorem circClosed_le_diamond (P Q : Set K.Stack) :
    K.circClosed P Q ≤ K.diamond P Q :=
  (K.circClosed_le_diamond_iff P Q).2 fun _ _ ht hs ↦ K.orthSet_app_circClosed ht hs

/-- Equivalence between realizing `(P ⇒_⊥ Q) ⇒_⊥ R` and realizing `(P ⇒ Q) ⇒ R`. -/
theorem orthSet_impClosed_left_iff (t : K.Term) (P Q R : Set K.Stack) :
    K.orthSet t (K.impClosed (K.impClosed P Q) R) ↔
      K.orthSet t (K.impRaw (K.impRaw P Q) R) := by
  simp only [RealizabilityLattice.orthSet_iff_mem_leftOrth,
    PushRealizabilityLattice.leftOrth_impClosed]
  have hImp : K.impRaw (K.impClosed P Q) R = K.impRaw (K.impRaw P Q) R := by
    rw [PushRealizabilityLattice.impRaw_def, PushRealizabilityLattice.impRaw_def,
      K.leftOrth_impClosed]
  rw [hImp]

/-- Realizing `P ⇒_⊥ (Q ⇒_⊥ R)` implies realizing `P ⇒ (Q ⇒ R)`. -/
theorem orthSet_impRaw_right_of_orthSet_impClosed {t : K.Term} {P Q R : Set K.Stack}
    (h : K.orthSet t (K.impClosed P (K.impClosed Q R))) :
    K.orthSet t (K.impRaw P (K.impRaw Q R)) := by
  rw [RealizabilityLattice.orthSet_iff_mem_leftOrth, K.leftOrth_impClosed] at h
  exact K.orthSet_mono (K.impRaw_mono_right P (K.impRaw_subset_impClosed Q R)) h

/-- Modus ponens for `impClosed`: `t ⊥ P ⇒_⊥ Q` and `u ⊥ P` imply `t u ⊥ Q`. -/
theorem orthSet_app_of_orthSet_impClosed {P Q : Set K.Stack} {t u : K.Term}
    (ht : K.orthSet t (K.impClosed P Q)) (hu : K.orthSet u P) :
    K.orthSet (K.app t u) Q := by
  intro π hπ
  exact K.orth_axS1 (ht (K.push u π) (K.impRaw_subset_impClosed P Q ⟨u, hu, π, hπ, rfl⟩))

/-- Modus ponens for raw implication `impRaw`: `t ⊥ P ⇒ Q` and `u ⊥ P` imply `t u ⊥ Q`. -/
theorem orthSet_app_of_orthSet_impRaw {P Q : Set K.Stack} {t u : K.Term}
    (ht : K.orthSet t (K.impRaw P Q)) (hu : K.orthSet u P) :
    K.orthSet (K.app t u) Q := by
  refine K.orthSet_app_of_orthSet_impClosed ?_ hu
  rwa [RealizabilityLattice.orthSet_iff_mem_leftOrth, K.leftOrth_impClosed]

/-- The combinator `K` realizes `P ⇒ Q ⇒ P`. -/
theorem orthSet_kComb_impRaw (P Q : Set K.Stack) :
    K.orthSet K.kComb (K.impRaw P (K.impRaw Q P)) := by
  rintro _ ⟨t, ht, _, ⟨u, _, π, hπ, rfl⟩, rfl⟩
  exact K.orth_axS2 u (ht π hπ)

/-- The combinator `S` realizes `(P ⇒ Q ⇒ R) ⇒ (P ⇒ Q) ⇒ P ⇒ R`. -/
theorem orthSet_sComb_impRaw (P Q R : Set K.Stack) :
    K.orthSet K.sComb
      (K.impRaw (K.impRaw P (K.impRaw Q R)) (K.impRaw (K.impRaw P Q) (K.impRaw P R))) := by
  rintro _ ⟨t, ht, _, ⟨u, hu, _, ⟨v, hv, π, hπ, rfl⟩, rfl⟩, rfl⟩
  have huv : K.orthSet (K.app u v) Q := K.orthSet_app_of_orthSet_impRaw hu hv
  have htv : K.orthSet (K.app t v) (K.impRaw Q R) := K.orthSet_app_of_orthSet_impRaw ht hv
  have htvuv : K.orthSet (K.app (K.app t v) (K.app u v)) R :=
    K.orthSet_app_of_orthSet_impRaw htv huv
  exact K.orth_axS3 (htvuv π hπ)

/-- The combinator `cc` realizes Peirce's law `((P ⇒_⊥ Q) ⇒_⊥ P) ⇒_⊥ P`. -/
theorem orthSet_ccComb_impClosed (P Q : Set K.Stack) :
    K.orthSet K.ccComb (K.impClosed (K.impClosed (K.impClosed P Q) P) P) := by
  rw [RealizabilityLattice.orthSet_iff_mem_leftOrth, K.leftOrth_impClosed]
  rintro _ ⟨t, ht, π, hπ, rfl⟩
  refine K.orth_axS4 (ht (K.push (K.store π) π) (K.impRaw_subset_impClosed _ _ ?_))
  refine ⟨K.store π, ?_, π, hπ, rfl⟩
  rw [K.leftOrth_impClosed]
  rintro _ ⟨u, hu, π', _, rfl⟩
  exact K.orth_axS5 π' (hu π hπ)

/-- Equivalence between the closed and raw Peirce's law formulations for any term. -/
theorem orthSet_peirce_closed_iff_raw (t : K.Term) (P Q : Set K.Stack) :
    K.orthSet t (K.impClosed (K.impClosed (K.impClosed P Q) P) P) ↔
      K.orthSet t (K.impRaw (K.impRaw (K.impRaw P Q) P) P) := by
  simp only [RealizabilityLattice.orthSet_iff_mem_leftOrth,
    PushRealizabilityLattice.leftOrth_impClosed, PushRealizabilityLattice.impRaw_def]

/-- The combinator `cc` realizes the raw Peirce's law `((P ⇒ Q) ⇒ P) ⇒ P`. -/
theorem orthSet_ccComb_impRaw (P Q : Set K.Stack) :
    K.orthSet K.ccComb (K.impRaw (K.impRaw (K.impRaw P Q) P) P) :=
  (K.orthSet_peirce_closed_iff_raw K.ccComb P Q).1 (K.orthSet_ccComb_impClosed P Q)

/-- Orthogonality rule for the `I` combinator: if `t ⊥ π`, then `I ⊥ t · π`. -/
theorem orth_iComb_push {t : K.Term} {π : K.Stack} (h : K.orth t π) :
    K.orth K.iComb (K.push t π) := by
  have h1 : K.orth K.kComb (K.push t (K.push (K.app K.kComb t) π)) :=
    K.orth_axS2 (K.app K.kComb t) h
  have h2 : K.orth (K.app (K.app K.kComb t) (K.app K.kComb t)) π :=
    K.orth_axS1 (K.orth_axS1 h1)
  have h3 : K.orth K.sComb (K.push K.kComb (K.push K.kComb (K.push t π))) :=
    K.orth_axS3 h2
  exact K.orth_axS1 (K.orth_axS1 h3)

/-- The combinator `I` realizes `P ⇒_⊥ P`. -/
theorem orthSet_iComb_impClosed (P : Set K.Stack) :
    K.orthSet K.iComb (K.impClosed P P) := by
  rw [RealizabilityLattice.orthSet_iff_mem_leftOrth, K.leftOrth_impClosed]
  rintro _ ⟨t, ht, π, hπ, rfl⟩
  exact K.orth_iComb_push (ht π hπ)

/-- Orthogonality rule for the `B` combinator: if `t ⊥ u v · π`, then `B ⊥ t · u · v · π`. -/
theorem orth_bComb_push {t u v : K.Term} {π : K.Stack}
    (h : K.orth t (K.push (K.app u v) π)) :
    K.orth K.bComb (K.push t (K.push u (K.push v π))) := by
  have h1 : K.orth K.kComb (K.push t (K.push v (K.push (K.app u v) π))) :=
    K.orth_axS2 v h
  have h2 : K.orth (K.app (K.app K.kComb t) v) (K.push (K.app u v) π) :=
    K.orth_axS1 (K.orth_axS1 h1)
  have h3 : K.orth (K.app (K.app (K.app K.kComb t) v) (K.app u v)) π :=
    K.orth_axS1 h2
  have h4 : K.orth K.sComb (K.push (K.app K.kComb t) (K.push u (K.push v π))) :=
    K.orth_axS3 h3
  have h5 : K.orth K.kComb
      (K.push K.sComb (K.push t (K.push (K.app K.kComb t) (K.push u (K.push v π))))) :=
    K.orth_axS2 t h4
  have h6 : K.orth (K.app (K.app K.kComb K.sComb) t)
      (K.push (K.app K.kComb t) (K.push u (K.push v π))) :=
    K.orth_axS1 (K.orth_axS1 h5)
  have h7 : K.orth (K.app (K.app (K.app K.kComb K.sComb) t) (K.app K.kComb t))
      (K.push u (K.push v π)) :=
    K.orth_axS1 h6
  have h8 : K.orth K.sComb
      (K.push (K.app K.kComb K.sComb) (K.push K.kComb (K.push t (K.push u (K.push v π))))) :=
    K.orth_axS3 h7
  exact K.orth_axS1 (K.orth_axS1 h8)

/-- The combinator `B` realizes `(Q ⇒ R) ⇒ (P ⇒ Q) ⇒ P ⇒ R`. -/
theorem orthSet_bComb_impRaw (P Q R : Set K.Stack) :
    K.orthSet K.bComb
      (K.impRaw (K.impRaw Q R) (K.impRaw (K.impRaw P Q) (K.impRaw P R))) := by
  rintro _ ⟨t, ht, _, ⟨u, hu, _, ⟨v, hv, π, hπ, rfl⟩, rfl⟩, rfl⟩
  have huv : K.orthSet (K.app u v) Q := K.orthSet_app_of_orthSet_impRaw hu hv
  exact K.orth_bComb_push (ht (K.push (K.app u v) π) ⟨K.app u v, huv, π, hπ, rfl⟩)

/-- Orthogonality rule for the `E` combinator: if `t u ⊥ π`, then `E t ⊥ u · π`. -/
theorem orth_eComb_app_push {t u : K.Term} {π : K.Stack} (h : K.orth (K.app t u) π) :
    K.orth (K.app K.eComb t) (K.push u π) := by
  have h1 : K.orth K.iComb (K.push (K.app t u) π) := K.orth_iComb_push h
  have h2 : K.orth K.kComb (K.push K.iComb (K.push u (K.push (K.app t u) π))) :=
    K.orth_axS2 u h1
  have h3 : K.orth (K.app (K.app (K.app K.kComb K.iComb) u) (K.app t u)) π :=
    K.orth_axS1 (K.orth_axS1 (K.orth_axS1 h2))
  have h4 : K.orth K.sComb (K.push (K.app K.kComb K.iComb) (K.push t (K.push u π))) :=
    K.orth_axS3 h3
  exact K.orth_axS1 (K.orth_axS1 h4)

/-- Predicate stating that a term `eHat` satisfies the `Sη`-rule: `t s ⊥ π` implies
`eHat t ⊥ s · π`. -/
def SatisfiesSEta (eHat : K.Term) : Prop :=
  ∀ ⦃t s : K.Term⦄ ⦃π : K.Stack⦄, K.orth (K.app t s) π → K.orth (K.app eHat t) (K.push s π)

theorem satisfiesSEta_def (eHat : K.Term) :
    K.SatisfiesSEta eHat =
      (∀ ⦃t s : K.Term⦄ ⦃π : K.Stack⦄, K.orth (K.app t s) π → K.orth (K.app eHat t) (K.push s π)) :=
  rfl

@[simp, grind =]
theorem satisfiesSEta_iff {eHat : K.Term} :
    K.SatisfiesSEta eHat ↔
      ∀ ⦃t s : K.Term⦄ ⦃π : K.Stack⦄, K.orth (K.app t s) π → K.orth (K.app eHat t) (K.push s π) :=
  Iff.rfl

/-- The combinator `K.eComb` satisfies the `Sη`-rule. -/
theorem satisfiesSEta_eComb : K.SatisfiesSEta K.eComb :=
  fun _ _ _ h ↦ K.orth_eComb_app_push h

/-- The set equality appearing in the first characterization of the `Sη`-rule. -/
theorem setOf_app_image_subset_leftOrth_eq (eHat : K.Term) (P Q : Set K.Stack) :
    {π | K.app eHat '' K.leftOrth P ⊆ K.leftOrth (K.pushSet (K.leftOrth Q) {π})} =
      {π | K.pushSet (K.leftOrth Q) {π} ⊆ K.rightOrth (K.app eHat '' K.leftOrth P)} := by
  ext π
  simp only [Set.mem_ofPred_eq]
  exact K.subset_rightOrth_iff_subset_leftOrth.symm

/-- Equivalence between the first and second reformulations of the `Sη`-rule for `eHat`. -/
theorem sEta_diamond_subset_iff_app_image_subset (eHat : K.Term) (P Q : Set K.Stack) :
    ((K.diamond P Q : Set K.Stack) ⊆
      {π | K.app eHat '' K.leftOrth P ⊆ K.leftOrth (K.pushSet (K.leftOrth Q) {π})}) ↔
      K.app eHat '' K.leftOrth P ⊆ K.leftOrth (K.pushSet (K.leftOrth Q) (K.diamond P Q)) := by
  refine ⟨?_, ?_⟩
  · rintro h _ ⟨t, ht, rfl⟩ _ ⟨s, hs, π, hπ, rfl⟩
    exact h hπ ⟨t, ht, rfl⟩ (K.push s π) (K.push_mem_pushSet hs (Set.mem_singleton π))
  · rintro h π hπ _ ⟨t, ht, rfl⟩ _ ⟨s, hs, σ, hσ, rfl⟩
    rcases hσ with rfl
    exact h ⟨t, ht, rfl⟩ (K.push s σ) (K.push_mem_pushSet hs hπ)

/-- Equivalence between the second and third reformulations of the `Sη`-rule for `eHat`. -/
theorem sEta_app_image_subset_diamond_iff_forall_le (eHat : K.Term) (P Q : Set K.Stack) :
    (K.app eHat '' K.leftOrth P ⊆ K.leftOrth (K.pushSet (K.leftOrth Q) (K.diamond P Q))) ↔
      ∀ R : K.ClosedStackSet, R ≤ K.diamond P Q →
        K.app eHat '' K.leftOrth P ⊆ K.leftOrth (K.pushSet (K.leftOrth Q) R) := by
  refine ⟨fun h R hR ↦ ?_, fun h ↦ h (K.diamond P Q) le_rfl⟩
  rw [RealizabilityLattice.ClosedStackSet.le_iff_subset] at hR
  exact Set.Subset.trans h (K.leftOrth_anti (K.pushSet_mono_right _ hR))

/-- A term `eHat` satisfying `Sη` satisfies the first diamond inclusion property. -/
theorem SatisfiesSEta.diamond_subset {K : AbstractKrivineStructure} {eHat : K.Term}
    (he : K.SatisfiesSEta eHat) (P Q : Set K.Stack) :
    (K.diamond P Q : Set K.Stack) ⊆
      {π | K.app eHat '' K.leftOrth P ⊆ K.leftOrth (K.pushSet (K.leftOrth Q) {π})} := by
  intro π hπ x hx y hy
  rcases hx with ⟨t, ht, rfl⟩
  rcases hy with ⟨s, hs, σ, hσ, rfl⟩
  rcases hσ with rfl
  exact he ((K.mem_diamond_iff.1 hπ) t ht s hs)

/-- A term `eHat` satisfying `Sη` satisfies `eHat (⊥P) ⊆ ⊥((⊥Q) · (P ♢ Q))`. -/
theorem SatisfiesSEta.app_image_subset_leftOrth_diamond {K : AbstractKrivineStructure}
    {eHat : K.Term} (he : K.SatisfiesSEta eHat) (P Q : Set K.Stack) :
    K.app eHat '' K.leftOrth P ⊆ K.leftOrth (K.pushSet (K.leftOrth Q) (K.diamond P Q)) :=
  (K.sEta_diamond_subset_iff_app_image_subset eHat P Q).1 (he.diamond_subset P Q)

/-- A term `eHat` satisfying `Sη` satisfies `eHat (⊥P) ⊆ ⊥((⊥Q) · R)` whenever `R ≤ P ♢ Q`. -/
theorem SatisfiesSEta.app_image_subset_leftOrth_of_le_diamond {K : AbstractKrivineStructure}
    {eHat : K.Term} (he : K.SatisfiesSEta eHat) {P Q : Set K.Stack} {R : K.ClosedStackSet}
    (hR : R ≤ K.diamond P Q) :
    K.app eHat '' K.leftOrth P ⊆ K.leftOrth (K.pushSet (K.leftOrth Q) R) :=
  (K.sEta_app_image_subset_diamond_iff_forall_le eHat P Q).1
    (he.app_image_subset_leftOrth_diamond P Q) R hR

/-- Stability of `⊥(P ⇒ Q)` under left-application by a term satisfying `Sη`. -/
theorem SatisfiesSEta.app_image_leftOrth_impRaw_subset {K : AbstractKrivineStructure}
    {eHat : K.Term} (he : K.SatisfiesSEta eHat) (P Q : Set K.Stack) :
    K.app eHat '' K.leftOrth (K.impRaw P Q) ⊆ K.leftOrth (K.impRaw P Q) := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, π, hπ, rfl⟩
  exact he (K.orth_axS1 (ht (K.push s π) ⟨s, hs, π, hπ, rfl⟩))

/-- Equivalence of stability of `⊥(P ⇒ Q)` and `⊥(P ⇒_⊥ Q)` under left-application by `eHat`. -/
theorem app_image_leftOrth_impRaw_subset_iff_impClosed (eHat : K.Term) (P Q : Set K.Stack) :
    K.app eHat '' K.leftOrth (K.impRaw P Q) ⊆ K.leftOrth (K.impRaw P Q) ↔
      K.app eHat '' K.leftOrth (K.impClosed P Q) ⊆ K.leftOrth (K.impClosed P Q) := by
  rw [K.leftOrth_impClosed]

/-- Stability of `⊥(P ⇒_⊥ Q)` under left-application by a term satisfying `Sη`. -/
theorem SatisfiesSEta.app_image_leftOrth_impClosed_subset {K : AbstractKrivineStructure}
    {eHat : K.Term} (he : K.SatisfiesSEta eHat) (P Q : Set K.Stack) :
    K.app eHat '' K.leftOrth (K.impClosed P Q) ⊆ K.leftOrth (K.impClosed P Q) :=
  (K.app_image_leftOrth_impRaw_subset_iff_impClosed eHat P Q).1
    (he.app_image_leftOrth_impRaw_subset P Q)

/-- First inclusion of the `t`-parameterized `Sη` chain: `(t(⊥P))⊥ ⊆ {π | (eHat t)⊥ ⊇ (⊥P) · π}`. -/
theorem SatisfiesSEta.rightOrth_app_image_subset {K : AbstractKrivineStructure}
    {eHat : K.Term} (he : K.SatisfiesSEta eHat) (t : K.Term) (P : Set K.Stack) :
    K.rightOrth (K.app t '' K.leftOrth P) ⊆
      {π | K.pushSet (K.leftOrth P) {π} ⊆ K.rightOrth {K.app eHat t}} := by
  intro π hπ y hy
  rcases hy with ⟨s, hs, σ, hσ, rfl⟩
  rcases hσ with rfl
  rw [RealizabilityLattice.mem_rightOrth_singleton]
  exact he (hπ (K.app t s) ⟨s, hs, rfl⟩)

/-- Identification of `{π | (eHat t)⊥ ⊇ (⊥P) · π}` with `circRaw ({eHat t}⊥) P`, and its closure
with `circClosed ({eHat t}⊥) P`. -/
theorem rightOrth_leftOrth_setOf_pushSet_subset_eq_circClosed (eHat t : K.Term)
    (P : Set K.Stack) :
    K.rightOrth (K.leftOrth
      {π | K.pushSet (K.leftOrth P) {π} ⊆ K.rightOrth {K.app eHat t}}) =
      (K.circClosed (K.rightOrth {K.app eHat t}) P : Set K.Stack) := by
  have hSet : {π | K.pushSet (K.leftOrth P) {π} ⊆ K.rightOrth {K.app eHat t}} =
      K.circRaw (K.rightOrth {K.app eHat t}) P := by
    ext π
    simp only [Set.mem_ofPred_eq, PushRealizabilityLattice.mem_circRaw_iff,
      PushRealizabilityLattice.pushSet_subset_iff, Set.singleton_subset_iff,
      PushRealizabilityLattice.mem_rightConductor_iff]
  rw [hSet, PushRealizabilityLattice.coe_circClosed]

/-- Full chain `(t(⊥P))⊥ ⊆ (eHat t)⊥ ∘_⊥ P` for any `eHat` satisfying `Sη`. -/
theorem SatisfiesSEta.rightOrth_app_image_subset_circClosed {K : AbstractKrivineStructure}
    {eHat : K.Term} (he : K.SatisfiesSEta eHat) (t : K.Term) (P : Set K.Stack) :
    K.rightOrth (K.app t '' K.leftOrth P) ⊆
      (K.circClosed (K.rightOrth {K.app eHat t}) P : Set K.Stack) := by
  refine Set.Subset.trans (he.rightOrth_app_image_subset t P) ?_
  rw [← K.rightOrth_leftOrth_setOf_pushSet_subset_eq_circClosed eHat t P]
  exact K.subset_rightOrth_leftOrth _

/-- For `eHat` satisfying `Sη`, `P ♢ Q ⊆ (eHat(⊥P))⊥ ∘_⊥ Q`. -/
theorem SatisfiesSEta.diamond_subset_circClosed {K : AbstractKrivineStructure}
    {eHat : K.Term} (he : K.SatisfiesSEta eHat) (P Q : Set K.Stack) :
    (K.diamond P Q : Set K.Stack) ⊆
      (K.circClosed (K.rightOrth (K.app eHat '' K.leftOrth P)) Q : Set K.Stack) := by
  refine Set.Subset.trans (he.diamond_subset P Q) ?_
  rw [K.setOf_app_image_subset_leftOrth_eq]
  have hSet : {π | K.pushSet (K.leftOrth Q) {π} ⊆ K.rightOrth (K.app eHat '' K.leftOrth P)} =
      K.circRaw (K.rightOrth (K.app eHat '' K.leftOrth P)) Q := by
    ext π
    simp only [Set.mem_ofPred_eq, PushRealizabilityLattice.mem_circRaw_iff,
      PushRealizabilityLattice.pushSet_subset_iff, Set.singleton_subset_iff,
      PushRealizabilityLattice.mem_rightConductor_iff]
  rw [hSet]
  exact K.circRaw_subset_circClosed _ Q

/-- Adjunctor property in an AKS: for `eHat` satisfying `Sη`,
`(eHat(⊥P))⊥ ⊆ (eHat eHat)⊥ ∘_⊥ P`. -/
theorem SatisfiesSEta.rightOrth_app_image_self_subset_circClosed {K : AbstractKrivineStructure}
    {eHat : K.Term} (he : K.SatisfiesSEta eHat) (P : Set K.Stack) :
    K.rightOrth (K.app eHat '' K.leftOrth P) ⊆
      (K.circClosed (K.rightOrth {K.app eHat eHat}) P : Set K.Stack) :=
  he.rightOrth_app_image_subset_circClosed eHat P

/-- Partial converse of the half adjunction property in an abstract Krivine structure: if
`R ≤ P ∘_⊥ Q`, then `Q ⇒_⊥ R ⊆ (E(⊥P))⊥ ⊆ (E E)⊥ ∘_⊥ P`. -/
theorem adjunctionConverse {P Q R : K.ClosedStackSet} (hR : R ≤ K.circClosed P Q) :
    (K.impClosed Q R : Set K.Stack) ⊆ K.rightOrth (K.app K.eComb '' K.leftOrth P) ∧
      K.rightOrth (K.app K.eComb '' K.leftOrth P) ⊆
        (K.circClosed (K.rightOrth {K.adjunctor}) P : Set K.Stack) := by
  have hDiamond : R ≤ K.diamond P Q := hR.trans (K.circClosed_le_diamond P Q)
  have hLeft : K.app K.eComb '' K.leftOrth P ⊆ K.leftOrth (K.impRaw Q R) :=
    K.satisfiesSEta_eComb.app_image_subset_leftOrth_of_le_diamond hDiamond
  have hFirst : (K.impClosed Q R : Set K.Stack) ⊆
      K.rightOrth (K.app K.eComb '' K.leftOrth P) := by
    rw [PushRealizabilityLattice.coe_impClosed]
    exact K.rightOrth_anti hLeft
  have hSecond : K.rightOrth (K.app K.eComb '' K.leftOrth P) ⊆
      (K.circClosed (K.rightOrth {K.adjunctor}) P : Set K.Stack) := by
    rw [K.adjunctor_def]
    exact K.satisfiesSEta_eComb.rightOrth_app_image_self_subset_circClosed P
  exact ⟨hFirst, hSecond⟩

/-- Transitive consequence of the partial converse: if `R ≤ P ∘_⊥ Q`, then
`Q ⇒_⊥ R ≤ (E E)⊥ ∘_⊥ P`. -/
theorem impClosed_le_circClosed_adjunctor {P Q R : K.ClosedStackSet}
    (hR : R ≤ K.circClosed P Q) :
    K.impClosed Q R ≤ K.circClosed (K.rightOrth {K.adjunctor}) P := by
  rw [RealizabilityLattice.ClosedStackSet.le_iff_subset]
  exact (K.adjunctionConverse hR).1.trans (K.adjunctionConverse hR).2

end MainResults

section Witness

/-- A nontrivial concrete abstract Krivine structure on `Bool`, induced by the two-element
Boolean algebra with pole `t = false ∨ π = true`, application `t && s`, push `(!s) || π`,
store `!π`, and quasi-proof set `{true}`. -/
def boolModel : AbstractKrivineStructure.{0, 0} where
  Term := Bool
  Stack := Bool
  pole := {p | p.1 = false ∨ p.2 = true}
  push s π := !s || π
  app t s := t && s
  store π := !π
  qp := {true}
  qp_app {t u} ht hu := by
    simp only [Set.mem_singleton_iff] at ht hu ⊢
    subst ht hu
    rfl
  kComb := true
  sComb := true
  ccComb := true
  kComb_mem_qp := rfl
  sComb_mem_qp := rfl
  ccComb_mem_qp := rfl
  axS1 {t s π} h := by
    cases t <;> cases s <;> cases π <;> simp_all
  axS2 {t s π} h := by
    cases t <;> cases s <;> cases π <;> simp_all
  axS3 {t s u π} h := by
    cases t <;> cases s <;> cases u <;> cases π <;> simp_all
  axS4 {t π} h := by
    cases t <;> cases π <;> simp_all
  axS5 {t π π'} h := by
    cases t <;> cases π <;> cases π' <;> simp_all

@[simp]
theorem boolModel_orth_iff (t : boolModel.Term) (π : boolModel.Stack) :
    boolModel.orth t π ↔ t = false ∨ π = true :=
  Iff.rfl

/-- The pole of `boolModel` is nontrivial: `true` is not orthogonal to `false`. -/
theorem not_boolModel_orth_true_false : ¬ boolModel.orth true false := by
  intro h
  rcases h with h | h <;> cases h

/-- The quasi-proof set `{true}` of `boolModel` is proper: `false ∉ boolModel.qp`. -/
theorem false_notMem_boolModel_qp : false ∉ boolModel.qp := by
  intro h
  cases h

/-- In `boolModel`, `⊥ ≠ ⊤` in the complete lattice of closed stack sets. -/
theorem boolModel_bot_ne_top :
    (⊥ : boolModel.ClosedStackSet) ≠ ⊤ := by
  intro h
  have hFalse : (false : boolModel.Stack) ∈
      ((⊥ : boolModel.ClosedStackSet) : Set boolModel.Stack) := by
    rw [h]
    exact Set.mem_univ _
  rw [RealizabilityLattice.ClosedStackSet.coe_bot] at hFalse
  exact not_boolModel_orth_true_false
    (((RealizabilityLattice.mem_rightOrth_iff _).1 hFalse) true (Set.mem_univ _))

/-- The lattice of closed stack sets of `boolModel` is nontrivial. -/
instance instNontrivialClosedStackSetBoolModel : Nontrivial boolModel.ClosedStackSet :=
  ⟨⟨⊥, ⊤, boolModel_bot_ne_top⟩⟩

end Witness

end AbstractKrivineStructure

end Papers.arxiv_1410_5034
