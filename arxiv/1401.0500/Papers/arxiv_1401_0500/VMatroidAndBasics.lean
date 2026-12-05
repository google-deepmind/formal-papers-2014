module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Cameron, "Kinser inequalities and
   related matroids", arXiv:1401.0500 (v1), https://arxiv.org/abs/1401.0500. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.KinserInequality
public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Truncation
public import PaperLib.Combinatorics.MatroidRelaxation.Basic

import PaperLib.Combinatorics.Matroid.Intersection
import Mathlib.Tactic.TautoSet

/-!
# Chapter 1 & Chapter 2: Ingleton/Kinser Inequalities, V-Matroids, and Matroid Fundamentals

This module formalizes Chapters 1 and 2 of Amanda Cameron's *"Kinser inequalities and related
matroids"* (`final2.tex:85-291`) inside `namespace Papers.«arxiv-1401.0500»` under standard Lean
axioms.

## Contents

- **Chapter 1 (Definitions 1.1–1.2, Conjecture 1.3, Definition 1.4)**: Bridges to
  `Matroid.IngletonInequality`, `Matroid.KinserInequality`, and
  `Matroid.FiniteRankAxiomImpossibilityConjecture`, together with Vámos' `VMatroid` structure,
  finite-ground `VMatroid.toMatroid`, general iterated augmentation (`VMatroid.indep_aug_of_lt`,
  `VMatroid.indep_iterated_aug`) inducing a `Finitary` matroid `VMatroid.toFinitaryMatroid`, and
  non-trivial finite and infinite examples.
- **Chapter 2 (Definitions 2.1–2.17, Lemmas 2.3–2.16)**: Finite matroids and rank
  (`matroid_indep_empty`, `matroid_indep_subset`), rank axioms R1–R3 and the converse
  `matroidOfRank`, closure formula (Definition 2.4) and CL1–CL4 (`closure_cl1`, `closure_cl2`,
  `closure_cl3`, `closure_cl4`, `isFlat_iff_closure_eq`), circuit axioms C1–C3 (`isCircuit_c1`,
  `isCircuit_c2`, `isCircuit_c3`) and the converse `matroidOfCircuits`, relaxation, deletion,
  contraction, duality, Oxley Prop. 2.1.7 and Prop. 3.3.5 (with the rank-1 loop edge case),
  transversal matroids and bipartite matching, and rank-`(r - 1)` truncation.
-/

public section

namespace Papers.arxiv_1401_0500

open Set
open scoped Matroid

/-! ### Chapter 1: Ingleton, Kinser, and Representability Impossibility -/

section Chapter1Inequalities

variable {α : Type*}

/-- Expansion of the Ingleton inequality (`final2.tex`, Definition 1.1). -/
theorem ingletonInequality_iff (M : Matroid α) (X₁ X₂ X₃ X₄ : Set α) :
    M.IngletonInequality X₁ X₂ X₃ X₄ ↔
      M.rk X₃ + M.rk X₄ + M.rk (X₁ ∪ X₂) + M.rk (X₁ ∪ X₃ ∪ X₄) + M.rk (X₂ ∪ X₃ ∪ X₄) ≤
        M.rk (X₁ ∪ X₃) + M.rk (X₁ ∪ X₄) + M.rk (X₂ ∪ X₃) + M.rk (X₂ ∪ X₄) +
          M.rk (X₃ ∪ X₄) :=
  Matroid.ingletonInequality_def M X₁ X₂ X₃ X₄

/-- `Matroid.SatisfiesIngleton` is equivalent to testing all quadruples of subsets of `M.E`. -/
theorem satisfiesIngleton_iff_subsets (M : Matroid α) :
    M.SatisfiesIngleton ↔
      ∀ X₁ X₂ X₃ X₄ : Set α, X₁ ⊆ M.E → X₂ ⊆ M.E → X₃ ⊆ M.E → X₄ ⊆ M.E →
        M.IngletonInequality X₁ X₂ X₃ X₄ := by
  rw [Matroid.satisfiesIngleton_def]
  refine ⟨fun h X₁ X₂ X₃ X₄ _ _ _ _ ↦ h X₁ X₂ X₃ X₄, fun h X₁ X₂ X₃ X₄ ↦ ?_⟩
  have hsub := h (X₁ ∩ M.E) (X₂ ∩ M.E) (X₃ ∩ M.E) (X₄ ∩ M.E)
    inter_subset_right inter_subset_right inter_subset_right inter_subset_right
  have hu : ∀ A B : Set α, M.rk ((A ∩ M.E) ∪ (B ∩ M.E)) = M.rk (A ∪ B) := fun A B ↦ by
    rw [← union_inter_distrib_right, M.rk_inter_ground]
  have hu3 : ∀ A B C : Set α,
      M.rk ((A ∩ M.E) ∪ (B ∩ M.E) ∪ (C ∩ M.E)) = M.rk (A ∪ B ∪ C) := fun A B C ↦ by
    rw [← union_inter_distrib_right, ← union_inter_distrib_right, M.rk_inter_ground]
  simpa only [ingletonInequality_iff, M.rk_inter_ground, hu, hu3] using hsub

/-- The `4`-th Kinser inequality is equivalent to the Ingleton inequality (`final2.tex`, Ch. 1). -/
theorem kinserInequality_four_iff_ingleton (M : Matroid α) (X : Fin 4 → Set α) :
    M.KinserInequality 4 X ↔ M.IngletonInequality (X 0) (X 1) (X 2) (X 3) :=
  Matroid.kinserInequality_four_iff_ingleton M X

/-- Membership in `\mathcal{K}_4` is equivalent to satisfying the Ingleton condition. -/
theorem isInKinserClass_four_iff_satisfiesIngleton (M : Matroid α) :
    M.IsInKinserClass 4 ↔ M.SatisfiesIngleton :=
  Matroid.isInKinserClass_four_iff_satisfiesIngleton M

/-- Membership in `\mathcal{K}_n` (`n ≥ 4`) is equivalent to testing families of subsets of
`M.E`. -/
theorem isInKinserClass_iff_subsets (M : Matroid α) {n : ℕ} (hn : 4 ≤ n) :
    M.IsInKinserClass n ↔
      ∀ X : Fin n → Set α, (∀ i, X i ⊆ M.E) → M.kinserLHS n X ≤ M.kinserRHS n X := by
  rw [Matroid.isInKinserClass_iff, and_iff_right hn]
  refine ⟨fun h X _ ↦ h X, fun h X ↦ ?_⟩
  rw [← M.kinserLHS_inter_ground n X, ← M.kinserRHS_inter_ground n X]
  exact h (fun i ↦ X i ∩ M.E) (fun _ ↦ inter_subset_right)

/-- Every finite-rank linearly representable matroid satisfies all Kinser inequalities and the
Ingleton condition. -/
theorem isRepresentableOver_isInKinserClass {K : Type*} [DivisionRing K] {M : Matroid α}
    [M.RankFinite] (hrep : M.IsRepresentableOver K) {n : ℕ} (hn : 4 ≤ n) :
    M.IsInKinserClass n :=
  hrep.isInKinserClass hn

/-- Every finite-rank linearly representable matroid satisfies the Ingleton condition. -/
theorem isRepresentableOver_satisfiesIngleton {K : Type*} [DivisionRing K] {M : Matroid α}
    [M.RankFinite] (hrep : M.IsRepresentableOver K) : M.SatisfiesIngleton :=
  (isInKinserClass_four_iff_satisfiesIngleton M).mp (hrep.isInKinserClass le_rfl)

/-- Every finite-rank linearly representable matroid belongs to `\mathcal{K}_\infty`. -/
theorem isRepresentableOver_isInKinserClassInf {K : Type*} [DivisionRing K] {M : Matroid α}
    [M.RankFinite] (hrep : M.IsRepresentableOver K) : M.IsInKinserClassInf :=
  hrep.isInKinserClassInf

/-- Conjecture 1.3 (`final2.tex:123-126`): no finite list of quantifier-free rank
inequalities characterizes field-representable finite matroids. -/
theorem finiteRankAxiomImpossibilityConjecture_iff :
    Matroid.FiniteRankAxiomImpossibilityConjecture ↔
      ¬ ∃ (axioms : List (Σ k : ℕ, Matroid.RankFormula k)),
        ∀ (m : ℕ) (M : Matroid (Fin m)),
          (∃ (K : Type) (_ : Field K), M.IsRepresentableOver K) ↔
            ∀ a ∈ axioms, a.2.Holds M :=
  Matroid.finiteRankAxiomImpossibilityConjecture_def

end Chapter1Inequalities

/-! ### Chapter 1: V-Matroids (Definition 1.4, `final2.tex:130-140`) -/

section VMatroids

/-- A *V-matroid* (Definition 1.4, `final2.tex:130-138`): a possibly infinite ground set `E`
together with a collection `Indep` of finite subsets of `E` satisfying I1, I2, and the
unit-difference augmentation axiom I3 (`|J| = |I| + 1`). -/
structure VMatroid (α : Type*) where
  /-- The ground set `E`. -/
  E : Set α
  /-- Collection of independent sets (all finite subsets of `E`). -/
  Indep : Set α → Prop
  /-- Every independent set is finite. -/
  finite_of_indep : ∀ ⦃I : Set α⦄, Indep I → I.Finite
  /-- Every independent set is a subset of `E`. -/
  subset_ground : ∀ ⦃I : Set α⦄, Indep I → I ⊆ E
  /-- Axiom I1: `∅` is independent. -/
  indep_empty : Indep ∅
  /-- Axiom I2: subsets of independent sets are independent. -/
  indep_subset : ∀ ⦃I J : Set α⦄, Indep J → I ⊆ J → Indep I
  /-- Axiom I3: if `|J| = |I| + 1`, some element of `J \ I` extends `I`. -/
  indep_aug : ∀ ⦃I J : Set α⦄, Indep I → Indep J → J.ncard = I.ncard + 1 →
    ∃ x ∈ J \ I, Indep (insert x I)

namespace VMatroid

variable {α : Type*}

/-- Extensionality for `VMatroid`: equal ground sets and equal independence predicates. -/
@[ext] theorem ext {V₁ V₂ : VMatroid α} (hE : V₁.E = V₂.E)
    (hI : ∀ I, V₁.Indep I ↔ V₂.Indep I) : V₁ = V₂ := by
  cases V₁; cases V₂; dsimp only at hE; subst hE
  have hfun : _ = _ := funext fun I ↦ propext (hI I)
  subst hfun; rfl

/-- Exact paper-notation phrasing of I3 (`|I| = |J| + 1 → ∃ x ∈ I \ J, insert x J ∈ ℐ`). -/
theorem indep_aug_eq_succ (V : VMatroid α) {I J : Set α} (hI : V.Indep I) (hJ : V.Indep J)
    (hcard : I.ncard = J.ncard + 1) : ∃ x ∈ I \ J, V.Indep (insert x J) :=
  V.indep_aug hJ hI hcard

/-- General size augmentation (`|I| < |J|`) for any `VMatroid`, deduced from I2 and I3 by
shrinking `J` to cardinality `|I| + 1`. -/
theorem indep_aug_of_lt (V : VMatroid α) {I J : Set α} (hI : V.Indep I) (hJ : V.Indep J)
    (hlt : I.ncard < J.ncard) : ∃ x ∈ J \ I, V.Indep (insert x I) := by
  obtain ⟨J', hJ'J, hJ'card⟩ := Set.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  obtain ⟨x, hx, hins⟩ := V.indep_aug hI (V.indep_subset hJ hJ'J) hJ'card
  exact ⟨x, ⟨hJ'J hx.1, hx.2⟩, hins⟩

/-- Iterated augmentation for any `VMatroid`: if `|I| ≤ |J|`, then `I` extends inside `I ∪ J` to
an independent set of cardinality `|J|`. -/
theorem indep_iterated_aug (V : VMatroid α) {I J : Set α} (hI : V.Indep I) (hJ : V.Indep J)
    (hle : I.ncard ≤ J.ncard) :
    ∃ K, I ⊆ K ∧ K ⊆ I ∪ J ∧ V.Indep K ∧ K.ncard = J.ncard := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  induction k generalizing I with
  | zero => exact ⟨I, Subset.rfl, subset_union_left, hI, by omega⟩
  | succ k ih =>
    have hlt : I.ncard < J.ncard := by omega
    obtain ⟨x, hx, hins⟩ := V.indep_aug_of_lt hI hJ hlt
    have hIfin : I.Finite := V.finite_of_indep hI
    have hcard : J.ncard = (insert x I).ncard + k := by
      rw [ncard_insert_of_notMem hx.2 hIfin]; omega
    obtain ⟨K, hIK, hKIJ, hK, hKcard⟩ := ih hins (by omega) hcard
    exact ⟨K, (subset_insert x I).trans hIK,
      hKIJ.trans (union_subset (insert_subset (Or.inr hx.1) subset_union_left) subset_union_right),
      hK, hKcard⟩

/-- Every finite V-matroid (`V.E.Finite`) induces a finite `Matroid α`. -/
def toMatroid (V : VMatroid α) (hE : V.E.Finite) : Matroid α :=
  (IndepMatroid.ofFinite hE V.Indep V.indep_empty V.indep_subset
    (fun _ _ hI hJ hlt ↦ let ⟨x, hx, hins⟩ := V.indep_aug_of_lt hI hJ hlt; ⟨x, hx.1, hx.2, hins⟩)
    (fun _ hI ↦ V.subset_ground hI)).matroid

/-- Ground set of `V.toMatroid hE`. -/
@[simp] theorem toMatroid_ground (V : VMatroid α) (hE : V.E.Finite) :
    (V.toMatroid hE).E = V.E := by
  rw [toMatroid]; rfl

/-- Independence characterization of `V.toMatroid hE`. -/
@[simp] theorem toMatroid_indep_iff (V : VMatroid α) (hE : V.E.Finite) (I : Set α) :
    (V.toMatroid hE).Indep I ↔ V.Indep I := by
  rw [toMatroid]; rfl

/-- `V.toMatroid hE` is a finite matroid. -/
instance instFiniteToMatroid (V : VMatroid α) (hE : V.E.Finite) :
    (V.toMatroid hE).Finite := ⟨by rw [toMatroid_ground]; exact hE⟩

/-- Finitary independence closure of a `VMatroid`: all finite subsets of `S` are independent in
`V`. -/
def FinitaryIndep (V : VMatroid α) (S : Set α) : Prop :=
  ∀ J, J ⊆ S → J.Finite → V.Indep J

/-- Unfolded definition of `VMatroid.FinitaryIndep`. -/
theorem finitaryIndep_def (V : VMatroid α) (S : Set α) :
    V.FinitaryIndep S ↔ ∀ J, J ⊆ S → J.Finite → V.Indep J := Iff.rfl

/-- On a finite set `S`, `V.FinitaryIndep S` agrees with `V.Indep S`. -/
theorem finitaryIndep_iff_of_finite (V : VMatroid α) {S : Set α} (hS : S.Finite) :
    V.FinitaryIndep S ↔ V.Indep S :=
  ⟨fun h ↦ h S Subset.rfl hS, fun hS' _ hJS _ ↦ V.indep_subset hS' hJS⟩

/-- Every (possibly infinite) V-matroid induces a `Finitary` matroid `V.toFinitaryMatroid` via
its finitary independence closure. -/
def toFinitaryMatroid (V : VMatroid α) : Matroid α :=
  (IndepMatroid.ofFinitaryCardAugment V.E V.FinitaryIndep
    (fun _ hJ _ ↦ (subset_empty_iff.mp hJ) ▸ V.indep_empty)
    (fun _ _ hJ hIJ K hKI hKfin ↦ hJ K (hKI.trans hIJ) hKfin)
    (fun {I J} hI hIfin hJ hJfin hlt ↦ by
      obtain ⟨x, hx, hins⟩ := V.indep_aug_of_lt ((V.finitaryIndep_iff_of_finite hIfin).mp hI)
        ((V.finitaryIndep_iff_of_finite hJfin).mp hJ) hlt
      exact ⟨x, hx.1, hx.2, (V.finitaryIndep_iff_of_finite (hIfin.insert x)).mpr hins⟩)
    (fun _ h K hKI hKfin ↦ h K hKI hKfin K Subset.rfl hKfin)
    (fun _ hI x hx ↦ V.subset_ground (hI {x} (singleton_subset_iff.mpr hx) (finite_singleton x))
      rfl)).matroid

/-- Ground set of `V.toFinitaryMatroid`. -/
@[simp] theorem toFinitaryMatroid_ground (V : VMatroid α) :
    V.toFinitaryMatroid.E = V.E := by
  rw [toFinitaryMatroid]; rfl

/-- Independence characterization of `V.toFinitaryMatroid`. -/
@[simp] theorem toFinitaryMatroid_indep_iff (V : VMatroid α) (I : Set α) :
    V.toFinitaryMatroid.Indep I ↔ V.FinitaryIndep I := by
  rw [toFinitaryMatroid]; rfl

/-- On finite sets `I`, `V.toFinitaryMatroid.Indep I` is equivalent to `V.Indep I`. -/
theorem toFinitaryMatroid_indep_iff_of_finite (V : VMatroid α) {I : Set α} (hI : I.Finite) :
    V.toFinitaryMatroid.Indep I ↔ V.Indep I := by
  rw [toFinitaryMatroid_indep_iff, finitaryIndep_iff_of_finite V hI]

/-- `V.toFinitaryMatroid` is always a `Matroid.Finitary` matroid. -/
instance instFinitaryToFinitaryMatroid (V : VMatroid α) : V.toFinitaryMatroid.Finitary :=
  ⟨fun I hI ↦ by
    rw [toFinitaryMatroid_indep_iff, finitaryIndep_def]
    intro J hJI hJfin
    exact (toFinitaryMatroid_indep_iff_of_finite V hJfin).mp (hI J hJI hJfin)⟩

/-- When `V.E` is finite, `V.toMatroid hE` equals `V.toFinitaryMatroid`. -/
theorem toMatroid_eq_toFinitaryMatroid (V : VMatroid α) (hE : V.E.Finite) :
    V.toMatroid hE = V.toFinitaryMatroid := by
  refine Matroid.ext_indep (by rw [toMatroid_ground, toFinitaryMatroid_ground]) fun I hIE ↦ ?_
  rw [toMatroid_ground] at hIE
  rw [toMatroid_indep_iff, toFinitaryMatroid_indep_iff_of_finite V (hE.subset hIE)]

/-- Restrict any `Matroid α` to its finite independent sets, producing a `VMatroid α`. -/
def ofMatroid (M : Matroid α) : VMatroid α where
  E := M.E
  Indep I := M.Indep I ∧ I.Finite
  finite_of_indep _ h := h.2
  subset_ground _ h := h.1.subset_ground
  indep_empty := ⟨M.empty_indep, finite_empty⟩
  indep_subset _ _ hJ hIJ := ⟨hJ.1.subset hIJ, hJ.2.subset hIJ⟩
  indep_aug {I J} hI hJ hcard := by
    have hlt : I.encard < J.encard := by
      rw [← hI.2.cast_ncard_eq, ← hJ.2.cast_ncard_eq, Nat.cast_lt]; omega
    obtain ⟨x, hx, hins⟩ := hI.1.exists_insert_of_encard_lt hJ.1 hlt
    exact ⟨x, hx, hins, hI.2.insert x⟩

/-- Ground set of `VMatroid.ofMatroid M`. -/
@[simp] theorem ofMatroid_ground (M : Matroid α) : (ofMatroid M).E = M.E := by
  rw [ofMatroid]

/-- Independence characterization of `VMatroid.ofMatroid M`. -/
@[simp] theorem ofMatroid_indep_iff (M : Matroid α) (I : Set α) :
    (ofMatroid M).Indep I ↔ M.Indep I ∧ I.Finite := by
  rw [ofMatroid]

/-- For any `Finitary` matroid `M`, `(VMatroid.ofMatroid M).toFinitaryMatroid = M`. -/
theorem ofMatroid_toFinitaryMatroid (M : Matroid α) [M.Finitary] :
    (ofMatroid M).toFinitaryMatroid = M := by
  refine Matroid.ext_indep (by rw [toFinitaryMatroid_ground, ofMatroid_ground]) fun I _ ↦ ?_
  rw [toFinitaryMatroid_indep_iff, finitaryIndep_def, Matroid.indep_iff_forall_finite_subset_indep]
  exact ⟨fun h J hJI hJfin ↦ (h J hJI hJfin).1, fun h J hJI hJfin ↦ ⟨h J hJI hJfin, hJfin⟩⟩

/-- For any finite matroid `M`, `(VMatroid.ofMatroid M).toMatroid hE = M`. -/
theorem ofMatroid_toMatroid (M : Matroid α) [M.Finite] :
    (ofMatroid M).toMatroid (by rw [ofMatroid_ground]; exact M.ground_finite) = M := by
  rw [toMatroid_eq_toFinitaryMatroid, ofMatroid_toFinitaryMatroid]

/-- The free V-matroid on a (possibly infinite) ground set `E`. -/
def freeOn (E : Set α) : VMatroid α where
  E := E
  Indep I := I ⊆ E ∧ I.Finite
  finite_of_indep _ h := h.2
  subset_ground _ h := h.1
  indep_empty := ⟨empty_subset E, finite_empty⟩
  indep_subset _ _ hJ hIJ := ⟨hIJ.trans hJ.1, hJ.2.subset hIJ⟩
  indep_aug {I J} hI hJ hcard := by
    have hlt : I.ncard < J.ncard := by omega
    have hnot : ¬ J ⊆ I := fun hsub ↦ by
      have := ncard_le_ncard hsub hI.2
      omega
    obtain ⟨x, hxJ, hxI⟩ := not_subset.mp hnot
    exact ⟨x, ⟨hxJ, hxI⟩, insert_subset (hJ.1 hxJ) hI.1, hI.2.insert x⟩

/-- Ground set of `VMatroid.freeOn E`. -/
@[simp] theorem freeOn_ground (E : Set α) : (freeOn E).E = E := by
  rw [freeOn]

/-- Independence characterization of `VMatroid.freeOn E`. -/
@[simp] theorem freeOn_indep_iff (E I : Set α) :
    (freeOn E).Indep I ↔ I ⊆ E ∧ I.Finite := by
  rw [freeOn]

/-- The finitary matroid induced by `VMatroid.freeOn E` equals `Matroid.freeOn E`. -/
theorem freeOn_toFinitaryMatroid (E : Set α) :
    (freeOn E).toFinitaryMatroid = Matroid.freeOn E := by
  refine Matroid.ext_indep (by rw [toFinitaryMatroid_ground, freeOn_ground, Matroid.freeOn_ground])
    fun I hIE ↦ ?_
  rw [toFinitaryMatroid_ground, freeOn_ground] at hIE
  simp only [toFinitaryMatroid_indep_iff, finitaryIndep_def, freeOn_indep_iff,
    Matroid.freeOn_indep_iff]
  exact ⟨fun _ ↦ hIE, fun h J hJI hJfin ↦ ⟨hJI.trans h, hJfin⟩⟩

/-- The finite matroid induced by `VMatroid.freeOn E` (`E.Finite`) equals `Matroid.freeOn E`. -/
theorem freeOn_toMatroid {E : Set α} (hE : E.Finite) :
    (freeOn E).toMatroid (by rw [freeOn_ground]; exact hE) = Matroid.freeOn E := by
  rw [toMatroid_eq_toFinitaryMatroid, freeOn_toFinitaryMatroid]

/-- The uniform V-matroid of rank `k` on a (possibly infinite) ground set `E`. -/
def unifOn (E : Set α) (k : ℕ) : VMatroid α where
  E := E
  Indep I := I ⊆ E ∧ I.Finite ∧ I.ncard ≤ k
  finite_of_indep _ h := h.2.1
  subset_ground _ h := h.1
  indep_empty := ⟨empty_subset E, finite_empty, by simp⟩
  indep_subset _ _ hJ hIJ := ⟨hIJ.trans hJ.1, hJ.2.1.subset hIJ,
    (ncard_le_ncard hIJ hJ.2.1).trans hJ.2.2⟩
  indep_aug {I J} hI hJ hcard := by
    have hnot : ¬ J ⊆ I := fun hsub ↦ by
      have := ncard_le_ncard hsub hI.2.1
      omega
    obtain ⟨x, hxJ, hxI⟩ := not_subset.mp hnot
    refine ⟨x, ⟨hxJ, hxI⟩, insert_subset (hJ.1 hxJ) hI.1, hI.2.1.insert x, ?_⟩
    rw [ncard_insert_of_notMem hxI hI.2.1]
    omega

/-- Ground set of `VMatroid.unifOn E k`. -/
@[simp] theorem unifOn_ground (E : Set α) (k : ℕ) : (unifOn E k).E = E := by
  rw [unifOn]

/-- Independence characterization of `VMatroid.unifOn E k`. -/
@[simp] theorem unifOn_indep_iff (E : Set α) (k : ℕ) (I : Set α) :
    (unifOn E k).Indep I ↔ I ⊆ E ∧ I.Finite ∧ I.ncard ≤ k := by
  rw [unifOn]

/-- The finitary matroid induced by `VMatroid.unifOn E k` equals `Matroid.unifOn E k`. -/
theorem unifOn_toFinitaryMatroid (E : Set α) (k : ℕ) :
    (unifOn E k).toFinitaryMatroid = Matroid.unifOn E k := by
  refine Matroid.ext_indep (by rw [toFinitaryMatroid_ground, unifOn_ground, Matroid.unifOn_ground])
    fun I hIE ↦ ?_
  rw [toFinitaryMatroid_ground, unifOn_ground] at hIE
  rw [toFinitaryMatroid_indep_iff, finitaryIndep_def, Matroid.unifOn_indep_iff,
    and_iff_right hIE]
  constructor
  · intro h
    by_cases hIfin : I.Finite
    · rw [← hIfin.cast_ncard_eq, Nat.cast_le]
      exact (h I Subset.rfl hIfin).2.2
    · obtain ⟨J, hJI, hJfin, hJcard⟩ := Set.Infinite.exists_subset_ncard_eq hIfin (k + 1)
      have hle := (h J hJI hJfin).2.2
      omega
  · intro hcard J hJI hJfin
    have hJe : J.encard ≤ k := (encard_mono hJI).trans hcard
    rw [← hJfin.cast_ncard_eq, Nat.cast_le] at hJe
    exact ⟨hJI.trans hIE, hJfin, hJe⟩

end VMatroid

/-- Concrete finite non-trivial `VMatroid` example on `Fin 3`. -/
def exampleVMatroidFinite : VMatroid (Fin 3) := VMatroid.freeOn Set.univ

/-- Properties of the finite non-trivial `VMatroid` example on `Fin 3`. -/
theorem exampleVMatroidFinite_props :
    exampleVMatroidFinite.E.Finite ∧ exampleVMatroidFinite.Indep {0, 1} ∧
      exampleVMatroidFinite.toMatroid
        (by rw [exampleVMatroidFinite, VMatroid.freeOn_ground]; exact Set.finite_univ) =
        Matroid.freeOn Set.univ :=
  ⟨by rw [exampleVMatroidFinite, VMatroid.freeOn_ground]; exact Set.finite_univ,
    by rw [exampleVMatroidFinite, VMatroid.freeOn_indep_iff]
       exact ⟨subset_univ _, (finite_singleton _).insert _⟩,
    by change (VMatroid.freeOn Set.univ).toMatroid _ = _
       exact VMatroid.freeOn_toMatroid Set.finite_univ⟩

/-- Concrete infinite non-trivial `VMatroid` example on `ℕ` (free V-matroid on `ℕ`). -/
def exampleVMatroidNat : VMatroid ℕ := VMatroid.freeOn Set.univ

/-- Properties of `exampleVMatroidNat`: infinite ground set, finite independent subsets, `Set.univ`
is not in `V.Indep` yet is independent in `V.toFinitaryMatroid`. -/
theorem exampleVMatroidNat_props :
    exampleVMatroidNat.E.Infinite ∧ exampleVMatroidNat.Indep {0, 1} ∧
      ¬ exampleVMatroidNat.Indep Set.univ ∧
      exampleVMatroidNat.toFinitaryMatroid = Matroid.freeOn Set.univ ∧
      exampleVMatroidNat.toFinitaryMatroid.Indep Set.univ := by
  refine ⟨by rw [exampleVMatroidNat, VMatroid.freeOn_ground]; exact Set.infinite_univ,
    by rw [exampleVMatroidNat, VMatroid.freeOn_indep_iff]
       exact ⟨subset_univ _, (finite_singleton _).insert _⟩,
    fun h ↦ by
      rw [exampleVMatroidNat, VMatroid.freeOn_indep_iff] at h
      exact Set.infinite_univ h.2,
    by rw [exampleVMatroidNat, VMatroid.freeOn_toFinitaryMatroid],
    by rw [exampleVMatroidNat, VMatroid.freeOn_toFinitaryMatroid]
       exact Matroid.freeOn_indep_iff.mpr Subset.rfl⟩

/-- Concrete infinite finite-rank `VMatroid` example (`U_{2,\infty}` on `ℕ`). -/
def exampleVMatroidNatUnif : VMatroid ℕ := VMatroid.unifOn Set.univ 2

/-- Properties of `exampleVMatroidNatUnif`: infinite ground set, finite rank `2`, and exact
agreement between `Indep` and `toFinitaryMatroid.Indep`. -/
theorem exampleVMatroidNatUnif_props :
    exampleVMatroidNatUnif.E.Infinite ∧ exampleVMatroidNatUnif.toFinitaryMatroid.rank = 2 ∧
      ∀ I, exampleVMatroidNatUnif.Indep I ↔ exampleVMatroidNatUnif.toFinitaryMatroid.Indep I := by
  refine ⟨by rw [exampleVMatroidNatUnif, VMatroid.unifOn_ground]; exact Set.infinite_univ,
    ?_, fun I ↦ ?_⟩
  · rw [exampleVMatroidNatUnif, VMatroid.unifOn_toFinitaryMatroid]
    apply ENat.natCast_inj.mp
    rw [Matroid.cast_rank_eq, Matroid.unifOn_eRank_eq, Set.infinite_univ.encard_eq]
    rfl
  · rw [exampleVMatroidNatUnif, VMatroid.unifOn_toFinitaryMatroid, Matroid.unifOn_indep_iff,
      VMatroid.unifOn_indep_iff]
    constructor
    · rintro ⟨hIE, hIfin, hcard⟩
      exact ⟨hIE, by rw [← hIfin.cast_ncard_eq, Nat.cast_le]; exact hcard⟩
    · rintro ⟨hIE, hcard⟩
      have hIfin : I.Finite := Set.finite_of_encard_le_coe hcard
      rw [← hIfin.cast_ncard_eq, Nat.cast_le] at hcard
      exact ⟨hIE, hIfin, hcard⟩

end VMatroids

/-! ### Chapter 2: Matroid Axioms, Rank, and Rank Converse (`final2.tex:156-184`) -/

section Chapter2Rank

variable {α : Type*}

/-- Axiom I1 (`final2.tex:160`): `∅` is independent in any matroid. -/
theorem matroid_indep_empty (M : Matroid α) : M.Indep ∅ := M.empty_indep

/-- Axiom I2 (`final2.tex:161`): subsets of independent sets are independent. -/
theorem matroid_indep_subset (M : Matroid α) {I J : Set α} (hJ : M.Indep J) (hIJ : I ⊆ J) :
    M.Indep I := hJ.subset hIJ

/-- Axiom I3 (`final2.tex:162`): cardinality augmentation for finite independent sets. -/
theorem matroid_indep_aug_ncard (M : Matroid α) [M.RankFinite] {I J : Set α} (hI : M.Indep I)
    (hJ : M.Indep J) (hlt : I.ncard < J.ncard) : ∃ x ∈ J \ I, M.Indep (insert x I) := by
  refine hI.exists_insert_of_encard_lt hJ ?_
  rwa [← hI.finite.cast_ncard_eq, ← hJ.finite.cast_ncard_eq, Nat.cast_lt]

/-- Loops (`final2.tex:166`): a dependent set of cardinality `1` is a singleton `{e}` where
`M.IsLoop e`. -/
theorem dep_ncard_eq_one_iff (M : Matroid α) {X : Set α} :
    M.Dep X ∧ X.ncard = 1 ↔ ∃ e, X = {e} ∧ M.IsLoop e := by
  constructor
  · rintro ⟨hdep, hcard⟩
    obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp hcard
    exact ⟨e, rfl, Matroid.singleton_dep.mp hdep⟩
  · rintro ⟨e, rfl, he⟩
    exact ⟨he.dep, ncard_singleton e⟩

/-- Rank realization (Definition 2.2, `final2.tex:168-171`): for any finite-rank subset `X`,
`M.rk X` is the maximum cardinality of an independent subset of `X`. -/
theorem rk_eq_max_indep_ncard (M : Matroid α) {X : Set α} (hX : M.IsRkFinite X) :
    (∃ I ⊆ X, M.Indep I ∧ I.ncard = M.rk X) ∧
      (∀ J ⊆ X, M.Indep J → J.ncard ≤ M.rk X) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  refine ⟨⟨I, hI.subset, hI.indep, hI.rk_eq_ncard.symm⟩, fun J hJX hJ ↦ ?_⟩
  rw [← hJ.rk_eq_ncard]
  exact Matroid.rk_mono_of_isRkFinite hX hJX

/-- Rank as `sSup` of cardinalities of independent subsets of `X` (Definition 2.2). -/
theorem rk_eq_sSup_indep_ncard (M : Matroid α) {X : Set α} (hX : M.IsRkFinite X) :
    M.rk X = sSup {k : ℕ | ∃ I ⊆ X, M.Indep I ∧ I.ncard = k} := by
  obtain ⟨⟨I, hIX, hI, hIcard⟩, hle⟩ := rk_eq_max_indep_ncard M hX
  refine le_antisymm ?_ (csSup_le ⟨0, ∅, empty_subset X, M.empty_indep, ncard_empty α⟩ ?_)
  · refine le_csSup ⟨M.rk X, ?_⟩ ⟨I, hIX, hI, hIcard⟩
    rintro _ ⟨J, hJX, hJ, rfl⟩; exact hle J hJX hJ
  · rintro _ ⟨J, hJX, hJ, rfl⟩; exact hle J hJX hJ

/-- Rank axiom R1 (Lemma 2.3, `final2.tex:177`): `M.rk X ≤ X.ncard` for `X.Finite`. -/
theorem rk_r1_of_finite (M : Matroid α) {X : Set α} (hX : X.Finite) : M.rk X ≤ X.ncard :=
  Matroid.rk_le_ncard hX

/-- Rank axiom R1 on a finite matroid for subsets `X ⊆ M.E`. -/
theorem rk_r1 (M : Matroid α) [M.Finite] {X : Set α} (hX : X ⊆ M.E) : M.rk X ≤ X.ncard :=
  Matroid.rk_le_ncard (M.set_finite X hX)

/-- Rank axiom R2 (Lemma 2.3, `final2.tex:178`): monotonicity of rank. -/
theorem rk_r2 (M : Matroid α) [M.RankFinite] {Y X : Set α} (hYX : Y ⊆ X) : M.rk Y ≤ M.rk X :=
  M.rk_mono hYX

/-- Rank axiom R3 (Lemma 2.3, `final2.tex:179`): submodularity of rank. -/
theorem rk_r3 (M : Matroid α) [M.RankFinite] (X Y : Set α) :
    M.rk (X ∪ Y) + M.rk (X ∩ Y) ≤ M.rk X + M.rk Y := by
  rw [add_comm (M.rk (X ∪ Y)) (M.rk (X ∩ Y))]
  exact M.rk_submod X Y

/-- `final2.tex:183`: a finite subset `X ⊆ M.E` is independent iff `M.rk X = X.ncard`. -/
theorem indep_iff_rk_eq_ncard (M : Matroid α) [M.Finite] {X : Set α} (hX : X ⊆ M.E) :
    M.Indep X ↔ M.rk X = X.ncard := by
  refine ⟨Matroid.Indep.rk_eq_ncard, fun h ↦ ?_⟩
  rw [← M.nullity_eq_zero_iff_indep hX (M.set_finite X hX), M.nullity_def,
    inter_eq_self_of_subset_left hX, h, Nat.sub_self]

/-- `final2.tex:183`: `B` is a basis of `M` iff `B` is independent and `M.rk B = M.rank`. -/
theorem isBase_iff_indep_and_rk_eq_rank (M : Matroid α) [M.RankFinite] {B : Set α} :
    M.IsBase B ↔ M.Indep B ∧ M.rk B = M.rank := by
  refine ⟨fun hB ↦ ⟨hB.indep, by rw [hB.indep.rk_eq_ncard, hB.ncard_eq_rank]⟩,
    fun ⟨hB, hrk⟩ ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := hB.exists_isBase_superset
  have hle : B'.ncard ≤ B.ncard := by rw [hB'.ncard_eq_rank, ← hrk, hB.rk_eq_ncard]
  rwa [Set.eq_of_subset_of_ncard_le hBB' hle hB'.finite]

/-- `final2.tex:183`: a subset `S ⊆ M.E` is spanning iff `M.rk S = M.rank`. -/
theorem spanning_iff_rk_eq_rank (M : Matroid α) [M.RankFinite] {S : Set α} (hS : S ⊆ M.E) :
    M.Spanning S ↔ M.rk S = M.rank := by
  refine ⟨fun h ↦ by rw [Matroid.rk_def, h.eRk_eq, Matroid.rank_def], fun h ↦ ?_⟩
  obtain ⟨I, hI⟩ := M.exists_isBasis S
  have hIB : M.IsBase I := (isBase_iff_indep_and_rk_eq_rank M).mpr
    ⟨hI.indep, by rw [← h, hI.indep.rk_eq_ncard, hI.rk_eq_ncard]⟩
  exact ⟨(M.closure_subset_ground S).antisymm
    (hIB.closure_eq.symm.subset.trans (M.closure_mono hI.subset)), hS⟩

private lemma isMatroidRankOn_of_r123 {E : Set α} (r : Set α → ℕ)
    (hr1 : ∀ X ⊆ E, r X ≤ X.ncard)
    (hr2 : ∀ ⦃Y X⦄, Y ⊆ X → X ⊆ E → r Y ≤ r X)
    (hr3 : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y) :
    Matroid.IsMatroidRankOn E r := by
  refine ⟨Nat.eq_zero_of_le_zero ((hr1 ∅ (empty_subset E)).trans_eq (ncard_empty α)),
    fun X hX e he ↦ ⟨hr2 (subset_insert e X) (insert_subset he hX), ?_⟩,
    fun X hX Y hY ↦ (add_comm (r (X ∩ Y)) (r (X ∪ Y))).trans_le (hr3 hX hY)⟩
  have hsub := hr3 hX (singleton_subset_iff.mpr he)
  have hr_e : r {e} ≤ 1 := (hr1 {e} (singleton_subset_iff.mpr he)).trans_eq (ncard_singleton e)
  rw [union_singleton] at hsub
  omega

/-- Converse of Lemma 2.3 (`final2.tex:173-181`): any rank function `r : Set α → ℕ`
on a finite set `E` satisfying R1, R2, R3 determines a finite `Matroid α`. -/
def matroidOfRank {E : Set α} (hE : E.Finite) (r : Set α → ℕ)
    (hr1 : ∀ X ⊆ E, r X ≤ X.ncard)
    (hr2 : ∀ ⦃Y X⦄, Y ⊆ X → X ⊆ E → r Y ≤ r X)
    (hr3 : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y) : Matroid α :=
  Matroid.ofSubmodularRank hE r (isMatroidRankOn_of_r123 r hr1 hr2 hr3)

section MatroidOfRankAPI

variable {E : Set α} {hE : E.Finite} {r : Set α → ℕ}
  {hr1 : ∀ X ⊆ E, r X ≤ X.ncard}
  {hr2 : ∀ ⦃Y X⦄, Y ⊆ X → X ⊆ E → r Y ≤ r X}
  {hr3 : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y}

/-- Ground set of `matroidOfRank`. -/
@[simp] theorem matroidOfRank_ground : (matroidOfRank hE r hr1 hr2 hr3).E = E := by
  rw [matroidOfRank]; rfl

/-- `matroidOfRank` produces a finite matroid. -/
instance instFiniteMatroidOfRank : (matroidOfRank hE r hr1 hr2 hr3).Finite := by
  rw [matroidOfRank]; infer_instance

/-- Independence characterization of `matroidOfRank`. -/
@[simp] theorem matroidOfRank_indep_iff (I : Set α) :
    (matroidOfRank hE r hr1 hr2 hr3).Indep I ↔ I ⊆ E ∧ r I = I.ncard := by
  rw [matroidOfRank]; exact Matroid.ofSubmodularRank_indep_iff

/-- Subset rank of `matroidOfRank` agrees with `r` on all `X ⊆ E`. -/
@[simp] theorem matroidOfRank_rk {X : Set α} (hX : X ⊆ E) :
    (matroidOfRank hE r hr1 hr2 hr3).rk X = r X := by
  rw [matroidOfRank]; exact Matroid.ofSubmodularRank_rk_eq hX

/-- Unconditional subset rank of `matroidOfRank`. -/
theorem matroidOfRank_rk' (X : Set α) :
    (matroidOfRank hE r hr1 hr2 hr3).rk X = r (X ∩ E) := by
  rw [matroidOfRank]; exact Matroid.ofSubmodularRank_rk_eq' hE r _ X

/-- Total rank of `matroidOfRank` equals `r E`. -/
@[simp] theorem matroidOfRank_rank : (matroidOfRank hE r hr1 hr2 hr3).rank = r E := by
  rw [matroidOfRank]; exact Matroid.ofSubmodularRank_rank_eq hE r _

end MatroidOfRankAPI

/-- Every finite matroid is recovered from its rank function via `matroidOfRank`. -/
theorem matroidOfRank_self (M : Matroid α) [M.Finite] :
    matroidOfRank M.ground_finite M.rk (fun _ hX ↦ rk_r1 M hX) (fun _ _ h _ ↦ rk_r2 M h)
      (fun X Y _ _ ↦ rk_r3 M X Y) = M := by
  rw [matroidOfRank]
  exact (Matroid.eq_ofSubmodularRank M).symm

end Chapter2Rank

/-! ### Chapter 2: Closure and Circuit Axioms (`final2.tex:187-213`) -/

section Chapter2ClosureAndCircuits

variable {α : Type*}

/-- Closure rank formula (Definition 2.4, `final2.tex:188`), guarded for arbitrary `X` by
intersecting with `M.E`. -/
theorem closure_eq_union_rk_insert (M : Matroid α) {X : Set α} (hX : M.IsRkFinite X) :
    M.closure X = (X ∩ M.E) ∪ {e ∈ M.E \ (X ∩ M.E) | M.rk (insert e X) = M.rk X} := by
  ext e
  simp only [mem_union, mem_sdiff]
  constructor
  · intro he
    by_cases heX : e ∈ X ∩ M.E
    · exact Or.inl heX
    · have heE : e ∈ M.E := M.closure_subset_ground X he
      exact Or.inr ⟨⟨heE, heX⟩, (M.mem_closure_iff_rk_insert_eq hX heE).mp he⟩
  · rintro (heX | ⟨⟨heE, _⟩, hrk⟩)
    · exact M.inter_ground_subset_closure X heX
    · exact (M.mem_closure_iff_rk_insert_eq hX heE).mpr hrk

/-- Closure rank formula (Definition 2.4, `final2.tex:188`) for `X ⊆ M.E`. -/
theorem closure_eq_union_rk_insert_of_subset (M : Matroid α) [M.RankFinite] {X : Set α}
    (hX : X ⊆ M.E) :
    M.closure X = X ∪ {e ∈ M.E \ X | M.rk (insert e X) = M.rk X} := by
  simpa [inter_eq_self_of_subset_left hX] using
    closure_eq_union_rk_insert M (M.isRkFinite_set X)

/-- Closure axiom CL1 (Lemma 2.5, `final2.tex:195`). -/
theorem closure_cl1 (M : Matroid α) {X : Set α} (hX : X ⊆ M.E) : X ⊆ M.closure X :=
  M.subset_closure X hX

/-- Closure axiom CL2 (Lemma 2.5, `final2.tex:196`). -/
theorem closure_cl2 (M : Matroid α) {X Y : Set α} (hXY : X ⊆ Y) : M.closure X ⊆ M.closure Y :=
  M.closure_subset_closure hXY

/-- Closure axiom CL3 (Lemma 2.5, `final2.tex:197`). -/
theorem closure_cl3 (M : Matroid α) (X : Set α) : M.closure (M.closure X) = M.closure X :=
  M.closure_closure X

/-- Closure axiom CL4 (Lemma 2.5, `final2.tex:198`, MacLane–Steinitz exchange). -/
theorem closure_cl4 (M : Matroid α) {X : Set α} {x y : α}
    (hy : y ∈ M.closure (insert x X) \ M.closure X) : x ∈ M.closure (insert y X) :=
  M.mem_closure_insert hy.2 hy.1

/-- `final2.tex:202`: `F` is a flat iff `M.closure F = F`. -/
theorem isFlat_iff_closure_eq (M : Matroid α) {F : Set α} : M.IsFlat F ↔ M.closure F = F :=
  Matroid.isFlat_iff_closure_eq

/-- `final2.tex:202`: in a finite-rank matroid, `H` is a hyperplane iff `H` is a flat of rank
`M.rank - 1` (written `M.rk H + 1 = M.rank` so rank `0` requires no subtraction guard). -/
theorem isHyperplane_iff_isFlat_and_rk_add_one (M : Matroid α) [M.RankFinite] {H : Set α} :
    M.IsHyperplane H ↔ M.IsFlat H ∧ M.rk H + 1 = M.rank :=
  Matroid.isHyperplane_iff_rk_add_one_eq_rank

/-- Circuit axiom C1 (Lemma 2.6, `final2.tex:209`): `∅` is not a circuit. -/
theorem isCircuit_c1 (M : Matroid α) : ¬ M.IsCircuit ∅ := M.empty_not_isCircuit

/-- Circuit axiom C2 (Lemma 2.6, `final2.tex:210`): circuits form an antichain. -/
theorem isCircuit_c2 (M : Matroid α) {C D : Set α} (hC : M.IsCircuit C) (hD : M.IsCircuit D)
    (hCD : C ⊆ D) : C = D :=
  hC.eq_of_subset_isCircuit hD hCD

/-- Standard circuit elimination C3 (`e ∈ C ∩ D`). -/
theorem isCircuit_c3 (M : Matroid α) {C D : Set α} (hC : M.IsCircuit C) (hD : M.IsCircuit D)
    (hne : C ≠ D) {e : α} (_ : e ∈ C ∩ D) : ∃ Z ⊆ (C ∪ D) \ {e}, M.IsCircuit Z :=
  hC.elimination hD hne e

/-- Circuit elimination C3 in the `e ∈ C ∪ D` form written in `final2.tex:211`. -/
theorem isCircuit_c3_union (M : Matroid α) {C D : Set α} (hC : M.IsCircuit C)
    (hD : M.IsCircuit D) (hne : C ≠ D) {e : α} (_ : e ∈ C ∪ D) :
    ∃ Z ⊆ (C ∪ D) \ {e}, M.IsCircuit Z :=
  hC.elimination hD hne e

/-- Equivalence between `e ∈ C ∩ D` and `e ∈ C ∪ D` in circuit elimination C3: when `e ∉ C ∩ D`,
`(C ∪ D) \ {e}` trivially contains either `C` or `D`. -/
theorem c3_union_iff_c3_inter (𝒞 : Set α → Prop) :
    (∀ C D e, 𝒞 C → 𝒞 D → C ≠ D → e ∈ C ∪ D → ∃ Z ⊆ (C ∪ D) \ {e}, 𝒞 Z) ↔
      (∀ C D e, 𝒞 C → 𝒞 D → C ≠ D → e ∈ C ∩ D → ∃ Z ⊆ (C ∪ D) \ {e}, 𝒞 Z) := by
  refine ⟨fun h C D e hC hD hne he ↦ h C D e hC hD hne (Or.inl he.1),
    fun h C D e hC hD hne he ↦ ?_⟩
  by_cases heC : e ∈ C
  · by_cases heD : e ∈ D
    · exact h C D e hC hD hne ⟨heC, heD⟩
    · exact ⟨D, subset_sdiff_singleton subset_union_right heD, hD⟩
  · exact ⟨C, subset_sdiff_singleton subset_union_left heC, hC⟩

private lemma circuit_indep_aug_of_c123 {E : Set α} (hE : E.Finite) (𝒞 : Set α → Prop)
    (hc3 : ∀ ⦃C D e⦄, 𝒞 C → 𝒞 D → C ≠ D → e ∈ C ∩ D → ∃ Z ⊆ (C ∪ D) \ {e}, 𝒞 Z) :
    ∀ ⦃I J⦄, (I ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ I) → (J ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ J) →
      I.ncard < J.ncard → ∃ e ∈ J, e ∉ I ∧ (insert e I ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ insert e I) := by
  classical
  let Ind : Set α → Prop := fun I ↦ I ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ I
  intro I J hI hJ hlt
  let S : Set (Set α) := {K | K ⊆ I ∪ J ∧ Ind K ∧ I.ncard < K.ncard}
  have hSfin : S.Finite :=
    (hE.subset (union_subset hI.1 hJ.1)).finite_subsets.subset fun _ hK ↦ hK.1
  have hJS : J ∈ S := ⟨subset_union_right, hJ, hlt⟩
  obtain ⟨K, hKS, hKmax⟩ := Set.Finite.exists_maximalFor (fun K ↦ (K ∩ I).ncard) S hSfin ⟨J, hJS⟩
  obtain ⟨hKIJ, hKind, hIKcard⟩ := hKS
  have hKfin : K.Finite := hE.subset hKind.1
  have hIfin : I.Finite := hE.subset hI.1
  by_cases hIK : I ⊆ K
  · have hne : I ≠ K := fun heq ↦ by rw [heq] at hIKcard; exact lt_irrefl _ hIKcard
    obtain ⟨e, heK, heI⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hIK hne)
    have heJ : e ∈ J := (hKIJ heK).resolve_left heI
    exact ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1, fun C hC hCI ↦
      hKind.2 C hC (hCI.trans (insert_subset heK hIK))⟩
  · obtain ⟨x, hxI, hxK⟩ := not_subset.mp hIK
    have hxInd : ¬ Ind (insert x K) := fun hind ↦ by
      have hmem : insert x K ∈ S := ⟨insert_subset (Or.inl hxI) hKIJ, hind, by
        rw [ncard_insert_of_notMem hxK hKfin]; exact Nat.lt_succ_of_lt hIKcard⟩
      have hle := hKmax hmem
      dsimp only at hle
      have hinter : (insert x K ∩ I) = insert x (K ∩ I) := by
        ext z; simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨hz, hzI⟩ ↦ hz.elim Or.inl fun h ↦ Or.inr ⟨h, hzI⟩,
          fun hz ↦ hz.elim (fun hzx ↦ ⟨Or.inl hzx, hzx ▸ hxI⟩)
            fun ⟨hzK, hzI⟩ ↦ ⟨Or.inr hzK, hzI⟩⟩
      have hnotMem : x ∉ K ∩ I := fun h ↦ hxK ((mem_inter_iff x K I).mp h).1
      rw [hinter, ncard_insert_of_notMem hnotMem (hKfin.inter_of_left I)] at hle
      omega
    have hnot : ¬ ∀ C, 𝒞 C → ¬ C ⊆ insert x K := fun h ↦
      hxInd ⟨insert_subset (hI.1 hxI) hKind.1, h⟩
    push Not at hnot
    obtain ⟨C, hC, hCK⟩ := hnot
    have hxC : x ∈ C := by_contra fun hxC ↦
      hKind.2 C hC (subset_sdiff_singleton hCK hxC |>.trans (by simp))
    have hCI : ¬ C ⊆ I := hI.2 C hC
    obtain ⟨y, hyC, hyI⟩ := not_subset.mp hCI
    have hyx : y ≠ x := fun hyx ↦ hyI (hyx ▸ hxI)
    have hyK : y ∈ K := (mem_insert_iff.mp (hCK hyC)).resolve_left hyx
    let K' : Set α := insert x (K \ {y})
    have hK'ind : Ind K' := by
      refine ⟨insert_subset (hI.1 hxI) (sdiff_subset.trans hKind.1), fun D hD hDK' ↦ ?_⟩
      have hxD : x ∈ D := by_contra fun hxD ↦ by
        have hDK : D ⊆ K := fun z hz ↦ by
          rcases mem_insert_iff.mp (hDK' hz) with rfl | hz'
          · exact absurd hz hxD
          · exact hz'.1
        exact hKind.2 D hD hDK
      have hyD : y ∉ D := fun hyD ↦ by
        rcases mem_insert_iff.mp (hDK' hyD) with hyx' | hyKs
        · exact hyx hyx'
        · exact hyKs.2 rfl
      have hCD : C ≠ D := fun heq ↦ hyD (heq ▸ hyC)
      obtain ⟨Z, hZsub, hZ⟩ := hc3 hC hD hCD ⟨hxC, hxD⟩
      refine hKind.2 Z hZ (hZsub.trans fun z hz ↦ ?_)
      have hzK : z ∈ insert x K := (hz.1).elim (fun h ↦ hCK h) fun h ↦
        (hDK' h).elim (fun hzx ↦ hzx ▸ mem_insert x K) (fun hzKs ↦ mem_insert_of_mem x hzKs.1)
      exact (mem_insert_iff.mp hzK).resolve_left hz.2
    have hK'card : K'.ncard = K.ncard := ncard_exchange hxK hyK
    have hK'S : K' ∈ S := ⟨insert_subset (Or.inl hxI) (sdiff_subset.trans hKIJ), hK'ind,
      hK'card.symm ▸ hIKcard⟩
    have hle := hKmax hK'S
    dsimp only at hle
    have hinter : K' ∩ I = insert x (K ∩ I) := by
      ext z; simp only [K', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨hz, hzI⟩ ↦ hz.elim Or.inl fun h ↦ Or.inr ⟨h.1, hzI⟩,
        fun hz ↦ hz.elim (fun hzx ↦ ⟨Or.inl hzx, hzx ▸ hxI⟩)
          fun ⟨hzK, hzI⟩ ↦ ⟨Or.inr ⟨hzK, fun hzy ↦ hyI (hzy ▸ hzI)⟩, hzI⟩⟩
    have hnotMem : x ∉ K ∩ I := fun h ↦ hxK ((mem_inter_iff x K I).mp h).1
    rw [hinter, ncard_insert_of_notMem hnotMem (hKfin.inter_of_left I)] at hle
    omega

/-- Converse of Lemma 2.6 (`final2.tex:206-213`): on a finite ground set `E`,
any family `𝒞` of subsets of `E` satisfying C1, C2, and C3 determines a finite `Matroid α`. -/
def matroidOfCircuits {E : Set α} (hE : E.Finite) (𝒞 : Set α → Prop)
    (_hsub : ∀ ⦃C⦄, 𝒞 C → C ⊆ E) (hc1 : ¬ 𝒞 ∅)
    (_hc2 : ∀ ⦃C D⦄, 𝒞 C → 𝒞 D → C ⊆ D → C = D)
    (hc3 : ∀ ⦃C D e⦄, 𝒞 C → 𝒞 D → C ≠ D → e ∈ C ∩ D → ∃ Z ⊆ (C ∪ D) \ {e}, 𝒞 Z) :
    Matroid α :=
  (IndepMatroid.ofFinite hE (fun I ↦ I ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ I)
    ⟨empty_subset E, fun _ hC hCE ↦ hc1 ((subset_empty_iff.mp hCE) ▸ hC)⟩
    (fun _ _ ⟨hJE, hJ⟩ hIJ ↦ ⟨hIJ.trans hJE, fun C hC hCI ↦ hJ C hC (hCI.trans hIJ)⟩)
    (circuit_indep_aug_of_c123 hE 𝒞 hc3)
    (fun _ h ↦ h.1)).matroid

section MatroidOfCircuitsAPI

variable {E : Set α} {hE : E.Finite} {𝒞 : Set α → Prop}
  {hsub : ∀ ⦃C⦄, 𝒞 C → C ⊆ E} {hc1 : ¬ 𝒞 ∅}
  {hc2 : ∀ ⦃C D⦄, 𝒞 C → 𝒞 D → C ⊆ D → C = D}
  {hc3 : ∀ ⦃C D e⦄, 𝒞 C → 𝒞 D → C ≠ D → e ∈ C ∩ D → ∃ Z ⊆ (C ∪ D) \ {e}, 𝒞 Z}

/-- Ground set of `matroidOfCircuits`. -/
@[simp] theorem matroidOfCircuits_ground : (matroidOfCircuits hE 𝒞 hsub hc1 hc2 hc3).E = E := by
  rw [matroidOfCircuits]; rfl

/-- `matroidOfCircuits` produces a finite matroid. -/
instance instFiniteMatroidOfCircuits :
    (matroidOfCircuits hE 𝒞 hsub hc1 hc2 hc3).Finite :=
  ⟨by rw [matroidOfCircuits_ground]; exact hE⟩

/-- Independence characterization of `matroidOfCircuits`. -/
@[simp] theorem matroidOfCircuits_indep_iff (I : Set α) :
    (matroidOfCircuits hE 𝒞 hsub hc1 hc2 hc3).Indep I ↔ I ⊆ E ∧ ∀ C, 𝒞 C → ¬ C ⊆ I := by
  rw [matroidOfCircuits]; rfl

/-- Circuit characterization of `matroidOfCircuits`: its circuits are precisely `𝒞`. -/
@[simp] theorem matroidOfCircuits_isCircuit_iff (C : Set α) :
    (matroidOfCircuits hE 𝒞 hsub hc1 hc2 hc3).IsCircuit C ↔ 𝒞 C := by
  let M := matroidOfCircuits hE 𝒞 hsub hc1 hc2 hc3
  have hback : ∀ ⦃D⦄, 𝒞 D → M.IsCircuit D := fun D hD ↦ by
    rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.dep_iff, matroidOfCircuits_ground,
      matroidOfCircuits_indep_iff]
    refine ⟨⟨fun ⟨_, h⟩ ↦ h D hD Subset.rfl, hsub hD⟩, fun I hID ↦
      ⟨hID.subset.trans (hsub hD), fun C' hC' hC'I ↦
        hID.not_subset ((hc2 hC' hD (hC'I.trans hID.subset)) ▸ hC'I)⟩⟩
  refine ⟨fun hC ↦ ?_, fun hC ↦ hback hC⟩
  have hdep := hC.dep
  rw [Matroid.dep_iff, matroidOfCircuits_ground, matroidOfCircuits_indep_iff] at hdep
  have hnot : ¬ ∀ C', 𝒞 C' → ¬ C' ⊆ C := fun h ↦ hdep.1 ⟨hdep.2, h⟩
  push Not at hnot
  obtain ⟨C', hC', hC'C⟩ := hnot
  exact (hback hC').eq_of_subset_isCircuit hC hC'C ▸ hC'

end MatroidOfCircuitsAPI

/-- Every finite matroid is recovered from its circuits via `matroidOfCircuits`. -/
theorem matroidOfCircuits_self (M : Matroid α) [M.Finite] :
    matroidOfCircuits M.ground_finite M.IsCircuit (fun _ h ↦ h.subset_ground)
      (isCircuit_c1 M) (fun _ _ hC hD h ↦ isCircuit_c2 M hC hD h)
      (fun _ _ _ hC hD hne he ↦ isCircuit_c3 M hC hD hne he) = M := by
  refine Matroid.ext_isCircuit (by rw [matroidOfCircuits_ground]) fun C _ ↦ ?_
  rw [matroidOfCircuits_isCircuit_iff]

end Chapter2ClosureAndCircuits

/-! ### Chapter 2: Relaxation, Minors, Duality, and Oxley Propositions (`final2.tex:215-265`) -/

section Chapter2MinorsDualityRelaxation

variable {α : Type*} {M : Matroid α} {H I X B : Set α} {e f : α}

/-- `final2.tex:218`: a circuit–hyperplane `H` has rank `M.rank - 1` (`M.rk H + 1 = M.rank`). -/
theorem isCircuitHyperplane_rk_add_one [M.RankFinite] (hH : M.IsCircuitHyperplane H) :
    M.rk H + 1 = M.rank :=
  (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2

/-- Subtraction form of `isCircuitHyperplane_rk_add_one`. -/
theorem isCircuitHyperplane_rk_eq_rank_sub_one [M.RankFinite] (hH : M.IsCircuitHyperplane H) :
    M.rk H = M.rank - 1 := by
  have h := isCircuitHyperplane_rk_add_one hH; omega

/-- Relaxing `H` (Definition 2.7, `final2.tex:218-220`) preserves rank and makes `H` a
basis of `M.relax H` with `(M.relax H).rk H = M.rank`. -/
theorem relax_rank_properties (hH : M.IsCircuitHyperplane H) :
    (M.relax H).IsBase H ∧ (M.relax H).rank = M.rank ∧ (M.relax H).rk H = M.rank :=
  ⟨hH.relax_isBase, hH.relax_rank, by
    rw [hH.relax_isBase.indep.rk_eq_ncard, hH.relax_isBase.ncard_eq_rank, hH.relax_rank]⟩

/-- Tightening (`final2.tex:219-220`): `M`'s independent sets are those of `M.relax H` except
`H` itself. -/
theorem relax_tighten_indep_iff (hH : M.IsCircuitHyperplane H) :
    M.Indep I ↔ (M.relax H).Indep I ∧ I ≠ H := by
  rw [hH.relax_indep_iff]
  exact ⟨fun hI ↦ ⟨Or.inl hI, fun heq ↦ hH.isCircuit.not_indep (heq ▸ hI)⟩,
    fun ⟨h, hne⟩ ↦ h.resolve_right hne⟩

/-- Deletion (Definition 2.9, `final2.tex:230-232`): ground set `M.E \ {e}` and rank identity. -/
theorem deleteElem_rk_eq (M : Matroid α) (e : α) (X : Set α) :
    (M ＼ {e}).rk X = M.rk (X \ {e}) :=
  M.delete_rk_eq {e} X

/-- Deletion rank identity (`final2.tex:231`) for `X ⊆ M.E \ {e}` (or any `X` with `e ∉ X`). -/
theorem deleteElem_rk_eq_of_notMem (M : Matroid α) {e : α} {X : Set α} (he : e ∉ X) :
    (M ＼ {e}).rk X = M.rk X := by
  rw [deleteElem_rk_eq, sdiff_singleton_eq_self he]

/-- Contraction (Definition 2.10, `final2.tex:234-237`) addition form. -/
theorem contractElem_rk_add_rk_eq (M : Matroid α) [M.RankFinite] (e : α) (X : Set α) :
    (M ／ {e}).rk X + M.rk {e} = M.rk (insert e X) := by
  simpa only [union_singleton] using M.contract_rk_add_rk_eq {e} X

/-- Contraction rank identity (Definition 2.10, `final2.tex:236`). -/
theorem contractElem_rk_eq (M : Matroid α) [M.RankFinite] (e : α) (X : Set α) :
    (M ／ {e}).rk X = M.rk (insert e X) - M.rk {e} := by
  have h := contractElem_rk_add_rk_eq M e X; omega

/-- Duality rank identity (Definition 2.11, `final2.tex:246-249`) in addition form. -/
theorem dual_rk_add_rank [M.Finite] (hX : X ⊆ M.E) :
    M✶.rk X + M.rank = M.rk (M.E \ X) + X.ncard :=
  M.dual_rk_add_rank hX

/-- Duality rank identity (Definition 2.11, `final2.tex:248`). -/
theorem dual_rk_eq [M.Finite] (hX : X ⊆ M.E) :
    M✶.rk X = X.ncard + M.rk (M.E \ X) - M.rank := by
  have h := M.dual_rk_add_rank hX; omega

/-- Cobases (`final2.tex:251`): `B` is a basis of `M` iff `M.E \ B` is a basis of `M✶`. -/
theorem isBase_iff_compl_dual_isBase (hB : B ⊆ M.E) :
    M.IsBase B ↔ M✶.IsBase (M.E \ B) := by
  rw [Matroid.dual_isBase_iff sdiff_subset, sdiff_sdiff_cancel_left hB]

/-- Lemma 2.12 (Oxley Prop. 2.1.7, `final2.tex:253-256`): duality commutes with relaxation
via complementation. -/
theorem relax_dual_eq (hH : M.IsCircuitHyperplane H) :
    (M.relax H)✶ = M✶.relax (M.E \ H) ∧ M✶.IsCircuitHyperplane (M.E \ H) :=
  ⟨hH.relax_dual, hH.compl_dual⟩

/-- Lemma 2.13 (Oxley Prop. 3.3.5 (i), `final2.tex:262`): contracting `e ∈ M.E \ H`. -/
theorem relax_contractElem_of_notMem (hH : M.IsCircuitHyperplane H) (he : e ∈ M.E \ H) :
    (M.relax H) ／ {e} = M ／ {e} :=
  hH.relax_contractElem_of_notMem he

/-- Lemma 2.13 (Oxley Prop. 3.3.5 (i), `final2.tex:262`): deleting `e ∈ M.E \ H` when
`¬ M.IsColoop e`. -/
theorem relax_deleteElem_of_notMem_of_not_isColoop (hH : M.IsCircuitHyperplane H)
    (he : e ∈ M.E \ H) (hnco : ¬ M.IsColoop e) :
    (M.relax H) ＼ {e} = (M ＼ {e}).relax H ∧ (M ＼ {e}).IsCircuitHyperplane H :=
  ⟨hH.relax_deleteElem_of_notMem he hnco, hH.deleteElem_of_not_isColoop he hnco⟩

/-- Lemma 2.13 (Oxley Prop. 3.3.5 (ii), `final2.tex:263`): deleting `f ∈ H`. -/
theorem relax_deleteElem_of_mem (hH : M.IsCircuitHyperplane H) (hf : f ∈ H) :
    (M.relax H) ＼ {f} = M ＼ {f} :=
  hH.relax_deleteElem_of_mem hf

/-- If `H` is a circuit–hyperplane containing `f` and `f` is not a loop of `M`, then `H \ {f}`
is automatically nonempty. -/
theorem sdiff_singleton_nonempty_of_isCircuitHyperplane (hH : M.IsCircuitHyperplane H)
    (hf : f ∈ H) (hnl : ¬ M.IsLoop f) : (H \ {f}).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  have hEq : H = {f} := Subset.antisymm hemp (singleton_subset_iff.mpr hf)
  exact hnl (Matroid.singleton_isCircuit.mp (hEq ▸ hH.isCircuit))

/-- Lemma 2.13 (Oxley Prop. 3.3.5 (ii), `final2.tex:263`): contracting `f ∈ H` when
`¬ M.IsLoop f` yields `(M ／ {f}).relax (H \ {f})`. -/
theorem relax_contractElem_of_mem_of_not_isLoop (hH : M.IsCircuitHyperplane H) (hf : f ∈ H)
    (hnl : ¬ M.IsLoop f) :
    (M.relax H) ／ {f} = (M ／ {f}).relax (H \ {f}) ∧
      (M ／ {f}).IsCircuitHyperplane (H \ {f}) := by
  have hne := sdiff_singleton_nonempty_of_isCircuitHyperplane hH hf hnl
  exact ⟨hH.relax_contractElem_of_mem hf hne, hH.contractElem_sdiff hf hne⟩

/-- Rank-1 / loop edge case of Oxley Prop. 3.3.5 (ii): if `f ∈ H` is a loop of `M`, then
`H = {f}`, `M.rank = 1`, `H \ {f} = ∅` is not a circuit–hyperplane of `M ／ {f}`, and
`(M.relax H) ／ {f} ≠ (M ／ {f}).relax (H \ {f})`. -/
theorem relax_contractElem_loop_edge [M.RankFinite] (hH : M.IsCircuitHyperplane H) (hf : f ∈ H)
    (hl : M.IsLoop f) :
    H = {f} ∧ M.rank = 1 ∧ H \ {f} = ∅ ∧ ¬ (M ／ {f}).IsCircuitHyperplane (H \ {f}) ∧
      (M.relax H) ／ {f} ≠ (M ／ {f}).relax (H \ {f}) := by
  have hEq : H = {f} := hl.eq_of_isCircuit_mem hH.isCircuit hf
  have hrk : M.rank = 1 := by
    have h1 := isCircuitHyperplane_rk_add_one hH
    have h0 : M.rk H = 0 := by
      rw [hEq, Matroid.rk_def, hl.eRk_eq]; simp
    omega
  have hsdiff : H \ {f} = ∅ := by rw [hEq, sdiff_self]
  refine ⟨hEq, hrk, hsdiff, ?_, ?_⟩
  · intro hCH
    simpa [hsdiff] using hCH.nonempty
  · intro heq
    have hf_nl : (M.relax H).IsNonloop f :=
      Matroid.indep_singleton.mp (hH.relax_indep_iff.mpr (Or.inr hEq.symm))
    have _ : (M.relax H).RankFinite := hH.relax_rankFinite
    have hr1 : ((M.relax H) ／ {f}).rank = 0 := by
      have h := hf_nl.contractElem_rank_add_one_eq
      rw [hH.relax_rank, hrk] at h; omega
    have hch : ¬ (M ／ {f}).IsCircuitHyperplane (H \ {f}) := fun h ↦ by
      simpa [hsdiff] using h.nonempty
    have hr_relax : (M ／ {f}).relax (H \ {f}) = M ／ {f} := by
      have hcon : (M ／ {f}).relax ∅ = M ／ {f} := by
        rw [Matroid.relax_def]; split_ifs with hex
        · exfalso; obtain ⟨N, -, hB⟩ := hex
          have hNE : N.IsBase ∅ := (hB ∅).mpr (Or.inr rfl)
          obtain ⟨B, hB0⟩ := (M ／ {f}).exists_isBase
          have hNB : N.IsBase B := (hB B).mpr (Or.inl hB0)
          have hB_empty : B = ∅ := (hNE.eq_of_subset_indep hNB.indep (empty_subset B)).symm
          have hrM : (M ／ {f}).rank = 0 := by
            rw [← hB0.ncard_eq_rank, hB_empty, ncard_empty]
          have hadd := contractElem_rk_add_rk_eq M f (M.E \ {f})
          have hunion : insert f (M.E \ {f}) = M.E :=
            Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem (hH.subset_ground hf))
          have hrkf : M.rk {f} = 0 := by rw [Matroid.rk_def, hl.eRk_eq]; simp
          have hcrk : (M ／ {f}).rk (M.E \ {f}) = (M ／ {f}).rank := by
            rw [← Matroid.contract_ground, Matroid.rk_ground]
          rw [hunion, M.rk_ground, hcrk, hrM, hrkf] at hadd; omega
        · rfl
      simpa [hsdiff] using hcon
    have hadd := contractElem_rk_add_rk_eq M f (M.E \ {f})
    have hunion : insert f (M.E \ {f}) = M.E :=
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem (hH.subset_ground hf))
    have hrkf : M.rk {f} = 0 := by rw [Matroid.rk_def, hl.eRk_eq]; simp
    have hcrk : (M ／ {f}).rk (M.E \ {f}) = (M ／ {f}).rank := by
      rw [← Matroid.contract_ground, Matroid.rk_ground]
    rw [hunion, M.rk_ground, hcrk, hrkf, hrk] at hadd
    rw [heq, hr_relax] at hr1
    omega

end Chapter2MinorsDualityRelaxation

/-! ### Chapter 2: Transversal Matroids, Bipartite Matching, and Truncation
(`final2.tex:269-291`) -/

section Chapter2TransversalsAndTruncation

variable {ι α : Type*}

/-- A *transversal* (system of distinct representatives, Definition 2.14,
`final2.tex:270-272`) of an indexed family `A : ι → Set α` is a subset `X` realized as the range
of an injective representative map `g : ι ↪ α` with `g i ∈ A i` for every `i`. -/
def IsTransversal (A : ι → Set α) (X : Set α) : Prop :=
  ∃ g : ι ↪ α, (∀ i, g i ∈ A i) ∧ Set.range g = X

/-- Unfolded definition of `IsTransversal`. -/
theorem isTransversal_def (A : ι → Set α) (X : Set α) :
    IsTransversal A X ↔ ∃ g : ι ↪ α, (∀ i, g i ∈ A i) ∧ Set.range g = X := Iff.rfl

/-- Bijective characterization of `IsTransversal`. -/
theorem isTransversal_iff_exists_equiv (A : ι → Set α) (X : Set α) :
    IsTransversal A X ↔ ∃ f : X ≃ ι, ∀ x : X, (x : α) ∈ A (f x) := by
  constructor
  · rintro ⟨g, hmem, rfl⟩
    let f : Set.range g ≃ ι := (Equiv.ofInjective g g.injective).symm
    refine ⟨f, fun x ↦ ?_⟩
    have hgx : g (f x) = x.1 :=
      congrArg Subtype.val ((Equiv.ofInjective g g.injective).apply_symm_apply x)
    rw [← hgx]
    exact hmem (f x)
  · rintro ⟨f, hmem⟩
    refine ⟨⟨fun i ↦ (f.symm i : α), fun i j h ↦ f.symm.injective (Subtype.ext h)⟩,
      fun i ↦ ?_, ?_⟩
    · change (f.symm i : α) ∈ A i
      simpa only [Equiv.apply_symm_apply] using hmem (f.symm i)
    · ext x
      refine ⟨?_, fun hx ↦ ⟨f ⟨x, hx⟩, by change (f.symm (f ⟨x, hx⟩) : α) = x; simp⟩⟩
      rintro ⟨i, rfl⟩
      exact (f.symm i).2

/-- Partial transversals (Definition 2.15, `final2.tex:274-277`) coincide with transversals of
index subfamilies `J : Set ι`. -/
theorem isPartialTransversal_iff_exists_isTransversal (A : ι → Set α) (X : Set α) :
    Matroid.IsPartialTransversal A X ↔ ∃ J : Set ι, IsTransversal (fun j : J ↦ A j.1) X := by
  rw [Matroid.isPartialTransversal_def]
  constructor
  · rintro ⟨g, hg, hmem⟩
    refine ⟨Set.range g, (isTransversal_iff_exists_equiv _ X).mpr
      ⟨Equiv.ofInjective g hg, fun x ↦ hmem x⟩⟩
  · rintro ⟨J, hT⟩
    obtain ⟨f, hmem⟩ := (isTransversal_iff_exists_equiv _ X).mp hT
    exact ⟨fun x ↦ (f x).1, fun x y hxy ↦ f.injective (Subtype.ext hxy), fun x ↦ hmem x⟩

/-- Finite-index partial transversals (`Fin m`) as transversals of subfamilies `Fin k ↪ Fin m`. -/
theorem isPartialTransversal_fin_iff_exists_isTransversal {m : ℕ} (A : Fin m → Set α)
    (X : Set α) :
    Matroid.IsPartialTransversal A X ↔
      ∃ (k : ℕ) (ι : Fin k ↪ Fin m), IsTransversal (A ∘ ι) X := by
  rw [isPartialTransversal_iff_exists_isTransversal]
  constructor
  · rintro ⟨J, hT⟩
    classical
    let e := Fintype.equivFin J
    refine ⟨Fintype.card J, ⟨fun k ↦ (e.symm k).1,
      fun a b h ↦ e.symm.injective (Subtype.ext h)⟩, ?_⟩
    obtain ⟨f, hmem⟩ := (isTransversal_iff_exists_equiv _ X).mp hT
    refine (isTransversal_iff_exists_equiv _ X).mpr ⟨f.trans e, fun x ↦ ?_⟩
    change (x : α) ∈ A (e.symm ((f.trans e) x)).1
    rw [Equiv.trans_apply, e.symm_apply_apply]
    exact hmem x
  · rintro ⟨k, ι, hT⟩
    obtain ⟨f, hmem⟩ := (isTransversal_iff_exists_equiv _ X).mp hT
    refine ⟨Set.range ι, (isTransversal_iff_exists_equiv _ X).mpr
      ⟨f.trans (Equiv.ofInjective ι ι.injective), fun x ↦ hmem x⟩⟩

/-- Lemma 2.16 (Transversal matroids, `final2.tex:279-282`): for any finite family
`A : ι → Set α` on ground set `S`, the partial transversals of `A` inside `S` form a matroid. -/
theorem transversalMatroid_spec [Finite ι] (S : Set α) (A : ι → Set α) :
    (Matroid.transversalMatroid S A).E = S ∧
      ∀ I, (Matroid.transversalMatroid S A).Indep I ↔ I ⊆ S ∧ Matroid.IsPartialTransversal A I :=
  ⟨Matroid.transversalMatroid_ground S A, fun _ ↦ Matroid.transversalMatroid_indep_iff⟩

/-- When every `A i ⊆ S`, the independent sets of `Matroid.transversalMatroid S A` are
precisely all partial transversals of `A`. -/
theorem transversalMatroid_indep_iff_of_subset [Finite ι] {S : Set α} {A : ι → Set α}
    (hAS : ∀ i, A i ⊆ S) (I : Set α) :
    (Matroid.transversalMatroid S A).Indep I ↔ Matroid.IsPartialTransversal A I := by
  rw [Matroid.transversalMatroid_indep_iff, and_iff_right_iff_imp]
  rintro ⟨g, _, hmem⟩ x hx
  exact hAS (g ⟨x, hx⟩) (hmem ⟨x, hx⟩)

/-- Partition specialization (`final2.tex:281`): when `A` partitions `S`, `transversalMatroid S A`
equals the rank-1 partition matroid. -/
theorem transversalMatroid_partition_eq [Finite ι] (S : Set α) (A : ι → Set α)
    (hA : Pairwise (Function.onFun Disjoint A)) (hcov : S ⊆ ⋃ i, A i) (I : Set α) :
    Matroid.transversalMatroid S A = Matroid.partitionMatroid S A (fun _ ↦ 1) hA ∧
      ((Matroid.transversalMatroid S A).Indep I ↔ I ⊆ S ∧ ∀ i, (I ∩ A i).encard ≤ 1) := by
  have heq := (Matroid.partitionMatroid_one_eq_transversalMatroid S A hA).symm
  refine ⟨heq, ?_⟩
  rw [heq, Matroid.partitionMatroid_indep_iff_of_subset hcov]
  rfl

/-- Bipartite graph matching characterization (`final2.tex:286`): `X` is a partial transversal of
`A` iff there exists a bipartite matching `M ⊆ {(x, j) | x ∈ A j}` covering `X` on the left. -/
theorem isPartialTransversal_iff_bipartiteMatching (A : ι → Set α) (X : Set α) :
    Matroid.IsPartialTransversal A X ↔
      ∃ M : Set (α × ι), (∀ p ∈ M, p.1 ∈ A p.2) ∧
        (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧ Prod.fst '' M = X := by
  rw [Matroid.isPartialTransversal_def]
  constructor
  · rintro ⟨g, hg, hmem⟩
    refine ⟨Set.range fun x : X ↦ (x.1, g x), ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact hmem x
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      have hxy : x ≠ y := fun h ↦ hne (by rw [h])
      exact ⟨fun h1 ↦ hxy (Subtype.ext h1), fun h2 ↦ hxy (hg h2)⟩
    · ext a
      exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.2,
        fun ha ↦ ⟨(a, g ⟨a, ha⟩), ⟨⟨a, ha⟩, rfl⟩, rfl⟩⟩
  · rintro ⟨M, hmem, hmatch, rfl⟩
    have hex : ∀ x : Prod.fst '' M, ∃ j, (x.1, j) ∈ M := fun ⟨a, p, hp, hpa⟩ ↦ ⟨p.2, hpa ▸ hp⟩
    choose g hg using hex
    refine ⟨g, fun x y hxy ↦ ?_, fun x ↦ hmem (x.1, g x) (hg x)⟩
    by_contra hne
    have hpq : (x.1, g x) ≠ (y.1, g y) := fun h ↦ hne (Subtype.ext (congrArg Prod.fst h))
    exact (hmatch _ (hg x) _ (hg y) hpq).2 hxy

/-- Definition 2.17 (Truncation, `final2.tex:288-291`): for a positive-rank finite-rank
matroid `M`, `M.truncation (M.rank - 1)` has independent sets `ℐ \ {I ∈ ℐ | |I| = r(M)}` and
rank `M.rank - 1`. -/
theorem truncation_spec (M : Matroid α) [M.RankFinite] [M.RankPos] (I : Set α) :
    (M.truncation (M.rank - 1)).E = M.E ∧
      ((M.truncation (M.rank - 1)).Indep I ↔ M.Indep I ∧ ¬ (M.Indep I ∧ I.ncard = M.rank)) ∧
      (M.truncation (M.rank - 1)).rank = M.rank - 1 := by
  have hpos : 0 < M.rank := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    rw [← hB.ncard_eq_rank]
    exact (ncard_pos hB.finite).mpr hB.nonempty
  refine ⟨Matroid.truncation_ground M _, ?_, ?_⟩
  · rw [Matroid.truncation_indep_iff]
    constructor
    · rintro ⟨hI, hcard⟩
      refine ⟨hI, fun ⟨_, heq⟩ ↦ ?_⟩
      rw [← hI.finite.cast_ncard_eq, Nat.cast_le] at hcard
      omega
    · rintro ⟨hI, hnot⟩
      refine ⟨hI, ?_⟩
      have hne : I.ncard ≠ M.rank := fun heq ↦ hnot ⟨hI, heq⟩
      have hle : I.ncard ≤ M.rank := by
        rw [← hI.rk_eq_ncard]
        exact M.rk_le_rank I
      rw [← hI.finite.cast_ncard_eq, Nat.cast_le]
      omega
  · rw [Matroid.truncation_rank_eq]
    exact min_eq_right (Nat.sub_le M.rank 1)

end Chapter2TransversalsAndTruncation

end Papers.arxiv_1401_0500
