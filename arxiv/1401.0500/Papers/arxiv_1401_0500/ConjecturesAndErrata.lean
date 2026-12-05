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

public import Papers.arxiv_1401_0500.KinserClasses
public import PaperLib.Combinatorics.Matroid.DowlingRepresentation
public import PaperLib.Combinatorics.Matroid.SkewPartialField

import Mathlib.RingTheory.IntegralDomain

/-!
# Chapter 8: Open Conjectures, Dowling Geometries (Lemma 8.6), and Skew Partial Fields

This module formalizes Chapter 8 of Amanda Cameron's *"Kinser inequalities and related
matroids"* (`final2.tex:2066-2166`) inside `namespace Papers.«arxiv-1401.0500»` under standard
Lean axioms.

## Contents

- **Kinser Hierarchy Conjectures (`final2.tex:2070-2094`)**: Re-exports
  `Matroid.KinserClassNotDualClosedConjecture`, `Matroid.KinserDualShiftConjecture`, and
  `Matroid.KinserInfDualClosedConjecture`, defines `kinserRelaxDualGapConjecture` and its reduced
  form (`final2.tex:2076`), proves `kinserRelaxDualGapConjecture → KinserClassNotDualClosed`, and
  proves `Matroid.KinserDualShiftConjecture → Matroid.KinserInfDualClosedConjecture`
  (`final2.tex:2087-2093`).
- **Dowling Geometries & Boundary-Condition Repair (`final2.tex:2107-2124`)**: Bridges
  `Matroid.dowlingGeometry`, proves the repaired Oxley Theorem 6.10.10 for `3 ≤ r`, exhibits
  standard-Lean-axioms counterexamples at `r = 1` and `r = 2` together with universal negations
  `oxley_6_10_10_unguarded_false` and non-vacuity witnesses on nontrivial
  `Multiplicative (ZMod 3)` and `ZMod 5`, deduces membership in `\mathcal{K}_\infty` for cyclic
  groups and subgroups of `Fˣ`, and bridges `Matroid.DowlingKinserConjecture`.
- **Skew Partial Fields (`final2.tex:2128-2165`)**: Bridges `Matroid.SkewPartialField`,
  `Matroid.RChainGroup`, `Matroid.IsElementarySkewChain`, `Matroid.IsGPrimitiveChain`,
  `Matroid.SkewPartialFieldChainGroup`, `Matroid.skewPartialFieldMatroid`,
  `Matroid.IsRepresentableOverSkewPartialField`, the representability-to-skew-partial-field
  bridge, and `Matroid.SkewPartialFieldKinserConjecture`, together with non-vacuity and sharpness
  witnesses.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function
open scoped Matroid

/-! ### Chapter 8, Section 1: Conjectures on the Kinser Hierarchy (`final2.tex:2070-2094`) -/

section KinserConjectures

/-- Conjecture (`final2.tex:2070-2072`): for every `n > 5`, `\mathcal{K}_n \neq \mathcal{K}_n^*`.
-/
def kinserClassNotDualClosedConjecture : Prop :=
  Matroid.KinserClassNotDualClosedConjecture

/-- Definitional characterization of `kinserClassNotDualClosedConjecture`. -/
@[simp]
theorem kinserClassNotDualClosedConjecture_iff :
    kinserClassNotDualClosedConjecture ↔ Matroid.KinserClassNotDualClosedConjecture :=
  Iff.rfl

/-- Expanded existential form of `kinserClassNotDualClosedConjecture`. -/
theorem kinserClassNotDualClosedConjecture_def :
    kinserClassNotDualClosedConjecture ↔
      ∀ n : ℕ, 5 < n → ∃ (m : ℕ) (M : Matroid (Fin m)),
        M.IsInKinserClass n ∧ ¬ M.IsInDualKinserClass n :=
  Matroid.kinserClassNotDualClosedConjecture_def

/-- Conjecture (`final2.tex:2076-2078`): for every `n > 5`, `Kin(n)^- ∈ \mathcal{K}_n^* \
\mathcal{K}_n`. -/
def kinserRelaxDualGapConjecture : Prop :=
  ∀ n : ℕ, 5 < n →
    (Matroid.kinserMatroidRelax n).IsInDualKinserClass n ∧
      ¬ (Matroid.kinserMatroidRelax n).IsInKinserClass n

/-- Definitional expansion of `kinserRelaxDualGapConjecture`. -/
theorem kinserRelaxDualGapConjecture_def :
    kinserRelaxDualGapConjecture ↔
      ∀ n : ℕ, 5 < n →
        (Matroid.kinserMatroidRelax n).IsInDualKinserClass n ∧
          ¬ (Matroid.kinserMatroidRelax n).IsInKinserClass n :=
  Iff.rfl

/-- Reduced form of `kinserRelaxDualGapConjecture`: because `Kin(n)^- ∉ \mathcal{K}_n` holds
unconditionally for `n ≥ 4`, the conjecture reduces to `Kin(n)^- ∈ \mathcal{K}_n^*`. -/
theorem kinserRelaxDualGapConjecture_iff_dual :
    kinserRelaxDualGapConjecture ↔
      ∀ n : ℕ, 5 < n → (Matroid.kinserMatroidRelax n).IsInDualKinserClass n := by
  refine ⟨fun h n hn ↦ (h n hn).1, fun h n hn ↦ ⟨h n hn, ?_⟩⟩
  exact kinserMatroidRelax_not_isInKinserClass (by omega)

/-- Strengthening (`final2.tex:2074`): `kinserRelaxDualGapConjecture` implies
`Matroid.KinserClassNotDualClosedConjecture`. -/
theorem kinserRelaxDualGapConjecture_implies_notDualClosed
    (h : kinserRelaxDualGapConjecture) :
    Matroid.KinserClassNotDualClosedConjecture := by
  rw [Matroid.kinserClassNotDualClosedConjecture_def]
  intro n hn
  obtain ⟨hdual, hnot⟩ := h n hn
  let M := (Matroid.kinserMatroidRelax n)✶
  let m := Fintype.card (Matroid.kinserElem n)
  let eqv : Matroid.kinserElem n ≃ Fin m := Fintype.equivFin (Matroid.kinserElem n)
  let N : Matroid (Fin m) := M.mapEquiv eqv
  let isoMN : M.Iso N := Matroid.Iso.ofEquiv rfl
  refine ⟨m, N, ?_, ?_⟩
  · exact (isoMN.isInKinserClass_iff n).mp ((Matroid.isInDualKinserClass_iff _ n).mp hdual)
  · intro hNdual
    have hMdual : M.IsInDualKinserClass n := (isoMN.isInDualKinserClass_iff n).mpr hNdual
    rw [Matroid.isInDualKinserClass_iff, Matroid.dual_dual] at hMdual
    exact hnot hMdual

/-- Conjecture 8.3 (`final2.tex:2082-2085`): for `n > 4`,
`\mathcal{K}_{n+1}^* \subseteq \mathcal{K}_n` on finite matroids. -/
def kinserDualShiftConjecture : Prop :=
  Matroid.KinserDualShiftConjecture

/-- Definitional characterization of `kinserDualShiftConjecture`. -/
@[simp]
theorem kinserDualShiftConjecture_iff :
    kinserDualShiftConjecture ↔ Matroid.KinserDualShiftConjecture :=
  Iff.rfl

/-- Expanded form of `kinserDualShiftConjecture`. -/
theorem kinserDualShiftConjecture_def :
    kinserDualShiftConjecture ↔
      ∀ n : ℕ, 4 < n → ∀ (m : ℕ) (M : Matroid (Fin m)),
        M.IsInDualKinserClass (n + 1) → M.IsInKinserClass n :=
  Matroid.kinserDualShiftConjecture_def

/-- Conjecture (`final2.tex:2089-2091`): `\mathcal{K}_\infty^* = \mathcal{K}_\infty` on finite
matroids. -/
def kinserInfDualClosedConjecture : Prop :=
  Matroid.KinserInfDualClosedConjecture

/-- Definitional characterization of `kinserInfDualClosedConjecture`. -/
@[simp]
theorem kinserInfDualClosedConjecture_iff :
    kinserInfDualClosedConjecture ↔ Matroid.KinserInfDualClosedConjecture :=
  Iff.rfl

/-- Expanded form of `kinserInfDualClosedConjecture`. -/
theorem kinserInfDualClosedConjecture_def :
    kinserInfDualClosedConjecture ↔
      ∀ (m : ℕ) (M : Matroid (Fin m)), M.IsInDualKinserClassInf ↔ M.IsInKinserClassInf :=
  Matroid.kinserInfDualClosedConjecture_def

/-- Under `Matroid.KinserDualShiftConjecture`, every finite matroid satisfies
`M.IsInDualKinserClassInf ↔ M.IsInKinserClassInf`. -/
theorem isInDualKinserClassInf_iff_isInKinserClassInf_of_dualShift
    (hshift : Matroid.KinserDualShiftConjecture) {α : Type*} (M : Matroid α) [M.Finite] :
    M.IsInDualKinserClassInf ↔ M.IsInKinserClassInf := by
  have fwd : ∀ {N : Matroid α} [N.Finite], N.IsInDualKinserClassInf → N.IsInKinserClassInf := by
    intro N _ hN
    rw [Matroid.isInDualKinserClassInf_iff, Matroid.isInKinserClassInf_iff] at hN
    rw [Matroid.isInKinserClassInf_iff]
    intro n hn
    by_cases hn4 : 4 < n
    · exact hshift.for_finite hn4 N
        ((Matroid.isInDualKinserClass_iff N (n + 1)).mpr (hN (by omega : 4 ≤ n + 1)))
    · obtain rfl : n = 4 := by omega
      exact isInKinserClass_of_succ le_rfl (hshift.for_finite (by omega : 4 < 5) N
        ((Matroid.isInDualKinserClass_iff N 6).mpr (hN (by omega : 4 ≤ 6))))
  refine ⟨fun h ↦ fwd h, fun h ↦ ?_⟩
  rw [Matroid.isInDualKinserClassInf_iff]
  refine fwd ?_
  rwa [Matroid.isInDualKinserClassInf_iff, Matroid.dual_dual]

/-- Derivation (`final2.tex:2087-2093`): Conjecture 8.3
(`Matroid.KinserDualShiftConjecture`) implies Conjecture 8.4
(`\mathcal{K}_\infty^* = \mathcal{K}_\infty`, `Matroid.KinserInfDualClosedConjecture`). -/
theorem kinserInfDualClosedConjecture_of_kinserDualShiftConjecture
    (hshift : Matroid.KinserDualShiftConjecture) :
    Matroid.KinserInfDualClosedConjecture := by
  rw [Matroid.kinserInfDualClosedConjecture_def]
  exact fun _ M ↦ isInDualKinserClassInf_iff_isInKinserClassInf_of_dualShift hshift M

end KinserConjectures

/-! ### Chapter 8, Section 2: Dowling Geometries and Lemma 8.6 (Oxley Theorem 6.10.10,
`final2.tex:2107-2124`) -/

section DowlingGeometriesAndErratum

/-- Rank-`r` Dowling geometry `Q_r(G)` (Definition 8.5, `final2.tex:2107-2112`). -/
noncomputable abbrev dowlingGeometry (r : ℕ) (G : Type*) [Group G] [Finite G] :
    Matroid (Matroid.dowlingSerreGraph r G).Edge :=
  Matroid.dowlingGeometry r G

/-- Rank of `dowlingGeometry r G` is `r`. -/
theorem dowlingGeometry_rank (r : ℕ) (G : Type*) [Group G] [Finite G] :
    (Matroid.dowlingGeometry r G).rank = r :=
  Matroid.dowlingGeometry_rank r G

/-- Triangle circuits of `dowlingGeometry r G` (`final2.tex:2111`). -/
theorem dowlingGeometry_isCircuit_triangle_iff {r : ℕ} {G : Type*} [Group G] [Finite G]
    {u v w : Fin r} (huv : u < v) (hvw : v < w) (g h k : G) :
    (Matroid.dowlingGeometry r G).IsCircuit
        {Matroid.dowlingLink r G u v huv g, Matroid.dowlingLink r G v w hvw h,
          Matroid.dowlingLink r G u w (huv.trans hvw) k} ↔
      g * h = k :=
  Matroid.dowlingGeometry_isCircuit_triangle_iff huv hvw g h k

/-- Handcuff `3`-circuits of `dowlingGeometry r G` (`final2.tex:2111`). -/
theorem dowlingGeometry_isCircuit_handcuff {r : ℕ} {G : Type*} [Group G] [Finite G]
    {u v : Fin r} (huv : u < v) (g : G) :
    (Matroid.dowlingGeometry r G).IsCircuit
      {Matroid.dowlingLoop r G u, Matroid.dowlingLoop r G v, Matroid.dowlingLink r G u v huv g} :=
  Matroid.dowlingGeometry_isCircuit_handcuff huv g

/-- **Lemma 8.6 (repaired Oxley Theorem 6.10.10)** (`final2.tex:2116-2118`, requiring `3 ≤ r`): for
`r ≥ 3`, `dowlingGeometry r G` is linearly representable over `F` iff `G` embeds into `Fˣ`. -/
theorem dowlingGeometry_isRepresentableOver_iff {r : ℕ} (hr : 3 ≤ r) {G : Type*} [Group G]
    [Finite G] (F : Type*) [Field F] :
    (Matroid.dowlingGeometry r G).IsRepresentableOver F ↔
      ∃ φ : G →* Fˣ, Function.Injective φ :=
  Matroid.dowlingGeometry_isRepresentableOver_iff hr F

/-- Subgroup-isomorphism formulation of the repaired Oxley Theorem 6.10.10 (`3 ≤ r`,
`final2.tex:2117`). -/
theorem dowlingGeometry_isRepresentableOver_iff_subgroup {r : ℕ} (hr : 3 ≤ r) {G : Type*}
    [Group G] [Finite G] (F : Type*) [Field F] :
    (Matroid.dowlingGeometry r G).IsRepresentableOver F ↔
      ∃ H : Subgroup Fˣ, Nonempty (G ≃* H) := by
  rw [dowlingGeometry_isRepresentableOver_iff hr F]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.range, ⟨MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h ↦ hφ (congrArg Subtype.val h), fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩⟩⟩
  · rintro ⟨H, ⟨e⟩⟩
    exact ⟨H.subtype.comp e.toMonoidHom, H.subtype_injective.comp e.injective⟩

/-- Rank-`1` counterexample to the unguarded statement of `final2.tex:2116-2118`:
`dowlingGeometry 1 (Multiplicative (ZMod 2))` is `ZMod 2`-representable, even though
`Multiplicative (ZMod 2)` does not embed into `(ZMod 2)ˣ`. -/
theorem dowlingGeometry_rank_one_counterexample :
    (Matroid.dowlingGeometry 1 (Multiplicative (ZMod 2))).IsRepresentableOver (ZMod 2) ∧
      ¬ ∃ φ : Multiplicative (ZMod 2) →* (ZMod 2)ˣ, Function.Injective φ :=
  Matroid.dowlingGeometry_rank_one_counterexample

/-- Rank-`2` counterexample to the unguarded statement of `final2.tex:2116-2118`:
`dowlingGeometry 2 (Multiplicative (ZMod 3))` (`≅ U_{2,5}`) is `ZMod 5`-representable, even
though `Multiplicative (ZMod 3)` does not embed into `(ZMod 5)ˣ` (`3 ∤ 4`). -/
theorem dowlingGeometry_rank_two_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (Matroid.dowlingGeometry 2 (Multiplicative (ZMod 3))).IsRepresentableOver (ZMod 5) ∧
      ¬ ∃ φ : Multiplicative (ZMod 3) →* (ZMod 5)ˣ, Function.Injective φ :=
  Matroid.dowlingGeometry_rank_two_counterexample

/-- Boundary-condition disproof for Lemma 8.6 (`final2.tex:2116-2118`): the unguarded statement
omitting `3 ≤ r` is false (even when `G` is restricted to finite abelian groups
`[CommGroup G] [Finite G]`) under standard Lean axioms. -/
theorem oxley_6_10_10_unguarded_false :
    ¬ (∀ (r : ℕ) (G : Type) [CommGroup G] [Finite G] (F : Type) [Field F],
      (Matroid.dowlingGeometry r G).IsRepresentableOver F ↔
        ∃ φ : G →* Fˣ, Function.Injective φ) := by
  intro h
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h2 := (h 2 (Multiplicative (ZMod 3)) (ZMod 5)).mp
    dowlingGeometry_rank_two_counterexample.1
  exact dowlingGeometry_rank_two_counterexample.2 h2

/-- Subgroup-isomorphism formulation of `oxley_6_10_10_unguarded_false`. -/
theorem oxley_6_10_10_unguarded_subgroup_false :
    ¬ (∀ (r : ℕ) (G : Type) [CommGroup G] [Finite G] (F : Type) [Field F],
      (Matroid.dowlingGeometry r G).IsRepresentableOver F ↔
        ∃ H : Subgroup Fˣ, Nonempty (G ≃* H)) := by
  intro h
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨H, ⟨e⟩⟩ := (h 2 (Multiplicative (ZMod 3)) (ZMod 5)).mp
    dowlingGeometry_rank_two_counterexample.1
  exact dowlingGeometry_rank_two_counterexample.2
    ⟨H.subtype.comp e.toMonoidHom, H.subtype_injective.comp e.injective⟩

/-- Non-vacuity witness for the standing hypotheses of `final2.tex:2116-2118` (`[CommGroup G]`,
`[Finite G]`, `[Field F]`): realized on nontrivial `G = Multiplicative (ZMod 3)` and
`F = ZMod 5`. -/
theorem oxley_6_10_10_hypotheses_nonvacuous :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (F : Type) (_ : Field F),
      Nontrivial G ∧ Nontrivial F := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, ZMod 5, inferInstance,
    inferInstance, inferInstance⟩

/-- `final2.tex:2120`: any finite group embedding into `Fˣ` for a field `F` is cyclic. -/
theorem finite_subgroup_units_isCyclic {G : Type*} [Group G] [Finite G] (F : Type*) [Field F]
    (hφ : ∃ φ : G →* Fˣ, Function.Injective φ) : _root_.IsCyclic G := by
  obtain ⟨φ, hφ_inj⟩ := hφ
  let e : G ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
  have _ : Finite φ.range := Finite.of_equiv G e.toEquiv
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- `final2.tex:2120`: if `G` embeds into `Fˣ`, then `dowlingGeometry r G` lies in
`\mathcal{K}_\infty`. -/
theorem dowlingGeometry_isInKinserClassInf_of_exists_inj_hom (r : ℕ) {G : Type*} [Group G]
    [Finite G] (F : Type*) [Field F] (hφ : ∃ φ : G →* Fˣ, Function.Injective φ) :
    (Matroid.dowlingGeometry r G).IsInKinserClassInf :=
  Matroid.dowlingGeometry_isInKinserClassInf_of_exists_inj_hom r F hφ

/-- `final2.tex:2120`: every Dowling geometry over a finite cyclic group satisfies every Kinser
inequality (`\mathcal{K}_\infty`). -/
theorem dowlingGeometry_isInKinserClassInf_of_isCyclic (r : ℕ) {G : Type*} [Group G] [Finite G]
    [_root_.IsCyclic G] : (Matroid.dowlingGeometry r G).IsInKinserClassInf :=
  Matroid.dowlingGeometry_isInKinserClassInf_of_isCyclic r

/-- Conjecture (`final2.tex:2122-2124`): every finite-abelian-group Dowling geometry satisfies
every Kinser inequality (`\mathcal{K}_\infty`). -/
def dowlingKinserConjecture : Prop :=
  Matroid.DowlingKinserConjecture

/-- Definitional characterization of `dowlingKinserConjecture`. -/
@[simp]
theorem dowlingKinserConjecture_iff :
    dowlingKinserConjecture ↔ Matroid.DowlingKinserConjecture :=
  Iff.rfl

/-- Expanded form of `dowlingKinserConjecture`. -/
theorem dowlingKinserConjecture_def :
    dowlingKinserConjecture ↔
      ∀ (r : ℕ) (G : Type) [CommGroup G] [Finite G],
        (Matroid.dowlingGeometry r G).IsInKinserClassInf :=
  Matroid.dowlingKinserConjecture_def

end DowlingGeometriesAndErratum

/-! ### Chapter 8, Section 3: Skew Partial Fields (`final2.tex:2128-2165`) -/

section SkewPartialFields

/-- Skew partial field `(R, G)` (Definition 8.8, `final2.tex:2128-2131`). -/
abbrev SkewPartialField := Matroid.SkewPartialField

/-- `R`-chain group on a ground set `E` (Definition 8.9, `final2.tex:2133-2141`). -/
abbrev RChainGroup := @Matroid.RChainGroup

/-- Elementary chain (`final2.tex:2145-2147`). -/
abbrev IsElementarySkewChain := @Matroid.IsElementarySkewChain

/-- `G`-primitive chain (`final2.tex:2149-2151`). -/
abbrev IsGPrimitiveChain := @Matroid.IsGPrimitiveChain

/-- `\mathbb{P}`-chain group (`final2.tex:2153-2155`). -/
abbrev SkewPartialFieldChainGroup := @Matroid.SkewPartialFieldChainGroup

/-- Matroid of a `\mathbb{P}`-chain group on a finite ground set (`final2.tex:2157-2159`). -/
noncomputable abbrev skewPartialFieldMatroid := @Matroid.skewPartialFieldMatroid

/-- Cocircuits of `skewPartialFieldMatroid hE C` are supports of elementary chains
(`final2.tex:2158`). -/
theorem skewPartialFieldMatroid_isCocircuit_iff {R : Type*} [Ring R]
    {P : Matroid.SkewPartialField R} {α : Type*} {E : Set α} (hE : E.Finite)
    (C : Matroid.SkewPartialFieldChainGroup P E) (K : Set α) :
    (Matroid.skewPartialFieldMatroid hE C).IsCocircuit K ↔
      ∃ c, Matroid.IsElementarySkewChain C.toRChainGroup c ∧ Function.support c = K :=
  Matroid.skewPartialFieldMatroid_isCocircuit_iff hE C K

/-- `\mathbb{P}`-representability (`final2.tex:2161`). -/
abbrev IsRepresentableOverSkewPartialField := @Matroid.IsRepresentableOverSkewPartialField

/-- `final2.tex:2161`: every finite matroid linearly representable over a field `K` is
representable over `fullSkewPartialField K`. -/
theorem isRepresentableOver_isRepresentableOverSkewPartialField {K : Type*} [Field K]
    {α : Type*} {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    M.IsRepresentableOverSkewPartialField (Matroid.fullSkewPartialField K) :=
  Matroid.IsRepresentableOver.isRepresentableOverSkewPartialField hM

/-- Division-ring generalization of `isRepresentableOver_isRepresentableOverSkewPartialField`. -/
theorem isRepresentableOver_isRepresentableOverSkewPartialField_mop {K : Type*} [DivisionRing K]
    {α : Type*} {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    M.IsRepresentableOverSkewPartialField (Matroid.fullSkewPartialField Kᵐᵒᵖ) :=
  Matroid.IsRepresentableOver.isRepresentableOverSkewPartialField_mop hM

/-- `final2.tex:2161`: every finite linearly representable matroid both belongs to
`\mathcal{K}_\infty` and is representable over a skew partial field. -/
theorem isRepresentableOver_skewPartialField_and_kinser {K : Type*} [Field K] {α : Type*}
    {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    M.IsInKinserClassInf ∧
      M.IsRepresentableOverSkewPartialField (Matroid.fullSkewPartialField K) :=
  ⟨hM.isInKinserClassInf, Matroid.IsRepresentableOver.isRepresentableOverSkewPartialField hM⟩

universe u in
/-- Conjecture (`final2.tex:2163-2165`): every finite `\mathbb{P}`-representable matroid
satisfies every Kinser inequality (`\mathcal{K}_\infty`). -/
def skewPartialFieldKinserConjecture : Prop :=
  Matroid.SkewPartialFieldKinserConjecture.{u}

universe u in
/-- Definitional characterization of `skewPartialFieldKinserConjecture`. -/
@[simp]
theorem skewPartialFieldKinserConjecture_iff :
    skewPartialFieldKinserConjecture.{u} ↔ Matroid.SkewPartialFieldKinserConjecture.{u} :=
  Iff.rfl

universe u in
/-- Expanded form of `skewPartialFieldKinserConjecture`. -/
theorem skewPartialFieldKinserConjecture_def :
    skewPartialFieldKinserConjecture.{u} ↔
      ∀ (m : ℕ) (M : Matroid (Fin m)) (R : Type u) [Ring R] (P : Matroid.SkewPartialField R),
        M.IsRepresentableOverSkewPartialField P → M.IsInKinserClassInf :=
  Matroid.skewPartialFieldKinserConjecture_def.{u}

end SkewPartialFields

/-! ### Joint Witness Suite -/

section Witnesses

/-- Non-trivial regular chain-group witness `regularSumZeroChainGroup`: its matroid is
`(ℤ, {±1})`-representable and lies in `\mathcal{K}_\infty`. -/
theorem regularSumZero_isRepresentableOverSkewPartialField :
    (Matroid.skewPartialFieldMatroid Set.finite_univ
        Matroid.regularSumZeroChainGroup).IsRepresentableOverSkewPartialField
        Matroid.regularSkewPartialField ∧
      (Matroid.skewPartialFieldMatroid Set.finite_univ
        Matroid.regularSumZeroChainGroup).IsInKinserClassInf :=
  Matroid.regularSumZero_isRepresentableOverSkewPartialField

/-- Cocircuits of the `regularSumZeroChainGroup` matroid are `{0, 1}`, `{0, 2}`, `{1, 2}`. -/
theorem regularSumZeroChainGroup_isCocircuit_iff (K : Set (Fin 3)) :
    (Matroid.skewPartialFieldMatroid Set.finite_univ
        Matroid.regularSumZeroChainGroup).IsCocircuit K ↔
      K = {0, 1} ∨ K = {0, 2} ∨ K = {1, 2} :=
  Matroid.regularSumZeroChainGroup_isCocircuit_iff K

/-- Sharpness witness: there exists a finite `ℤ`-chain group that is not a
`regularSkewPartialField`-chain group. -/
theorem exists_rChainGroup_not_skewPartialFieldChainGroup :
    ∃ C : Matroid.RChainGroup ℤ (Set.univ : Set (Fin 2)),
      ¬ ∃ P : Matroid.SkewPartialFieldChainGroup Matroid.regularSkewPartialField
          (Set.univ : Set (Fin 2)),
        P.toRChainGroup = C :=
  Matroid.exists_rChainGroup_not_skewPartialFieldChainGroup

/-- Open non-cyclic Dowling obstruction: for `r ≥ 3` and every field `F`, `Q_r(ℤ/2ℤ × ℤ/2ℤ)` is
not linearly representable over `F`. -/
theorem dowlingGeometry_zmodTwoProd_not_isRepresentableOver {r : ℕ} (hr : 3 ≤ r) (F : Type*)
    [Field F] :
    ¬ (Matroid.dowlingGeometry r (Multiplicative (ZMod 2 × ZMod 2))).IsRepresentableOver F :=
  Matroid.dowlingGeometry_zmodTwoProd_not_isRepresentableOver hr F

/-- Rank-`3` witness over nontrivial cyclic `Multiplicative (ZMod 3)`: represents over `ℂ`, lies
in `\mathcal{K}_\infty`, and fails `ZMod 5`-representability (`3 ∤ 4`). -/
theorem dowlingGeometry_rank_three_zmod_three_witness :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (Matroid.dowlingGeometry 3 (Multiplicative (ZMod 3))).IsRepresentableOver ℂ ∧
      (Matroid.dowlingGeometry 3 (Multiplicative (ZMod 3))).IsInKinserClassInf ∧
      ¬ (Matroid.dowlingGeometry 3 (Multiplicative (ZMod 3))).IsRepresentableOver (ZMod 5) := by
  intro _
  refine ⟨Matroid.dowlingGeometry_isRepresentableOver_complex_of_isCyclic 3,
    Matroid.dowlingGeometry_isInKinserClassInf_of_isCyclic 3, fun hrep ↦ ?_⟩
  exact dowlingGeometry_rank_two_counterexample.2
    ((dowlingGeometry_isRepresentableOver_iff le_rfl (ZMod 5)).mp hrep)

end Witnesses

end Papers.arxiv_1401_0500
