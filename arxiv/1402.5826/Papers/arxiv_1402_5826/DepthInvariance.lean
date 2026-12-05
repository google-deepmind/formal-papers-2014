module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1402_5826.DepthConstancy
public import Papers.arxiv_1402_5826.Examples
public import Papers.arxiv_1402_5826.MonomialSlice

import Mathlib.Tactic.FinCases

/-!
# Graded Depth Invariance, Stanley Conjecture Equivalence, and Benchmark Examples

Proves graded depth invariance under threshold shifts and canonical forms for monomial ideals and
factors `I / J`, transfers Stanley's conjecture between a factor (or ideal) and its canonical form,
verifies benchmark examples over `ℚ`, and gives a joint non-vacuity witness for tower depth
constancy under standard Lean axioms.

## Main declarations

- Inclusion preservation: `shiftIdealAt_le_of_le`, `shiftIdealAt_lt_of_lt`,
  `canonicalFormFactor_snd_lt_fst`.
- Depth invariance & Stanley conjecture: `mvPolyGradedDepth_monomialFactor_shiftIdealAt`,
  `mvPolyGradedDepth_monomialFactor_canonicalFormFactorAt`,
  `mvPolyGradedDepth_monomialFactor_canonicalFormFactor`, `mvPolyGradedDepth_canonicalFormIdeal`,
  `satisfiesStanleyConjecture_monomialFactor_canonicalFormFactorAt`,
  `satisfiesStanleyConjecture_monomialFactor_canonicalFormFactor`,
  `satisfiesStanleyConjecture_canonicalFormIdeal`.
- Examples & witness: `mvPolyGradedDepth_exampleFactor`,
  `satisfiesStanleyConjecture_exampleFactor`, `stanleyDepth_timingExampleIdeal`,
  `mvPolyGradedDepth_timingExampleIdeal`, `timingExample3I`, `timingExample3J`,
  `timingExample3J_lt_timingExample3I`, `mvPolyGradedDepth_timingExample3`,
  `satisfiesStanleyConjecture_timingExample3`, `exists_polyTowerExtIdeal_depth_constancy_witness`.

## Source correspondence (`main.tex`, `arXiv:1402.5826`)

- Corollary 1 (lines 275–278): `mvPolyGradedDepth_monomialFactor_shiftIdealAt`.
- Theorem 2 (lines 282–284): `mvPolyGradedDepth_monomialFactor_canonicalFormFactorAt`,
  `mvPolyGradedDepth_monomialFactor_canonicalFormFactor`, `mvPolyGradedDepth_canonicalFormIdeal`.
- Theorem 3 (lines 292–294): `satisfiesStanleyConjecture_monomialFactor_*`,
  `satisfiesStanleyConjecture_canonicalFormIdeal`.
- Example 3 (lines 298–323): `*_exampleFactor`, `*_timingExampleIdeal`,
  `timingExample3I`, `timingExample3J`, `*_timingExample3`.
-/

public section
namespace Papers.arxiv_1402_5826
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u v

/-! ### 1. Preservation of inclusions and strict inclusions -/
section InclusionPreservation

private lemma exists_minimalMonomialExponent_notMem {K σ : Type*} [CommSemiring K]
    {I J : Ideal (MvPolynomial σ K)} (hI : MvPolynomial.IsMonomialIdeal I) (hnot : ¬ I ≤ J) :
    ∃ α ∈ MvPolynomial.minimalMonomialExponents I, MvPolynomial.monomial α (1 : K) ∉ J := by
  by_contra hnone; push Not at hnone; apply hnot
  rw [hI.eq_span_minimalMonomialExponents, Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩; exact hnone α hα

/-- Threshold shift `shiftIdealAt K x k` preserves ideal inclusion `I ≤ J`. -/
theorem shiftIdealAt_le_of_le {K σ : Type*} [CommSemiring K] (x : σ) (k : ℕ)
    {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) :
    shiftIdealAt K x k I ≤ shiftIdealAt K x k J := by
  rw [shiftIdealAt_def, Ideal.span_le]; rintro _ ⟨α, hαI, rfl⟩
  have hαJ_up : α ∈ MvPolynomial.monomialUpperSet J :=
    hIJ (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I hαI)
  obtain ⟨β, hβJ, hβα⟩ := MvPolynomial.exists_minimalMonomialExponents_le hαJ_up
  exact MvPolynomial.monomial_one_mem_of_le ((shiftExponentAt_le_iff x k β α).mpr hβα)
    (Ideal.subset_span ⟨β, hβJ, rfl⟩)

/-- Threshold shift `shiftIdealAt K x k` preserves strict inclusion `J < I` when `I` is a
monomial ideal over a nontrivial commutative semiring `K`. -/
theorem shiftIdealAt_lt_of_lt {K σ : Type*} [CommSemiring K] [Nontrivial K] (x : σ) (k : ℕ)
    {I J : Ideal (MvPolynomial σ K)} (hI : MvPolynomial.IsMonomialIdeal I) (hJI : J < I) :
    shiftIdealAt K x k J < shiftIdealAt K x k I := by
  refine lt_of_le_not_ge (shiftIdealAt_le_of_le x k hJI.le) fun hle ↦ ?_
  obtain ⟨α, hαI, hαJ⟩ := exists_minimalMonomialExponent_notMem hI (not_le_of_gt hJI)
  have hshift : MvPolynomial.monomial (shiftExponentAt x k α) (1 : K) ∈ shiftIdealAt K x k J := by
    apply hle; rw [shiftIdealAt_def]; exact Ideal.subset_span ⟨α, hαI, rfl⟩
  rw [← MvPolynomial.mem_monomialUpperSet_iff, mem_monomialUpperSet_shiftIdealAt_iff] at hshift
  obtain ⟨β, hβJ, hβα⟩ := hshift
  exact hαJ (MvPolynomial.monomial_one_mem_of_le ((shiftExponentAt_le_iff x k β α).mp hβα)
    (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet J hβJ))

/-- Global canonical form preserves strict factor inclusion: if `J < I` for monomial ideals
`I, J`, then `(canonicalFormFactor K I J).2 < (canonicalFormFactor K I J).1`. -/
theorem canonicalFormFactor_snd_lt_fst {K σ : Type*} [CommSemiring K] [Finite σ] [Nontrivial K]
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) (hJI : J < I) :
    (canonicalFormFactor K I J).2 < (canonicalFormFactor K I J).1 := by
  classical
  refine lt_of_le_not_ge (canonicalFormFactor_snd_le_fst hI hJ hJI.le) fun hle ↦ ?_
  obtain ⟨α, hαI, hαJ⟩ := exists_minimalMonomialExponent_notMem hI (not_le_of_gt hJI)
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  have hmem2 : MvPolynomial.monomial (compressExponent B α) (1 : K) ∈
      (canonicalFormFactor K I J).2 :=
    hle (by rw [canonicalFormFactor_def]; exact Ideal.subset_span ⟨α, hαI, rfl⟩)
  rw [canonicalFormFactor_def] at hmem2; dsimp only at hmem2
  rw [← Set.image_image (g := fun γ ↦ MvPolynomial.monomial γ (1 : K)),
    MvPolynomial.mem_ideal_span_monomial_image] at hmem2
  obtain ⟨_, ⟨β, hβJ, rfl⟩, hβα⟩ := hmem2 (compressExponent B α)
    (by simp [MvPolynomial.support_monomial])
  have hβB : β ∈ B :=
    Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hβJ)
  exact hαJ (MvPolynomial.monomial_one_mem_of_le ((compressExponent_le_iff B hβB).mp hβα)
    (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet J hβJ))

end InclusionPreservation

/-! ### 2. Graded depth invariance under threshold shifts -/
section DepthShiftInvariance

/-- Shifting two monomial ideals `I, J` at any variable `x` and any threshold `e : ℕ` preserves
the graded depth of the monomial factor `I / J`. -/
theorem mvPolyGradedDepth_monomialFactor_shiftIdealAt
    {K : Type u} {σ : Type v} [Field K] [Finite σ] (x : σ) (e : ℕ)
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    mvPolyGradedDepth K σ (MonomialFactor K σ (shiftIdealAt K x e I) (shiftIdealAt K x e J)) =
      mvPolyGradedDepth K σ (MonomialFactor K σ I J) := by
  cases e with
  | zero => exact mvPolyGradedDepth_monomialFactor_shiftIdealAt_zero x hI hJ
  | succ e₀ =>
    let J₀ := I ⊓ J; let φ := varSplitEquiv x
    let eSymm := (MvPolynomial.renameEquiv K φ).symm.toRingHom
    let A := Ideal.map eSymm I; let B := Ideal.map eSymm J₀
    have hA : MvPolynomial.IsMonomialIdeal A := isMonomialIdeal_map_renameEquiv_symm φ hI
    have hB : MvPolynomial.IsMonomialIdeal B := isMonomialIdeal_map_renameEquiv_symm φ (hI.inf hJ)
    have hBA : B ≤ A := Ideal.map_mono inf_le_left
    have hR := mvPolyGradedDepth_monomialFactor_map_varSplitEquiv_symm (K := K) x I J₀
    have hL := mvPolyGradedDepth_monomialFactor_map_renameEquiv (K := K) φ
      (shiftIdealAt K (none : Option {y : σ // y ≠ x}) (e₀ + 1) A)
      (shiftIdealAt K (none : Option {y : σ // y ≠ x}) (e₀ + 1) B)
    rw [map_varSplitEquiv_shiftIdealAt_none, map_varSplitEquiv_shiftIdealAt_none] at hL
    rw [mvPolyGradedDepth_monomialFactor_eq_inf I J,
      mvPolyGradedDepth_monomialFactor_eq_inf (shiftIdealAt K x (e₀ + 1) I)
        (shiftIdealAt K x (e₀ + 1) J), ← shiftIdealAt_inf_all x (e₀ + 1) I J, hL, ← hR]
    have h_const := mvPolyGradedDepth_polyTowerExtIdeal_eq (K := K)
      (τ := {y : σ // y ≠ x}) (e := e₀)
      (I := fun i ↦ monomialSliceIdeal i A) (U := fun i ↦ monomialSliceIdeal i B)
      (J := monomialTailIdeal e₀ A) (V := monomialTailIdeal e₀ B)
      (fun i _ ↦ isHomogeneous_monomialSliceIdeal i hA)
      (fun i _ ↦ isHomogeneous_monomialSliceIdeal i hB)
      (isHomogeneous_monomialTailIdeal e₀ hA) (isHomogeneous_monomialTailIdeal e₀ hB)
      (fun hij _ ↦ monomialSliceIdeal_mono hij A) (fun hij _ ↦ monomialSliceIdeal_mono hij B)
      (fun i _ ↦ monomialSliceIdeal_mono_ideal i hBA)
      (map_monomialSliceIdeal_le_monomialTailIdeal e₀ A) (monomialTailIdeal_mono_ideal e₀ hBA)
      (map_monomialSliceIdeal_le_monomialTailIdeal e₀ B)
      (Nat.lt_succ_self e₀) (by omega : e₀ < e₀ + 2)
    rw [polyTowerExtIdeal_succ_eq_self e₀ hA, polyTowerExtIdeal_succ_eq_self e₀ hB,
      polyTowerExtIdeal_add_two_eq_shiftIdealAt e₀ hA,
      polyTowerExtIdeal_add_two_eq_shiftIdealAt e₀ hB] at h_const
    exact h_const.symm

end DepthShiftInvariance

/-! ### 3. Canonical-form invariance of graded depth and Stanley's conjecture -/
section CanonicalFormDepthAndConjecture
variable {K : Type u} {σ : Type v} [Field K] [Finite σ]

/-- Taking the single-variable canonical form `canonicalFormFactorAt K x I J` preserves the
graded depth of the monomial factor `I / J`. -/
theorem mvPolyGradedDepth_monomialFactor_canonicalFormFactorAt (x : σ)
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    mvPolyGradedDepth K σ (MonomialFactor K σ I J) = mvPolyGradedDepth K σ
      (MonomialFactor K σ (canonicalFormFactorAt K x I J).1 (canonicalFormFactorAt K x I J).2) :=
  let d := mvPolyGradedDepth K σ
    (MonomialFactor K σ (canonicalFormFactorAt K x I J).1 (canonicalFormFactorAt K x I J).2)
  eq_canonicalFormFactorAt_of_shiftIdealAt_invariant x
    (fun A B ↦ mvPolyGradedDepth K σ (MonomialFactor K σ A B) = d)
    (fun r _ _I' _J' hI' hJ' hP ↦
      (mvPolyGradedDepth_monomialFactor_shiftIdealAt x r hI' hJ').trans hP) I J hI hJ rfl

/-- Taking the global canonical form `canonicalFormFactor K I J` across all variables preserves
the graded depth of the monomial factor `I / J`. -/
theorem mvPolyGradedDepth_monomialFactor_canonicalFormFactor {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    mvPolyGradedDepth K σ (MonomialFactor K σ I J) = mvPolyGradedDepth K σ
      (MonomialFactor K σ (canonicalFormFactor K I J).1 (canonicalFormFactor K I J).2) :=
  let d := mvPolyGradedDepth K σ
    (MonomialFactor K σ (canonicalFormFactor K I J).1 (canonicalFormFactor K I J).2)
  eq_canonicalFormFactor_of_shiftIdealAt_invariant
    (fun A B ↦ mvPolyGradedDepth K σ (MonomialFactor K σ A B) = d)
    (fun x r _ _I' _J' hI' hJ' hP ↦
      (mvPolyGradedDepth_monomialFactor_shiftIdealAt x r hI' hJ').trans hP) I J hI hJ rfl

/-- Taking the canonical form `canonicalFormIdeal K I` of any monomial ideal `I` preserves its
graded depth. -/
theorem mvPolyGradedDepth_canonicalFormIdeal {I : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    mvPolyGradedDepth K σ ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) =
      mvPolyGradedDepth K σ
        ↥(canonicalFormIdeal K I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
  rw [← mvPolyGradedDepth_monomialFactor_bot I,
    mvPolyGradedDepth_monomialFactor_canonicalFormFactor hI MvPolynomial.isMonomialIdeal_bot,
    canonicalFormFactor_bot_right, mvPolyGradedDepth_monomialFactor_bot]

/-- Stanley's conjecture holds for `I / J` iff it holds for `canonicalFormFactorAt K x I J`. -/
theorem satisfiesStanleyConjecture_monomialFactor_canonicalFormFactorAt (x : σ)
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    SatisfiesStanleyConjecture (monomialFactorPiece K I J) ↔ SatisfiesStanleyConjecture
      (monomialFactorPiece K (canonicalFormFactorAt K x I J).1
        (canonicalFormFactorAt K x I J).2) := by
  simp only [satisfiesStanleyConjecture_iff,
    mvPolyGradedDepth_monomialFactor_canonicalFormFactorAt (K := K) (σ := σ) x hI hJ,
    stanleyDepth_monomialFactor_canonicalFormFactorAt (K := K) (σ := σ) x hI hJ]

/-- Stanley's conjecture holds for `I / J` iff it holds for its global canonical form
`canonicalFormFactor K I J`. -/
theorem satisfiesStanleyConjecture_monomialFactor_canonicalFormFactor
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    SatisfiesStanleyConjecture (monomialFactorPiece K I J) ↔ SatisfiesStanleyConjecture
      (monomialFactorPiece K (canonicalFormFactor K I J).1 (canonicalFormFactor K I J).2) := by
  simp only [satisfiesStanleyConjecture_iff,
    mvPolyGradedDepth_monomialFactor_canonicalFormFactor (K := K) (σ := σ) hI hJ,
    stanleyDepth_monomialFactor_canonicalFormFactor (K := K) (σ := σ) hI hJ]

/-- Stanley's conjecture holds for a monomial ideal `I` iff it holds for
`canonicalFormIdeal K I`. -/
theorem satisfiesStanleyConjecture_canonicalFormIdeal {I : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    SatisfiesStanleyConjecture
        (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ↔
      SatisfiesStanleyConjecture
        (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
          (canonicalFormIdeal K I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  simp only [satisfiesStanleyConjecture_iff,
    mvPolyGradedDepth_canonicalFormIdeal (K := K) (σ := σ) hI,
    stanleyDepth_canonicalFormIdeal (K := K) (σ := σ) hI]

end CanonicalFormDepthAndConjecture

/-! ### 4. Benchmark computations and joint non-vacuity witness -/
section BenchmarkExamplesAndWitness

/-- `(exampleFactorI, exampleFactorJ)` and `(exampleFactorCanonI, exampleFactorCanonJ)` have
equal graded depth over `MvPolynomial (Fin 3) ℚ`. -/
theorem mvPolyGradedDepth_exampleFactor :
    mvPolyGradedDepth ℚ (Fin 3) (MonomialFactor ℚ (Fin 3) exampleFactorI exampleFactorJ) =
      mvPolyGradedDepth ℚ (Fin 3)
        (MonomialFactor ℚ (Fin 3) exampleFactorCanonI exampleFactorCanonJ) := by
  have h := mvPolyGradedDepth_monomialFactor_canonicalFormFactor (K := ℚ)
    isMonomialIdeal_exampleFactorI isMonomialIdeal_exampleFactorJ
  rwa [canonicalFormFactor_exampleFactor] at h

/-- Stanley's conjecture holds for `(exampleFactorI, exampleFactorJ)` iff it holds for
`(exampleFactorCanonI, exampleFactorCanonJ)`. -/
theorem satisfiesStanleyConjecture_exampleFactor :
    SatisfiesStanleyConjecture (monomialFactorPiece ℚ exampleFactorI exampleFactorJ) ↔
      SatisfiesStanleyConjecture
        (monomialFactorPiece ℚ exampleFactorCanonI exampleFactorCanonJ) := by
  have h := satisfiesStanleyConjecture_monomialFactor_canonicalFormFactor (K := ℚ)
    isMonomialIdeal_exampleFactorI isMonomialIdeal_exampleFactorJ
  rwa [canonicalFormFactor_exampleFactor] at h

/-- `timingExampleIdeal` and its canonical form `(X 0 ^ 2 * X 1 * X 2, X 0 * X 1 * X 2 ^ 2,
X 0 * X 1 ^ 2 * X 2)` have equal Stanley depth. -/
theorem stanleyDepth_timingExampleIdeal :
    stanleyDepth (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece ℚ (Fin 3))
      (timingExampleIdeal : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))) =
      stanleyDepth (MvPolynomial.submoduleMultigradedPiece
        (MvPolynomial.multigradedPiece ℚ (Fin 3))
        ((Ideal.span {X 0 ^ 2 * X 1 * X 2, X 0 * X 1 * X 2 ^ 2, X 0 * X 1 ^ 2 * X 2} :
            Ideal (MvPolynomial (Fin 3) ℚ)) :
          Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))) := by
  rw [stanleyDepth_canonicalFormIdeal isMonomialIdeal_timingExampleIdeal,
    canonicalFormIdeal_timingExampleIdeal]

/-- `timingExampleIdeal` and its canonical form `(X 0 ^ 2 * X 1 * X 2, X 0 * X 1 * X 2 ^ 2,
X 0 * X 1 ^ 2 * X 2)` have equal graded depth. -/
theorem mvPolyGradedDepth_timingExampleIdeal :
    mvPolyGradedDepth ℚ (Fin 3)
      ↥(timingExampleIdeal : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)) =
      mvPolyGradedDepth ℚ (Fin 3)
        ↥((Ideal.span {X 0 ^ 2 * X 1 * X 2, X 0 * X 1 * X 2 ^ 2, X 0 * X 1 ^ 2 * X 2} :
            Ideal (MvPolynomial (Fin 3) ℚ)) :
          Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)) := by
  rw [mvPolyGradedDepth_canonicalFormIdeal isMonomialIdeal_timingExampleIdeal,
    canonicalFormIdeal_timingExampleIdeal]

private noncomputable abbrev spanM {σ : Type*} (S : Set (σ →₀ ℕ)) : Ideal (MvPolynomial σ ℚ) :=
  Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : ℚ)) '' S)

private lemma not_mem_spanM {σ : Type*} (γ : σ →₀ ℕ) {S : Set (σ →₀ ℕ)}
    (h : ∀ α ∈ S, ¬ α ≤ γ) : MvPolynomial.monomial γ (1 : ℚ) ∉ spanM S := by
  rw [spanM, MvPolynomial.mem_ideal_span_monomial_image]; intro hmem
  obtain ⟨α, hα, hle⟩ := hmem γ (by simp [MvPolynomial.support_monomial])
  exact h α hα hle

private lemma isHomog_spanM {σ : Type*} (S : Set (σ →₀ ℕ)) :
    (spanM S).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ ℚ) :=
  (MvPolynomial.isMonomialIdeal_span_monomial_image S).isHomogeneous

private lemma spanM_bot_lt {σ : Type*} {S : Set (σ →₀ ℕ)} {α : σ →₀ ℕ} (h : α ∈ S) :
    ⊥ < spanM S := by
  refine bot_lt_iff_ne_bot.mpr fun hb ↦ (one_ne_zero : (1 : ℚ) ≠ 0) ?_
  have hmem : MvPolynomial.monomial α (1 : ℚ) ∈ spanM S := Ideal.subset_span ⟨α, h, rfl⟩
  rw [hb, Ideal.mem_bot, MvPolynomial.monomial_eq_zero] at hmem; exact hmem

private lemma spanM_lt_of_le {σ : Type*} {S₁ S₂ : Set (σ →₀ ℕ)} (γ : σ →₀ ℕ)
    (hle : spanM S₁ ≤ spanM S₂) (h2 : γ ∈ S₂) (h1 : ∀ α ∈ S₁, ¬ α ≤ γ) :
    spanM S₁ < spanM S₂ :=
  lt_of_le_of_ne hle fun h ↦ not_mem_spanM γ h1 (by rw [h]; exact Ideal.subset_span ⟨_, h2, rfl⟩)

private noncomputable def exp10 (x y z t v a₁ a₂ : ℕ) : Fin 10 →₀ ℕ :=
  Finsupp.single 0 x + Finsupp.single 1 y + Finsupp.single 2 z + Finsupp.single 3 t +
    Finsupp.single 4 v + Finsupp.single 5 a₁ + Finsupp.single 6 a₂

private lemma exp10_le_iff (x y z t v a₁ a₂ x' y' z' t' v' a₁' a₂' : ℕ) :
    exp10 x y z t v a₁ a₂ ≤ exp10 x' y' z' t' v' a₁' a₂' ↔
      x ≤ x' ∧ y ≤ y' ∧ z ≤ z' ∧ t ≤ t' ∧ v ≤ v' ∧ a₁ ≤ a₁' ∧ a₂ ≤ a₂' :=
  ⟨fun h ↦ ⟨by simpa [exp10] using h 0, by simpa [exp10] using h 1,
    by simpa [exp10] using h 2, by simpa [exp10] using h 3, by simpa [exp10] using h 4,
    by simpa [exp10] using h 5, by simpa [exp10] using h 6⟩, fun h i ↦ by
    fin_cases i <;> simp [exp10, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]⟩

private lemma e3 (i j k : Fin 10) (a b c : ℕ) (α : Fin 10 →₀ ℕ)
    (h : Finsupp.single i a + Finsupp.single j b + Finsupp.single k c = α) :
    (X i : MvPolynomial (Fin 10) ℚ) ^ a * X j ^ b * X k ^ c = MvPolynomial.monomial α 1 := by
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, h]

private lemma e4 (i j k l : Fin 10) (a b c d : ℕ) (α : Fin 10 →₀ ℕ)
    (h : Finsupp.single i a + Finsupp.single j b + Finsupp.single k c + Finsupp.single l d = α) :
    (X i : MvPolynomial (Fin 10) ℚ) ^ a * X j ^ b * X k ^ c * X l ^ d =
      MvPolynomial.monomial α 1 := by
  rw [e3 i j k a b c _ rfl, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, h]

private lemma e1 (i j k : Fin 10) (α : Fin 10 →₀ ℕ)
    (h : Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 = α) :
    (X i : MvPolynomial (Fin 10) ℚ) * X j * X k = MvPolynomial.monomial α 1 := by
  simpa only [pow_one] using e3 i j k 1 1 1 α h

private lemma eP (i : Fin 10) (a : ℕ) (α : Fin 10 →₀ ℕ) (h : Finsupp.single i a = α) :
    (X i : MvPolynomial (Fin 10) ℚ) ^ a = MvPolynomial.monomial α 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, h]

/-- Ten-variable numerator ideal `(v^4 x^12 z^73, v^87 t^21 y^13, x^43 y^18 z^72 t^28, v x y,
v y z, v z t, v t x, a_1^7000, a_2^413)` in `MvPolynomial (Fin 10) ℚ` (`x..a_5` at `0..9`). -/
noncomputable def timingExample3I : Ideal (MvPolynomial (Fin 10) ℚ) :=
  Ideal.span { X 4 ^ 4 * X 0 ^ 12 * X 2 ^ 73, X 4 ^ 87 * X 3 ^ 21 * X 1 ^ 13,
    X 0 ^ 43 * X 1 ^ 18 * X 2 ^ 72 * X 3 ^ 28, X 4 * X 0 * X 1, X 4 * X 1 * X 2,
    X 4 * X 2 * X 3, X 4 * X 3 * X 0, X 5 ^ 7000, X 6 ^ 413 }

/-- Definitional unfolding of `Papers.arxiv_1402_5826.timingExample3I`. -/
lemma timingExample3I_def : timingExample3I = Ideal.span
    { X 4 ^ 4 * X 0 ^ 12 * X 2 ^ 73, X 4 ^ 87 * X 3 ^ 21 * X 1 ^ 13,
      X 0 ^ 43 * X 1 ^ 18 * X 2 ^ 72 * X 3 ^ 28, X 4 * X 0 * X 1, X 4 * X 1 * X 2,
      X 4 * X 2 * X 3, X 4 * X 3 * X 0, X 5 ^ 7000, X 6 ^ 413 } := by rfl

/-- Ten-variable denominator ideal `(v^5 x^13 z^74, v^88 t^22 y^14, x^44 y^19 z^73 t^29,
v^2 x^2 y^2, v^2 y^2 z^2, v^2 z^2 t^2, v^2 t^2 x^2)` in `MvPolynomial (Fin 10) ℚ`. -/
noncomputable def timingExample3J : Ideal (MvPolynomial (Fin 10) ℚ) :=
  Ideal.span { X 4 ^ 5 * X 0 ^ 13 * X 2 ^ 74, X 4 ^ 88 * X 3 ^ 22 * X 1 ^ 14,
    X 0 ^ 44 * X 1 ^ 19 * X 2 ^ 73 * X 3 ^ 29, X 4 ^ 2 * X 0 ^ 2 * X 1 ^ 2,
    X 4 ^ 2 * X 1 ^ 2 * X 2 ^ 2, X 4 ^ 2 * X 2 ^ 2 * X 3 ^ 2, X 4 ^ 2 * X 3 ^ 2 * X 0 ^ 2 }

/-- Definitional unfolding of `Papers.arxiv_1402_5826.timingExample3J`. -/
lemma timingExample3J_def : timingExample3J = Ideal.span
    { X 4 ^ 5 * X 0 ^ 13 * X 2 ^ 74, X 4 ^ 88 * X 3 ^ 22 * X 1 ^ 14,
      X 0 ^ 44 * X 1 ^ 19 * X 2 ^ 73 * X 3 ^ 29, X 4 ^ 2 * X 0 ^ 2 * X 1 ^ 2,
      X 4 ^ 2 * X 1 ^ 2 * X 2 ^ 2, X 4 ^ 2 * X 2 ^ 2 * X 3 ^ 2,
      X 4 ^ 2 * X 3 ^ 2 * X 0 ^ 2 } := by rfl

private noncomputable def timingExample3ISet : Set (Fin 10 →₀ ℕ) :=
  { exp10 12 0 73 0 4 0 0, exp10 0 13 0 21 87 0 0, exp10 43 18 72 28 0 0 0,
    exp10 1 1 0 0 1 0 0, exp10 0 1 1 0 1 0 0, exp10 0 0 1 1 1 0 0, exp10 1 0 0 1 1 0 0,
    exp10 0 0 0 0 0 7000 0, exp10 0 0 0 0 0 0 413 }

private noncomputable def timingExample3JSet : Set (Fin 10 →₀ ℕ) :=
  { exp10 13 0 74 0 5 0 0, exp10 0 14 0 22 88 0 0, exp10 44 19 73 29 0 0 0,
    exp10 2 2 0 0 2 0 0, exp10 0 2 2 0 2 0 0, exp10 0 0 2 2 2 0 0, exp10 2 0 0 2 2 0 0 }

private lemma timingExample3I_eq : timingExample3I = spanM timingExample3ISet := by
  have g1 := e3 4 0 2 4 12 73 (exp10 12 0 73 0 4 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have g2 := e3 4 3 1 87 21 13 (exp10 0 13 0 21 87 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have g3 := e4 0 1 2 3 43 18 72 28 (exp10 43 18 72 28 0 0 0)
    (by ext i; fin_cases i <;> simp [exp10])
  have g4 := e1 4 0 1 (exp10 1 1 0 0 1 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have g5 := e1 4 1 2 (exp10 0 1 1 0 1 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have g6 := e1 4 2 3 (exp10 0 0 1 1 1 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have g7 := e1 4 3 0 (exp10 1 0 0 1 1 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have g8 := eP 5 7000 (exp10 0 0 0 0 0 7000 0) (by ext i; fin_cases i <;> simp [exp10])
  have g9 := eP 6 413 (exp10 0 0 0 0 0 0 413) (by ext i; fin_cases i <;> simp [exp10])
  rw [timingExample3I_def, g1, g2, g3, g4, g5, g6, g7, g8, g9]
  simp only [spanM, timingExample3ISet, Set.image_insert_eq, Set.image_singleton]

private lemma timingExample3J_eq : timingExample3J = spanM timingExample3JSet := by
  have h1 := e3 4 0 2 5 13 74 (exp10 13 0 74 0 5 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have h2 := e3 4 3 1 88 22 14 (exp10 0 14 0 22 88 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have h3 := e4 0 1 2 3 44 19 73 29 (exp10 44 19 73 29 0 0 0)
    (by ext i; fin_cases i <;> simp [exp10])
  have h4 := e3 4 0 1 2 2 2 (exp10 2 2 0 0 2 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have h5 := e3 4 1 2 2 2 2 (exp10 0 2 2 0 2 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have h6 := e3 4 2 3 2 2 2 (exp10 0 0 2 2 2 0 0) (by ext i; fin_cases i <;> simp [exp10])
  have h7 := e3 4 3 0 2 2 2 (exp10 2 0 0 2 2 0 0) (by ext i; fin_cases i <;> simp [exp10])
  rw [timingExample3J_def, h1, h2, h3, h4, h5, h6, h7]
  simp only [spanM, timingExample3JSet, Set.image_insert_eq, Set.image_singleton]

/-- `timingExample3I` is a monomial ideal in `MvPolynomial (Fin 10) ℚ`. -/
theorem isMonomialIdeal_timingExample3I : MvPolynomial.IsMonomialIdeal timingExample3I :=
  timingExample3I_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- `timingExample3J` is a monomial ideal in `MvPolynomial (Fin 10) ℚ`. -/
theorem isMonomialIdeal_timingExample3J : MvPolynomial.IsMonomialIdeal timingExample3J :=
  timingExample3J_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma mem3I (x y z t v a₁ a₂ : ℕ) {x' y' z' t' v' a₁' a₂' : ℕ}
    (hα : exp10 x y z t v a₁ a₂ ∈ timingExample3ISet)
    (hle : x ≤ x' ∧ y ≤ y' ∧ z ≤ z' ∧ t ≤ t' ∧ v ≤ v' ∧ a₁ ≤ a₁' ∧ a₂ ≤ a₂') :
    MvPolynomial.monomial (exp10 x' y' z' t' v' a₁' a₂') (1 : ℚ) ∈ spanM timingExample3ISet :=
  MvPolynomial.monomial_one_mem_of_le ((exp10_le_iff ..).mpr hle) (Ideal.subset_span ⟨_, hα, rfl⟩)

/-- Strict inclusion `timingExample3J < timingExample3I` in `MvPolynomial (Fin 10) ℚ`. -/
theorem timingExample3J_lt_timingExample3I : timingExample3J < timingExample3I := by
  refine lt_of_le_not_ge ?_ fun hle ↦ ?_
  · rw [timingExample3J_eq, timingExample3I_eq, Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    simp only [timingExample3JSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
    rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem3I 12 0 73 0 4 0 0 (by simp [timingExample3ISet]) (by omega)
    · exact mem3I 0 13 0 21 87 0 0 (by simp [timingExample3ISet]) (by omega)
    · exact mem3I 43 18 72 28 0 0 0 (by simp [timingExample3ISet]) (by omega)
    · exact mem3I 1 1 0 0 1 0 0 (by simp [timingExample3ISet]) (by omega)
    · exact mem3I 0 1 1 0 1 0 0 (by simp [timingExample3ISet]) (by omega)
    · exact mem3I 0 0 1 1 1 0 0 (by simp [timingExample3ISet]) (by omega)
    · exact mem3I 1 0 0 1 1 0 0 (by simp [timingExample3ISet]) (by omega)
  · have hmemI : MvPolynomial.monomial (exp10 1 1 0 0 1 0 0) (1 : ℚ) ∈ timingExample3I := by
      rw [timingExample3I_eq]; exact Ideal.subset_span ⟨_, by simp [timingExample3ISet], rfl⟩
    refine not_mem_spanM (exp10 1 1 0 0 1 0 0) (fun β hβ hleβ ↦ ?_)
      (timingExample3J_eq ▸ hle hmemI)
    simp only [timingExample3JSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
    rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [exp10_le_iff] at hleβ <;> omega

/-- Graded depth invariance for `(timingExample3I, timingExample3J)` under
`canonicalFormFactor`. -/
theorem mvPolyGradedDepth_timingExample3 :
    mvPolyGradedDepth ℚ (Fin 10) (MonomialFactor ℚ (Fin 10) timingExample3I timingExample3J) =
      mvPolyGradedDepth ℚ (Fin 10) (MonomialFactor ℚ (Fin 10)
        (canonicalFormFactor ℚ timingExample3I timingExample3J).1
        (canonicalFormFactor ℚ timingExample3I timingExample3J).2) :=
  mvPolyGradedDepth_monomialFactor_canonicalFormFactor
    isMonomialIdeal_timingExample3I isMonomialIdeal_timingExample3J

/-- Stanley's conjecture holds for `(timingExample3I, timingExample3J)` iff it holds for its
canonical form `canonicalFormFactor ℚ timingExample3I timingExample3J`. -/
theorem satisfiesStanleyConjecture_timingExample3 :
    SatisfiesStanleyConjecture (monomialFactorPiece ℚ timingExample3I timingExample3J) ↔
      SatisfiesStanleyConjecture (monomialFactorPiece ℚ
        (canonicalFormFactor ℚ timingExample3I timingExample3J).1
        (canonicalFormFactor ℚ timingExample3I timingExample3J).2) :=
  satisfiesStanleyConjecture_monomialFactor_canonicalFormFactor
    isMonomialIdeal_timingExample3I isMonomialIdeal_timingExample3J

private noncomputable def exp2' (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma exp2'_le_iff (a b a' b' : ℕ) : exp2' a b ≤ exp2' a' b' ↔ a ≤ a' ∧ b ≤ b' :=
  ⟨fun h ↦ ⟨by simpa [exp2'] using h 0, by simpa [exp2'] using h 1⟩, fun h i ↦ by
    fin_cases i <;> simp [exp2', h.1, h.2]⟩

private noncomputable def expOpt (c a b : ℕ) : Option (Fin 2) →₀ ℕ :=
  Finsupp.single none c + Finsupp.single (some 0) a + Finsupp.single (some 1) b

private lemma expOpt_le_iff (c a b c' a' b' : ℕ) :
    expOpt c a b ≤ expOpt c' a' b' ↔ c ≤ c' ∧ a ≤ a' ∧ b ≤ b' :=
  ⟨fun h ↦ ⟨by simpa [expOpt] using h none, by simpa [expOpt] using h (some 0),
      by simpa [expOpt] using h (some 1)⟩, fun h o ↦ by
    rcases o with _ | i
    · simp [expOpt, h.1]
    · fin_cases i <;> simp [expOpt, h.2.1, h.2.2]⟩

private lemma mapDomain_some_exp2' (a b : ℕ) :
    (exp2' a b).mapDomain (some : Fin 2 → Option (Fin 2)) = expOpt 0 a b := by
  ext o; rcases o with _ | i
  · simp [expOpt, Finsupp.mapDomain_of_notMem_range]
  · rw [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
    fin_cases i <;> simp [exp2', expOpt]

private lemma mem2_le (a b : ℕ) {S : Set (Fin 2 →₀ ℕ)} {a' b' : ℕ}
    (h : exp2' a b ∈ S) (hle : a ≤ a' ∧ b ≤ b') :
    MvPolynomial.monomial (exp2' a' b') (1 : ℚ) ∈ spanM S :=
  MvPolynomial.monomial_one_mem_of_le ((exp2'_le_iff ..).mpr hle) (Ideal.subset_span ⟨_, h, rfl⟩)

private lemma memOpt_le (c a b : ℕ) {S : Set (Option (Fin 2) →₀ ℕ)} {c' a' b' : ℕ}
    (h : expOpt c a b ∈ S) (hle : c ≤ c' ∧ a ≤ a' ∧ b ≤ b') :
    MvPolynomial.monomial (expOpt c' a' b') (1 : ℚ) ∈ spanM S :=
  MvPolynomial.monomial_one_mem_of_le ((expOpt_le_iff ..).mpr hle) (Ideal.subset_span ⟨_, h, rfl⟩)

private lemma rename_exp2'_mem {S : Set (Option (Fin 2) →₀ ℕ)} (a b : ℕ) (h : expOpt 0 a b ∈ S) :
    MvPolynomial.rename (some : Fin 2 → Option (Fin 2))
      (MvPolynomial.monomial (exp2' a b) (1 : ℚ)) ∈ spanM S := by
  rw [MvPolynomial.rename_monomial, mapDomain_some_exp2']; exact Ideal.subset_span ⟨_, h, rfl⟩

/-- Joint non-vacuity witness for `mvPolyGradedDepth_polyTowerExtIdeal_eq`: inhabits all ten
hypotheses simultaneously on a strictly nested, nonzero, proper `e = 1` tower over
`MvPolynomial (Option (Fin 2)) ℚ`, with nontrivial factor modules and equal graded depths at
`k = 2` and `l = 3`. -/
theorem exists_polyTowerExtIdeal_depth_constancy_witness :
    ∃ (I U : ℕ → Ideal (MvPolynomial (Fin 2) ℚ)) (J V : Ideal (MvPolynomial (Option (Fin 2)) ℚ)),
      (∀ i ≤ 1, (I i).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) ∧
      (∀ i ≤ 1, (U i).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) ∧
      J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) ℚ) ∧
      V.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) ℚ) ∧
      (∀ {i j : ℕ}, i ≤ j → j ≤ 1 → I i ≤ I j) ∧ (∀ {i j : ℕ}, i ≤ j → j ≤ 1 → U i ≤ U j) ∧
      (∀ i ≤ 1, U i ≤ I i) ∧
      Ideal.map (MvPolynomial.rename (some : Fin 2 → Option (Fin 2))) (I 1) ≤ J ∧ V ≤ J ∧
      Ideal.map (MvPolynomial.rename (some : Fin 2 → Option (Fin 2))) (U 1) ≤ V ∧
      ⊥ < U 0 ∧ U 0 < I 0 ∧ U 1 < I 1 ∧ I 0 < I 1 ∧ U 0 < U 1 ∧ ⊥ < V ∧ V < J ∧ J < ⊤ ∧
      polyTowerExtIdeal 1 2 U V < polyTowerExtIdeal 1 2 I J ∧
      mvPolyGradedDepth ℚ (Option (Fin 2)) (MonomialFactor ℚ (Option (Fin 2))
        (polyTowerExtIdeal 1 2 I J) (polyTowerExtIdeal 1 2 U V)) =
        mvPolyGradedDepth ℚ (Option (Fin 2)) (MonomialFactor ℚ (Option (Fin 2))
          (polyTowerExtIdeal 1 3 I J) (polyTowerExtIdeal 1 3 U V)) := by
  let I₀ := spanM {exp2' 2 0}; let I₁ := spanM {exp2' 1 0, exp2' 0 2}
  let U₀ := spanM {exp2' 3 1}; let U₁ := spanM {exp2' 2 0, exp2' 0 3}
  let I : ℕ → Ideal (MvPolynomial (Fin 2) ℚ) := fun i ↦ if i = 0 then I₀ else I₁
  let U : ℕ → Ideal (MvPolynomial (Fin 2) ℚ) := fun i ↦ if i = 0 then U₀ else U₁
  let J := spanM {expOpt 0 1 0, expOpt 0 0 2, expOpt 1 0 1}
  let V := spanM {expOpt 0 2 0, expOpt 0 0 3, expOpt 1 1 1}
  have hI₀I₁ : I₀ ≤ I₁ := by
    rw [Ideal.span_le]; rintro _ ⟨_, rfl, rfl⟩; exact mem2_le 1 0 (by simp) (by omega)
  have hU₀U₁ : U₀ ≤ U₁ := by
    rw [Ideal.span_le]; rintro _ ⟨_, rfl, rfl⟩; exact mem2_le 2 0 (by simp) (by omega)
  have hU₀I₀ : U₀ ≤ I₀ := by
    rw [Ideal.span_le]; rintro _ ⟨_, rfl, rfl⟩; exact mem2_le 2 0 rfl (by omega)
  have hU₁I₁ : U₁ ≤ I₁ := by
    rw [Ideal.span_le]; rintro _ ⟨_, rfl | rfl, rfl⟩
    · exact mem2_le 1 0 (by simp) (by omega)
    · exact mem2_le 0 2 (by simp) (by omega)
  have hU₀_lt_I₀ := spanM_lt_of_le (exp2' 2 0) hU₀I₀ rfl fun _ h hle ↦ by
    obtain rfl := h; rw [exp2'_le_iff] at hle; omega
  have hU₁_lt_I₁ := spanM_lt_of_le (exp2' 1 0) hU₁I₁ (by simp) fun _ hs hle ↦ by
    rcases hs with rfl | rfl <;> rw [exp2'_le_iff] at hle <;> omega
  have hI₀_lt_I₁ := spanM_lt_of_le (exp2' 1 0) hI₀I₁ (by simp) fun _ hs hle ↦ by
    obtain rfl := hs; rw [exp2'_le_iff] at hle; omega
  have hU₀_lt_U₁ := spanM_lt_of_le (exp2' 2 0) hU₀U₁ (by simp) fun _ h hle ↦ by
    obtain rfl := h; rw [exp2'_le_iff] at hle; omega
  have hVJ : V ≤ J := by
    rw [Ideal.span_le]; rintro _ ⟨_, rfl | rfl | rfl, rfl⟩
    · exact memOpt_le 0 1 0 (by simp) (by omega)
    · exact memOpt_le 0 0 2 (by simp) (by omega)
    · exact memOpt_le 1 0 1 (by simp) (by omega)
  have hV_lt_J := spanM_lt_of_le (expOpt 0 1 0) hVJ (by simp) fun _ hs hle ↦ by
    rcases hs with rfl | rfl | rfl <;> rw [expOpt_le_iff] at hle <;> omega
  have hI_homog : ∀ i ≤ 1, (I i).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) :=
    fun i _ ↦ by dsimp only [I, I₀, I₁]; split_ifs <;> exact isHomog_spanM _
  have hU_homog : ∀ i ≤ 1, (U i).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) :=
    fun i _ ↦ by dsimp only [U, U₀, U₁]; split_ifs <;> exact isHomog_spanM _
  have hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ 1 → I i ≤ I j := fun {i j} hij hj ↦ by
    dsimp only [I]; split_ifs <;> first | exact le_rfl | exact hI₀I₁ | omega
  have hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ 1 → U i ≤ U j := fun {i j} hij hj ↦ by
    dsimp only [U]; split_ifs <;> first | exact le_rfl | exact hU₀U₁ | omega
  have hUI : ∀ i ≤ 1, U i ≤ I i := fun i _ ↦ by
    by_cases hi : i = 0 <;> simp [U, I, hi, hU₀I₀, hU₁I₁]
  have hIeJ : Ideal.map (MvPolynomial.rename (some : Fin 2 → Option (Fin 2))) (I 1) ≤ J := by
    rw [Ideal.map_le_iff_le_comap]; change I₁ ≤ Ideal.comap _ J
    rw [Ideal.span_le]; rintro _ ⟨_, rfl | rfl, rfl⟩
    · exact rename_exp2'_mem 1 0 (by simp)
    · exact rename_exp2'_mem 0 2 (by simp)
  have hUeV : Ideal.map (MvPolynomial.rename (some : Fin 2 → Option (Fin 2))) (U 1) ≤ V := by
    rw [Ideal.map_le_iff_le_comap]; change U₁ ≤ Ideal.comap _ V
    rw [Ideal.span_le]; rintro _ ⟨_, rfl | rfl, rfl⟩
    · exact rename_exp2'_mem 2 0 (by simp)
    · exact rename_exp2'_mem 0 3 (by simp)
  have hJ_top : J < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
    not_mem_spanM (expOpt 0 0 0) (S := {expOpt 0 1 0, expOpt 0 0 2, expOpt 1 0 1})
      (fun _ hs hle ↦ by rcases hs with rfl | rfl | rfl <;> rw [expOpt_le_iff] at hle <;> omega)
      (by simpa [J, expOpt] using (h.symm ▸ Submodule.mem_top :
        (1 : MvPolynomial (Option (Fin 2)) ℚ) ∈ J))
  have hT_lt : polyTowerExtIdeal 1 2 U V < polyTowerExtIdeal 1 2 I J := by
    refine lt_of_le_of_ne (polyTowerExtIdeal_mono hUI hVJ) fun h ↦ ?_
    have hmemI : MvPolynomial.rename (some : Fin 2 → Option (Fin 2))
        (MvPolynomial.monomial (exp2' 2 0) 1) ∈ polyTowerExtIdeal 1 2 I J := by
      rw [polyTowerExtIdeal_def]; refine Submodule.mem_sup_left ?_
      rw [mem_polyTowerIdeal_iff hI_mono]; intro m; rw [polyCoeff_rename_some]
      split_ifs with hm
      · simp only [hm, Nat.zero_min, I, ↓reduceIte]; exact Ideal.subset_span ⟨_, rfl, rfl⟩
      · exact (I (min m 1)).zero_mem
    have hmemU := h ▸ hmemI; rw [polyTowerExtIdeal_def] at hmemU
    rcases Submodule.mem_sup.mp hmemU with ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩
    have hpc := congrArg (polyCoeff 0) hp_eq
    obtain ⟨q, _, rfl⟩ := Ideal.mem_span_singleton_mul.mp hp₂
    rw [polyCoeff_add, polyCoeff_rename_some, polyCoeff_X_none_pow_mul] at hpc
    simp only [↓reduceIte, Nat.ofNat_pos, add_zero] at hpc
    exact not_mem_spanM (exp2' 2 0) (fun _ hs hle ↦ by
      obtain rfl := hs; rw [exp2'_le_iff] at hle; omega)
      (hpc ▸ (mem_polyTowerIdeal_iff hU_mono).mp hp₁ 0)
  exact ⟨I, U, J, V, hI_homog, hU_homog, isHomog_spanM _, isHomog_spanM _, hI_mono, hU_mono, hUI,
    hIeJ, hV_lt_J.le, hUeV,
    by simpa [U] using spanM_bot_lt (S := {exp2' 3 1}) (α := exp2' 3 1) rfl,
    hU₀_lt_I₀, hU₁_lt_I₁, hI₀_lt_I₁, hU₀_lt_U₁,
    spanM_bot_lt (S := {expOpt 0 2 0, expOpt 0 0 3, expOpt 1 1 1}) (α := expOpt 0 2 0) (by simp),
    hV_lt_J, hJ_top, hT_lt,
    mvPolyGradedDepth_polyTowerExtIdeal_eq hI_homog hU_homog (isHomog_spanM _) (isHomog_spanM _)
      hI_mono hU_mono hUI hIeJ hV_lt_J.le hUeV (by omega : 1 < 2) (by omega : 1 < 3)⟩

end BenchmarkExamplesAndWitness
end Papers.arxiv_1402_5826
