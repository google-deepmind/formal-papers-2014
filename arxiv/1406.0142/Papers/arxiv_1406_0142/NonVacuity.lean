module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Orthogonal basis for
   functions over a slice of the Boolean hypercube", arXiv:1406.0142 (v2),
   https://arxiv.org/abs/1406.0142, DOI: https://doi.org/10.37236/4567. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_0142.Influence
public import Papers.arxiv_1406_0142.TopSets
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Non-vacuity witnesses

* `stdTop_witness`: for `2d ≤ n`, `B = (2, 4, …, 2d)` is a top set and `A = (1, 3, …, 2d - 1)`
  is a disjoint sequence of distinct elements below it (hypotheses of `isHarmonic_chiAB`,
  `isHarmonic_chiB`); moreover `χ_B ≠ 0`.
* `cubeExpectation`: the uniform distribution on `{0, 1}^n` is exchangeable
  (`isExchangeable_cubeExpectation`), so the hypotheses of `influence_triangle` are jointly
  satisfiable, e.g. with `i, j, k = 0, 1, 2` in `Fin 3` (`influence_triangle_witness`).
-/

public section

open MvPolynomial Finset

namespace Papers.arxiv_1406_0142

variable {n d : ℕ}

/-- **Non-vacuity of `isHarmonic_chiAB` and `isHarmonic_chiB`.** -/
theorem stdTop_witness (h : 2 * d ≤ n) :
    IsTopSet (stdTop h) ∧ Function.Injective (stdLow h) ∧ Function.Injective (stdTop h) ∧
      SeqDisjoint (stdLow h) (stdTop h) ∧ (chiB (stdTop h) : MvPolynomial (Fin n) ℚ) ≠ 0 := by
  have hl : stdLow h ∈ lowerSeqs (stdTop h) := by
    rw [lowerSeqs_stdTop]
    exact mem_singleton_self _
  obtain ⟨hA, hAB, -⟩ := mem_lowerSeqs.mp hl
  refine ⟨isTopSet_stdTop h, hA, (isTopSet_def.mp (isTopSet_stdTop h)).1.injective, hAB, ?_⟩
  rw [chiB_stdTop, prod_ne_zero_iff]
  intro i _
  rw [sub_ne_zero]
  intro hX
  have := congrArg Fin.val (X_injective hX)
  simp at this

/-- The expectation with respect to the uniform distribution on `{0, 1}^n`. -/
noncomputable def cubeExpectation (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  (2 ^ n : ℝ)⁻¹ • ∑ x : Fin n → Bool, (aeval fun i ↦ if x i then (1 : ℝ) else 0).toLinearMap

theorem cubeExpectation_apply (P : MvPolynomial (Fin n) ℝ) :
    cubeExpectation n P =
      (2 ^ n : ℝ)⁻¹ * ∑ x : Fin n → Bool, aeval (fun i ↦ if x i then (1 : ℝ) else 0) P := by
  simp [cubeExpectation]

/-- The uniform distribution on `{0, 1}^n` is exchangeable. -/
theorem isExchangeable_cubeExpectation : IsExchangeable (cubeExpectation n) where
  map_one := by
    rw [cubeExpectation_apply]
    simp
  map_rename π P := by
    rw [cubeExpectation_apply, cubeExpectation_apply]
    congr 1
    simp only [aeval_rename]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨fun x ↦ x ∘ π, fun x ↦ x ∘ π.symm, fun x ↦ by ext; simp, fun x ↦ by ext; simp⟩
    exact e.sum_comp (fun x ↦ aeval (fun i ↦ if x i then (1 : ℝ) else 0) P)
  sq_nonneg P := by
    rw [cubeExpectation_apply]
    refine mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ ?_)
    rw [map_pow]
    positivity

/-- The `k`-slice of the Boolean hypercube: `k`-element subsets of `Fin n` (Definition 4.1). -/
@[expose] def slice (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

@[simp] theorem mem_slice {n k : ℕ} {S : Finset (Fin n)} :
    S ∈ slice n k ↔ S.card = k := by
  simp [slice]

@[simp] theorem card_slice (n k : ℕ) : (slice n k).card = n.choose k := by
  simp [slice]

/-- The uniform expectation on the `k`-slice of the Boolean hypercube (when `k ≤ n`). -/
noncomputable def sliceExpectation (n k : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  ((Nat.choose n k : ℝ)⁻¹) •
    ∑ S ∈ slice n k, (aeval fun i ↦ if i ∈ S then (1 : ℝ) else 0).toLinearMap

theorem sliceExpectation_apply (n k : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    sliceExpectation n k P =
      (Nat.choose n k : ℝ)⁻¹ *
        ∑ S ∈ slice n k, aeval (fun i ↦ if i ∈ S then (1 : ℝ) else 0) P := by
  simp [sliceExpectation]

/-- The uniform distribution on the `k`-slice (`k ≤ n`) is exchangeable. -/
theorem isExchangeable_sliceExpectation {n k : ℕ} (hk : k ≤ n) :
    IsExchangeable (sliceExpectation n k) where
  map_one := by
    rw [sliceExpectation_apply]
    simp only [map_one, Finset.sum_const, nsmul_eq_mul, mul_one, slice, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    have hpos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    exact inv_mul_cancel₀ hpos.ne'
  map_rename π P := by
    rw [sliceExpectation_apply, sliceExpectation_apply]
    congr 1
    simp only [aeval_rename]
    refine Finset.sum_bij (fun S _ ↦ S.map π.symm.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [slice, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.card_map] at hS ⊢
      exact hS
    · intro S₁ _ S₂ _ h
      exact Finset.map_injective π.symm.toEmbedding h
    · intro T hT
      refine ⟨T.map π.toEmbedding, ?_, ?_⟩
      · simp only [slice, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.card_map] at hT ⊢
        exact hT
      · ext i
        simp
    · intro S _
      congr 1
      ext i
      simp
  sq_nonneg P := by
    rw [sliceExpectation_apply]
    refine mul_nonneg (by positivity) (sum_nonneg fun S _ ↦ ?_)
    rw [map_pow]
    positivity

/-- **Non-vacuity of `influence_triangle`.** -/
theorem influence_triangle_witness :
    IsExchangeable (cubeExpectation 3) ∧ (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 :=
  ⟨isExchangeable_cubeExpectation, by decide, by decide, by decide⟩

end Papers.arxiv_1406_0142
