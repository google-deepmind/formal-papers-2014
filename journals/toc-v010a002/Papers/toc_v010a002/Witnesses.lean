module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Diakonikolas, Rocco A. Servedio,
   Li-Yang Tan, and Andrew Wan, "A Regularity Lemma and Low-Weight Approximators for Low-Degree
   Polynomial Threshold Functions", toc-v010a002, DOI: https://doi.org/10.4086/toc.2014.v010a002.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
   See README.md.
-/

public import Papers.toc_v010a002.LowWeight
public import Papers.toc_v010a002.LowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for `Papers.toc_v010a002`

Provides unconditional, non-degenerate, intended-domain joint-hypothesis witnesses confirming that
the hypotheses of the headline definitions and theorems of `Papers.toc_v010a002` are jointly
satisfiable on genuine low-degree non-constant polynomials over Boolean cubes of dimension `≥ 3`.
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset
open scoped BigOperators

section Witnesses

/-- A concrete symmetric degree-2 polynomial on `Fin (2 * m) → Bool` built as the normalized sum
of `m` disjoint quadratic characters `χ_{2k, 2k+1}`. -/
noncomputable def disjointPairsPoly (m : ℕ) (x : Fin (2 * m) → Bool) : ℝ :=
  (√(m : ℝ))⁻¹ * ∑ k : Fin m,
    chi ℝ ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin (2 * m))) x

/-- Helper: the `m` pairs `{2k, 2k+1}` are distinct sets of cardinality `2`. -/
private theorem pairSet_card {m : ℕ} (k : Fin m) :
    #({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin (2 * m))) = 2 := by
  rw [Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  simp at this

private theorem pairSet_inj {m : ℕ} :
    Function.Injective fun k : Fin m ↦
      ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin (2 * m))) := by
  intro k₁ k₂ h
  dsimp only at h
  have hmem : (⟨2 * k₁.val, by omega⟩ : Fin (2 * m)) ∈
      ({⟨2 * k₂.val, by omega⟩, ⟨2 * k₂.val + 1, by omega⟩} : Finset (Fin (2 * m))) := by
    rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
  exact Fin.ext (by omega)

/-- Exact Fourier coefficients of `disjointPairsPoly m`. -/
private theorem fourierCoeff_disjointPairsPoly {m : ℕ} (S : Finset (Fin (2 * m))) :
    fourierCoeff (disjointPairsPoly m) S =
      if ∃ k : Fin m, S = {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}
      then (√(m : ℝ))⁻¹ else 0 := by
  classical
  let pairOf (k : Fin m) : Finset (Fin (2 * m)) :=
    {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}
  have hexp : disjointPairsPoly m = fun x ↦ ∑ T : Finset (Fin (2 * m)),
      (if ∃ k : Fin m, T = pairOf k then (√(m : ℝ))⁻¹ else 0) * chi ℝ T x := by
    funext x
    unfold disjointPairsPoly
    rw [Finset.mul_sum]
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter (p := fun T ↦ ∃ k : Fin m, T = pairOf k)]
    have hfilt : (Finset.univ.filter fun T : Finset (Fin (2 * m)) ↦ ∃ k : Fin m, T = pairOf k) =
        Finset.univ.image pairOf := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, eq_comm]
    rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ pairSet_inj h)]
  rw [hexp, fourierCoeff_sum_mul_chi]

/-- `disjointPairsPoly m` has degree at most `2`, mean `0`, variance `1` (for `m ≥ 1`), and
uniform coordinate influence `1 / m`. -/
private theorem disjointPairsPoly_props {m : ℕ} (hm : 1 ≤ m) :
    disjointPairsPoly m ∈ lowDegree ℝ (Fin (2 * m)) 2 ∧
    𝔼 x, disjointPairsPoly m x = 0 ∧
    variance (disjointPairsPoly m) = 1 ∧
    (∀ i : Fin (2 * m), influence i (disjointPairsPoly m) = (m : ℝ)⁻¹) ∧
    totalInfluence (disjointPairsPoly m) = 2 := by
  classical
  let pairOf (k : Fin m) : Finset (Fin (2 * m)) :=
    {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}
  have hdeg : disjointPairsPoly m ∈ lowDegree ℝ (Fin (2 * m)) 2 := by
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
    intro S hS
    rw [fourierCoeff_disjointPairsPoly]
    rw [ite_eq_right]
    rintro ⟨k, rfl⟩
    have hc := pairSet_card k
    omega
  have hmean : 𝔼 x, disjointPairsPoly m x = 0 := by
    have h0 : 𝔼 x, disjointPairsPoly m x = fourierCoeff (disjointPairsPoly m) ∅ := by
      simp [fourierCoeff, chi_empty]
    rw [h0, fourierCoeff_disjointPairsPoly, ite_eq_right]
    rintro ⟨k, hk⟩
    have := pairSet_card k
    rw [← hk, Finset.card_empty] at this
    omega
  have hvar : variance (disjointPairsPoly m) = 1 := by
    rw [variance_eq_sum_fourierCoeff_sq]
    have hsub : Finset.univ.image pairOf ⊆ Finset.univ.filter fun S : Finset (Fin (2 * m)) ↦ S ≠
      ∅ := by
      intro S hS
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hS
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 ↦ ?_⟩
      have := pairSet_card k
      dsimp only [pairOf] at h0
      rw [h0, Finset.card_empty] at this
      omega
    have hsum : ∑ S : Finset (Fin (2 * m)) with S ≠ ∅, fourierCoeff (disjointPairsPoly m) S ^ 2 =
        ∑ S ∈ Finset.univ.image pairOf, fourierCoeff (disjointPairsPoly m) S ^ 2 := by
      symm
      refine Finset.sum_subset hsub fun S _ hS ↦ ?_
      rw [fourierCoeff_disjointPairsPoly, ite_eq_right]
      · simp
      · rintro ⟨k, rfl⟩
        exact hS (Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩)
    rw [hsum, Finset.sum_image (fun a _ b _ h ↦ pairSet_inj h)]
    have hterm : ∀ k : Fin m, fourierCoeff (disjointPairsPoly m) (pairOf k) ^ 2 = (m : ℝ)⁻¹ := by
      intro k
      rw [fourierCoeff_disjointPairsPoly, ite_eq_left ⟨k, rfl⟩, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg m)]
    dsimp only [pairOf] at hterm
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact mul_inv_cancel₀ hmne
  have hinf : ∀ i : Fin (2 * m), influence i (disjointPairsPoly m) = (m : ℝ)⁻¹ := by
    intro i
    rw [influence_eq_sum_fourierCoeff_sq]
    let k0 : Fin m := ⟨i.val / 2, by omega⟩
    have hi_mem : i ∈ pairOf k0 := by
      dsimp [pairOf, k0]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [Finset.sum_eq_single (pairOf k0)]
    · rw [fourierCoeff_disjointPairsPoly, ite_eq_left ⟨k0, rfl⟩, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg m)]
    · intro S hS hne
      have hiS : i ∈ S := (Finset.mem_filter.1 hS).2
      rw [fourierCoeff_disjointPairsPoly, ite_eq_right]
      · simp
      · rintro ⟨k, rfl⟩
        have hk : k = k0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hiS
          exact Fin.ext (by dsimp [k0]; omega)
        exact hne (hk ▸ rfl)
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (pairOf k0), hi_mem⟩) hnot
  have htot : totalInfluence (disjointPairsPoly m) = 2 := by
    unfold totalInfluence
    simp_rw [hinf]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  exact ⟨hdeg, hmean, hvar, hinf, htot⟩

/-- Unconditional joint-hypothesis witness for Theorems 1.1, 1.2, 2.3, 2.4, 2.5, Claim 4.2, and
Lemma 4.1 on a genuinely non-degenerate degree-2 polynomial over a Boolean cube of dimension
`≥ 4`. -/
theorem witness_regular_degree_two :
    ∃ (n : ℕ) (p : (Fin n → Bool) → ℝ),
      4 ≤ n ∧
      p ∈ lowDegree ℝ (Fin n) 2 ∧
      p ≠ 0 ∧
      𝔼 x, p x = 0 ∧
      variance p = 1 ∧
      IsRegular (tau41 2 1) p ∧
      IsPTF 2 (signRound p) := by
  let m : ℕ := Nat.ceil (1 / tau41 2 1) + 2
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hdeg, hmean, hvar, hinf, htot⟩ := disjointPairsPoly_props hm1
  refine ⟨2 * m, disjointPairsPoly m, by omega, hdeg, ?_, hmean, hvar, ?_, isPTF_signRound hdeg⟩
  · intro h0
    have hv0 : variance (disjointPairsPoly m) = 0 := by rw [h0]; exact variance_zero
    linarith
  · intro i
    rw [hinf i, htot]
    have hτpos : 0 < tau41 2 1 := tau41_pos (by norm_num) zero_lt_one
    have hm_ge : 1 / tau41 2 1 ≤ (m : ℝ) := by
      have h1 : 1 / tau41 2 1 ≤ (Nat.ceil (1 / tau41 2 1) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / tau41 2 1) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show Nat.ceil (1 / tau41 2 1) ≤ m by omega)
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hinv : (m : ℝ)⁻¹ ≤ tau41 2 1 := by
      have h1 : 1 ≤ (m : ℝ) * tau41 2 1 := by
        have := (div_le_iff₀ hτpos).1 hm_ge
        linarith
      exact (inv_le_iff_one_le_mul₀' hm_pos).2 h1
    linarith

/-- Unconditional joint-hypothesis witness for Lemma 3.9 (finite critical index `0`) on a
non-degenerate degree-2 polynomial over `Fin 4 → Bool`. -/
theorem witness_lemma_3_9 :
    ∃ p : (Fin 4 → Bool) → ℝ,
      p ∈ lowDegree ℝ (Fin 4) 2 ∧
      variance p = 1 ∧
      Antitone (fun i : Fin 4 ↦ influence i p) ∧
      criticalIndex (Equiv.refl (Fin 4)) (1 / 2 : ℝ) p = (0 : ℕ∞) := by
  obtain ⟨hdeg, _, hvar, hinf, htot⟩ := disjointPairsPoly_props (m := 2) (by norm_num)
  refine ⟨disjointPairsPoly 2, hdeg, hvar, fun i j _ ↦ by simp [hinf], ?_⟩
  have hcond : influence (0 : Fin 4) (disjointPairsPoly 2) ≤
      (1 / 2 : ℝ) * ∑ j : Fin 4 with (0 : Fin 4) ≤ j, influence j (disjointPairsPoly 2) := by
    have hsum : ∑ j : Fin 4 with (0 : Fin 4) ≤ j, influence j (disjointPairsPoly 2) =
        totalInfluence (disjointPairsPoly 2) := by
      unfold totalInfluence
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp
    rw [hinf 0, hsum, htot]
    norm_num
  exact criticalIndex_eq_zero_of_le (by norm_num : 0 < 4) (Equiv.refl (Fin 4)) hcond

/-- Unconditional joint-hypothesis witness for Theorems 4.3, 4.4, 4.5 and Lemma 4.6 at `d = 2`. -/
theorem witness_lower_bounds_degree_two :
    ∃ (c : ℝ), 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ f : (Fin n → Bool) → Bool,
        IsPTF 2 f ∧
        ∀ q : (Fin n → Bool) → ℝ,
          HasIntCoeffs q →
          ptfDist f (signRound q) ≤ constC⁻¹ ^ 2 / 2 →
          c * (n : ℝ) ≤ polyWeight q := by
  simpa using theorem_4_4 (d := 2) (by norm_num)

end Witnesses

end Papers.toc_v010a002
