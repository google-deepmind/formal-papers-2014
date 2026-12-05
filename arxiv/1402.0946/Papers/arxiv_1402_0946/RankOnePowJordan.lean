module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Jinchuan Hou, Xiaofei Qi, "Maps
   preserving peripheral spectrum of generalized Jordan products of operators", arXiv:1402.0946v1,
   https://arxiv.org/abs/1402.0946. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1402_0946.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Papers.arxiv_1402_0946.FiniteRankMatrix
import Papers.arxiv_1402_0946.RankOneSpectrum

/-!
# Positive-Exponent Generalized Jordan Characterizations of Rank-One Operators

This module establishes the spectral characterizations of bounded rank-one operators on complex
Banach spaces in terms of the peripheral spectrum of positive-exponent generalized Jordan products
`B ^ r * A * B ^ s + B ^ s * A * B ^ r`, together with bidirectional preservation of rank-one
operators under maps between standard operator algebras preserving the peripheral spectrum of such
products, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1402.0946».tfae_rank_eq_one_pow_jordan_gt_two`: equivalence for `0 < r < s`,
  `3 ≤ Module.rank ℂ X`, and `A ≠ 0` between (1) `LinearMap.rank A = 1`, (2)
  `(peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard ≤ 2` for every `B`, and (3)
  nonexistence of `B` with `LinearMap.rank B ≤ 3`,
  `LinearMap.rank (B ^ r * A * B ^ s + B ^ s * A * B ^ r) = 3`, and
  `2 < (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard`.
* `Papers.«arxiv-1402.0946».tfae_rank_eq_one_pow_jordan`: companion equivalence for `0 < r < s`,
  `3 ≤ Module.rank ℂ X`, and `A ≠ 0` whose third condition rules out `B` of rank at most `3` such
  that `B ^ r * A * B ^ s + B ^ s * A * B ^ r` has rank `3` and peripheral spectrum of cardinality
  at most `2`.
* `Papers.«arxiv-1402.0946».rank_eq_one_iff_forall_rank_le_three_pow_jordan`: symmetric distinct
  positive-exponent (`0 < r`, `0 < s`, `r ≠ s`) characterization of rank-one operators via test
  operators `B` of rank at most `3`.
* `Papers.«arxiv-1402.0946».rank_eq_one_iff_forall_rank_le_two_pow_self_jordan`: equal-exponent
  (`s = r > 0`) characterization of rank-one operators via test operators `B` of rank at most `2`
  yielding peripheral spectra of cardinality at most `1`.
* `Papers.«arxiv-1402.0946».rank_map_eq_one_iff_of_pow_jordan_preserver`,
  `Papers.«arxiv-1402.0946».exists_rankOneOp_map_eq_of_pow_jordan_preserver`: bidirectional
  rank-one preservation for maps between standard operator algebras preserving
  `peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)` for arbitrary `0 < r` and `0 < s`.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 2, Lemma 2.1
  (lines 193–347): `tfae_rank_eq_one_pow_jordan_gt_two`, `tfae_rank_eq_one_pow_jordan`,
  `rank_eq_one_iff_forall_rank_le_three_pow_jordan`.
* Section 3, equal-exponent reduction cited from `[ZH2]` (lines 675–677):
  `rank_eq_one_iff_forall_rank_le_two_pow_self_jordan`.
* Section 3, Proof of Theorem 3.1, Claim 1.2 (lines 836–853):
  `rank_map_eq_one_iff_of_pow_jordan_preserver`,
  `exists_rankOneOp_map_eq_of_pow_jordan_preserver`.
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_1402_0946

/-! ### 1. Algebraic, Root, and Block-Spectral Preliminaries -/

private lemma exists_pow_eq_complex {k : ℕ} (hk : 0 < k) (w : ℂ) :
    ∃ z : ℂ, z ^ k = w := by
  have hdeg : (Polynomial.X ^ k - Polynomial.C w).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hk w]
    exact_mod_cast hk.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ k - Polynomial.C w) hdeg
  exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩

private lemma exists_mul_pow_eq_complex {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 0 < k) (w : ℂ) :
    ∃ z : ℂ, a * z ^ k = w := by
  obtain ⟨z, hz⟩ := exists_pow_eq_complex hk (a⁻¹ * w)
  exact ⟨z, by rw [hz, mul_inv_cancel_left₀ ha]⟩

private lemma two_le_rank_of_ne_zero_of_ne_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X →L[ℂ] X} (hA0 : A ≠ 0)
    (hA1 : LinearMap.rank (A : X →ₗ[ℂ] X) ≠ 1) :
    (2 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := by
  by_contra! hlt
  have hfin : LinearMap.rank (A : X →ₗ[ℂ] X) < Cardinal.aleph0 :=
    hlt.trans (by norm_num : (2 : Cardinal) < Cardinal.aleph0)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  have hn2 : n < 2 := by
    rw [hn] at hlt
    exact_mod_cast hlt
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · simp only [Nat.cast_zero] at hn
    have hbot : Subsingleton (LinearMap.range (A : X →ₗ[ℂ] X)) := rank_zero_iff.mp hn
    apply hA0
    ext x
    have hmem : (⟨A x, LinearMap.mem_range_self _ x⟩ : LinearMap.range (A : X →ₗ[ℂ] X)) = 0 :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val hmem
  · exact hA1 (by simpa using hn)

private lemma rank_eq_two_or_three_le_of_two_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X →L[ℂ] X} (h2 : (2 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X)) :
    LinearMap.rank (A : X →ₗ[ℂ] X) = 2 ∨ (3 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := by
  by_cases h3 : (3 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X)
  · exact Or.inr h3
  · push Not at h3
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp
      (h3.trans (by norm_num : (3 : Cardinal) < Cardinal.aleph0))
    have hn_ge : 2 ≤ n := by rw [hn] at h2; exact_mod_cast h2
    have hn_lt : n < 3 := by rw [hn] at h3; exact_mod_cast h3
    have hn_eq : n = 2 := by omega
    exact Or.inl (by simpa [hn_eq] using hn)

private lemma rank_pow_jordan_le_two_of_rank_le_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X →L[ℂ] X} (hA : LinearMap.rank (A : X →ₗ[ℂ] X) ≤ 1)
    (B : X →L[ℂ] X) (r s : ℕ) :
    LinearMap.rank ((B ^ r * A * B ^ s + B ^ s * A * B ^ r : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 2 := by
  obtain ⟨x, f, rfl⟩ := exists_eq_rankOneOp_of_rank_le_one hA
  have hfactor : B ^ r * rankOneOp x f * B ^ s + B ^ s * rankOneOp x f * B ^ r =
      (embedVec ![(B ^ r) x, (B ^ s) x]).comp
        (projVec ![f.comp (B ^ s), f.comp (B ^ r)]) := by
    ext z
    simp [mul_rankOneOp, rankOneOp_mul, embedVec_apply, Fin.sum_univ_two]
  rw [hfactor]
  exact rank_embedVec_comp_le _ _

private lemma rank_blockOp_eq_of_det_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {e : Fin n → X} {f : Fin n → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) {N : Matrix (Fin n) (Fin n) ℂ}
    (hdet : N.det ≠ 0) :
    LinearMap.rank (blockOp e f N : X →ₗ[ℂ] X) = n := by
  rw [blockOp_def]
  refine rank_embedVec_comp_eq (linearIndependent_of_biorthogonal hf) ?_ hdet
  rw [ContinuousLinearMap.comp_assoc, projVec_comp_embedVec hf, ContinuousLinearMap.comp_id]

private lemma rank_and_gt_two_peripheralSpectrum_blockOp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {e : Fin 3 → X} {f : Fin 3 → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) {N : Matrix (Fin 3) (Fin 3) ℂ}
    {z₀ z₁ z₂ : ℂ}
    (hchar : ∀ z : ℂ,
      (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det = (z - z₀) * (z - z₁) * (z - z₂))
    (hz₀ : z₀ ≠ 0) (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂)
    (hn1 : ‖z₁‖ = ‖z₀‖) (hn2 : ‖z₂‖ = ‖z₀‖) :
    LinearMap.rank (blockOp e f N : X →ₗ[ℂ] X) = 3 ∧
      2 < (peripheralSpectrum (blockOp e f N)).ncard := by
  have hz₁ : z₁ ≠ 0 := fun h ↦ hz₀ (norm_eq_zero.mp (by rw [← hn1, h, norm_zero]))
  have hz₂ : z₂ ≠ 0 := fun h ↦ hz₀ (norm_eq_zero.mp (by rw [← hn2, h, norm_zero]))
  have hdet0 := hchar 0
  simp only [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at hdet0
  have hdet_eq : N.det = z₀ * z₁ * z₂ := by linear_combination -hdet0
  have hdet_ne : N.det ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero hz₀ hz₁) hz₂
  have hS : ∀ z : ℂ,
      (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det = 0 ↔ z ∈ ({z₀, z₁, z₂} : Set ℂ) := by
    intro z
    rw [hchar z, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hper : peripheralSpectrum (blockOp e f N) = {z₀, z₁, z₂} := by
    rw [peripheralSpectrum_def,
      peripheralSpectrum_blockOp_eq hf hS ⟨z₀, by simp, hz₀⟩]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun w hw ↦ ?_⟩⟩
    have hzn : ‖z‖ = ‖z₀‖ := by
      rcases h with rfl | rfl | rfl
      · rfl
      · exact hn1
      · exact hn2
    have hwn : ‖w‖ = ‖z₀‖ := by
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact hn1
      · exact hn2
    rw [hzn, hwn]
  have hcard : ({z₀, z₁, z₂} : Set ℂ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12]
  exact ⟨rank_blockOp_eq_of_det_ne_zero hf hdet_ne, by rw [hper, hcard]; omega⟩

private lemma rank_and_le_two_peripheralSpectrum_blockOp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {e : Fin 3 → X} {f : Fin 3 → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0) {N : Matrix (Fin 3) (Fin 3) ℂ}
    {z₀ z₁ z₂ : ℂ}
    (hchar : ∀ z : ℂ,
      (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det = (z - z₀) * (z - z₁) * (z - z₂))
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hn1 : ‖z₁‖ < ‖z₀‖) (hn2 : ‖z₂‖ < ‖z₀‖) :
    LinearMap.rank (blockOp e f N : X →ₗ[ℂ] X) = 3 ∧
      (peripheralSpectrum (blockOp e f N)).ncard ≤ 2 := by
  have hdet0 := hchar 0
  simp only [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at hdet0
  have hdet_ne : N.det ≠ 0 := by
    have hdet_eq : N.det = z₀ * z₁ * z₂ := by linear_combination -hdet0
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero hz₀ hz₁) hz₂
  have hS : ∀ z : ℂ,
      (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det = 0 ↔ z ∈ ({z₀, z₁, z₂} : Set ℂ) := by
    intro z
    rw [hchar z, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hper : peripheralSpectrum (blockOp e f N) = {z₀} := by
    rw [peripheralSpectrum_def,
      peripheralSpectrum_blockOp_eq hf hS ⟨z₀, by simp, hz₀⟩]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hmem, hmax⟩ ↦ ?_, ?_⟩
    · rcases hmem with rfl | rfl | rfl
      · rfl
      · exact absurd (hmax z₀ (Or.inl rfl)) hn1.not_ge
      · exact absurd (hmax z₀ (Or.inl rfl)) hn2.not_ge
    · rintro rfl
      refine ⟨Or.inl rfl, fun w hw ↦ ?_⟩
      rcases hw with rfl | rfl | rfl
      · exact le_rfl
      · exact hn1.le
      · exact hn2.le
  exact ⟨rank_blockOp_eq_of_det_ne_zero hf hdet_ne, by simp [hper]⟩

private lemma diag_pow_jordan_apply {n : ℕ} (d : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (r s : ℕ) (i j : Fin n) :
    ((Matrix.diagonal d) ^ r * M * (Matrix.diagonal d) ^ s +
        (Matrix.diagonal d) ^ s * M * (Matrix.diagonal d) ^ r) i j =
      (d i ^ r * d j ^ s + d i ^ s * d j ^ r) * M i j := by
  rw [Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.add_apply, Matrix.mul_assoc,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  simp only [Pi.pow_apply]
  ring

private lemma isUpperTriangular_diag_pow_jordan {n : ℕ} (d : Fin n → ℂ)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsUpperTriangular) (r s : ℕ) :
    ((Matrix.diagonal d) ^ r * M * (Matrix.diagonal d) ^ s +
      (Matrix.diagonal d) ^ s * M * (Matrix.diagonal d) ^ r).IsUpperTriangular := by
  intro i j hij
  rw [diag_pow_jordan_apply, hM hij, mul_zero]

private lemma det_sub_of_isUpperTriangular_fin2 {N : Matrix (Fin 2) (Fin 2) ℂ}
    (hN : N.IsUpperTriangular) (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - N).det = (z - N 0 0) * (z - N 1 1) := by
  have htri : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - N).IsUpperTriangular := fun i j hij ↦ by
    have hne : i ≠ j := (hij : j < i).ne'
    simp [hne, hN hij]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_two]
  simp

private lemma det_sub_of_isUpperTriangular_fin3 {N : Matrix (Fin 3) (Fin 3) ℂ}
    (hN : N.IsUpperTriangular) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
      (z - N 0 0) * (z - N 1 1) * (z - N 2 2) := by
  have htri : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).IsUpperTriangular := fun i j hij ↦ by
    have hne : i ≠ j := (hij : j < i).ne'
    simp [hne, hN hij]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_three]
  simp

private noncomputable def cubeRootUnity : ℂ :=
  (-1 + Complex.I * Real.sqrt 3) / 2

private lemma cubeRootUnity_sq :
    cubeRootUnity ^ 2 = (-1 - Complex.I * Real.sqrt 3) / 2 := by
  unfold cubeRootUnity
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by positivity)
  calc ((-1 + Complex.I * Real.sqrt 3) / 2) ^ 2
    _ = (1 - 2 * Complex.I * Real.sqrt 3 + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = (-1 - Complex.I * Real.sqrt 3) / 2 := by rw [Complex.I_sq, h3]; ring

private lemma cubeRootUnity_cubed : cubeRootUnity ^ 3 = 1 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by positivity)
  calc cubeRootUnity ^ 3
    _ = cubeRootUnity ^ 2 * cubeRootUnity := by ring
    _ = ((-1 - Complex.I * Real.sqrt 3) / 2) * ((-1 + Complex.I * Real.sqrt 3) / 2) := by
          rw [cubeRootUnity_sq]; rfl
    _ = (1 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = 1 := by rw [Complex.I_sq, h3]; ring

private lemma norm_cubeRootUnity : ‖cubeRootUnity‖ = 1 := by
  have hsq : ‖cubeRootUnity‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [cubeRootUnity, div_eq_mul_inv, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
    linarith
  nlinarith [norm_nonneg cubeRootUnity]

private lemma cubeRootUnity_distinct :
    (1 : ℂ) ≠ cubeRootUnity ∧ (1 : ℂ) ≠ cubeRootUnity ^ 2 ∧
      cubeRootUnity ≠ cubeRootUnity ^ 2 := by
  have hrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by positivity)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre := congrArg Complex.re h; unfold cubeRootUnity at hre; simp at hre; linarith
  · have hre := congrArg Complex.re h; rw [cubeRootUnity_sq] at hre; simp at hre; linarith
  · have him := congrArg Complex.im h
    rw [cubeRootUnity_sq] at him; unfold cubeRootUnity at him; simp at him; linarith

private lemma mul_I_distinct_and_norm {u : ℂ} (hu : u ≠ 0) :
    u * Complex.I ≠ u ∧ u * Complex.I ≠ -u ∧ u ≠ -u ∧
      ‖u‖ = ‖u * Complex.I‖ ∧ ‖-u‖ = ‖u * Complex.I‖ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ hu (by linear_combination h / 2), by simp, by simp⟩
  · rcases mul_eq_zero.mp (by linear_combination h : u * (Complex.I - 1) = 0) with h1 | h1
    · exact hu h1
    · have him := congrArg Complex.im h1; simp at him
  · rcases mul_eq_zero.mp (by linear_combination h : u * (Complex.I + 1) = 0) with h1 | h1
    · exact hu h1
    · have him := congrArg Complex.im h1; simp at him

private noncomputable def rotTopMat (θ : ℝ) (d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(Real.cos θ : ℂ), -(Real.sin θ : ℂ), 0],
              ![(Real.sin θ : ℂ), (Real.cos θ : ℂ), 0],
              ![0, 0, d]]

private lemma rotTopMat_pow (θ : ℝ) (d : ℂ) (k : ℕ) :
    (rotTopMat θ d) ^ k = rotTopMat ((k : ℝ) * θ) (d ^ k) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [rotTopMat]
  | succ k ih =>
    ext i j; rw [pow_succ, ih]
    have hcos : (Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℂ) =
        Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
      have hr : Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
          Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
        push_cast; rw [add_mul, one_mul, Real.cos_add]
      exact_mod_cast hr
    have hsin : (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ) =
        Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
      have hr : Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
          Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
        push_cast; rw [add_mul, one_mul, Real.sin_add]
      exact_mod_cast hr
    fin_cases i <;> fin_cases j <;> dsimp [rotTopMat] <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hcos,
        hsin, pow_succ] <;> ring

private noncomputable def rotBotMat (d : ℂ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![d, 0, 0],
              ![0, (Real.cos θ : ℂ), -(Real.sin θ : ℂ)],
              ![0, (Real.sin θ : ℂ), (Real.cos θ : ℂ)]]

private lemma rotBotMat_pow (d : ℂ) (θ : ℝ) (k : ℕ) :
    (rotBotMat d θ) ^ k = rotBotMat (d ^ k) ((k : ℝ) * θ) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [rotBotMat]
  | succ k ih =>
    ext i j; rw [pow_succ, ih]
    have hcos : (Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℂ) =
        Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
      have hr : Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
          Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
        push_cast; rw [add_mul, one_mul, Real.cos_add]
      exact_mod_cast hr
    have hsin : (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ) =
        Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
      have hr : Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
          Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
        push_cast; rw [add_mul, one_mul, Real.sin_add]
      exact_mod_cast hr
    fin_cases i <;> fin_cases j <;> dsimp [rotBotMat] <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hcos,
        hsin, pow_succ] <;> ring

private lemma det_sub_rotTopMat_jordan (a b c d : ℂ) {r s : ℕ} (hrs : 0 < r + s) (z : ℂ) :
    let θ : ℝ := Real.pi / (2 * ((r : ℝ) + (s : ℝ)))
    let M_A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![a, 0, b], ![0, 0, 0], ![0, 0, c]]
    let N : Matrix (Fin 3) (Fin 3) ℂ :=
      (rotTopMat θ d) ^ r * M_A * (rotTopMat θ d) ^ s +
        (rotTopMat θ d) ^ s * M_A * (rotTopMat θ d) ^ r
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
      (z - 2 * c * d ^ (r + s)) *
        (z - Complex.I * a * (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ)) *
        (z - -(Complex.I * a * (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ))) := by
  intro θ M_A N
  have hrs_pos : (0 : ℝ) < (r : ℝ) + (s : ℝ) := by exact_mod_cast hrs
  have hsum_θ : (r : ℝ) * θ + (s : ℝ) * θ = Real.pi / 2 := by
    dsimp [θ]
    rw [← add_mul]
    field_simp
  have hdiff_θ : (r : ℝ) * θ - (s : ℝ) * θ = ((r : ℝ) - (s : ℝ)) * θ := by ring
  have hcc : 2 * Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) =
      Real.cos (((r : ℝ) - (s : ℝ)) * θ) := by
    have h1 : Real.cos ((r : ℝ) * θ + (s : ℝ) * θ) +
        Real.cos ((r : ℝ) * θ - (s : ℝ) * θ) =
        2 * Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) := by
      rw [Real.cos_add, Real.cos_sub]; ring
    rw [← h1, hsum_θ, hdiff_θ, Real.cos_pi_div_two, zero_add]
  have hss : 2 * Real.sin ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) =
      Real.cos (((r : ℝ) - (s : ℝ)) * θ) := by
    have h1 : Real.cos ((r : ℝ) * θ - (s : ℝ) * θ) -
        Real.cos ((r : ℝ) * θ + (s : ℝ) * θ) =
        2 * Real.sin ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    rw [← h1, hsum_θ, hdiff_θ, Real.cos_pi_div_two, sub_zero]
  have hsc : Real.sin ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) +
      Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) = 1 := by
    rw [← Real.sin_add, hsum_θ, Real.sin_pi_div_two]
  have hpyth : (Real.cos (((r : ℝ) - (s : ℝ)) * θ) : ℂ) ^ 2 +
      (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ) ^ 2 = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq _
  have hN00 : N 0 0 = a * (Real.cos (((r : ℝ) - (s : ℝ)) * θ) : ℂ) := by
    dsimp [N]
    rw [rotTopMat_pow, rotTopMat_pow]
    simp only [rotTopMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hcc' : (2 : ℂ) * Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) =
        Real.cos (((r : ℝ) - (s : ℝ)) * θ) := by exact_mod_cast hcc
    linear_combination a * hcc'
  have hN01 : N 0 1 = -a := by
    dsimp [N]
    rw [rotTopMat_pow, rotTopMat_pow]
    simp only [rotTopMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hsc' : (Real.sin ((r : ℝ) * θ) : ℂ) * Real.cos ((s : ℝ) * θ) +
        Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) = 1 := by exact_mod_cast hsc
    linear_combination -a * hsc'
  have hN10 : N 1 0 = a := by
    dsimp [N]
    rw [rotTopMat_pow, rotTopMat_pow]
    simp only [rotTopMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hsc' : (Real.sin ((r : ℝ) * θ) : ℂ) * Real.cos ((s : ℝ) * θ) +
        Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) = 1 := by exact_mod_cast hsc
    linear_combination a * hsc'
  have hN11 : N 1 1 = -a * (Real.cos (((r : ℝ) - (s : ℝ)) * θ) : ℂ) := by
    dsimp [N]
    rw [rotTopMat_pow, rotTopMat_pow]
    simp only [rotTopMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hss' : (2 : ℂ) * Real.sin ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) =
        Real.cos (((r : ℝ) - (s : ℝ)) * θ) := by exact_mod_cast hss
    linear_combination -a * hss'
  have hN20 : N 2 0 = 0 := by
    dsimp [N]; rw [rotTopMat_pow, rotTopMat_pow]
    simp [rotTopMat, M_A, Matrix.mul_apply, Fin.sum_univ_three]
  have hN21 : N 2 1 = 0 := by
    dsimp [N]; rw [rotTopMat_pow, rotTopMat_pow]
    simp [rotTopMat, M_A, Matrix.mul_apply, Fin.sum_univ_three]
  have hN22 : N 2 2 = 2 * c * d ^ (r + s) := by
    dsimp [N]; rw [rotTopMat_pow, rotTopMat_pow]
    simp only [rotTopMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, pow_add]
    ring
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, ite_true, mul_one,
    show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
    show (1 : Fin 3) = 0 ↔ False by decide, show (1 : Fin 3) = 2 ↔ False by decide,
    show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
    ite_false, mul_zero, zero_sub, hN00, hN01, hN10, hN11, hN20, hN21, hN22, neg_zero]
  linear_combination (z - 2 * c * d ^ (r + s)) * a ^ 2 *
    (-hpyth + (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ) ^ 2 * Complex.I_sq)

private lemma det_sub_rotBotMat_jordan (a d : ℂ) {r s : ℕ} (hrs : 0 < r + s) (z : ℂ) :
    let θ : ℝ := Real.pi / ((r : ℝ) + (s : ℝ))
    let M_A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![a, 0, 0], ![0, 0, 1], ![0, 0, 0]]
    let N : Matrix (Fin 3) (Fin 3) ℂ :=
      (rotBotMat d θ) ^ r * M_A * (rotBotMat d θ) ^ s +
        (rotBotMat d θ) ^ s * M_A * (rotBotMat d θ) ^ r
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
      (z - 2 * a * d ^ (r + s)) *
        (z - Complex.I * (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ)) *
        (z - -(Complex.I * (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ))) := by
  intro θ M_A N
  have hrs_pos : (0 : ℝ) < (r : ℝ) + (s : ℝ) := by exact_mod_cast hrs
  have hsum_θ : (r : ℝ) * θ + (s : ℝ) * θ = Real.pi := by
    dsimp [θ]
    rw [← add_mul]
    field_simp
  have hdiff_θ : (r : ℝ) * θ - (s : ℝ) * θ = ((r : ℝ) - (s : ℝ)) * θ := by ring
  have hcc : 2 * Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) =
      Real.cos (((r : ℝ) - (s : ℝ)) * θ) - 1 := by
    have h1 : Real.cos ((r : ℝ) * θ + (s : ℝ) * θ) +
        Real.cos ((r : ℝ) * θ - (s : ℝ) * θ) =
        2 * Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) := by
      rw [Real.cos_add, Real.cos_sub]; ring
    rw [← h1, hsum_θ, hdiff_θ, Real.cos_pi]; ring
  have hss : 2 * Real.sin ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) =
      Real.cos (((r : ℝ) - (s : ℝ)) * θ) + 1 := by
    have h1 : Real.cos ((r : ℝ) * θ - (s : ℝ) * θ) -
        Real.cos ((r : ℝ) * θ + (s : ℝ) * θ) =
        2 * Real.sin ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    rw [← h1, hsum_θ, hdiff_θ, Real.cos_pi]; ring
  have hsc : Real.sin ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) +
      Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) = 0 := by
    rw [← Real.sin_add, hsum_θ, Real.sin_pi]
  have hpyth : (Real.cos (((r : ℝ) - (s : ℝ)) * θ) : ℂ) ^ 2 +
      (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ) ^ 2 = 1 := by
    norm_cast
    exact Real.cos_sq_add_sin_sq _
  have hN00 : N 0 0 = 2 * a * d ^ (r + s) := by
    dsimp [N]; rw [rotBotMat_pow, rotBotMat_pow]
    simp only [rotBotMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, pow_add]
    ring
  have hN01 : N 0 1 = 0 := by
    dsimp [N]; rw [rotBotMat_pow, rotBotMat_pow]
    simp [rotBotMat, M_A, Matrix.mul_apply, Fin.sum_univ_three]
  have hN02 : N 0 2 = 0 := by
    dsimp [N]; rw [rotBotMat_pow, rotBotMat_pow]
    simp [rotBotMat, M_A, Matrix.mul_apply, Fin.sum_univ_three]
  have hN11 : N 1 1 = 0 := by
    dsimp [N]; rw [rotBotMat_pow, rotBotMat_pow]
    simp only [rotBotMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hsc' : (Real.sin ((r : ℝ) * θ) : ℂ) * Real.cos ((s : ℝ) * θ) +
        Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) = 0 := by exact_mod_cast hsc
    linear_combination hsc'
  have hN12 : N 1 2 = (Real.cos (((r : ℝ) - (s : ℝ)) * θ) : ℂ) - 1 := by
    dsimp [N]; rw [rotBotMat_pow, rotBotMat_pow]
    simp only [rotBotMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hcc' : (2 : ℂ) * Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) =
        (Real.cos (((r : ℝ) - (s : ℝ)) * θ) : ℂ) - 1 := by exact_mod_cast hcc
    linear_combination hcc'
  have hN21 : N 2 1 = (Real.cos (((r : ℝ) - (s : ℝ)) * θ) : ℂ) + 1 := by
    dsimp [N]; rw [rotBotMat_pow, rotBotMat_pow]
    simp only [rotBotMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hss' : (2 : ℂ) * Real.sin ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) =
        (Real.cos (((r : ℝ) - (s : ℝ)) * θ) : ℂ) + 1 := by exact_mod_cast hss
    linear_combination hss'
  have hN22 : N 2 2 = 0 := by
    dsimp [N]; rw [rotBotMat_pow, rotBotMat_pow]
    simp only [rotBotMat, M_A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hsc' : (Real.sin ((r : ℝ) * θ) : ℂ) * Real.cos ((s : ℝ) * θ) +
        Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) = 0 := by exact_mod_cast hsc
    linear_combination hsc'
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, ite_true, mul_one,
    show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
    show (1 : Fin 3) = 0 ↔ False by decide, show (1 : Fin 3) = 2 ↔ False by decide,
    show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
    ite_false, mul_zero, zero_sub, hN00, hN01, hN02, hN11, hN12, hN21, hN22, neg_zero]
  linear_combination (z - 2 * a * d ^ (r + s)) *
    (-hpyth + (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ) ^ 2 * Complex.I_sq)

private lemma sin_sub_mul_pi_div_two_add_ne_zero {r s : ℕ} (hr : 0 < r) (hrs : r < s) :
    Real.sin (((r : ℝ) - (s : ℝ)) * (Real.pi / (2 * ((r : ℝ) + (s : ℝ))))) ≠ 0 := by
  have hrs_pos : (0 : ℝ) < (r : ℝ) + (s : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  set x := ((r : ℝ) - (s : ℝ)) * (Real.pi / (2 * ((r : ℝ) + (s : ℝ))))
  have hx_neg : x < 0 := by
    dsimp [x]
    apply mul_neg_of_neg_of_pos
    · exact sub_neg.mpr (by exact_mod_cast hrs)
    · positivity
  have hx_gt : -Real.pi < x := by
    dsimp [x]
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
    have hsr : (s : ℝ) - (r : ℝ) < 2 * ((r : ℝ) + (s : ℝ)) := by
      have : (0 : ℝ) < r := by exact_mod_cast hr
      linarith
    nlinarith
  exact (Real.sin_neg_of_neg_of_neg_pi_lt hx_neg hx_gt).ne

private lemma sin_sub_mul_pi_div_add_ne_zero {r s : ℕ} (hr : 0 < r) (hrs : r < s) :
    Real.sin (((r : ℝ) - (s : ℝ)) * (Real.pi / ((r : ℝ) + (s : ℝ)))) ≠ 0 := by
  have hrs_pos : (0 : ℝ) < (r : ℝ) + (s : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  set x := ((r : ℝ) - (s : ℝ)) * (Real.pi / ((r : ℝ) + (s : ℝ)))
  have hx_neg : x < 0 := by
    dsimp [x]
    apply mul_neg_of_neg_of_pos
    · exact sub_neg.mpr (by exact_mod_cast hrs)
    · positivity
  have hx_gt : -Real.pi < x := by
    dsimp [x]
    rw [mul_div_assoc', lt_div_iff₀ hrs_pos]
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    nlinarith
  exact (Real.sin_neg_of_neg_of_neg_pi_lt hx_neg hx_gt).ne

/-! ### 2. Equal-Exponent (`s = r > 0`) Rank-One Characterization -/

/-- When `A ≠ 0` and `0 < r`, `A` has rank `1` if and only if for every operator `B` of rank at
most `2`, the peripheral spectrum of `B ^ r * A * B ^ r + B ^ r * A * B ^ r` has at most one
element. -/
theorem rank_eq_one_iff_forall_rank_le_two_pow_self_jordan {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X →L[ℂ] X} (hA : A ≠ 0) {r : ℕ} (hr : 0 < r) :
    LinearMap.rank (A : X →ₗ[ℂ] X) = 1 ↔
      ∀ B : X →L[ℂ] X, LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 2 →
        (peripheralSpectrum (B ^ r * A * B ^ r + B ^ r * A * B ^ r)).ncard ≤ 1 := by
  have : Nontrivial X := by
    by_contra hsub
    have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hsub
    exact hA (Subsingleton.elim A 0)
  constructor
  · intro hrank B _
    obtain ⟨x, f, _, _, rfl⟩ := exists_eq_rankOneOp_of_rank_eq_one hrank
    have hform : B ^ r * rankOneOp x f * B ^ r + B ^ r * rankOneOp x f * B ^ r =
        rankOneOp ((2 : ℂ) • (B ^ r) x) (f.comp (B ^ r)) := by
      rw [mul_rankOneOp, rankOneOp_mul, ← rankOneOp_add_left, ← two_smul ℂ]
    rw [hform, peripheralSpectrum_rankOneOp]
    simp
  · intro hall
    by_contra hne1
    have h2 : (2 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) :=
      two_le_rank_of_ne_zero_of_ne_one hA hne1
    obtain ⟨e, f, hf, htri, hdiag, _⟩ :=
      exists_biorthogonal_upperTriangular_compressMat_of_le_rank A h2
    set M := compressMat e f A
    have ha0 : M 0 0 ≠ 0 := hdiag 0
    have ha1 : M 1 1 ≠ 0 := hdiag 1
    have h2r : 0 < 2 * r := by omega
    obtain ⟨d₀, hd₀⟩ := exists_pow_eq_complex h2r (M 0 0)⁻¹
    obtain ⟨d₁, hd₁⟩ := exists_pow_eq_complex h2r (-(M 1 1)⁻¹)
    let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![d₀, d₁]
    let B : X →L[ℂ] X := blockOp e f D
    have hBrank : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 2 := rank_blockOp_le e f D
    let N : Matrix (Fin 2) (Fin 2) ℂ := D ^ r * M * D ^ r + D ^ r * M * D ^ r
    have hprod : B ^ r * A * B ^ r + B ^ r * A * B ^ r = blockOp e f N :=
      pow_jordan_blockOp hf A D hr hr
    have hN_tri : N.IsUpperTriangular := isUpperTriangular_diag_pow_jordan ![d₀, d₁] htri r r
    have hN00 : N 0 0 = 2 := by
      dsimp only [N, D]; rw [diag_pow_jordan_apply]; simp only [Matrix.cons_val_zero]
      have hp : d₀ ^ (2 * r) = d₀ ^ r * d₀ ^ r := by rw [two_mul, pow_add]
      calc (d₀ ^ r * d₀ ^ r + d₀ ^ r * d₀ ^ r) * M 0 0
        _ = 2 * (M 0 0 * (d₀ ^ r * d₀ ^ r)) := by ring
        _ = 2 * (M 0 0 * (M 0 0)⁻¹) := by rw [← hp, hd₀]
        _ = 2 := by rw [mul_inv_cancel₀ ha0, mul_one]
    have hN11 : N 1 1 = -2 := by
      dsimp only [N, D]; rw [diag_pow_jordan_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hp : d₁ ^ (2 * r) = d₁ ^ r * d₁ ^ r := by rw [two_mul, pow_add]
      calc (d₁ ^ r * d₁ ^ r + d₁ ^ r * d₁ ^ r) * M 1 1
        _ = 2 * (M 1 1 * (d₁ ^ r * d₁ ^ r)) := by ring
        _ = 2 * (M 1 1 * -(M 1 1)⁻¹) := by rw [← hp, hd₁]
        _ = -2 := by rw [mul_neg, mul_inv_cancel₀ ha1]; ring
    have hS : ∀ z : ℂ,
        (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - N).det = 0 ↔ z ∈ ({2, -2} : Set ℂ) := by
      intro z
      rw [det_sub_of_isUpperTriangular_fin2 hN_tri z, hN00, hN11, mul_eq_zero, sub_eq_zero,
        sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hper : peripheralSpectrum (blockOp e f N) = {2, -2} := by
      rw [peripheralSpectrum_def,
        peripheralSpectrum_blockOp_eq hf hS ⟨2, by simp, by norm_num⟩]
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun w hw ↦ ?_⟩⟩
      rcases h with rfl | rfl <;> rcases hw with rfl | rfl <;> norm_num
    have hcard : (peripheralSpectrum (B ^ r * A * B ^ r + B ^ r * A * B ^ r)).ncard = 2 := by
      rw [hprod, hper, Set.ncard_pair (by norm_num : (2 : ℂ) ≠ -2)]
    have hle := hall B hBrank
    omega

/-! ### 3. Distinct Positive-Exponent (`0 < r < s`) Rank-One Characterizations -/

private lemma conj_pow_inv {n : ℕ} {P D : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P.det)
    (k : ℕ) : (P * D * P⁻¹) ^ k = P * D ^ k * P⁻¹ := by
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv P hP]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * D ^ k * P⁻¹ * (P * D * P⁻¹)
      _ = P * D ^ k * (P⁻¹ * P) * D * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (D ^ k * D) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_one, Matrix.mul_assoc P (D ^ k) D]

private lemma exp_two_pi_I_mul_div_ne_one {k s : ℕ} (hs : 0 < s) (hk0 : 0 < k)
    (hks : k < 2 * s) (hne : k ≠ s) :
    (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ k ≠ 1 := by
  rw [← Complex.exp_nat_mul]
  intro h1
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have harg : (k : ℂ) * (2 * Real.pi * Complex.I / (s : ℂ)) =
      (((k : ℝ) / (s : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [harg, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv_eq : (((k : ℝ) / (s : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    simpa using mul_right_cancel₀ h2piI hn
  have hreal : (k : ℝ) / (s : ℝ) = (n : ℝ) := Complex.ofReal_inj.mp hdiv_eq
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hmul : (k : ℝ) = (n : ℝ) * (s : ℝ) := (div_eq_iff hs_pos.ne').mp hreal
  have hint : (k : ℤ) = n * (s : ℤ) := by exact_mod_cast hmul
  have hn_pos : 0 < n := by
    by_contra! hle
    have hnonpos : n * (s : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
    omega
  have hn_lt : n < 2 := by
    by_contra! hge
    have hbig : 2 * (s : ℤ) ≤ n * (s : ℤ) := mul_le_mul_of_nonneg_right hge (by positivity)
    omega
  have hn1 : n = 1 := by omega
  rw [hn1, one_mul] at hint
  exact hne (by exact_mod_cast hint)

private lemma exists_witness_gt_two_shift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →L[ℂ] X} {e : Fin 3 → X} {f : Fin 3 → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0)
    (hMA : compressMat e f A = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]])
    {r s : ℕ} (hr : 0 < r) (hrs : r < s) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((B ^ r * A * B ^ s + B ^ s * A * B ^ r : X →L[ℂ] X) : X →ₗ[ℂ] X) = 3 ∧
      2 < (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard := by
  set M_A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  have hs_pos : 0 < s := hr.trans hrs
  have hω_sum : 1 + cubeRootUnity + cubeRootUnity ^ 2 = 0 := by
    rw [cubeRootUnity_sq]; unfold cubeRootUnity; ring
  obtain ⟨h01_ω, h02_ω, h12_ω⟩ := cubeRootUnity_distinct
  by_cases hs2r : s = 2 * r
  · let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    have hC_char : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C).det = z ^ 3 - 1 := fun z ↦ by
      rw [Matrix.det_fin_three]
      simp only [C, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, ite_true, mul_one,
        show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
        show (1 : Fin 3) = 0 ↔ False by decide, show (1 : Fin 3) = 2 ↔ False by decide,
        show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
        ite_false, mul_zero, zero_sub, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    let μ : Fin 3 → ℂ := ![1, cubeRootUnity, cubeRootUnity ^ 2]
    have hμ_inj : Function.Injective μ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [μ] at hij <;>
        first | rfl | exact absurd hij h01_ω | exact absurd hij.symm h01_ω |
          exact absurd hij h02_ω | exact absurd hij.symm h02_ω |
          exact absurd hij h12_ω | exact absurd hij.symm h12_ω
    have hμ_det : ∀ i : Fin 3, (μ i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C).det = 0 := fun i ↦ by
      rw [hC_char]
      fin_cases i <;> dsimp [μ]
      · ring
      · rw [cubeRootUnity_cubed, sub_self]
      · rw [← pow_mul, mul_comm 2 3, pow_mul, cubeRootUnity_cubed, one_pow, sub_self]
    obtain ⟨B, hBr, hBrank_eq⟩ := exists_blockOp_pow_eq_of_det_eq_zero hf hr C hμ_inj hμ_det
    have hBrank : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 := by
      rw [hBrank_eq]
      exact_mod_cast Matrix.rank_le_card_height C
    have hBs : B ^ s = blockOp e f (C ^ 2) := by
      rw [hs2r, mul_comm 2 r, pow_mul, hBr, ← blockOp_pow hf C two_pos]
    let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![2, 0, 0]]
    have hN_eq : C * M_A * C ^ 2 + C ^ 2 * M_A * C = N := by
      ext i j
      rw [sq]
      fin_cases i <;> fin_cases j <;> simp [C, M_A, N]; norm_num
    have hprod : B ^ r * A * B ^ s + B ^ s * A * B ^ r = blockOp e f N := by
      rw [hBr, hBs, blockOp_mul_op_mul_blockOp, blockOp_mul_op_mul_blockOp, ← blockOp_add, hMA,
        hN_eq]
    obtain ⟨ρ, hρ⟩ := exists_pow_eq_complex (by positivity : 0 < 3) (2 : ℂ)
    have hρ_ne : ρ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by positivity)] at hρ; norm_num at hρ
    have hN_char : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
        (z - ρ) * (z - ρ * cubeRootUnity) * (z - ρ * cubeRootUnity ^ 2) := fun z ↦ by
      rw [Matrix.det_fin_three]
      simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, ite_true, mul_one,
        show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
        show (1 : Fin 3) = 0 ↔ False by decide, show (1 : Fin 3) = 2 ↔ False by decide,
        show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
        ite_false, mul_zero, zero_sub, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination
        ρ * z ^ 2 * hω_sum - ρ ^ 2 * z * (hω_sum + cubeRootUnity_cubed) +
          ρ ^ 3 * cubeRootUnity_cubed + hρ
    have h_res := rank_and_gt_two_peripheralSpectrum_blockOp hf hN_char hρ_ne
      (fun h ↦ h01_ω (mul_left_cancel₀ hρ_ne (by linear_combination h)))
      (fun h ↦ h02_ω (mul_left_cancel₀ hρ_ne (by linear_combination h)))
      (fun h ↦ h12_ω (mul_left_cancel₀ hρ_ne h))
      (by rw [norm_mul, norm_cubeRootUnity, mul_one])
      (by rw [norm_mul, norm_pow, norm_cubeRootUnity, one_pow, mul_one])
    exact ⟨B, hBrank, by rw [hprod]; exact h_res.1, by rw [hprod]; exact h_res.2⟩
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
    let ξ : ℂ := ζ ^ r
    have hζ_s : ζ ^ s = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
      have harg : (s : ℂ) * (2 * Real.pi * Complex.I / (s : ℂ)) = 2 * Real.pi * Complex.I := by
        field_simp
      rw [harg, Complex.exp_two_pi_mul_I]
    have hξ_ne0 : ξ ≠ 0 := pow_ne_zero r (Complex.exp_ne_zero _)
    have hξ_ne1 : ξ ≠ 1 :=
      exp_two_pi_I_mul_div_ne_one hs_pos hr (by omega) hrs.ne
    have hξ2_ne1 : ξ ^ 2 ≠ 1 := by
      have h2r : ζ ^ (2 * r) ≠ 1 :=
        exp_two_pi_I_mul_div_ne_one hs_pos (by omega) (by omega) (Ne.symm hs2r)
      simpa [ξ, pow_mul, mul_comm 2 r] using h2r
    have hξ_ne_sq : ξ ≠ ξ ^ 2 := fun h ↦
      hξ_ne1 (mul_left_cancel₀ hξ_ne0 (by linear_combination -h))
    have h1ξ_ne : 1 + ξ ≠ 0 := fun h ↦ by
      have hneg : ξ = -1 := by linear_combination h
      exact hξ2_ne1 (by rw [hneg]; ring)
    have hex_mα : ∃ m α : ℂ, m * (1 + ξ) ^ 2 = -3 ∧ m ^ 2 * α = m * (1 + ξ) + 8 := by
      let m₀ : ℂ := -3 / (1 + ξ) ^ 2
      have hm₀ : m₀ ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 h1ξ_ne)
      exact ⟨m₀, (m₀ * (1 + ξ) + 8) / m₀ ^ 2,
        div_mul_cancel₀ (-3) (pow_ne_zero 2 h1ξ_ne),
        mul_div_cancel₀ (m₀ * (1 + ξ) + 8) (pow_ne_zero 2 hm₀)⟩
    obtain ⟨m, α, hm_rel, hα_rel⟩ := hex_mα
    let C_r : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![1, α, 0], ![0, ξ, 0], ![m, 1, ξ ^ 2]]
    have hCr_char : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C_r).det =
        (z - 1) * (z - ξ) * (z - ξ ^ 2) := fun z ↦ by
      rw [Matrix.det_fin_three]
      simp only [C_r, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, ite_true, mul_one,
        show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
        show (1 : Fin 3) = 0 ↔ False by decide, show (1 : Fin 3) = 2 ↔ False by decide,
        show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
        ite_false, mul_zero, zero_sub, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    let μ : Fin 3 → ℂ := ![1, ξ, ξ ^ 2]
    have hμ_inj : Function.Injective μ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [μ] at hij <;>
        first | rfl | exact absurd hij.symm hξ_ne1 | exact absurd hij hξ_ne1 |
          exact absurd hij.symm hξ2_ne1 | exact absurd hij hξ2_ne1 |
          exact absurd hij hξ_ne_sq | exact absurd hij.symm hξ_ne_sq
    have hμ_det : ∀ i : Fin 3, (μ i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C_r).det = 0 := fun i ↦ by
      rw [hCr_char]; fin_cases i <;> dsimp [μ] <;> ring
    obtain ⟨P, hP, hCr_conj⟩ := exists_conj_diagonal_of_det_eq_zero C_r hμ_inj hμ_det
    let M_B : Matrix (Fin 3) (Fin 3) ℂ := P * Matrix.diagonal ![1, ζ, ζ ^ 2] * P⁻¹
    let B : X →L[ℂ] X := blockOp e f M_B
    have hBrank : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 := rank_blockOp_le e f M_B
    have hMB_r : M_B ^ r = C_r := by
      dsimp [M_B]
      rw [conj_pow_inv hP r, Matrix.diagonal_pow]
      have hvec : (![1, ζ, ζ ^ 2] : Fin 3 → ℂ) ^ r = ![1, ξ, ξ ^ 2] := by
        ext i; simp only [Pi.pow_apply]; fin_cases i <;> dsimp [ξ]
        · exact one_pow r
        · rw [← pow_mul, mul_comm 2 r, pow_mul]
      rw [hvec, ← hCr_conj]
    have hMB_s : M_B ^ s = 1 := by
      dsimp [M_B]
      rw [conj_pow_inv hP s, Matrix.diagonal_pow]
      have hvec : (![1, ζ, ζ ^ 2] : Fin 3 → ℂ) ^ s = 1 := by
        ext i; simp only [Pi.pow_apply, Pi.one_apply]; fin_cases i <;> dsimp
        · exact one_pow s
        · exact hζ_s
        · rw [← pow_mul, mul_comm 2 s, pow_mul, hζ_s, one_pow]
      rw [hvec]
      simp [Matrix.mul_nonsing_inv P hP]
    let N : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![0, 1 + ξ, α], ![m, 1, ξ + ξ ^ 2], ![0, m, 1]]
    have hN_eq : M_B ^ r * M_A * M_B ^ s + M_B ^ s * M_A * M_B ^ r = N := by
      rw [hMB_r, hMB_s, Matrix.mul_one, Matrix.one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> dsimp [C_r, M_A, N] <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    have hprod : B ^ r * A * B ^ s + B ^ s * A * B ^ r = blockOp e f N := by
      rw [pow_jordan_blockOp hf A M_B hr hs_pos, hMA, hN_eq]
    have hN_char : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
        (z - 2) * (z - 2 * Complex.I) * (z - -(2 * Complex.I)) := fun z ↦ by
      rw [Matrix.det_fin_three]
      simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, ite_true, mul_one,
        show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
        show (1 : Fin 3) = 0 ↔ False by decide, show (1 : Fin 3) = 2 ↔ False by decide,
        show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
        ite_false, mul_zero, zero_sub, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination
        -z * hm_rel - hα_rel + 4 * (z - 2) * Complex.I_sq
    have h_res := rank_and_gt_two_peripheralSpectrum_blockOp hf hN_char
      (by norm_num : (2 : ℂ) ≠ 0)
      (fun h ↦ by have him := congrArg Complex.im h; simp at him)
      (fun h ↦ by have him := congrArg Complex.im h; simp at him)
      (fun h ↦ by have him := congrArg Complex.im h; simp at him; norm_num at him)
      (by simp) (by simp)
    exact ⟨B, hBrank, by rw [hprod]; exact h_res.1, by rw [hprod]; exact h_res.2⟩

private lemma exists_witness_gt_two_of_two_le_rank {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X}
    (h2 : (2 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X))
    {r s : ℕ} (hr : 0 < r) (hrs : r < s) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((B ^ r * A * B ^ s + B ^ s * A * B ^ r : X →L[ℂ] X) : X →ₗ[ℂ] X) = 3 ∧
      2 < (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard := by
  have hs_pos : 0 < s := hr.trans hrs
  have hrs_pos : 0 < r + s := by omega
  rcases rank_eq_two_or_three_le_of_two_le h2 with hrank2 | hrank3
  · rcases rank_two_compressMat_normal_form hX A hrank2 with
      ⟨e, f, a, b, c, ha, hc, hf, hMA⟩ | ⟨e, f, a, ha, hf, hMA⟩ | ⟨e, f, hf, hMA⟩
    · set θ : ℝ := Real.pi / (2 * ((r : ℝ) + (s : ℝ)))
      have hsin_ne : Real.sin (((r : ℝ) - (s : ℝ)) * θ) ≠ 0 :=
        sin_sub_mul_pi_div_two_add_ne_zero hr hrs
      set u : ℂ := Complex.I * a * (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ)
      have hu_ne : u ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero ha) (Complex.ofReal_ne_zero.mpr hsin_ne)
      obtain ⟨d, hd⟩ := exists_mul_pow_eq_complex (mul_ne_zero two_ne_zero hc) hrs_pos
        (u * Complex.I)
      let B : X →L[ℂ] X := blockOp e f (rotTopMat θ d)
      let N := (rotTopMat θ d) ^ r * compressMat e f A * (rotTopMat θ d) ^ s +
        (rotTopMat θ d) ^ s * compressMat e f A * (rotTopMat θ d) ^ r
      have hprod : B ^ r * A * B ^ s + B ^ s * A * B ^ r = blockOp e f N :=
        pow_jordan_blockOp hf A (rotTopMat θ d) hr hs_pos
      have hchar : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
          (z - u * Complex.I) * (z - u) * (z - -u) := fun z ↦ by
        dsimp [N]; rw [hMA, det_sub_rotTopMat_jordan a b c d hrs_pos z, hd]
      obtain ⟨hd1, hd2, hd3, hn1, hn2⟩ := mul_I_distinct_and_norm hu_ne
      have h_res := rank_and_gt_two_peripheralSpectrum_blockOp hf hchar
        (mul_ne_zero hu_ne Complex.I_ne_zero) hd1 hd2 hd3 hn1 hn2
      exact ⟨B, rank_blockOp_le e f _, by rw [hprod]; exact h_res.1,
        by rw [hprod]; exact h_res.2⟩
    · set θ : ℝ := Real.pi / ((r : ℝ) + (s : ℝ))
      have hsin_ne : Real.sin (((r : ℝ) - (s : ℝ)) * θ) ≠ 0 :=
        sin_sub_mul_pi_div_add_ne_zero hr hrs
      set u : ℂ := Complex.I * (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ)
      have hu_ne : u ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsin_ne)
      obtain ⟨d, hd⟩ := exists_mul_pow_eq_complex (mul_ne_zero two_ne_zero ha) hrs_pos
        (u * Complex.I)
      let B : X →L[ℂ] X := blockOp e f (rotBotMat d θ)
      let N := (rotBotMat d θ) ^ r * compressMat e f A * (rotBotMat d θ) ^ s +
        (rotBotMat d θ) ^ s * compressMat e f A * (rotBotMat d θ) ^ r
      have hprod : B ^ r * A * B ^ s + B ^ s * A * B ^ r = blockOp e f N :=
        pow_jordan_blockOp hf A (rotBotMat d θ) hr hs_pos
      have hchar : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
          (z - u * Complex.I) * (z - u) * (z - -u) := fun z ↦ by
        dsimp [N]; rw [hMA, det_sub_rotBotMat_jordan a d hrs_pos z, hd]
      obtain ⟨hd1, hd2, hd3, hn1, hn2⟩ := mul_I_distinct_and_norm hu_ne
      have h_res := rank_and_gt_two_peripheralSpectrum_blockOp hf hchar
        (mul_ne_zero hu_ne Complex.I_ne_zero) hd1 hd2 hd3 hn1 hn2
      exact ⟨B, rank_blockOp_le e f _, by rw [hprod]; exact h_res.1,
        by rw [hprod]; exact h_res.2⟩
    · exact exists_witness_gt_two_shift hf hMA hr hrs
  · obtain ⟨e, f, hf, htri, hdiag, _⟩ :=
      exists_biorthogonal_upperTriangular_compressMat_of_three_le_rank A hrank3
    set M := compressMat e f A
    have ha0 : 2 * M 0 0 ≠ 0 := mul_ne_zero two_ne_zero (hdiag 0)
    have ha1 : 2 * M 1 1 ≠ 0 := mul_ne_zero two_ne_zero (hdiag 1)
    have ha2 : 2 * M 2 2 ≠ 0 := mul_ne_zero two_ne_zero (hdiag 2)
    obtain ⟨b₁, hb₁⟩ := exists_mul_pow_eq_complex ha1 hrs_pos (2 * M 0 0 * cubeRootUnity)
    obtain ⟨b₂, hb₂⟩ := exists_mul_pow_eq_complex ha2 hrs_pos (2 * M 0 0 * cubeRootUnity ^ 2)
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, b₁, b₂]
    let B : X →L[ℂ] X := blockOp e f D
    let N : Matrix (Fin 3) (Fin 3) ℂ := D ^ r * M * D ^ s + D ^ s * M * D ^ r
    have hprod : B ^ r * A * B ^ s + B ^ s * A * B ^ r = blockOp e f N :=
      pow_jordan_blockOp hf A D hr hs_pos
    have hN_tri : N.IsUpperTriangular := isUpperTriangular_diag_pow_jordan ![1, b₁, b₂] htri r s
    have hN00 : N 0 0 = 2 * M 0 0 := by
      dsimp only [N, D]; rw [diag_pow_jordan_apply]; simp only [Matrix.cons_val_zero]; ring
    have hN11 : N 1 1 = 2 * M 0 0 * cubeRootUnity := by
      dsimp only [N, D]; rw [diag_pow_jordan_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      calc (b₁ ^ r * b₁ ^ s + b₁ ^ s * b₁ ^ r) * M 1 1
        _ = (2 * M 1 1) * b₁ ^ (r + s) := by rw [pow_add]; ring
        _ = 2 * M 0 0 * cubeRootUnity := hb₁
    have hN22 : N 2 2 = 2 * M 0 0 * cubeRootUnity ^ 2 := by
      dsimp only [N, D]; rw [diag_pow_jordan_apply]
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      calc (b₂ ^ r * b₂ ^ s + b₂ ^ s * b₂ ^ r) * M 2 2
        _ = (2 * M 2 2) * b₂ ^ (r + s) := by rw [pow_add]; ring
        _ = 2 * M 0 0 * cubeRootUnity ^ 2 := hb₂
    have hchar : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
        (z - 2 * M 0 0) * (z - 2 * M 0 0 * cubeRootUnity) *
          (z - 2 * M 0 0 * cubeRootUnity ^ 2) := fun z ↦ by
      rw [det_sub_of_isUpperTriangular_fin3 hN_tri z, hN00, hN11, hN22]
    obtain ⟨hd01, hd02, hd12⟩ := cubeRootUnity_distinct
    have h_res := rank_and_gt_two_peripheralSpectrum_blockOp hf hchar ha0
      (fun h ↦ hd01 (mul_left_cancel₀ ha0 (by linear_combination h)))
      (fun h ↦ hd02 (mul_left_cancel₀ ha0 (by linear_combination h)))
      (fun h ↦ hd12 (mul_left_cancel₀ ha0 h))
      (by rw [norm_mul, norm_cubeRootUnity, mul_one])
      (by rw [norm_mul, norm_pow, norm_cubeRootUnity, one_pow, mul_one])
    exact ⟨B, rank_blockOp_le e f D, by rw [hprod]; exact h_res.1,
      by rw [hprod]; exact h_res.2⟩

/-- For a nonzero bounded linear operator `A` on a complex normed space `X` of dimension at least
`3` and integers `0 < r < s`, the following three conditions are equivalent:
(1) `A` has rank `1`;
(2) for every `B`, `peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)` has at most `2`
    elements;
(3) there is no `B` of rank at most `3` such that `B ^ r * A * B ^ s + B ^ s * A * B ^ r` has rank
    `3` and peripheral spectrum of cardinality strictly greater than `2`. -/
theorem tfae_rank_eq_one_pow_jordan_gt_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X} (hA : A ≠ 0)
    {r s : ℕ} (hr : 0 < r) (hrs : r < s) :
    [LinearMap.rank (A : X →ₗ[ℂ] X) = 1,
     ∀ B : X →L[ℂ] X,
       (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard ≤ 2,
     ¬ ∃ B : X →L[ℂ] X,
       LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
       LinearMap.rank ((B ^ r * A * B ^ s + B ^ s * A * B ^ r : X →L[ℂ] X) : X →ₗ[ℂ] X) = 3 ∧
       2 < (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard].TFAE := by
  tfae_have 1 → 2
  | h1, B => ncard_peripheralSpectrum_pow_jordan_le_two h1.le B r s
  tfae_have 2 → 3
  | h2, ⟨B, _, _, hgt⟩ => (h2 B).not_gt hgt
  tfae_have 3 → 1
  | h3 => by
    by_contra hne1
    exact h3 (exists_witness_gt_two_of_two_le_rank hX
      (two_le_rank_of_ne_zero_of_ne_one hA hne1) hr hrs)
  tfae_finish

private lemma monic_pos_factor {q : ℂ[X]} (hq : q.Monic) (hd : 0 < q.natDegree) :
    ∃ (w : ℂ) (r : ℂ[X]), r.Monic ∧ r.natDegree + 1 = q.natDegree ∧
      q = (Polynomial.X - Polynomial.C w) * r := by
  have hdeg : q.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hq.ne_zero]
    exact_mod_cast hd.ne'
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root q hdeg
  let r : ℂ[X] := q /ₘ (Polynomial.X - Polynomial.C w)
  have hfac : (Polynomial.X - Polynomial.C w) * r = q :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hw
  have hmx : (Polynomial.X - Polynomial.C w).Monic := Polynomial.monic_X_sub_C w
  have hr_ne : r ≠ 0 := fun h0 ↦ hq.ne_zero (by rw [← hfac, h0, mul_zero])
  have hr_mon : r.Monic := by
    have h1 : ((Polynomial.X - Polynomial.C w) * r).Monic := hfac.symm ▸ hq
    rwa [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, hmx.leadingCoeff, one_mul,
      ← Polynomial.Monic.def] at h1
  have hr_deg : r.natDegree + 1 = q.natDegree := by
    rw [← hfac, Polynomial.natDegree_mul hmx.ne_zero hr_ne, Polynomial.natDegree_X_sub_C,
      add_comm]
  exact ⟨w, r, hr_mon, hr_deg, hfac.symm⟩

private lemma charpoly_fin3_roots (N : Matrix (Fin 3) (Fin 3) ℂ) :
    ∃ z₀ z₁ z₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
        (z - z₀) * (z - z₁) * (z - z₂)) ∧
      N.trace = z₀ + z₁ + z₂ ∧ N.det = z₀ * z₁ * z₂ := by
  have hdeg0 : N.charpoly.natDegree = 3 := by simp
  obtain ⟨z₀, r₁, hr₁_mon, hr₁_deg, hfac₀⟩ :=
    monic_pos_factor (Matrix.charpoly_monic N) (by omega)
  obtain ⟨z₁, r₂, hr₂_mon, hr₂_deg, hfac₁⟩ := monic_pos_factor hr₁_mon (by omega)
  obtain ⟨z₂, r₃, hr₃_mon, hr₃_deg, hfac₂⟩ := monic_pos_factor hr₂_mon (by omega)
  have hr₃_one : r₃ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr₃_mon (by omega)
  have hcp : N.charpoly =
      (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C z₁) *
        (Polynomial.X - Polynomial.C z₂) := by
    rw [hfac₀, hfac₁, hfac₂, hr₃_one, mul_one, mul_assoc]
  have hchar : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
      (z - z₀) * (z - z₁) * (z - z₂) := fun z ↦ by
    have hsc : z • (1 : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.scalar (Fin 3) z := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hsc, ← Matrix.eval_charpoly N z, hcp]
    simp
  have htr : N.trace = z₀ + z₁ + z₂ := by
    have hcoeff := Matrix.trace_eq_neg_charpoly_coeff N
    simp only [Fintype.card_fin] at hcoeff
    rw [hcoeff]
    have hc2 : N.charpoly.coeff 2 = -(z₀ + z₁ + z₂) := by
      rw [hcp]
      simp only [sub_mul, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      ring
    rw [hc2, neg_neg]
  have hdet0 := hchar 0
  simp only [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at hdet0
  exact ⟨z₀, z₁, z₂, hchar, htr, by linear_combination -hdet0⟩

private noncomputable def unipotMat (t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![t, 1, 0], ![t * (t - 1) / 2, t, 1]]

private lemma unipotMat_pow (k : ℕ) : (unipotMat 1) ^ k = unipotMat (k : ℂ) := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [unipotMat]
  | succ k ih =>
    ext i j
    rw [pow_succ, ih]
    fin_cases i <;> fin_cases j <;> dsimp [unipotMat] <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Nat.cast_add, Nat.cast_one] <;>
      ring

private lemma exists_witness_le_two_shift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →L[ℂ] X} {e : Fin 3 → X} {f : Fin 3 → StrongDual ℂ X}
    (hf : ∀ i j, f i (e j) = if i = j then 1 else 0)
    (hMA : compressMat e f A = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]])
    {r s : ℕ} (hr : 0 < r) (hrs : r < s) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((B ^ r * A * B ^ s + B ^ s * A * B ^ r : X →L[ℂ] X) : X →ₗ[ℂ] X) = 3 ∧
      (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard ≤ 2 := by
  have hs_pos : 0 < s := hr.trans hrs
  set M_A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  let B : X →L[ℂ] X := blockOp e f (unipotMat 1)
  let N : Matrix (Fin 3) (Fin 3) ℂ :=
    (unipotMat 1) ^ r * M_A * (unipotMat 1) ^ s + (unipotMat 1) ^ s * M_A * (unipotMat 1) ^ r
  have hprod : B ^ r * A * B ^ s + B ^ s * A * B ^ r = blockOp e f N := by
    rw [pow_jordan_blockOp hf A (unipotMat 1) hr hs_pos, hMA]
  have hN_tr : N.trace = 4 * ((r : ℂ) + (s : ℂ)) := by
    dsimp [N]
    rw [unipotMat_pow, unipotMat_pow, Matrix.trace_fin_three]
    simp only [unipotMat, M_A, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hN_det : N.det = 2 * ((s : ℂ) - (r : ℂ)) ^ 2 := by
    dsimp [N]
    rw [unipotMat_pow, unipotMat_pow, Matrix.det_fin_three]
    simp only [unipotMat, M_A, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hsr_pos : (0 : ℝ) < (s : ℝ) - (r : ℝ) := sub_pos.mpr (by exact_mod_cast hrs)
  have hdet_ne : N.det ≠ 0 := by
    rw [hN_det]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (by exact_mod_cast hsr_pos.ne'))
  obtain ⟨z₀, z₁, z₂, hchar, htr_eq, hdet_eq⟩ := charpoly_fin3_roots N
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hdet_ne (by rw [hdet_eq, h0, zero_mul, zero_mul])
  have hS : ∀ z : ℂ,
      (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det = 0 ↔ z ∈ ({z₀, z₁, z₂} : Set ℂ) := by
    intro z
    rw [hchar z, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hper_eq : peripheralSpectrum (blockOp e f N) =
      {z ∈ ({z₀, z₁, z₂} : Set ℂ) | ∀ w ∈ ({z₀, z₁, z₂} : Set ℂ), ‖w‖ ≤ ‖z‖} := by
    rw [peripheralSpectrum_def]
    exact peripheralSpectrum_blockOp_eq hf hS ⟨z₀, by simp, hz₀_ne⟩
  have hncard : (peripheralSpectrum (blockOp e f N)).ncard ≤ 2 := by
    by_contra! hgt
    set S : Set ℂ := {z₀, z₁, z₂}
    have hsub : peripheralSpectrum (blockOp e f N) ⊆ S := by
      rw [hper_eq]; exact fun z hz ↦ hz.1
    have hS_le : S.ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans
        (add_le_add_left ((Set.ncard_insert_le _ _).trans (by simp)) _)
    have heq_set : peripheralSpectrum (blockOp e f N) = S :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite S)
    have hm0 : z₀ ∈ peripheralSpectrum (blockOp e f N) := by rw [heq_set]; simp [S]
    have hm1 : z₁ ∈ peripheralSpectrum (blockOp e f N) := by rw [heq_set]; simp [S]
    have hm2 : z₂ ∈ peripheralSpectrum (blockOp e f N) := by rw [heq_set]; simp [S]
    rw [hper_eq] at hm0 hm1 hm2
    have hn1 : ‖z₁‖ = ‖z₀‖ :=
      le_antisymm (hm0.2 z₁ (Or.inr (Or.inl rfl))) (hm1.2 z₀ (Or.inl rfl))
    have hn2 : ‖z₂‖ = ‖z₀‖ :=
      le_antisymm (hm0.2 z₂ (Or.inr (Or.inr rfl))) (hm2.2 z₀ (Or.inl rfl))
    have htr_le : ‖N.trace‖ ≤ 3 * ‖z₀‖ := by
      rw [htr_eq]
      calc ‖z₀ + z₁ + z₂‖
        _ ≤ ‖z₀ + z₁‖ + ‖z₂‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ := add_le_add_left (norm_add_le _ _) _
        _ = 3 * ‖z₀‖ := by rw [hn1, hn2]; ring
    have hdet_norm : ‖N.det‖ = ‖z₀‖ ^ 3 := by
      rw [hdet_eq, norm_mul, norm_mul, hn1, hn2]; ring
    have htr_val : ‖N.trace‖ = 4 * ((r : ℝ) + (s : ℝ)) := by
      have : N.trace = ((4 * ((r : ℝ) + (s : ℝ)) : ℝ) : ℂ) := by push_cast; exact hN_tr
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hdet_val : ‖N.det‖ = 2 * ((s : ℝ) - (r : ℝ)) ^ 2 := by
      have : N.det = ((2 * ((s : ℝ) - (r : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; exact hN_det
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hcube : ‖N.trace‖ ^ 3 ≤ 27 * ‖N.det‖ := by
      rw [hdet_norm]
      have h0 : 0 ≤ ‖N.trace‖ := norm_nonneg _
      nlinarith [sq_nonneg ‖N.trace‖, sq_nonneg (3 * ‖z₀‖ - ‖N.trace‖)]
    rw [htr_val, hdet_val] at hcube
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith [sq_nonneg ((r : ℝ) + (s : ℝ))]
  exact ⟨B, rank_blockOp_le e f _, by rw [hprod]; exact rank_blockOp_eq_of_det_ne_zero hf hdet_ne,
    by rw [hprod]; exact hncard⟩

private lemma exists_witness_le_two_of_two_le_rank {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X}
    (h2 : (2 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X))
    {r s : ℕ} (hr : 0 < r) (hrs : r < s) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((B ^ r * A * B ^ s + B ^ s * A * B ^ r : X →L[ℂ] X) : X →ₗ[ℂ] X) = 3 ∧
      (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard ≤ 2 := by
  have hs_pos : 0 < s := hr.trans hrs
  have hrs_pos : 0 < r + s := by omega
  rcases rank_eq_two_or_three_le_of_two_le h2 with hrank2 | hrank3
  · rcases rank_two_compressMat_normal_form hX A hrank2 with
      ⟨e, f, a, b, c, ha, hc, hf, hMA⟩ | ⟨e, f, a, ha, hf, hMA⟩ | ⟨e, f, hf, hMA⟩
    · set θ : ℝ := Real.pi / (2 * ((r : ℝ) + (s : ℝ)))
      have hsin_ne : Real.sin (((r : ℝ) - (s : ℝ)) * θ) ≠ 0 :=
        sin_sub_mul_pi_div_two_add_ne_zero hr hrs
      set u : ℂ := Complex.I * a * (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ)
      have hu_ne : u ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero ha) (Complex.ofReal_ne_zero.mpr hsin_ne)
      set z₀ : ℂ := ((‖a‖ + 1 : ℝ) : ℂ)
      have hz₀_ne : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      obtain ⟨d, hd⟩ := exists_mul_pow_eq_complex (mul_ne_zero two_ne_zero hc) hrs_pos z₀
      let B : X →L[ℂ] X := blockOp e f (rotTopMat θ d)
      let N := (rotTopMat θ d) ^ r * compressMat e f A * (rotTopMat θ d) ^ s +
        (rotTopMat θ d) ^ s * compressMat e f A * (rotTopMat θ d) ^ r
      have hprod : B ^ r * A * B ^ s + B ^ s * A * B ^ r = blockOp e f N :=
        pow_jordan_blockOp hf A (rotTopMat θ d) hr hs_pos
      have hchar : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
          (z - z₀) * (z - u) * (z - -u) := fun z ↦ by
        dsimp [N]; rw [hMA, det_sub_rotTopMat_jordan a b c d hrs_pos z, hd]
      have hu_lt : ‖u‖ < ‖z₀‖ := by
        have h1 : ‖u‖ ≤ ‖a‖ := by
          dsimp [u]
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg a) (Real.abs_sin_le_one _)
        have h2 : ‖z₀‖ = ‖a‖ + 1 := by
          dsimp [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have h_res := rank_and_le_two_peripheralSpectrum_blockOp hf hchar hz₀_ne hu_ne
        (neg_ne_zero.mpr hu_ne) hu_lt (by simpa using hu_lt)
      exact ⟨B, rank_blockOp_le e f _, by rw [hprod]; exact h_res.1,
        by rw [hprod]; exact h_res.2⟩
    · set θ : ℝ := Real.pi / ((r : ℝ) + (s : ℝ))
      have hsin_ne : Real.sin (((r : ℝ) - (s : ℝ)) * θ) ≠ 0 :=
        sin_sub_mul_pi_div_add_ne_zero hr hrs
      set u : ℂ := Complex.I * (Real.sin (((r : ℝ) - (s : ℝ)) * θ) : ℂ)
      have hu_ne : u ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsin_ne)
      obtain ⟨d, hd⟩ := exists_mul_pow_eq_complex (mul_ne_zero two_ne_zero ha) hrs_pos 2
      let B : X →L[ℂ] X := blockOp e f (rotBotMat d θ)
      let N := (rotBotMat d θ) ^ r * compressMat e f A * (rotBotMat d θ) ^ s +
        (rotBotMat d θ) ^ s * compressMat e f A * (rotBotMat d θ) ^ r
      have hprod : B ^ r * A * B ^ s + B ^ s * A * B ^ r = blockOp e f N :=
        pow_jordan_blockOp hf A (rotBotMat d θ) hr hs_pos
      have hchar : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
          (z - 2) * (z - u) * (z - -u) := fun z ↦ by
        dsimp [N]; rw [hMA, det_sub_rotBotMat_jordan a d hrs_pos z, hd]
      have hu_lt : ‖u‖ < ‖(2 : ℂ)‖ := by
        have h1 : ‖u‖ ≤ 1 := by
          dsimp [u]
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_sin_le_one _
        norm_num at h1 ⊢
        linarith
      have h_res := rank_and_le_two_peripheralSpectrum_blockOp hf hchar
        (by norm_num : (2 : ℂ) ≠ 0) hu_ne (neg_ne_zero.mpr hu_ne) hu_lt (by simpa using hu_lt)
      exact ⟨B, rank_blockOp_le e f _, by rw [hprod]; exact h_res.1,
        by rw [hprod]; exact h_res.2⟩
    · exact exists_witness_le_two_shift hf hMA hr hrs
  · obtain ⟨e, f, hf, htri, hdiag, _⟩ :=
      exists_biorthogonal_upperTriangular_compressMat_of_three_le_rank A hrank3
    set M := compressMat e f A
    have hm0 : M 0 0 ≠ 0 := hdiag 0
    have ha0 : 2 * M 0 0 ≠ 0 := mul_ne_zero two_ne_zero hm0
    have ha1 : 2 * M 1 1 ≠ 0 := mul_ne_zero two_ne_zero (hdiag 1)
    have ha2 : 2 * M 2 2 ≠ 0 := mul_ne_zero two_ne_zero (hdiag 2)
    obtain ⟨b₁, hb₁⟩ := exists_mul_pow_eq_complex ha1 hrs_pos (M 0 0)
    obtain ⟨b₂, hb₂⟩ := exists_mul_pow_eq_complex ha2 hrs_pos (M 0 0)
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, b₁, b₂]
    let B : X →L[ℂ] X := blockOp e f D
    let N : Matrix (Fin 3) (Fin 3) ℂ := D ^ r * M * D ^ s + D ^ s * M * D ^ r
    have hprod : B ^ r * A * B ^ s + B ^ s * A * B ^ r = blockOp e f N :=
      pow_jordan_blockOp hf A D hr hs_pos
    have hN_tri : N.IsUpperTriangular := isUpperTriangular_diag_pow_jordan ![1, b₁, b₂] htri r s
    have hN00 : N 0 0 = 2 * M 0 0 := by
      dsimp only [N, D]; rw [diag_pow_jordan_apply]; simp only [Matrix.cons_val_zero]; ring
    have hN11 : N 1 1 = M 0 0 := by
      dsimp only [N, D]; rw [diag_pow_jordan_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      calc (b₁ ^ r * b₁ ^ s + b₁ ^ s * b₁ ^ r) * M 1 1
        _ = (2 * M 1 1) * b₁ ^ (r + s) := by rw [pow_add]; ring
        _ = M 0 0 := hb₁
    have hN22 : N 2 2 = M 0 0 := by
      dsimp only [N, D]; rw [diag_pow_jordan_apply]
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      calc (b₂ ^ r * b₂ ^ s + b₂ ^ s * b₂ ^ r) * M 2 2
        _ = (2 * M 2 2) * b₂ ^ (r + s) := by rw [pow_add]; ring
        _ = M 0 0 := hb₂
    have hchar : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det =
        (z - 2 * M 0 0) * (z - M 0 0) * (z - M 0 0) := fun z ↦ by
      rw [det_sub_of_isUpperTriangular_fin3 hN_tri z, hN00, hN11, hN22]
    have hlt_norm : ‖M 0 0‖ < ‖2 * M 0 0‖ := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith [norm_pos_iff.mpr hm0]
    have h_res := rank_and_le_two_peripheralSpectrum_blockOp hf hchar ha0 hm0 hm0
      hlt_norm hlt_norm
    exact ⟨B, rank_blockOp_le e f D, by rw [hprod]; exact h_res.1,
      by rw [hprod]; exact h_res.2⟩

/-- Companion equivalence for `0 < r < s`, `3 ≤ Module.rank ℂ X`, and `A ≠ 0`:
(1) `A` has rank `1`;
(2) for every `B`, `peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)` has at most `2`
    elements;
(3) there is no `B` of rank at most `3` such that `B ^ r * A * B ^ s + B ^ s * A * B ^ r` has rank
    `3` and peripheral spectrum of cardinality at most `2`. -/
theorem tfae_rank_eq_one_pow_jordan {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X} (hA : A ≠ 0)
    {r s : ℕ} (hr : 0 < r) (hrs : r < s) :
    [LinearMap.rank (A : X →ₗ[ℂ] X) = 1,
     ∀ B : X →L[ℂ] X,
       (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard ≤ 2,
     ¬ ∃ B : X →L[ℂ] X,
       LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
       LinearMap.rank ((B ^ r * A * B ^ s + B ^ s * A * B ^ r : X →L[ℂ] X) : X →ₗ[ℂ] X) = 3 ∧
       (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard ≤ 2].TFAE := by
  tfae_have 1 → 2
  | h1, B => ncard_peripheralSpectrum_pow_jordan_le_two h1.le B r s
  tfae_have 2 → 1
  | h2 => by
    by_contra hne1
    obtain ⟨B, _, _, hgt⟩ := exists_witness_gt_two_of_two_le_rank hX
      (two_le_rank_of_ne_zero_of_ne_one hA hne1) hr hrs
    exact (h2 B).not_gt hgt
  tfae_have 1 → 3
  | h1, ⟨B, _, hrank3, _⟩ => by
    have hle2 := rank_pow_jordan_le_two_of_rank_le_one h1.le B r s
    rw [hrank3] at hle2
    norm_num at hle2
  tfae_have 3 → 1
  | h3 => by
    by_contra hne1
    exact h3 (exists_witness_le_two_of_two_le_rank hX
      (two_le_rank_of_ne_zero_of_ne_one hA hne1) hr hrs)
  tfae_finish

/-- Symmetric distinct positive-exponent (`0 < r`, `0 < s`, `r ≠ s`) characterization of rank-one
operators via test operators `B` of rank at most `3`. -/
theorem rank_eq_one_iff_forall_rank_le_three_pow_jordan {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X} (hA : A ≠ 0)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    LinearMap.rank (A : X →ₗ[ℂ] X) = 1 ↔
      ∀ B : X →L[ℂ] X, LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 →
        (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard ≤ 2 := by
  constructor
  · intro h1 B _
    exact ncard_peripheralSpectrum_pow_jordan_le_two h1.le B r s
  · intro hall
    by_contra hne1
    have h2 := two_le_rank_of_ne_zero_of_ne_one hA hne1
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · obtain ⟨B, hBr, _, hcard⟩ := exists_witness_gt_two_of_two_le_rank hX h2 hr hlt
      exact (hall B hBr).not_gt hcard
    · obtain ⟨B, hBr, _, hcard⟩ := exists_witness_gt_two_of_two_le_rank hX h2 hs hgt
      rw [add_comm (B ^ s * A * B ^ r)] at hcard
      exact (hall B hBr).not_gt hcard

/-! ### 4. Bidirectional Rank-One Preservation under Positive-Exponent Jordan Preservers -/

private lemma ncard_peripheralSpectrum_pow_self_jordan_le_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] {T : X →L[ℂ] X}
    (hT : LinearMap.rank (T : X →ₗ[ℂ] X) = 1) (D : X →L[ℂ] X) (r : ℕ) :
    (peripheralSpectrum (D ^ r * T * D ^ r + D ^ r * T * D ^ r)).ncard ≤ 1 := by
  obtain ⟨x, f, _, _, rfl⟩ := exists_eq_rankOneOp_of_rank_eq_one hT
  have hform : D ^ r * rankOneOp x f * D ^ r + D ^ r * rankOneOp x f * D ^ r =
      rankOneOp ((2 : ℂ) • (D ^ r) x) (f.comp (D ^ r)) := by
    rw [mul_rankOneOp, rankOneOp_mul, ← rankOneOp_add_left, ← two_smul ℂ]
  rw [hform, peripheralSpectrum_rankOneOp]
  simp

/-- If `Φ : 𝒜₁ → 𝒜₂` between standard operator algebras on complex normed spaces of dimension at
least `3` has range containing all operators of rank at most `3` in `𝒜₂` and preserves the
peripheral spectrum of `B ^ r * A * B ^ s + B ^ s * A * B ^ r` for `0 < r` and `0 < s`, then `Φ`
preserves rank-one operators in both directions: `Φ A` has rank `1` if and only if `A` has rank
`1`. -/
theorem rank_map_eq_one_iff_of_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r))
    (A : 𝒜₁) :
    LinearMap.rank ((Φ A : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) = 1 ↔
      LinearMap.rank ((A : X₁ →L[ℂ] X₁) : X₁ →ₗ[ℂ] X₁) = 1 := by
  have : Nontrivial X₁ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₁)
  have : Nontrivial X₂ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₂)
  obtain ⟨hΦ_inj, hΦ_zero⟩ :=
    injective_and_map_zero_of_pow_jordan_preserver h𝒜₁ h𝒜₂ (Or.inl hr.ne') hrange hpres
  by_cases hA0 : (A : X₁ →L[ℂ] X₁) = 0
  · have hAe : A = 0 := Subtype.ext hA0
    rw [hAe, hΦ_zero]
    simp
  · have hΦA0 : (Φ A : X₂ →L[ℂ] X₂) ≠ 0 := fun h0 ↦
      hA0 (congrArg Subtype.val (hΦ_inj ((Subtype.ext h0).trans hΦ_zero.symm)))
    by_cases hrs : r = s
    · subst hrs
      constructor
      · intro hΦ1
        refine (rank_eq_one_iff_forall_rank_le_two_pow_self_jordan hA0 hr).mpr fun B₀ hB₀ ↦ ?_
        let B : 𝒜₁ := ⟨B₀, h𝒜₁.mem_of_rank_le hB₀⟩
        change (peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r +
            (B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r)).ncard ≤ 1
        rw [← hpres A B]
        exact ncard_peripheralSpectrum_pow_self_jordan_le_one hΦ1 (Φ B : X₂ →L[ℂ] X₂) r
      · intro hA1
        refine (rank_eq_one_iff_forall_rank_le_two_pow_self_jordan hΦA0 hr).mpr fun C₀ hC₀ ↦ ?_
        let C : 𝒜₂ := ⟨C₀, h𝒜₂.mem_of_rank_le hC₀⟩
        have hC3 : LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 :=
          hC₀.trans (by norm_num)
        obtain ⟨B, hB⟩ := hrange C hC3
        have hBC : (Φ B : X₂ →L[ℂ] X₂) = C₀ := congrArg Subtype.val hB
        rw [← hBC, hpres A B]
        exact ncard_peripheralSpectrum_pow_self_jordan_le_one hA1 (B : X₁ →L[ℂ] X₁) r
    · constructor
      · intro hΦ1
        refine (rank_eq_one_iff_forall_rank_le_three_pow_jordan hX₁ hA0 hr hs hrs).mpr
          fun B₀ hB₀ ↦ ?_
        let B : 𝒜₁ := ⟨B₀, h𝒜₁.mem_of_rank_le hB₀⟩
        change (peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r)).ncard ≤ 2
        rw [← hpres A B]
        exact ncard_peripheralSpectrum_pow_jordan_le_two hΦ1.le (Φ B : X₂ →L[ℂ] X₂) r s
      · intro hA1
        refine (rank_eq_one_iff_forall_rank_le_three_pow_jordan hX₂ hΦA0 hr hs hrs).mpr
          fun C₀ hC₀ ↦ ?_
        let C : 𝒜₂ := ⟨C₀, h𝒜₂.mem_of_rank_le hC₀⟩
        obtain ⟨B, hB⟩ := hrange C hC₀
        have hBC : (Φ B : X₂ →L[ℂ] X₂) = C₀ := congrArg Subtype.val hB
        rw [← hBC, hpres A B]
        exact ncard_peripheralSpectrum_pow_jordan_le_two hA1.le (B : X₁ →L[ℂ] X₁) r s

/-- Under the hypotheses of `rank_map_eq_one_iff_of_pow_jordan_preserver`, every nonzero rank-one
operator `rankOneOp y g` on `X₂` is the image under `Φ` of a nonzero rank-one operator
`rankOneOp x f` on `X₁`. -/
theorem exists_rankOneOp_map_eq_of_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r))
    {y : X₂} {g : StrongDual ℂ X₂} (hy : y ≠ 0) (hg : g ≠ 0) :
    ∃ (x : X₁) (f : StrongDual ℂ X₁), x ≠ 0 ∧ f ≠ 0 ∧
      (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) = rankOneOp y g := by
  let C : 𝒜₂ := ⟨rankOneOp y g, h𝒜₂.rankOneOp_mem y g⟩
  have hC1 : LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) = 1 :=
    rank_rankOneOp_eq_one_iff.mpr ⟨hy, hg⟩
  obtain ⟨A, hA⟩ := hrange C (hC1.le.trans (by norm_num))
  have hA1 : LinearMap.rank ((A : X₁ →L[ℂ] X₁) : X₁ →ₗ[ℂ] X₁) = 1 :=
    (rank_map_eq_one_iff_of_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres A).mp
      (hA.symm ▸ hC1)
  obtain ⟨x, f, hx, hf, hAx⟩ := exists_eq_rankOneOp_of_rank_eq_one hA1
  have hA_eq : A = ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ := Subtype.ext hAx
  exact ⟨x, f, hx, hf, by rw [← hA_eq, congrArg Subtype.val hA]⟩

end Papers.arxiv_1402_0946
