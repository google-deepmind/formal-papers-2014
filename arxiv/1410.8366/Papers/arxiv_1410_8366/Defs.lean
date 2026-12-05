module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ralf Müller, Farokh
   Marvasti, "On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA",
   arXiv:1410.8366 (v1), https://arxiv.org/abs/1410.8366. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Core Definitions for Asymptotic Multiuser Efficiency and Detecting Matrices

This module formalizes the core mathematical objects of Sedaghat, Müller, and Marvasti
(`arXiv:1410.8366v1`): the discrete CDMA signal model `y = H b + n`, ternary error vectors
`{-1, 0, 1}^K`, Hamming weight, spreading-matrix correlation `R = H^T H`, optimum asymptotic
multiuser efficiency `η`, logarithmic loading factor `ζ = K / (N log_3 K)`, i.i.d. symmetric,
binary antipodal, and Gaussian random spreading ensembles, detecting matrices, and rational rank
`rank_ℚ(Σ)`.

## Main declarations

* `cdmaReceivedVector`: received vector `y = H b + n` in Eq. (1).
* `ternaryErrorVectors`: finite set of ternary error vectors `x ∈ {-1, 0, 1}^K`.
* `nonzeroTernaryErrorVectors`: finite set of nonzero ternary error vectors `{-1, 0, 1}^K \ {0}`.
* `errorWeight`: number of nonzero coordinates of a vector `x : Fin K → R`.
* `ternaryVectorsOfWeight`: finite set of ternary vectors of weight `m`, of size `C(K, m) * 2^m`.
* `correlationMatrix`: correlation matrix `R = Hᵀ * H` of a real spreading matrix `H`.
* `errorEnergy`: quadratic form `xᵀ R x = ∑ ℓ, (H x)_ℓ ^ 2`.
* `optAsymptoticMultiuserEfficiency`: `η(H) = min_{x ∈ {-1, 0, 1}^K \ {0}} xᵀ R x`.
* `loadingFactorLog3`: logarithmic loading factor `ζ = K / (N log_3 K)`.
* `IsIIDSymmetricSpreading`: i.i.d. spreading matrix whose entry law is negation-invariant.
* `IsBinaryAntipodalMatrix`: predicate `H_{i,j} ∈ {± 1 / √N}`.
* `IsIIDBinaryAntipodalSpreading`: i.i.d. uniform `{± 1 / √N}` random spreading matrix.
* `IsIIDGaussianSpreading`: i.i.d. `𝒩(0, 1 / N)` random spreading matrix.
* `IsDetectingMatrix`: injectivity of `x ↦ H x` on `S^K`.
* `rationalRank`: dimension over `ℚ` of the `ℚ`-span of a finite subset `S`.

## Source correspondence

* `ITpaper2.tex` Section II (Eqs. (1)–(3)): CDMA model, error vectors, correlation matrix `R`,
  and optimum asymptotic multiuser efficiency `η`.
* `ITpaper2.tex` Section II-A (Lemmas 1–3): Hamming weight, symmetric i.i.d. spreading, and
  binary antipodal matrices.
* `ITpaper2.tex` Section III (Eqs. (62)–(67), Theorem 4): detecting matrices and rational rank
  `rank(Σ)`.
-/

@[expose] public section

namespace Papers.arxiv_1410_8366

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Discrete CDMA channel model -/

/-- Received vector `y = H b + n` for the discrete synchronous CDMA channel model (Eq. (1)). -/
def cdmaReceivedVector {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ)
    (b : Fin K → ℝ) (n : Fin N → ℝ) : Fin N → ℝ :=
  H.mulVec b + n

theorem cdmaReceivedVector_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ)
    (b : Fin K → ℝ) (n : Fin N → ℝ) :
    cdmaReceivedVector H b n = H.mulVec b + n := rfl

@[simp]
theorem cdmaReceivedVector_zero_noise {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ)
    (b : Fin K → ℝ) :
    cdmaReceivedVector H b 0 = H.mulVec b := by
  simp [cdmaReceivedVector]

@[simp]
theorem cdmaReceivedVector_zero_data {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ)
    (n : Fin N → ℝ) :
    cdmaReceivedVector H 0 n = n := by
  simp [cdmaReceivedVector]

theorem cdmaReceivedVector_sub_eq_mulVec_sub {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ)
    (b₁ b₂ : Fin K → ℝ) (n : Fin N → ℝ) :
    cdmaReceivedVector H b₁ n - cdmaReceivedVector H b₂ n = H.mulVec (b₁ - b₂) := by
  simp [cdmaReceivedVector, Matrix.mulVec_sub]

/-! ### Ternary error vectors and Hamming weight -/

/-- The finite set of ternary error vectors `{-1, 0, 1}^K`. -/
noncomputable def ternaryErrorVectors (K : ℕ) : Finset (Fin K → ℝ) :=
  Fintype.piFinset fun _ : Fin K ↦ ({-1, 0, 1} : Finset ℝ)

theorem ternaryErrorVectors_def (K : ℕ) :
    ternaryErrorVectors K = Fintype.piFinset fun _ : Fin K ↦ ({-1, 0, 1} : Finset ℝ) := rfl

@[simp]
theorem mem_ternaryErrorVectors {K : ℕ} {x : Fin K → ℝ} :
    x ∈ ternaryErrorVectors K ↔ ∀ k : Fin K, x k = -1 ∨ x k = 0 ∨ x k = 1 := by
  simp [ternaryErrorVectors]

theorem zero_mem_ternaryErrorVectors (K : ℕ) : (0 : Fin K → ℝ) ∈ ternaryErrorVectors K := by
  simp

theorem half_sub_mem_ternaryErrorVectors {K : ℕ} {b₁ b₂ : Fin K → ℝ}
    (hb₁ : ∀ k, b₁ k = -1 ∨ b₁ k = 1) (hb₂ : ∀ k, b₂ k = -1 ∨ b₂ k = 1) :
    (fun k ↦ (b₁ k - b₂ k) / 2) ∈ ternaryErrorVectors K := by
  rw [mem_ternaryErrorVectors]
  intro k
  rcases hb₁ k with h1 | h1 <;> rcases hb₂ k with h2 | h2 <;> norm_num [h1, h2]

/-- The finite set of nonzero ternary error vectors `{-1, 0, 1}^K \ {0}`. -/
noncomputable def nonzeroTernaryErrorVectors (K : ℕ) : Finset (Fin K → ℝ) :=
  (ternaryErrorVectors K).erase 0

theorem nonzeroTernaryErrorVectors_def (K : ℕ) :
    nonzeroTernaryErrorVectors K = (ternaryErrorVectors K).erase 0 := rfl

@[simp]
theorem mem_nonzeroTernaryErrorVectors {K : ℕ} {x : Fin K → ℝ} :
    x ∈ nonzeroTernaryErrorVectors K ↔
      (∀ k : Fin K, x k = -1 ∨ x k = 0 ∨ x k = 1) ∧ x ≠ 0 := by
  simp [nonzeroTernaryErrorVectors, and_comm]

theorem single_one_mem_nonzeroTernaryErrorVectors {K : ℕ} (k₀ : Fin K) :
    Pi.single k₀ (1 : ℝ) ∈ nonzeroTernaryErrorVectors K := by
  refine mem_nonzeroTernaryErrorVectors.mpr ⟨fun k ↦ ?_, ?_⟩
  · by_cases hk : k = k₀
    · subst hk
      simp
    · simp [Pi.single_eq_of_ne hk]
  · intro h0
    have h1 := congr_fun h0 k₀
    simp at h1

theorem single_neg_one_mem_nonzeroTernaryErrorVectors {K : ℕ} (k₀ : Fin K) :
    Pi.single k₀ (-1 : ℝ) ∈ nonzeroTernaryErrorVectors K := by
  refine mem_nonzeroTernaryErrorVectors.mpr ⟨fun k ↦ ?_, ?_⟩
  · by_cases hk : k = k₀
    · subst hk
      simp
    · simp [Pi.single_eq_of_ne hk]
  · intro h0
    have h1 := congr_fun h0 k₀
    simp at h1

theorem nonzeroTernaryErrorVectors_nonempty {K : ℕ} (hK : 1 ≤ K) :
    (nonzeroTernaryErrorVectors K).Nonempty :=
  ⟨Pi.single ⟨0, hK⟩ 1, single_one_mem_nonzeroTernaryErrorVectors ⟨0, hK⟩⟩

/-- Hamming weight of a vector `x : Fin K → R`, i.e., the number of nonzero entries. -/
noncomputable def errorWeight {K : ℕ} {R : Type*} [Zero R] (x : Fin K → R) : ℕ :=
  (@Finset.filter (Fin K) (fun k ↦ x k ≠ 0) (Classical.decPred _) Finset.univ).card

theorem errorWeight_def {K : ℕ} {R : Type*} [Zero R] (x : Fin K → R) :
    errorWeight x =
      (@Finset.filter (Fin K) (fun k ↦ x k ≠ 0) (Classical.decPred _) Finset.univ).card := rfl

@[simp]
theorem errorWeight_zero (K : ℕ) (R : Type*) [Zero R] :
    errorWeight (0 : Fin K → R) = 0 := by
  rw [errorWeight_def]
  convert Finset.card_empty
  ext k
  simp

theorem errorWeight_eq_zero_iff {K : ℕ} {R : Type*} [Zero R] (x : Fin K → R) :
    errorWeight x = 0 ↔ x = 0 := by
  rw [errorWeight_def, @Finset.card_eq_zero (Fin K)
    (@Finset.filter (Fin K) (fun k ↦ x k ≠ 0) (Classical.decPred _) Finset.univ)]
  constructor
  · intro h
    ext k
    by_contra hk
    have hmem :
        k ∈ @Finset.filter (Fin K) (fun i ↦ x i ≠ 0)
          (Classical.decPred _) Finset.univ := by
      let _ : DecidablePred (fun i : Fin K ↦ x i ≠ 0) := Classical.decPred _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [h] at hmem
    exact Finset.notMem_empty k hmem
  · rintro rfl
    ext k
    simp

theorem errorWeight_le {K : ℕ} {R : Type*} [Zero R] (x : Fin K → R) :
    errorWeight x ≤ K := by
  rw [errorWeight_def]
  exact (@Finset.card_filter_le (Fin K) Finset.univ (fun k ↦ x k ≠ 0)
    (Classical.decPred _)).trans (by simp)

theorem errorWeight_single_of_ne_zero {K : ℕ} {R : Type*} [Zero R] (k₀ : Fin K) {v : R}
    (hv : v ≠ 0) :
    errorWeight (Pi.single (M := fun _ : Fin K ↦ R) k₀ v) = 1 := by
  rw [errorWeight_def]
  have hflt :
      (@Finset.filter (Fin K) (fun k ↦ Pi.single (M := fun _ : Fin K ↦ R) k₀ v k ≠ 0)
        (Classical.decPred _) Finset.univ) = {k₀} := by
    ext k
    by_cases hk : k = k₀
    · subst hk
      simp [hv]
    · simp [hk]
  rw [hflt, Finset.card_singleton]

/-- The finite set of ternary error vectors in `{-1, 0, 1}^K` of exact Hamming weight `m`. -/
noncomputable def ternaryVectorsOfWeight (K m : ℕ) : Finset (Fin K → ℝ) :=
  (ternaryErrorVectors K).filter fun x ↦ errorWeight x = m

theorem ternaryVectorsOfWeight_def (K m : ℕ) :
    ternaryVectorsOfWeight K m = (ternaryErrorVectors K).filter fun x ↦ errorWeight x = m := rfl

@[simp]
theorem mem_ternaryVectorsOfWeight {K m : ℕ} {x : Fin K → ℝ} :
    x ∈ ternaryVectorsOfWeight K m ↔
      (∀ k : Fin K, x k = -1 ∨ x k = 0 ∨ x k = 1) ∧ errorWeight x = m := by
  simp [ternaryVectorsOfWeight]

theorem single_one_mem_ternaryVectorsOfWeight {K : ℕ} (k₀ : Fin K) :
    Pi.single k₀ (1 : ℝ) ∈ ternaryVectorsOfWeight K 1 := by
  rw [mem_ternaryVectorsOfWeight]
  exact ⟨(mem_nonzeroTernaryErrorVectors.mp (single_one_mem_nonzeroTernaryErrorVectors k₀)).1,
    errorWeight_single_of_ne_zero k₀ one_ne_zero⟩

/-- Ternary vectors with exact support `S ⊆ Fin K` (entries in `{-1, 1}` on `S` and `0` outside). -/
private noncomputable def ternaryVectorsOnSupport {K : ℕ} (S : Finset (Fin K)) :
    Finset (Fin K → ℝ) :=
  Fintype.piFinset fun k : Fin K ↦
    if k ∈ S then ({-1, 1} : Finset ℝ) else ({0} : Finset ℝ)

private theorem support_filter_eq_of_mem_ternaryVectorsOnSupport {K : ℕ} {S : Finset (Fin K)}
    {x : Fin K → ℝ} (hx : x ∈ ternaryVectorsOnSupport S) :
    (@Finset.filter (Fin K) (fun k ↦ x k ≠ 0) (Classical.decPred _) Finset.univ) = S := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hxk := (Fintype.mem_piFinset.mp hx) k
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hxk
    simp only [hk, iff_true]
    rcases hxk with h | h <;> norm_num [h]
  · simp only [hk, ↓reduceIte, Finset.mem_singleton] at hxk
    simp [hk, hxk]

theorem card_ternaryVectorsOfWeight (K m : ℕ) :
    (ternaryVectorsOfWeight K m).card = Nat.choose K m * 2 ^ m := by
  classical
  have hbi : ternaryVectorsOfWeight K m =
      (Finset.powersetCard m (Finset.univ : Finset (Fin K))).biUnion ternaryVectorsOnSupport := by
    ext x
    simp only [mem_ternaryVectorsOfWeight, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hxter, hxw⟩
      refine ⟨@Finset.filter (Fin K) (fun k ↦ x k ≠ 0) (Classical.decPred _) Finset.univ,
        hxw, Fintype.mem_piFinset.mpr fun k ↦ ?_⟩
      by_cases hk : x k ≠ 0
      · have hk' :
            k ∈ @Finset.filter (Fin K) (fun k ↦ x k ≠ 0)
              (Classical.decPred _) Finset.univ := by
          simp [hk]
        simp only [hk', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        rcases hxter k with h | h | h
        · left; exact h
        · exact False.elim (hk h)
        · right; exact h
      · push Not at hk
        simp [hk]
    · rintro ⟨S, hScard, hxS⟩
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hxk := (Fintype.mem_piFinset.mp hxS) k
        by_cases hk : k ∈ S
        · simp only [hk, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hxk
          rcases hxk with h | h
          · left; exact h
          · right; right; exact h
        · simp only [hk, ↓reduceIte, Finset.mem_singleton] at hxk
          right; left; exact hxk
      · rw [errorWeight_def, support_filter_eq_of_mem_ternaryVectorsOnSupport hxS, hScard]
  rw [hbi, Finset.card_biUnion]
  · have hcard : ∀ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin K)),
        (ternaryVectorsOnSupport S).card = 2 ^ m := by
      intro S hS
      rw [ternaryVectorsOnSupport, Fintype.card_piFinset]
      have h2 : ∀ k : Fin K,
          (if k ∈ S then ({-1, 1} : Finset ℝ) else ({0} : Finset ℝ)).card =
            if k ∈ S then 2 else 1 := by
        intro k
        split_ifs
        · rw [Finset.card_pair (by norm_num)]
        · simp
      simp_rw [h2, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hflt : Finset.univ.filter (fun k : Fin K ↦ k ∈ S) = S := by
        ext k
        simp
      rw [hflt, (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro S₁ _ S₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rw [← support_filter_eq_of_mem_ternaryVectorsOnSupport hx₁,
      support_filter_eq_of_mem_ternaryVectorsOnSupport hx₂]

/-! ### Spreading matrices, correlation matrix, and optimum asymptotic multiuser efficiency -/

/-- Correlation matrix `R = Hᵀ * H` for an `N × K` real spreading matrix `H`. -/
def correlationMatrix {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  H.transpose * H

theorem correlationMatrix_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) :
    correlationMatrix H = H.transpose * H := rfl

@[simp]
theorem correlationMatrix_zero (N K : ℕ) :
    correlationMatrix (0 : Matrix (Fin N) (Fin K) ℝ) = 0 := by
  simp [correlationMatrix]

@[simp]
theorem correlationMatrix_one (K : ℕ) :
    correlationMatrix (1 : Matrix (Fin K) (Fin K) ℝ) = 1 := by
  simp [correlationMatrix]

/-- Quadratic error energy `xᵀ R x` for a spreading matrix `H` and error vector `x`. -/
def errorEnergy {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (x : Fin K → ℝ) : ℝ :=
  dotProduct x ((correlationMatrix H).mulVec x)

theorem errorEnergy_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (x : Fin K → ℝ) :
    errorEnergy H x = dotProduct x ((correlationMatrix H).mulVec x) := rfl

/-- Eq. (6): `xᵀ R x = ‖H x‖₂² = ∑ ℓ, (H x)_ℓ ^ 2`. -/
theorem errorEnergy_eq_sum_sq {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (x : Fin K → ℝ) :
    errorEnergy H x = ∑ ℓ : Fin N, (H.mulVec x ℓ) ^ 2 := by
  rw [errorEnergy, correlationMatrix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp [dotProduct, sq]

theorem errorEnergy_nonneg {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (x : Fin K → ℝ) :
    0 ≤ errorEnergy H x := by
  rw [errorEnergy_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem errorEnergy_zero {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) :
    errorEnergy H 0 = 0 := by
  simp [errorEnergy_eq_sum_sq]

@[simp]
theorem errorEnergy_zero_matrix {N K : ℕ} (x : Fin K → ℝ) :
    errorEnergy (0 : Matrix (Fin N) (Fin K) ℝ) x = 0 := by
  simp [errorEnergy_eq_sum_sq]

/-- Optimum asymptotic multiuser efficiency `η(H) = min_{x ∈ {-1, 0, 1}^K \ {0}} xᵀ R x`
(defined as `0` in the degenerate `K = 0` case). -/
noncomputable def optAsymptoticMultiuserEfficiency {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  if hK : (nonzeroTernaryErrorVectors K).Nonempty then
    (nonzeroTernaryErrorVectors K).inf' hK (errorEnergy H)
  else 0

theorem optAsymptoticMultiuserEfficiency_eq_inf' {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ)
    (hK : (nonzeroTernaryErrorVectors K).Nonempty) :
    optAsymptoticMultiuserEfficiency H =
      (nonzeroTernaryErrorVectors K).inf' hK (errorEnergy H) := by
  simp [optAsymptoticMultiuserEfficiency, hK]

@[simp]
theorem optAsymptoticMultiuserEfficiency_zero_matrix (N K : ℕ) :
    optAsymptoticMultiuserEfficiency (0 : Matrix (Fin N) (Fin K) ℝ) = 0 := by
  unfold optAsymptoticMultiuserEfficiency
  split_ifs with hK
  · simp
  · rfl

theorem optAsymptoticMultiuserEfficiency_nonneg {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) :
    0 ≤ optAsymptoticMultiuserEfficiency H := by
  unfold optAsymptoticMultiuserEfficiency
  split_ifs with hK
  · exact (Finset.le_inf'_iff hK _).mpr fun x _ ↦ errorEnergy_nonneg H x
  · exact le_rfl

theorem le_optAsymptoticMultiuserEfficiency_iff {N K : ℕ} (hK : 1 ≤ K)
    (H : Matrix (Fin N) (Fin K) ℝ) (γ : ℝ) :
    γ ≤ optAsymptoticMultiuserEfficiency H ↔
      ∀ x ∈ nonzeroTernaryErrorVectors K, γ ≤ errorEnergy H x := by
  rw [optAsymptoticMultiuserEfficiency_eq_inf' H (nonzeroTernaryErrorVectors_nonempty hK),
    Finset.le_inf'_iff]

theorem optAsymptoticMultiuserEfficiency_lt_iff {N K : ℕ} (hK : 1 ≤ K)
    (H : Matrix (Fin N) (Fin K) ℝ) (γ : ℝ) :
    optAsymptoticMultiuserEfficiency H < γ ↔
      ∃ x ∈ nonzeroTernaryErrorVectors K, errorEnergy H x < γ := by
  rw [optAsymptoticMultiuserEfficiency_eq_inf' H (nonzeroTernaryErrorVectors_nonempty hK),
    Finset.inf'_lt_iff]

theorem optAsymptoticMultiuserEfficiency_le_of_mem {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) {x : Fin K → ℝ}
    (hx : x ∈ nonzeroTernaryErrorVectors K) :
    optAsymptoticMultiuserEfficiency H ≤ errorEnergy H x := by
  rw [optAsymptoticMultiuserEfficiency_eq_inf' H ⟨x, hx⟩]
  exact Finset.inf'_le _ hx

theorem optAsymptoticMultiuserEfficiency_le_one_of_col_norm_sq_le_one {N K : ℕ} (hK : 1 ≤ K)
    (H : Matrix (Fin N) (Fin K) ℝ)
    (hcol : ∑ ℓ : Fin N, (H ℓ ⟨0, hK⟩) ^ 2 ≤ 1) :
    optAsymptoticMultiuserEfficiency H ≤ 1 := by
  let k₀ : Fin K := ⟨0, hK⟩
  have hk₀ : Pi.single k₀ (1 : ℝ) ∈ nonzeroTernaryErrorVectors K :=
    single_one_mem_nonzeroTernaryErrorVectors k₀
  calc
    optAsymptoticMultiuserEfficiency H ≤ errorEnergy H (Pi.single k₀ 1) :=
      optAsymptoticMultiuserEfficiency_le_of_mem H hk₀
    _ = ∑ ℓ : Fin N, (H ℓ k₀) ^ 2 := by
      simp [errorEnergy_eq_sum_sq, Matrix.mulVec_single]
    _ ≤ 1 := hcol

/-- Logarithmic loading factor `ζ = K / (N log_3 K) = (K log 3) / (N log K)`. -/
noncomputable def loadingFactorLog3 (K N : ℕ) : ℝ :=
  (K : ℝ) / ((N : ℝ) * (Real.log K / Real.log 3))

theorem loadingFactorLog3_def (K N : ℕ) :
    loadingFactorLog3 K N = (K : ℝ) / ((N : ℝ) * (Real.log K / Real.log 3)) := rfl

theorem loadingFactorLog3_eq_mul_log_three (K N : ℕ) :
    loadingFactorLog3 K N = (K : ℝ) * Real.log 3 / ((N : ℝ) * Real.log K) := by
  unfold loadingFactorLog3
  rw [← mul_div_assoc, div_div_eq_mul_div]

@[simp]
theorem loadingFactorLog3_three_left (N : ℕ) :
    loadingFactorLog3 3 N = 3 / (N : ℝ) := by
  have hlog3 : Real.log (3 : ℝ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  unfold loadingFactorLog3
  push_cast
  rw [div_self hlog3, mul_one]

theorem loadingFactorLog3_pos {K N : ℕ} (hK : 2 ≤ K) (hN : 1 ≤ N) :
    0 < loadingFactorLog3 K N := by
  rw [loadingFactorLog3_eq_mul_log_three]
  have hK' : (1 : ℝ) < K := by exact_mod_cast hK
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogK : 0 < Real.log K := Real.log_pos hK'
  positivity

/-! ### Random spreading ensembles -/

/-- Predicate that a random `N × K` matrix `H` has i.i.d. entries with negation-invariant law `μ`
(covering both continuous symmetric PDFs and discrete symmetric laws). -/
def IsIIDSymmetricSpreading {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N K : ℕ} (H : Ω → Matrix (Fin N) (Fin K) ℝ) (μ : Measure ℝ) : Prop :=
  iIndepFun (fun (p : Fin N × Fin K) (ω : Ω) ↦ H ω p.1 p.2) P ∧
    μ.map (fun x : ℝ ↦ -x) = μ ∧
    ∀ (i : Fin N) (j : Fin K), HasLaw (fun ω ↦ H ω i j) μ P

/-- Predicate that `H` has entries in `{± 1 / √N}`. -/
def IsBinaryAntipodalMatrix {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) : Prop :=
  ∀ (i : Fin N) (j : Fin K), H i j = 1 / Real.sqrt N ∨ H i j = -(1 / Real.sqrt N)

/-- Entrywise characterization of `IsBinaryAntipodalMatrix`. -/
theorem isBinaryAntipodalMatrix_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} :
    IsBinaryAntipodalMatrix H ↔
      ∀ (i : Fin N) (j : Fin K), H i j = 1 / Real.sqrt N ∨ H i j = -(1 / Real.sqrt N) :=
  Iff.rfl

theorem isBinaryAntipodalMatrix_const_pos (N K : ℕ) :
    IsBinaryAntipodalMatrix (Matrix.of fun (_ : Fin N) (_ : Fin K) ↦ 1 / Real.sqrt N) := by
  intro _ _
  left
  rfl

theorem isBinaryAntipodalMatrix_const_neg (N K : ℕ) :
    IsBinaryAntipodalMatrix (Matrix.of fun (_ : Fin N) (_ : Fin K) ↦ -(1 / Real.sqrt N)) := by
  intro _ _
  right
  rfl

theorem col_norm_sq_eq_one_of_isBinaryAntipodalMatrix {N K : ℕ} (hN : 1 ≤ N)
    {H : Matrix (Fin N) (Fin K) ℝ} (hH : IsBinaryAntipodalMatrix H) (j : Fin K) :
    ∑ ℓ : Fin N, (H ℓ j) ^ 2 = 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : ∀ ℓ : Fin N, (H ℓ j) ^ 2 = 1 / (N : ℝ) := by
    intro ℓ
    rcases hH ℓ j with h | h <;> rw [h]
    · rw [div_pow, one_pow, Real.sq_sqrt hNpos.le]
    · rw [neg_sq, div_pow, one_pow, Real.sq_sqrt hNpos.le]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hNpos.ne'

/-- Predicate that a random `N × K` matrix `H` has i.i.d. uniform `{± 1 / √N}` entries. -/
def IsIIDBinaryAntipodalSpreading {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N K : ℕ} (H : Ω → Matrix (Fin N) (Fin K) ℝ) : Prop :=
  iIndepFun (fun (p : Fin N × Fin K) (ω : Ω) ↦ H ω p.1 p.2) P ∧
    ∀ (i : Fin N) (j : Fin K),
      HasLaw (fun ω ↦ H ω i j)
        (TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N)) P

private theorem rademacher_scaled_map_neg (N : ℕ) :
    (TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N)).map
      (fun x : ℝ ↦ -x) =
      TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : ℝ ↦ -x) ∘ fun s : ℝ ↦ s / Real.sqrt N) =
      (fun s : ℝ ↦ s / Real.sqrt N) ∘ (fun s : ℝ ↦ -s) := by
    ext s
    simp only [Function.comp_apply]
    ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.rademacherMeasure_map_neg]

private noncomputable def binaryChipMeasure (N : ℕ) : Measure ℝ :=
  TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N)

private local instance (N : ℕ) : IsProbabilityMeasure (binaryChipMeasure N) :=
  ⟨by rw [binaryChipMeasure, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

/-- Canonical product probability measure for i.i.d. binary antipodal spreading on
`Fin N × Fin K → ℝ`. -/
noncomputable def binaryAntipodalPiMeasure (N K : ℕ) : Measure (Fin N × Fin K → ℝ) :=
  Measure.pi fun _ : Fin N × Fin K ↦
    TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N)

theorem isIIDBinaryAntipodalSpreading_pi (N K : ℕ) :
    IsIIDBinaryAntipodalSpreading (binaryAntipodalPiMeasure N K)
      (fun ω : Fin N × Fin K → ℝ ↦ Matrix.of fun i j ↦ ω (i, j)) := by
  have hpi : binaryAntipodalPiMeasure N K =
      Measure.pi (fun _ : Fin N × Fin K ↦ binaryChipMeasure N) := rfl
  rw [IsIIDBinaryAntipodalSpreading, hpi]
  refine ⟨iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable), fun i j ↦ ?_⟩
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin N × Fin K ↦ binaryChipMeasure N) (i, j)
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

theorem isIIDBinaryAntipodalSpreading_neg_pi (N K : ℕ) :
    IsIIDBinaryAntipodalSpreading (binaryAntipodalPiMeasure N K)
      (fun ω : Fin N × Fin K → ℝ ↦ Matrix.of fun i j ↦ -ω (i, j)) := by
  have hpi : binaryAntipodalPiMeasure N K =
      Measure.pi (fun _ : Fin N × Fin K ↦ binaryChipMeasure N) := rfl
  rw [IsIIDBinaryAntipodalSpreading, hpi]
  refine ⟨?_, fun i j ↦ ?_⟩
  · have hind := iIndepFun_pi
      (μ := fun _ : Fin N × Fin K ↦ binaryChipMeasure N)
      (fun _ ↦ measurable_id.aemeasurable)
    exact hind.comp (fun _ : Fin N × Fin K ↦ fun x : ℝ ↦ -x) (fun _ ↦ measurable_neg)
  · have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin N × Fin K ↦ binaryChipMeasure N) (i, j)
    refine ⟨hmp.measurable.neg.aemeasurable, ?_⟩
    have hf : (fun ω : Fin N × Fin K → ℝ ↦ -ω (i, j)) =
        (fun x : ℝ ↦ -x) ∘ Function.eval (i, j) := rfl
    change (Measure.pi fun _ : Fin N × Fin K ↦ binaryChipMeasure N).map
      (fun ω ↦ -ω (i, j)) = _
    rw [hf, ← Measure.map_map measurable_neg hmp.measurable, hmp.map_eq]
    exact rademacher_scaled_map_neg N

theorem IsIIDBinaryAntipodalSpreading.isIIDSymmetricSpreading
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : IsIIDBinaryAntipodalSpreading P H) :
    IsIIDSymmetricSpreading P H
      (TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N)) :=
  ⟨hH.1, rademacher_scaled_map_neg N, hH.2⟩

/-- Predicate that a random `N × K` matrix `H` has i.i.d. `𝒩(0, 1 / N)` entries. -/
def IsIIDGaussianSpreading {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N K : ℕ} (H : Ω → Matrix (Fin N) (Fin K) ℝ) : Prop :=
  iIndepFun (fun (p : Fin N × Fin K) (ω : Ω) ↦ H ω p.1 p.2) P ∧
    ∀ (i : Fin N) (j : Fin K),
      HasLaw (fun ω ↦ H ω i j) (gaussianReal 0 (NNReal.mk (1 / (N : ℝ)) (by positivity))) P

private noncomputable def gaussianChipMeasure (N : ℕ) : Measure ℝ :=
  gaussianReal 0 (NNReal.mk (1 / (N : ℝ)) (by positivity))

private local instance (N : ℕ) : IsProbabilityMeasure (gaussianChipMeasure N) := by
  unfold gaussianChipMeasure
  infer_instance

private theorem gaussian_scaled_map_neg (N : ℕ) :
    (gaussianChipMeasure N).map (fun x : ℝ ↦ -x) = gaussianChipMeasure N := by
  unfold gaussianChipMeasure
  have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ))
    (v := NNReal.mk (1 / (N : ℝ)) (by positivity)) (-1 : ℝ)
  have heq : (fun x : ℝ ↦ -x) = (fun x : ℝ ↦ (-1 : ℝ) * x) := by
    ext x
    ring
  rw [heq, h1, gaussianReal_ext_iff]
  simp

/-- Canonical product probability measure for i.i.d. Gaussian spreading on
`Fin N × Fin K → ℝ`. -/
noncomputable def gaussianSpreadingPiMeasure (N K : ℕ) : Measure (Fin N × Fin K → ℝ) :=
  Measure.pi fun _ : Fin N × Fin K ↦ gaussianReal 0 (NNReal.mk (1 / (N : ℝ)) (by positivity))

theorem isIIDGaussianSpreading_pi (N K : ℕ) :
    IsIIDGaussianSpreading (gaussianSpreadingPiMeasure N K)
      (fun ω : Fin N × Fin K → ℝ ↦ Matrix.of fun i j ↦ ω (i, j)) := by
  have hpi : gaussianSpreadingPiMeasure N K =
      Measure.pi (fun _ : Fin N × Fin K ↦ gaussianChipMeasure N) := rfl
  rw [IsIIDGaussianSpreading, hpi]
  refine ⟨iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable), fun i j ↦ ?_⟩
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin N × Fin K ↦ gaussianChipMeasure N) (i, j)
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

theorem isIIDGaussianSpreading_neg_pi (N K : ℕ) :
    IsIIDGaussianSpreading (gaussianSpreadingPiMeasure N K)
      (fun ω : Fin N × Fin K → ℝ ↦ Matrix.of fun i j ↦ -ω (i, j)) := by
  have hpi : gaussianSpreadingPiMeasure N K =
      Measure.pi (fun _ : Fin N × Fin K ↦ gaussianChipMeasure N) := rfl
  rw [IsIIDGaussianSpreading, hpi]
  refine ⟨?_, fun i j ↦ ?_⟩
  · have hind := iIndepFun_pi
      (μ := fun _ : Fin N × Fin K ↦ gaussianChipMeasure N)
      (fun _ ↦ measurable_id.aemeasurable)
    exact hind.comp (fun _ : Fin N × Fin K ↦ fun x : ℝ ↦ -x) (fun _ ↦ measurable_neg)
  · have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin N × Fin K ↦ gaussianChipMeasure N) (i, j)
    refine ⟨hmp.measurable.neg.aemeasurable, ?_⟩
    have hf : (fun ω : Fin N × Fin K → ℝ ↦ -ω (i, j)) =
        (fun x : ℝ ↦ -x) ∘ Function.eval (i, j) := rfl
    change (Measure.pi fun _ : Fin N × Fin K ↦ gaussianChipMeasure N).map
      (fun ω ↦ -ω (i, j)) = _
    rw [hf, ← Measure.map_map measurable_neg hmp.measurable, hmp.map_eq]
    exact gaussian_scaled_map_neg N

theorem IsIIDGaussianSpreading.isIIDSymmetricSpreading
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {H : Ω → Matrix (Fin N) (Fin K) ℝ}
    (hH : IsIIDGaussianSpreading P H) :
    IsIIDSymmetricSpreading P H (gaussianReal 0 (NNReal.mk (1 / (N : ℝ)) (by positivity))) :=
  ⟨hH.1, gaussian_scaled_map_neg N, hH.2⟩

theorem isIIDSymmetricSpreading_binary_pi (N K : ℕ) :
    IsIIDSymmetricSpreading (binaryAntipodalPiMeasure N K)
      (fun ω : Fin N × Fin K → ℝ ↦ Matrix.of fun i j ↦ ω (i, j))
      (TauCeti.Probability.rademacherMeasure.map (fun s : ℝ ↦ s / Real.sqrt N)) :=
  (isIIDBinaryAntipodalSpreading_pi N K).isIIDSymmetricSpreading

theorem isIIDSymmetricSpreading_gaussian_pi (N K : ℕ) :
    IsIIDSymmetricSpreading (gaussianSpreadingPiMeasure N K)
      (fun ω : Fin N × Fin K → ℝ ↦ Matrix.of fun i j ↦ ω (i, j))
      (gaussianReal 0 (NNReal.mk (1 / (N : ℝ)) (by positivity))) :=
  (isIIDGaussianSpreading_pi N K).isIIDSymmetricSpreading

/-! ### Detecting matrices and rational rank -/

/-- An `N × K` matrix `H` is a detecting matrix for an alphabet `S` if `x ↦ H x` is
injective on `S^K` (Eq. (62)). -/
def IsDetectingMatrix {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {N K : ℕ} (H : Matrix (Fin N) (Fin K) R) (S : Set E) : Prop :=
  ∀ x₁ x₂ : Fin K → E, (∀ k, x₁ k ∈ S) → (∀ k, x₂ k ∈ S) →
    (fun i : Fin N ↦ ∑ k : Fin K, H i k • x₁ k) =
      (fun i : Fin N ↦ ∑ k : Fin K, H i k • x₂ k) → x₁ = x₂

theorem isDetectingMatrix_one {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (K : ℕ) (S : Set E) :
    IsDetectingMatrix (1 : Matrix (Fin K) (Fin K) R) S := by
  intro x₁ x₂ _ _ h
  ext i
  have hi := congr_fun h i
  simpa [Matrix.one_apply] using hi

theorem isDetectingMatrix_singleton {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {N K : ℕ} (H : Matrix (Fin N) (Fin K) R) (e : E) :
    IsDetectingMatrix H ({e} : Set E) := by
  intro x₁ x₂ hx₁ hx₂ _
  ext k
  rw [Set.mem_singleton_iff.mp (hx₁ k), Set.mem_singleton_iff.mp (hx₂ k)]

/-- Dimension over `ℚ` of the `ℚ`-linear span of a finite set `S` in a `ℚ`-vector space `E`
(Theorem 4, `rank(Σ)`). -/
noncomputable def rationalRank {E : Type*} [AddCommGroup E] [Module ℚ E] (S : Finset E) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (S : Set E))

theorem rationalRank_def {E : Type*} [AddCommGroup E] [Module ℚ E] (S : Finset E) :
    rationalRank S = Module.finrank ℚ (Submodule.span ℚ (S : Set E)) := rfl

@[simp]
theorem rationalRank_empty (E : Type*) [AddCommGroup E] [Module ℚ E] :
    rationalRank (∅ : Finset E) = 0 := by
  simp [rationalRank]

theorem rationalRank_le_card {E : Type*} [AddCommGroup E] [Module ℚ E] (S : Finset E) :
    rationalRank S ≤ S.card := by
  simpa [rationalRank] using finrank_span_le_card (R := ℚ) (s := (S : Set E))

theorem rationalRank_eq_max_linearIndependent_card {E : Type*} [AddCommGroup E] [Module ℚ E]
    (S : Finset E) :
    ∃ T : Finset E, (T : Set E) ⊆ (S : Set E) ∧ LinearIndependent ℚ ((↑) : T → E) ∧
      T.card = rationalRank S ∧
      ∀ T' : Finset E, (T' : Set E) ⊆ (S : Set E) → LinearIndependent ℚ ((↑) : T' → E) →
        T'.card ≤ T.card := by
  classical
  obtain ⟨Tset, hTsub, hTspan, hTind⟩ := exists_linearIndependent ℚ (S : Set E)
  have hTfin : Tset.Finite := S.finite_toSet.subset hTsub
  let B : Finset E := hTfin.toFinset
  have hBcoe : (B : Set E) = Tset := hTfin.coe_toFinset
  have hBsub : (B : Set E) ⊆ (S : Set E) := by
    rwa [hBcoe]
  have hBind : LinearIndependent ℚ ((↑) : B → E) := by
    let e : B ≃ Tset := Equiv.subtypeEquivRight fun x ↦ by
      rw [← Finset.mem_coe, hBcoe]
    exact (linearIndependent_equiv e).mpr hTind
  have hBrange : (B : Set E) = Set.range ((↑) : B → E) := by
    ext y
    simp
  have hBcard : B.card = rationalRank S := by
    rw [rationalRank, ← hTspan, ← hBcoe, hBrange, finrank_span_eq_card hBind, Fintype.card_coe]
  refine ⟨B, hBsub, hBind, hBcard, fun T' hT'sub hT'ind ↦ ?_⟩
  have hT'range : (T' : Set E) = Set.range ((↑) : T' → E) := by
    ext y
    simp
  have hle : Module.finrank ℚ (Submodule.span ℚ (T' : Set E)) ≤
      Module.finrank ℚ (Submodule.span ℚ (S : Set E)) :=
    Submodule.finrank_mono (Submodule.span_mono hT'sub)
  rw [hT'range, finrank_span_eq_card hT'ind, Fintype.card_coe, ← rationalRank, ← hBcard] at hle
  exact hle

/-! ### Concrete non-vacuity sanity checks on small dimensions -/

theorem sanity_efficiency_identity_two :
    optAsymptoticMultiuserEfficiency (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hK : 1 ≤ 2 := by omega
  apply le_antisymm
  · apply optAsymptoticMultiuserEfficiency_le_one_of_col_norm_sq_le_one hK
    simp [Matrix.one_apply]
  · rw [le_optAsymptoticMultiuserEfficiency_iff hK]
    intro x hx
    rcases mem_nonzeroTernaryErrorVectors.mp hx with ⟨hxval, hxne⟩
    rw [errorEnergy_eq_sum_sq]
    have hsq : ∀ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec x i) ^ 2 = (x i) ^ 2 := by
      intro i
      simp [Matrix.one_mulVec]
    simp_rw [hsq, Fin.sum_univ_two]
    have h0 : x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 := hxval 0
    have h1 : x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1 := hxval 1
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1
    · norm_num [h0, h1]
    · norm_num [h0, h1]
    · norm_num [h0, h1]
    · norm_num [h0, h1]
    · exfalso
      apply hxne
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · norm_num [h0, h1]
    · norm_num [h0, h1]
    · norm_num [h0, h1]
    · norm_num [h0, h1]

end Papers.arxiv_1410_8366
