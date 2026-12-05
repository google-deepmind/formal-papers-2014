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

public import Papers.arxiv_1402_0946.Defs
public import Papers.arxiv_1402_0946.FiniteRankMatrix
public import Papers.arxiv_1402_0946.RankOneSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Constructions

import Papers.arxiv_1402_0946.KaplanskyAlgebraic

/-!
# Spectral Characterizations of Rank-One and Square-Zero Rank-Two Operators via `A B^s + B^s A`

This module formalizes Lemma 2.2 and Corollary 2.3 of `arXiv:1402.0946v1`, characterizing
rank-one operators with nonzero square and rank-one or square-zero rank-two operators via the
peripheral spectrum of Jordan products `A * B ^ s + B ^ s * A`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1402.0946».exists_rank_le_three_gt_two_peripheralSpectrum_jordan_pow`,
  `Papers.«arxiv-1402.0946».tfae_rank_eq_one_jordan_pow`: for `0 < s`, `3 ≤ Module.rank ℂ X`, and
  `A ^ 2 ≠ 0`, `A` has rank `1` if and only if `σ_π(A B^s + B^s A)` has at most two elements for
  every bounded operator `B` (equivalently, whenever `rank B ≤ 3` and `rank(A B^s + B^s A) ≤ 3`).
* `Papers.«arxiv-1402.0946».tfae_rank_eq_one_or_two_sq_zero_jordan_pow`: for `0 < s`,
  `3 ≤ Module.rank ℂ X`, and `A ≠ 0`, `A` has rank `1` or has rank `2` with `A ^ 2 = 0` if and
  only if `σ_π(A B^s + B^s A)` has at most two elements for every `B` (equivalently, whenever
  `rank B ≤ 3` and `rank(A B^s + B^s A) ≤ 6`).
* `Papers.«arxiv-1402.0946».counterexample_corollary_2_3_pos_r`: explicit counterexample on
  `EuclideanSpace ℂ (Fin 4)` showing that for any `0 < r < s`, a nonzero square-zero rank-two
  operator `A` admits a rank-`≤ 3` operator `B` whose product
  `B ^ r * A * B ^ s + B ^ s * A * B ^ r` has rank `≤ 6` and strictly more than two elements in
  its peripheral spectrum.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 2, Lemma 2.2
  (lines 349–593): `exists_rank_le_three_gt_two_peripheralSpectrum_jordan_pow`,
  `tfae_rank_eq_one_jordan_pow`.
* Section 2, Corollary 2.3 (lines 595–638): `tfae_rank_eq_one_or_two_sq_zero_jordan_pow` and
  `counterexample_corollary_2_3_pos_r`.

## Formalization notes

* In Corollary 2.3(3) (`arXiv:1402.0946v1`, `main.tex` lines 604–606), the expression is printed
  as `B^r A B^s + B^s A B^r` with an unbound symbol `r`, whereas the hypothesis introduces only
  `s > 0`, item (2) and the proof (lines 608–638) use `A B^s + B^s A`, and Section 3 Claim 2.2
  (line 1094) applies Corollary 2.3 for `s > r = 0`. For `0 < r < s`, condition (1) does not imply
  literal condition (3), as witnessed by `counterexample_corollary_2_3_pos_r`. Accordingly,
  `tfae_rank_eq_one_or_two_sq_zero_jordan_pow` states condition (3) with `r = 0`, i.e.,
  `A * B ^ s + B ^ s * A`. See `Papers/arxiv-1402.0946/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal Matrix

namespace Papers.arxiv_1402_0946

/-! ### 2. Three-Point Peripheral-Spectrum Helpers, Rank-Two Case, and Cyclic `3`-Frame Case -/

private def cubeRootUnity : ℂ :=
  (-1 / 2 : ℂ) + ((Real.sqrt 3 : ℝ) : ℂ) / 2 * Complex.I

private lemma cubeRootUnity_sq_add_add_one :
    cubeRootUnity ^ 2 + cubeRootUnity + 1 = 0 := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  dsimp only [cubeRootUnity]
  calc
    ((-1 / 2 : ℂ) + ((Real.sqrt 3 : ℝ) : ℂ) / 2 * Complex.I) ^ 2 +
        ((-1 / 2 : ℂ) + ((Real.sqrt 3 : ℝ) : ℂ) / 2 * Complex.I) + 1
      = (3 / 4 : ℂ) + ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I ^ 2 := by ring
    _ = 0 := by rw [hs, Complex.I_sq]; ring

private lemma cubeRootUnity_cubed : cubeRootUnity ^ 3 = 1 := by
  linear_combination (cubeRootUnity - 1) * cubeRootUnity_sq_add_add_one

private lemma norm_cubeRootUnity : ‖cubeRootUnity‖ = 1 := by
  have hsq : ‖cubeRootUnity‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : cubeRootUnity.re = -1 / 2 := by simp [cubeRootUnity]
    have him : cubeRootUnity.im = Real.sqrt 3 / 2 := by simp [cubeRootUnity]
    rw [hre, him]
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg cubeRootUnity]

private lemma injective_fin3_of_ne {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Function.Injective ![a, b, c] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
  · exact absurd hij hab
  · exact absurd hij hac
  · exact absurd hij.symm hab
  · exact absurd hij hbc
  · exact absurd hij.symm hac
  · exact absurd hij.symm hbc

private lemma injective_one_cubeRootUnity :
    Function.Injective ![1, cubeRootUnity, cubeRootUnity ^ 2] := by
  have hsq_eq : cubeRootUnity ^ 2 = -1 - cubeRootUnity := by
    linear_combination cubeRootUnity_sq_add_add_one
  have him0 : (1 : ℂ).im = 0 := Complex.one_im
  have him1 : cubeRootUnity.im = Real.sqrt 3 / 2 := by simp [cubeRootUnity]
  have him2 : (cubeRootUnity ^ 2).im = -Real.sqrt 3 / 2 := by
    rw [hsq_eq]; simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, him1]; ring
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine injective_fin3_of_ne (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
  · have := congrArg Complex.im h; linarith [him0, him1]
  · have := congrArg Complex.im h; linarith [him0, him2]
  · have := congrArg Complex.im h; linarith [him1, him2]

private lemma injective_mul_one_cubeRootUnity {c : ℂ} (hc : c ≠ 0) :
    Function.Injective ![c, c * cubeRootUnity, c * cubeRootUnity ^ 2] := by
  have hne := injective_one_cubeRootUnity
  refine injective_fin3_of_ne
    (fun h ↦ absurd (hne (a₁ := 0) (a₂ := 1) (mul_left_cancel₀ hc (by simpa using h))) (by decide))
    (fun h ↦ absurd (hne (a₁ := 0) (a₂ := 2) (mul_left_cancel₀ hc (by simpa using h))) (by decide))
    (fun h ↦ absurd (hne (a₁ := 1) (a₂ := 2) (mul_left_cancel₀ hc h)) (by decide))

private lemma exists_cube_roots_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    ∃ (μ : Fin 3 → ℂ) (ρ : ℝ), 0 < ρ ∧ Function.Injective μ ∧
      (∀ i : Fin 3, ‖μ i‖ = ρ) ∧
      (∀ z : ℂ, z ^ 3 - w = 0 ↔ z = μ 0 ∨ z = μ 1 ∨ z = μ 2) := by
  have hdeg : (Polynomial.X ^ 3 - Polynomial.C w).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) w]; norm_num
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 - Polynomial.C w) hdeg
  have hr3 : r ^ 3 = w := sub_eq_zero.mp (by simpa using hr_root)
  have hr_ne : r ≠ 0 := fun h0 ↦ hw (by rw [← hr3, h0, zero_pow (by norm_num)])
  let μ : Fin 3 → ℂ := ![r, r * cubeRootUnity, r * cubeRootUnity ^ 2]
  refine ⟨μ, ‖r‖, norm_pos_iff.mpr hr_ne, injective_mul_one_cubeRootUnity hr_ne,
    fun i ↦ by fin_cases i <;> simp [μ, norm_cubeRootUnity], fun z ↦ ?_⟩
  have hfac : z ^ 3 - w = (z - μ 0) * (z - μ 1) * (z - μ 2) := by
    change z ^ 3 - w = (z - r) * (z - r * cubeRootUnity) * (z - r * cubeRootUnity ^ 2)
    linear_combination hr3 + r ^ 3 * cubeRootUnity_cubed +
      (r * z ^ 2 - r ^ 2 * cubeRootUnity * z) * cubeRootUnity_sq_add_add_one
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]; tauto

private lemma ncard_triple_of_injective {μ : Fin 3 → ℂ} (hμ : Function.Injective μ) :
    ({μ 0, μ 1, μ 2} : Set ℂ).ncard = 3 := by
  have h01 : μ 0 ≠ μ 1 := fun h ↦ absurd (hμ h) (by decide)
  have h02 : μ 0 ≠ μ 2 := fun h ↦ absurd (hμ h) (by decide)
  have h12 : μ 1 ≠ μ 2 := fun h ↦ absurd (hμ h) (by decide)
  have hnot0 : μ 0 ∉ ({μ 1, μ 2} : Set ℂ) := by simp [h01, h02]
  have hnot1 : μ 1 ∉ ({μ 2} : Set ℂ) := by simp [h12]
  rw [Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnot1, Set.ncard_singleton]

private lemma ncard_peripheralSpectrum_embedVec_comp_eq_three {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ} (e : Fin n → X)
    (G : X →L[ℂ] (Fin n → ℂ)) {N : Matrix (Fin n) (Fin n) ℂ}
    (hGN : G.comp (embedVec e) = matrixAlgEquivCLM n N)
    {μ : Fin 3 → ℂ} (hμ_inj : Function.Injective μ) {ρ : ℝ} (hρ : 0 < ρ)
    (hnorm : ∀ i : Fin 3, ‖μ i‖ = ρ)
    (hdet : ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - N).det = 0 ↔
      z = μ 0 ∨ z = μ 1 ∨ z = μ 2) :
    (peripheralSpectrum ((embedVec e).comp G)).ncard = 3 := by
  let S : Set ℂ := {μ 0, μ 1, μ 2}
  have hS : ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - N).det = 0 ↔ z ∈ S := fun z ↦ by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]; exact hdet z
  have hz₀ : ∃ z₀ ∈ S, z₀ ≠ 0 := ⟨μ 0, by simp [S], fun h0 ↦ by
    have := hnorm 0; rw [h0, norm_zero] at this; linarith⟩
  have hper := peripheralSpectrum_embedVec_comp_eq e G hGN hS hz₀
  have hmax : {z ∈ S | ∀ w ∈ S, ‖w‖ ≤ ‖z‖} = S := by
    ext z; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun w hw ↦ ?_⟩⟩
    have hzw : ∀ u ∈ S, ‖u‖ = ρ := fun u hu ↦ by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl <;> [exact hnorm 0; exact hnorm 1; exact hnorm 2]
    rw [hzw w hw, hzw z hz]
  rw [peripheralSpectrum_def, hper, hmax]; exact ncard_triple_of_injective hμ_inj

private lemma exists_gt_two_jordan_pow_of_rank_eq_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {s : ℕ} (hs : 0 < s) (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X}
    (hA2 : A ^ 2 ≠ 0) (hrank : LinearMap.rank (A : X →ₗ[ℂ] X) = 2) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 ∧
      2 < (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard := by
  have hI_ne_negI : (Complex.I : ℂ) ≠ -Complex.I := fun h ↦ by
    have him := congrArg Complex.im h; norm_num at him
  have hAA : A * A ≠ 0 := by rwa [← sq]
  rcases rank_two_normal_form_of_sq_ne_zero hX A hrank hAA with
    ⟨e, f, a, b, c, ha, hc, hf, hspan, hMA⟩ |
    ⟨e, f, a, ha, hf, hspan, hMA⟩ |
    ⟨e, f, hf, hspan, hMA⟩
  · -- Form (i): `compressMat e f A = ![![a, 0, b], ![0, 0, 0], ![0, 0, c]]`
    let d₀ : ℂ := a / (2 * c)
    let u : ℂ := if d₀ = Complex.I ∨ d₀ = -Complex.I then (3 + 4 * Complex.I) / 5 else 1
    let ds : ℂ := u * d₀
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; split_ifs
      · have hsq : ‖((3 : ℂ) + 4 * Complex.I) / 5‖ ^ 2 = 1 := by
          rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]; norm_num
        nlinarith [norm_nonneg (((3 : ℂ) + 4 * Complex.I) / 5)]
      · exact norm_one
    have hu_not_pmI : u ≠ Complex.I ∧ u ≠ -Complex.I := by
      dsimp only [u]; split_ifs <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (have hre := congrArg Complex.re h; norm_num at hre)
    have hds_not_pmI : ds ≠ Complex.I ∧ ds ≠ -Complex.I := by
      dsimp only [ds, u]; split_ifs with hd₀
      · rcases hd₀ with hd₀_eq | hd₀_eq <;> rw [hd₀_eq] <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          (have hre := congrArg Complex.re h; simp at hre)
      · push Not at hd₀; simpa using hd₀
    let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, ds]]
    let ν : Fin 3 → ℂ := ![Complex.I, -Complex.I, ds]
    have hν_inj : Function.Injective ν :=
      injective_fin3_of_ne hI_ne_negI hds_not_pmI.1.symm hds_not_pmI.2.symm
    have hν_det : ∀ i : Fin 3, (ν i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C).det = 0 := fun i ↦ by
      rw [Matrix.det_fin_three]; fin_cases i <;> simp [ν, C]
    obtain ⟨B, hBs, hBrank⟩ := exists_blockOp_pow_eq_of_det_eq_zero hf hs C hν_inj hν_det
    have hBrank_le : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 := by
      rw [hBrank]; exact Nat.cast_le.mpr (Matrix.rank_le_card_height C)
    obtain ⟨G, hAB_eq, hGN⟩ := jordan_pow_blockOp_factor hf A B hs C hBs fun i _ ↦ hspan (e i)
    have h2cds : 2 * c * ds = u * a := by dsimp only [ds, d₀]; field_simp [hc]
    let μ : Fin 3 → ℂ := ![Complex.I * a, -Complex.I * a, u * a]
    have hμ_inj : Function.Injective μ :=
      injective_fin3_of_ne
        (fun h ↦ hI_ne_negI (mul_right_cancel₀ ha h))
        (fun h ↦ hu_not_pmI.1 (mul_right_cancel₀ ha h.symm))
        (fun h ↦ hu_not_pmI.2 (mul_right_cancel₀ ha h.symm))
    have hμ_norm : ∀ i : Fin 3, ‖μ i‖ = ‖a‖ := fun i ↦ by fin_cases i <;> simp [μ, hu_norm]
    have hdetN : ∀ z : ℂ,
        (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (compressMat e f A * C + C * compressMat e f A)).det =
          0 ↔ z = μ 0 ∨ z = μ 1 ∨ z = μ 2 := fun z ↦ by
      rw [hMA]
      have hid : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (Matrix.of ![![a, 0, b], ![0, 0, 0], ![0, 0, c]] * C +
            C * Matrix.of ![![a, 0, b], ![0, 0, 0], ![0, 0, c]])).det =
          (z - μ 0) * (z - μ 1) * (z - μ 2) := by
        rw [Matrix.det_fin_three]
        simp only [C, μ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
        norm_num
        linear_combination (z - 2 * c * ds) * a ^ 2 * Complex.I_sq -
          (z ^ 2 - Complex.I ^ 2 * a ^ 2) * h2cds
      rw [hid, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]; tauto
    refine ⟨B, hBrank_le, hAB_eq ▸ rank_embedVec_comp_le e G, ?_⟩
    rw [hAB_eq, ncard_peripheralSpectrum_embedVec_comp_eq_three e G hGN hμ_inj
      (norm_pos_iff.mpr ha) hμ_norm hdetN]
    norm_num
  · -- Form (ii): `compressMat e f A = ![![a, 0, 0], ![0, 0, 1], ![0, 0, 0]]`
    let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1 / 2, a, 0], ![0, 0, 0], ![-1 / 2, 0, -2]]
    let ν : Fin 3 → ℂ := ![1 / 2, 0, -2]
    have hν_inj : Function.Injective ν :=
      injective_fin3_of_ne (by norm_num) (by norm_num) (by norm_num)
    have hν_det : ∀ i : Fin 3, (ν i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C).det = 0 := fun i ↦ by
      rw [Matrix.det_fin_three]; fin_cases i <;> simp [ν, C]
    obtain ⟨B, hBs, hBrank⟩ := exists_blockOp_pow_eq_of_det_eq_zero hf hs C hν_inj hν_det
    have hBrank_le : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 := by
      rw [hBrank]; exact Nat.cast_le.mpr (Matrix.rank_le_card_height C)
    obtain ⟨G, hAB_eq, hGN⟩ := jordan_pow_blockOp_factor hf A B hs C hBs fun i _ ↦ hspan (e i)
    let μ : Fin 3 → ℂ := ![a, Complex.I * a, -Complex.I * a]
    have h1_ne_I : (1 : ℂ) ≠ Complex.I := fun h ↦ by
      have hre := congrArg Complex.re h; norm_num at hre
    have h1_ne_negI : (1 : ℂ) ≠ -Complex.I := fun h ↦ by
      have hre := congrArg Complex.re h; norm_num at hre
    have hμ_inj : Function.Injective μ :=
      injective_fin3_of_ne
        (fun h ↦ h1_ne_I (mul_right_cancel₀ ha (by linear_combination h)))
        (fun h ↦ h1_ne_negI (mul_right_cancel₀ ha (by linear_combination h)))
        (fun h ↦ hI_ne_negI (mul_right_cancel₀ ha h))
    have hμ_norm : ∀ i : Fin 3, ‖μ i‖ = ‖a‖ := fun i ↦ by fin_cases i <;> simp [μ]
    have hdetN : ∀ z : ℂ,
        (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (compressMat e f A * C + C * compressMat e f A)).det =
          0 ↔ z = μ 0 ∨ z = μ 1 ∨ z = μ 2 := fun z ↦ by
      rw [hMA]
      have hid : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (Matrix.of ![![a, 0, 0], ![0, 0, 1], ![0, 0, 0]] * C +
            C * Matrix.of ![![a, 0, 0], ![0, 0, 1], ![0, 0, 0]])).det =
          (z - μ 0) * (z - μ 1) * (z - μ 2) := by
        rw [Matrix.det_fin_three]
        simp only [C, μ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
        norm_num; linear_combination (z - a) * a ^ 2 * Complex.I_sq
      rw [hid, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]; tauto
    refine ⟨B, hBrank_le, hAB_eq ▸ rank_embedVec_comp_le e G, ?_⟩
    rw [hAB_eq, ncard_peripheralSpectrum_embedVec_comp_eq_three e G hGN hμ_inj
      (norm_pos_iff.mpr ha) hμ_norm hdetN]
    norm_num
  · -- Form (iii): `compressMat e f A = ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]`
    let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    let ν : Fin 3 → ℂ := ![1, cubeRootUnity, cubeRootUnity ^ 2]
    have hν_det : ∀ i : Fin 3, (ν i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C).det = 0 := fun i ↦ by
      rw [Matrix.det_fin_three]
      fin_cases i <;> simp only [ν, C, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        smul_eq_mul] <;> norm_num
      · linear_combination cubeRootUnity_cubed
      · linear_combination (cubeRootUnity ^ 3 + 1) * cubeRootUnity_cubed
    obtain ⟨B, hBs, hBrank⟩ :=
      exists_blockOp_pow_eq_of_det_eq_zero hf hs C injective_one_cubeRootUnity hν_det
    have hBrank_le : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 := by
      rw [hBrank]; exact Nat.cast_le.mpr (Matrix.rank_le_card_height C)
    obtain ⟨G, hAB_eq, hGN⟩ := jordan_pow_blockOp_factor hf A B hs C hBs fun i _ ↦ hspan (e i)
    obtain ⟨μ, ρ, hρ, hμ_inj, hμ_norm, hμ_roots⟩ :=
      exists_cube_roots_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)
    have hdetN : ∀ z : ℂ,
        (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (compressMat e f A * C + C * compressMat e f A)).det =
          0 ↔ z = μ 0 ∨ z = μ 1 ∨ z = μ 2 := fun z ↦ by
      rw [hMA, ← hμ_roots z]
      have hid : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]] * C +
            C * Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]])).det = z ^ 3 - 2 := by
        rw [Matrix.det_fin_three]; simp [C]; ring
      rw [hid]
    refine ⟨B, hBrank_le, hAB_eq ▸ rank_embedVec_comp_le e G, ?_⟩
    rw [hAB_eq, ncard_peripheralSpectrum_embedVec_comp_eq_three e G hGN hμ_inj hρ hμ_norm hdetN]
    norm_num

private lemma exists_gt_two_jordan_pow_of_cyclic_three_frame {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {s : ℕ} (hs : 0 < s) {A : X →L[ℂ] X} {x : X}
    (hx : LinearIndependent ℂ ![x, A x, (A ^ 2) x]) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 ∧
      2 < (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard := by
  let e : Fin 3 → X := ![x, A x, (A ^ 2) x]
  obtain ⟨f, hf⟩ := exists_biorthogonal_strongDual (e := e) hx
  have he0 : A (e 0) = e 1 := rfl
  have he1 : A (e 1) = e 2 := by simp [e, sq]
  let c₁ : ℂ := f 0 (A (e 2))
  let c₂ : ℂ := f 1 (A (e 2))
  let c₃ : ℂ := f 2 (A (e 2))
  have hMA : compressMat e f A = Matrix.of ![![0, 0, c₁], ![1, 0, c₂], ![0, 1, c₃]] := by
    ext i j; rw [compressMat_apply]; fin_cases j
    · dsimp; rw [he0, hf i 1]; fin_cases i <;> simp
    · dsimp; rw [he1, hf i 2]; fin_cases i <;> simp
    · fin_cases i <;> rfl
  by_cases hc₁ : c₁ ≠ 0
  · let α : ℂ := -4 * c₂ / (3 * c₁)
    let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![α, 2, 0], ![0, 0, 0]]
    let ν : Fin 3 → ℂ := ![1, 2, 0]
    have hν_inj : Function.Injective ν :=
      injective_fin3_of_ne (by norm_num) (by norm_num) (by norm_num)
    have hν_det : ∀ i : Fin 3, (ν i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C).det = 0 := fun i ↦ by
      rw [Matrix.det_fin_three]; fin_cases i <;> simp [ν, C]
    obtain ⟨B, hBs, hBrank⟩ := exists_blockOp_pow_eq_of_det_eq_zero hf hs C hν_inj hν_det
    have hBrank_le : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 := by
      rw [hBrank]; exact Nat.cast_le.mpr (Matrix.rank_le_card_height C)
    have hrow2 : ∀ j : Fin 3, C 2 j = 0 := fun j ↦ by fin_cases j <;> rfl
    obtain ⟨G, hAB_eq, hGN⟩ :=
      jordan_pow_blockOp_factor_of_row_two_zero hf A B hs C hBs he0 he1 hrow2
    obtain ⟨μ, ρ, hρ, hμ_inj, hμ_norm, hμ_roots⟩ :=
      exists_cube_roots_of_ne_zero (mul_ne_zero (by norm_num : (6 : ℂ) ≠ 0) hc₁)
    have hα_rel : 3 * α * c₁ + 4 * c₂ = 0 := by
      dsimp only [α]
      have h3c₁ : (3 : ℂ) * c₁ ≠ 0 := mul_ne_zero (by norm_num) hc₁
      field_simp [h3c₁]; ring
    have hdetN : ∀ z : ℂ,
        (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (compressMat e f A * C + C * compressMat e f A)).det =
          0 ↔ z = μ 0 ∨ z = μ 1 ∨ z = μ 2 := fun z ↦ by
      rw [hMA, ← hμ_roots z]
      have hid : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (Matrix.of ![![0, 0, c₁], ![1, 0, c₂], ![0, 1, c₃]] * C +
            C * Matrix.of ![![0, 0, c₁], ![1, 0, c₂], ![0, 1, c₃]])).det = z ^ 3 - 6 * c₁ := by
        rw [Matrix.det_fin_three]
        simp only [C, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
        norm_num; linear_combination -z * hα_rel
      rw [hid]
    refine ⟨B, hBrank_le, hAB_eq ▸ rank_embedVec_comp_le e G, ?_⟩
    rw [hAB_eq, ncard_peripheralSpectrum_embedVec_comp_eq_three e G hGN hμ_inj hρ hμ_norm hdetN]
    norm_num
  · push Not at hc₁
    by_cases hc₂₃ : c₂ ≠ 0 ∨ c₃ ≠ 0
    · have hex_α : ∃ α : ℂ, α ≠ 0 ∧ α ^ 2 * c₂ + α * c₃ + 1 = 0 := by
        by_cases hc₂ : c₂ = 0
        · have hc₃ : c₃ ≠ 0 := hc₂₃.resolve_left (not_not.mpr hc₂)
          exact ⟨-c₃⁻¹, neg_ne_zero.mpr (inv_ne_zero hc₃), by
            rw [hc₂, mul_zero, zero_add, neg_mul, inv_mul_cancel₀ hc₃, neg_add_cancel]⟩
        · let Q : ℂ[X] := Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X + 1
          have hQ_deg : Q.degree ≠ 0 := by
            have hdeg2 : Q.degree = 2 := by dsimp only [Q]; compute_degree!
            rw [hdeg2]; norm_num
          obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root Q hQ_deg
          have hα_eq : α ^ 2 * c₂ + α * c₃ + 1 = 0 := by
            have heval : c₂ * α ^ 2 + c₃ * α + 1 = 0 := by simpa [Q] using hα_root
            linear_combination heval
          exact ⟨α, fun h0 ↦ by simp [h0] at hα_eq, hα_eq⟩
      obtain ⟨α, hα_ne, hα_eq⟩ := hex_α
      let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![α, 1, 0], ![0, -α, -1], ![0, 0, 0]]
      let ν : Fin 3 → ℂ := ![α, -α, 0]
      have hν_inj : Function.Injective ν :=
        injective_fin3_of_ne (fun h ↦ hα_ne (by linear_combination h / 2)) hα_ne
          (neg_ne_zero.mpr hα_ne)
      have hν_det : ∀ i : Fin 3, (ν i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C).det = 0 := fun i ↦ by
        rw [Matrix.det_fin_three]; fin_cases i <;> simp [ν, C]
      obtain ⟨B, hBs, hBrank⟩ := exists_blockOp_pow_eq_of_det_eq_zero hf hs C hν_inj hν_det
      have hBrank_le : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 := by
        rw [hBrank]; exact Nat.cast_le.mpr (Matrix.rank_le_card_height C)
      have hrow2 : ∀ j : Fin 3, C 2 j = 0 := fun j ↦ by fin_cases j <;> rfl
      obtain ⟨G, hAB_eq, hGN⟩ :=
        jordan_pow_blockOp_factor_of_row_two_zero hf A B hs C hBs he0 he1 hrow2
      obtain ⟨μ, ρ, hρ, hμ_inj, hμ_norm, hμ_roots⟩ :=
        exists_cube_roots_of_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0)
      have hdetN : ∀ z : ℂ,
          (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
              (compressMat e f A * C + C * compressMat e f A)).det = 0 ↔
            z = μ 0 ∨ z = μ 1 ∨ z = μ 2 := fun z ↦ by
        rw [hMA, ← hμ_roots z]
        have hid : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (Matrix.of ![![0, 0, c₁], ![1, 0, c₂], ![0, 1, c₃]] * C +
              C * Matrix.of ![![0, 0, c₁], ![1, 0, c₂], ![0, 1, c₃]])).det = z ^ 3 - 1 := by
          rw [Matrix.det_fin_three]
          simp only [C, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
            Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
          norm_num; linear_combination -(z - 1) * hα_eq
        rw [hid]
      refine ⟨B, hBrank_le, hAB_eq ▸ rank_embedVec_comp_le e G, ?_⟩
      rw [hAB_eq, ncard_peripheralSpectrum_embedVec_comp_eq_three e G hGN hμ_inj hρ hμ_norm hdetN]
      norm_num
    · push Not at hc₂₃; obtain ⟨hc₂, hc₃⟩ := hc₂₃
      let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![-1, 1, -1], ![2, 1, -1], ![0, 0, 0]]
      let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
      have hs3_sq : s3 ^ 2 = 3 := by dsimp only [s3]; norm_cast; exact Real.sq_sqrt (by norm_num)
      have hs3_ne : s3 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      let ν : Fin 3 → ℂ := ![s3, -s3, 0]
      have hν_inj : Function.Injective ν :=
        injective_fin3_of_ne (fun h ↦ hs3_ne (by linear_combination h / 2)) hs3_ne
          (neg_ne_zero.mpr hs3_ne)
      have hν_det : ∀ i : Fin 3, (ν i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C).det = 0 := fun i ↦ by
        rw [Matrix.det_fin_three]
        fin_cases i <;> simp only [ν, C, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          smul_eq_mul] <;> norm_num
        · linear_combination s3 * hs3_sq
        · linear_combination -s3 * hs3_sq
      obtain ⟨B, hBs, hBrank⟩ := exists_blockOp_pow_eq_of_det_eq_zero hf hs C hν_inj hν_det
      have hBrank_le : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 := by
        rw [hBrank]; exact Nat.cast_le.mpr (Matrix.rank_le_card_height C)
      have hrow2 : ∀ j : Fin 3, C 2 j = 0 := fun j ↦ by fin_cases j <;> rfl
      obtain ⟨G, hAB_eq, hGN⟩ :=
        jordan_pow_blockOp_factor_of_row_two_zero hf A B hs C hBs he0 he1 hrow2
      obtain ⟨μ, ρ, hρ, hμ_inj, hμ_norm, hμ_roots⟩ :=
        exists_cube_roots_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0)
      have hdetN : ∀ z : ℂ,
          (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
              (compressMat e f A * C + C * compressMat e f A)).det = 0 ↔
            z = μ 0 ∨ z = μ 1 ∨ z = μ 2 := fun z ↦ by
        rw [hMA, hc₁, hc₂, hc₃, ← hμ_roots z]
        have hid : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]] * C +
              C * Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]])).det = z ^ 3 - 3 := by
          rw [Matrix.det_fin_three]; simp [C]; ring
        rw [hid]
      refine ⟨B, hBrank_le, hAB_eq ▸ rank_embedVec_comp_le e G, ?_⟩
      rw [hAB_eq, ncard_peripheralSpectrum_embedVec_comp_eq_three e G hGN hμ_inj hρ hμ_norm hdetN]
      norm_num

/-! ### 3. Locally Algebraic Case and Characterization of Rank-One Operators (`A ^ 2 ≠ 0`) -/

private lemma exists_nat_eq_of_lt_nat {κ : Cardinal} (n : ℕ) (h : κ < (n : Cardinal)) :
    ∃ m : ℕ, m < n ∧ κ = m := by
  have hfin : κ < Cardinal.aleph0 := h.trans (Cardinal.natCast_lt_aleph0)
  refine ⟨Cardinal.toNat κ, ?_, (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm⟩
  have hcast : ((Cardinal.toNat κ : ℕ) : Cardinal) < (n : Cardinal) := by
    rwa [Cardinal.cast_toNat_of_lt_aleph0 hfin]
  exact Nat.cast_lt.mp hcast

private lemma one_le_rank_of_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →L[ℂ] X} (hA : A ≠ 0) :
    (1 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := by
  have hex : ∃ x : X, A x ≠ 0 := by
    by_contra! hall; exact hA (ContinuousLinearMap.ext hall)
  obtain ⟨x, hx⟩ := hex
  have hli_range : LinearIndependent ℂ
      (fun _ : Fin 1 ↦ (⟨A x, ⟨x, rfl⟩⟩ : LinearMap.range (A : X →ₗ[ℂ] X))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i; fin_cases i
    exact (smul_eq_zero.mp (by simpa using congrArg Subtype.val hc)).resolve_right hx
  simpa using hli_range.cardinal_lift_le_rank

private lemma exists_linearIndependent_submodule {X : Type*} [AddCommGroup X] [Module ℂ X]
    (m : ℕ) {S : Submodule ℂ X} (hrank : (m : Cardinal) ≤ Module.rank ℂ S) :
    ∃ v : Fin m → X, (∀ i : Fin m, v i ∈ S) ∧ LinearIndependent ℂ v := by
  obtain ⟨s, hs_card, hs_lin⟩ :=
    exists_finset_linearIndependent_of_le_rank (R := ℂ) (M := S) hrank
  let eqv : Fin m ≃ s := (s.equivFinOfCardEq hs_card).symm
  let u : Fin m → S := fun i ↦ (eqv i : S)
  have hu_lin : LinearIndependent ℂ u := by
    simpa [u, Function.comp_def] using hs_lin.comp eqv eqv.injective
  exact ⟨fun i ↦ (u i : X), fun i ↦ (u i).2, hu_lin.map' S.subtype S.ker_subtype⟩

private lemma exists_gt_two_jordan_pow_of_invariant_upperTriangular {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {s : ℕ} (hs : 0 < s) {A : X →L[ℂ] X}
    {e : Fin 3 → X} (he : LinearIndependent ℂ e)
    (hspan : ∀ i : Fin 3, A (e i) ∈ Submodule.span ℂ (Set.range e))
    {f : Fin 3 → StrongDual ℂ X} (hf : ∀ i j, f i (e j) = if i = j then 1 else 0)
    (htri : (compressMat e f A).IsUpperTriangular)
    (hdiag : ∀ i : Fin 3, compressMat e f A i i ≠ 0) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 ∧
      2 < (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard := by
  let _ := he
  let d : Fin 3 → ℂ := fun i ↦ compressMat e f A i i
  let c : Fin 3 → ℂ := ![1, (d 0 / d 1) * cubeRootUnity, (d 0 / d 2) * cubeRootUnity ^ 2]
  have hex_root : ∀ i : Fin 3, ∃ z : ℂ, z ^ s = c i := fun i ↦ by
    have hdeg : (Polynomial.X ^ s - Polynomial.C (c i)).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hs (c i)]; exact_mod_cast hs.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ s - Polynomial.C (c i)) hdeg
    exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩
  choose b hb using hex_root
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal b
  let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal c
  let B : X →L[ℂ] X := blockOp e f M
  have hMs : M ^ s = C := by rw [Matrix.diagonal_pow]; congr 1; exact funext hb
  have hBs : B ^ s = blockOp e f C := by rw [← blockOp_pow hf M hs, hMs]
  obtain ⟨G, hAB_eq, hGN⟩ := jordan_pow_blockOp_factor hf A B hs C hBs fun i _ ↦ hspan i
  let N : Matrix (Fin 3) (Fin 3) ℂ := compressMat e f A * C + C * compressMat e f A
  have hN_tri : N.IsUpperTriangular := fun i j hij ↦ by
    have hMA_ij : compressMat e f A i j = 0 := htri hij
    simp only [N, C, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hMA_ij, zero_mul,
      mul_zero, add_zero]
  have h2d0 : 2 * d 0 ≠ 0 := mul_ne_zero two_ne_zero (hdiag 0)
  let μ : Fin 3 → ℂ := ![2 * d 0, 2 * d 0 * cubeRootUnity, 2 * d 0 * cubeRootUnity ^ 2]
  have hμ_inj : Function.Injective μ := injective_mul_one_cubeRootUnity h2d0
  have hμ_norm : ∀ i : Fin 3, ‖μ i‖ = ‖2 * d 0‖ := fun i ↦ by
    fin_cases i <;> simp [μ, norm_cubeRootUnity]
  have hN_diag : ∀ i : Fin 3, N i i = μ i := fun i ↦ by
    have hval : N i i = 2 * d i * c i := by
      simp only [N, C, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, d]; ring
    rw [hval]; fin_cases i
    · simp [c, μ]
    · change 2 * d 1 * (d 0 / d 1 * cubeRootUnity) = 2 * d 0 * cubeRootUnity
      have hd1 : d 1 ≠ 0 := hdiag 1; field_simp [hd1]
    · change 2 * d 2 * (d 0 / d 2 * cubeRootUnity ^ 2) = 2 * d 0 * cubeRootUnity ^ 2
      have hd2 : d 2 ≠ 0 := hdiag 2; field_simp [hd2]
  have hdetN : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det = 0 ↔
      z = μ 0 ∨ z = μ 1 ∨ z = μ 2 := fun z ↦ by
    have hsub_tri : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).IsUpperTriangular :=
      fun i j hij ↦ by
        have hij' : i ≠ j := ne_of_gt hij
        simp [Matrix.sub_apply, Matrix.smul_apply, hij', hN_tri hij]
    rw [Matrix.det_of_isUpperTriangular hsub_tri, Fin.prod_univ_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      hN_diag, mul_eq_zero, sub_eq_zero]
    tauto
  refine ⟨B, rank_blockOp_le e f M, hAB_eq ▸ rank_embedVec_comp_le e G, ?_⟩
  rw [hAB_eq,
    ncard_peripheralSpectrum_embedVec_comp_eq_three e G hGN hμ_inj (norm_pos_iff.mpr h2d0)
      hμ_norm hdetN]
  norm_num

private lemma exists_diag_three_frame_of_eigen {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {s : ℕ} (hs : 0 < s) {A : X →L[ℂ] X}
    {e : Fin 3 → X} (he : LinearIndependent ℂ e)
    {d : Fin 3 → ℂ} (hd_ne : ∀ i : Fin 3, d i ≠ 0)
    (heig : ∀ i : Fin 3, A (e i) = d i • e i) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 ∧
      2 < (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard := by
  obtain ⟨f, hf⟩ := exists_biorthogonal_strongDual he
  have hspan : ∀ i : Fin 3, A (e i) ∈ Submodule.span ℂ (Set.range e) := fun i ↦ by
    rw [heig i]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hMA : compressMat e f A = Matrix.diagonal d := by
    ext i j; rw [compressMat_apply, heig j, map_smul, hf i j, smul_eq_mul, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; ring
    · simp
  exact exists_gt_two_jordan_pow_of_invariant_upperTriangular hs he hspan hf
    (by rw [hMA]; exact fun i j hij ↦ Matrix.diagonal_apply_ne' d hij.ne)
    (fun i ↦ by rw [hMA, Matrix.diagonal_apply_eq]; exact hd_ne i)

private lemma exists_gt_two_jordan_pow_of_locally_algebraic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {s : ℕ} (hs : 0 < s) (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X}
    (hA2 : A ^ 2 ≠ 0) (hrank : 3 ≤ LinearMap.rank (A : X →ₗ[ℂ] X))
    (hdep : ∀ x : X, ¬ LinearIndependent ℂ ![x, A x, (A ^ 2) x]) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 ∧
      2 < (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard := by
  obtain ⟨α, β, γ, hαβγ, hquad⟩ := exists_quadratic_eq_zero_of_forall_not_linearIndependent hdep
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun hβ0 ↦ by
      have hγ : γ ≠ 0 := by tauto
      have h10 : γ • (1 : X →L[ℂ] X) = 0 := by simpa [hα, hβ0] using hquad
      have hid0 : (1 : X →L[ℂ] X) = 0 := (smul_eq_zero.mp h10).resolve_left hγ
      exact hA2 (by rw [← mul_one (A ^ 2), hid0, mul_zero])
    let c : ℂ := -β⁻¹ * γ
    have hAc : A = c • (1 : X →L[ℂ] X) := by
      have hsmul := congrArg (β⁻¹ • ·) hquad
      simp only [hα, zero_smul, zero_add, smul_add, smul_smul, inv_mul_cancel₀ hβ, one_smul,
        smul_zero] at hsmul
      dsimp only [c]
      calc
        A = (A + (β⁻¹ * γ) • (1 : X →L[ℂ] X)) - (β⁻¹ * γ) • (1 : X →L[ℂ] X) := by abel
        _ = (-β⁻¹ * γ) • (1 : X →L[ℂ] X) := by rw [hsmul, zero_sub, ← neg_smul, neg_mul]
    have hc_ne : c ≠ 0 := fun hc0 ↦ hA2 (by simp [hAc, hc0])
    obtain ⟨e, _, he_li⟩ := exists_linearIndependent_submodule 3
      (by simpa using hX : (3 : Cardinal) ≤ Module.rank ℂ (⊤ : Submodule ℂ X))
    exact exists_diag_three_frame_of_eigen hs he_li (fun _ ↦ hc_ne) fun i ↦ by simp [hAc]
  · let p : ℂ := α⁻¹ * β
    let q : ℂ := α⁻¹ * γ
    have hmonic : A ^ 2 + p • A + q • (1 : X →L[ℂ] X) = 0 := by
      simpa [p, q, smul_add, smul_smul, inv_mul_cancel₀ hα, add_assoc] using
        congrArg (α⁻¹ • ·) hquad
    obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare (p ^ 2 - 4 * q)
    let a : ℂ := (-p + δ) / 2
    let b : ℂ := (-p - δ) / 2
    have hab_sum : -(a + b) = p := by dsimp only [a, b]; ring
    have hab_mul : a * b = q := by dsimp only [a, b]; linear_combination hδ / 4
    have hfac : (A - a • (1 : X →L[ℂ] X)) * (A - b • (1 : X →L[ℂ] X)) = 0 := by
      ext x
      have hx0 := DFunLike.congr_fun hmonic x
      simp only [add_apply, smul_apply, one_apply_eq_self, zero_apply, sq, mul_apply_eq_comp]
        at hx0
      change A (A x - b • x) - a • (A x - b • x) = 0
      rw [← hab_sum, ← hab_mul] at hx0
      calc
        A (A x - b • x) - a • (A x - b • x)
            = A (A x) + -(a + b) • A x + (a * b) • x := by
              rw [map_sub, map_smul, smul_sub, ← mul_smul, neg_add_rev, add_smul, neg_smul,
                neg_smul]
              abel
        _ = 0 := hx0
    by_cases hab : a = b
    · have hfac_aa : (A - a • (1 : X →L[ℂ] X)) * (A - a • (1 : X →L[ℂ] X)) = 0 := by
        rwa [← hab] at hfac
      have ha_ne : a ≠ 0 := fun ha0 ↦ hA2 (by rw [sq]; simpa [ha0] using hfac_aa)
      let N : X →L[ℂ] X := A - a • (1 : X →L[ℂ] X)
      have hNN : N * N = 0 := hfac_aa
      by_cases hN0 : N = 0
      · have hAa : A = a • (1 : X →L[ℂ] X) := sub_eq_zero.mp hN0
        obtain ⟨e, _, he_li⟩ := exists_linearIndependent_submodule 3
          (by simpa using hX : (3 : Cardinal) ≤ Module.rank ℂ (⊤ : Submodule ℂ X))
        exact exists_diag_three_frame_of_eigen hs he_li (fun _ ↦ ha_ne) fun i ↦ by simp [hAa]
      · have hex_u : ∃ u : X, N u ≠ 0 := by
          by_contra! hall; exact hN0 (ContinuousLinearMap.ext hall)
        obtain ⟨u, hNu_ne⟩ := hex_u
        let K : Submodule ℂ X := LinearMap.ker (N : X →ₗ[ℂ] X)
        have hNu_mem : N u ∈ K := DFunLike.congr_fun hNN u
        have hrange_le : LinearMap.range (N : X →ₗ[ℂ] X) ≤ K := by
          rintro _ ⟨z, rfl⟩; exact DFunLike.congr_fun hNN z
        have hK_rank : (2 : Cardinal) ≤ Module.rank ℂ K := by
          have hrn := LinearMap.rank_range_add_rank_ker (N : X →ₗ[ℂ] X)
          have hle_rn := Submodule.rank_mono hrange_le
          by_contra! hlt2
          obtain ⟨m, hm_lt, hm_eq⟩ := exists_nat_eq_of_lt_nat 2 hlt2
          have hle1 : Module.rank ℂ K ≤ 1 := by
            rw [hm_eq]; exact_mod_cast Nat.le_of_lt_succ hm_lt
          have hsum_le : Module.rank ℂ X ≤ 2 := by
            calc
              Module.rank ℂ X = LinearMap.rank (N : X →ₗ[ℂ] X) + Module.rank ℂ K := hrn.symm
              _ ≤ 1 + 1 := add_le_add (hle_rn.trans hle1) hle1
              _ = 2 := by norm_num
          have h32 : (3 : Cardinal) ≤ 2 := hX.trans hsum_le
          norm_cast at h32
        have hex_w : ∃ w ∈ K, w ∉ Submodule.span ℂ ({N u} : Set X) := by
          by_contra! hsub
          have hK_le1 : Module.rank ℂ K ≤ 1 :=
            (Submodule.rank_mono hsub).trans ((rank_span_le {N u}).trans (by simp))
          have h21 : (2 : Cardinal) ≤ 1 := hK_rank.trans hK_le1
          norm_cast at h21
        obtain ⟨w, hwK, hw_not_span⟩ := hex_w
        have hNw : N w = 0 := hwK
        have hNNu : N (N u) = 0 := hNu_mem
        let e : Fin 3 → X := ![N u, w, u]
        have he_li : LinearIndependent ℂ e := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hc3 : c 0 • N u + c 1 • w + c 2 • u = 0 := by simpa [Fin.sum_univ_three, e] using hc
          have hN_app : N (c 0 • N u + c 1 • w + c 2 • u) = 0 := by rw [hc3, map_zero]
          simp only [map_add, map_smul, hNNu, hNw, smul_zero, zero_add] at hN_app
          have hc2 : c 2 = 0 := (smul_eq_zero.mp hN_app).resolve_right hNu_ne
          have hc01 : c 0 • N u + c 1 • w = 0 := by simpa [hc2] using hc3
          have hc1 : c 1 = 0 := by
            by_contra hc1_ne; apply hw_not_span; rw [Submodule.mem_span_singleton]
            refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
            have hsmul := congrArg ((c 1)⁻¹ • ·) hc01
            simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hc1_ne, one_smul] at hsmul
            calc
              (-(c 1)⁻¹ * c 0) • N u = -(((c 1)⁻¹ * c 0) • N u + w) + w := by
                rw [neg_add, ← neg_smul, neg_mul]; abel
              _ = w := by rw [hsmul, neg_zero, zero_add]
          have hc0 : c 0 = 0 :=
            (smul_eq_zero.mp (by simpa [hc1] using hc01)).resolve_right hNu_ne
          intro i; fin_cases i <;> assumption
        obtain ⟨f, hf⟩ := exists_biorthogonal_strongDual he_li
        have hAe0 : A (e 0) = a • e 0 := sub_eq_zero.mp (by simpa [e, N] using hNNu)
        have hAe1 : A (e 1) = a • e 1 := sub_eq_zero.mp (by simpa [e, N] using hNw)
        have hAe2 : A (e 2) = e 0 + a • e 2 := by change A u = (A u - a • u) + a • u; abel
        have hspan : ∀ i : Fin 3, A (e i) ∈ Submodule.span ℂ (Set.range e) := fun i ↦ by
          fin_cases i
          · dsimp; rw [hAe0]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
          · dsimp; rw [hAe1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
          · dsimp; rw [hAe2]
            exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
        have hMA : compressMat e f A = Matrix.of ![![a, 0, 1], ![0, a, 0], ![0, 0, a]] := by
          ext i j; rw [compressMat_apply]; fin_cases j
          · dsimp; rw [hAe0, map_smul, hf i 0]; fin_cases i <;> simp
          · dsimp; rw [hAe1, map_smul, hf i 1]; fin_cases i <;> simp
          · dsimp; rw [hAe2, map_add, map_smul, hf i 0, hf i 2]; fin_cases i <;> simp
        refine exists_gt_two_jordan_pow_of_invariant_upperTriangular hs he_li hspan hf ?_ ?_
        · rw [hMA]; intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · intro i; rw [hMA]; fin_cases i <;> exact ha_ne
    · by_cases hb0 : b = 0
      · have ha_ne : a ≠ 0 := fun ha0 ↦ hab (ha0.trans hb0.symm)
        obtain ⟨e, he_mem, he_li⟩ := exists_linearIndependent_submodule 3 hrank
        refine exists_diag_three_frame_of_eigen hs he_li (fun _ ↦ ha_ne) fun i ↦ ?_
        obtain ⟨z, hz⟩ := he_mem i
        have h0 : ((A - a • (1 : X →L[ℂ] X)) * A) z = 0 := by
          simpa [hb0] using DFunLike.congr_fun hfac z
        change A (e i) = a • e i; rw [← hz]
        exact sub_eq_zero.mp (by simpa [mul_apply_eq_comp] using h0)
      · by_cases ha0 : a = 0
        · obtain ⟨e, he_mem, he_li⟩ := exists_linearIndependent_submodule 3 hrank
          refine exists_diag_three_frame_of_eigen hs he_li (fun _ ↦ hb0) fun i ↦ ?_
          obtain ⟨z, hz⟩ := he_mem i
          have hcomm : (A - b • (1 : X →L[ℂ] X)) * A = A * (A - b • (1 : X →L[ℂ] X)) := by
            ext u; simp [mul_apply_eq_comp, sub_apply, map_sub, map_smul]
          have h0 : ((A - b • (1 : X →L[ℂ] X)) * A) z = 0 := by
            rw [hcomm]; simpa [ha0] using DFunLike.congr_fun hfac z
          change A (e i) = b • e i; rw [← hz]
          exact sub_eq_zero.mp (by simpa [mul_apply_eq_comp] using h0)
        · let Ka : Submodule ℂ X := LinearMap.ker ((A - a • (1 : X →L[ℂ] X)) : X →ₗ[ℂ] X)
          let Kb : Submodule ℂ X := LinearMap.ker ((A - b • (1 : X →L[ℂ] X)) : X →ₗ[ℂ] X)
          have hAa_ker : ∀ u ∈ Ka, A u = a • u := fun u hu ↦ by
            have hu' : (A - a • (1 : X →L[ℂ] X)) u = 0 := hu
            exact sub_eq_zero.mp (by simpa using hu')
          have hAb_ker : ∀ v ∈ Kb, A v = b • v := fun v hv ↦ by
            have hv' : (A - b • (1 : X →L[ℂ] X)) v = 0 := hv
            exact sub_eq_zero.mp (by simpa using hv')
          have hdisj : Disjoint Ka Kb := by
            rw [Submodule.disjoint_def]; intro u hua hub
            have hdiff : (a - b) • u = 0 := by
              rw [sub_smul, ← hAa_ker u hua, ← hAb_ker u hub, sub_self]
            exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hab)
          have hcoprod_surj : Function.Surjective (Ka.subtype.coprod Kb.subtype) := fun x ↦ by
            let u : X := (a - b)⁻¹ • (A x - b • x)
            let v : X := (b - a)⁻¹ • (A x - a • x)
            have huKa : u ∈ Ka := by
              change (A - a • (1 : X →L[ℂ] X)) ((a - b)⁻¹ • (A x - b • x)) = 0
              rw [map_smul]
              have hfx : (A - a • (1 : X →L[ℂ] X)) (A x - b • x) = 0 := DFunLike.congr_fun hfac x
              rw [hfx, smul_zero]
            have hvKb : v ∈ Kb := by
              change (A - b • (1 : X →L[ℂ] X)) ((b - a)⁻¹ • (A x - a • x)) = 0
              rw [map_smul]
              have hcomm : (A - b • (1 : X →L[ℂ] X)) * (A - a • (1 : X →L[ℂ] X)) =
                  (A - a • (1 : X →L[ℂ] X)) * (A - b • (1 : X →L[ℂ] X)) := by
                ext z
                change A (A z - a • z) - b • (A z - a • z) = A (A z - b • z) - a • (A z - b • z)
                rw [map_sub, map_smul, smul_sub, map_sub, map_smul, smul_sub, smul_comm a b z]
                abel
              have hfx : (A - b • (1 : X →L[ℂ] X)) (A x - a • x) = 0 := by
                change ((A - b • (1 : X →L[ℂ] X)) * (A - a • (1 : X →L[ℂ] X))) x = 0
                rw [hcomm]; exact DFunLike.congr_fun hfac x
              rw [hfx, smul_zero]
            refine ⟨(⟨u, huKa⟩, ⟨v, hvKb⟩), ?_⟩
            change u + v = x
            have hba : (b - a)⁻¹ = -(a - b)⁻¹ := by rw [← neg_sub a b, inv_neg]
            dsimp only [u, v]
            rw [hba, smul_sub, smul_sub, neg_smul, neg_smul]
            have h1 : (a - b)⁻¹ • A x - (a - b)⁻¹ • (b • x) +
                (-((a - b)⁻¹ • A x) - -((a - b)⁻¹ • (a • x))) = ((a - b)⁻¹ * (a - b)) • x := by
              rw [mul_sub, sub_smul, mul_smul, mul_smul]; abel
            rw [h1, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul]
          have hrank_sum : (3 : Cardinal) ≤ Module.rank ℂ Ka + Module.rank ℂ Kb := by
            calc
              (3 : Cardinal) ≤ Module.rank ℂ X := hX
              _ = LinearMap.rank (Ka.subtype.coprod Kb.subtype) :=
                (rank_range_of_surjective _ hcoprod_surj).symm
              _ ≤ Module.rank ℂ (Ka × Kb) := LinearMap.rank_le_domain _
              _ = Module.rank ℂ Ka + Module.rank ℂ Kb := by
                simp [rank_prod (R := ℂ) (M := Ka) (M' := Kb)]
          by_cases hKa3 : (3 : Cardinal) ≤ Module.rank ℂ Ka
          · obtain ⟨e, he_mem, he_li⟩ := exists_linearIndependent_submodule 3 hKa3
            exact exists_diag_three_frame_of_eigen hs he_li (fun _ ↦ ha0)
              fun i ↦ hAa_ker (e i) (he_mem i)
          · by_cases hKb3 : (3 : Cardinal) ≤ Module.rank ℂ Kb
            · obtain ⟨e, he_mem, he_li⟩ := exists_linearIndependent_submodule 3 hKb3
              exact exists_diag_three_frame_of_eigen hs he_li (fun _ ↦ hb0)
                fun i ↦ hAb_ker (e i) (he_mem i)
            · push Not at hKa3 hKb3
              obtain ⟨ma, hma_lt, hma_eq⟩ := exists_nat_eq_of_lt_nat 3 hKa3
              obtain ⟨mb, hmb_lt, hmb_eq⟩ := exists_nat_eq_of_lt_nat 3 hKb3
              have hm_sum : 3 ≤ ma + mb := by
                rw [hma_eq, hmb_eq] at hrank_sum; exact_mod_cast hrank_sum
              have hpair_cases : (2 ≤ ma ∧ 1 ≤ mb) ∨ (1 ≤ ma ∧ 2 ≤ mb) := by omega
              have htwo_one : ∀ (U V : Submodule ℂ X) (cu cv : ℂ),
                  cu ≠ 0 → cv ≠ 0 → Disjoint U V →
                  (∀ u ∈ U, A u = cu • u) → (∀ v ∈ V, A v = cv • v) →
                  (2 : Cardinal) ≤ Module.rank ℂ U → (1 : Cardinal) ≤ Module.rank ℂ V →
                  ∃ B : X →L[ℂ] X,
                    LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
                    LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 ∧
                    2 < (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard := by
                intro U V cu cv hcu hcv hUV hAU hAV hU2 hV1
                obtain ⟨u, hu_mem, hu_li⟩ := exists_linearIndependent_submodule 2 hU2
                obtain ⟨v, hv_mem, hv_li⟩ := exists_linearIndependent_submodule 1 hV1
                have hv0_ne : v 0 ≠ 0 := hv_li.ne_zero 0
                let e : Fin 3 → X := ![u 0, u 1, v 0]
                have he_li : LinearIndependent ℂ e := by
                  rw [Fintype.linearIndependent_iff]; intro c hc
                  have hc3 : c 0 • u 0 + c 1 • u 1 + c 2 • v 0 = 0 := by
                    simpa [Fin.sum_univ_three, e] using hc
                  have hmemU : (-c 2) • v 0 ∈ U := by
                    have h1 : (-c 2) • v 0 = c 0 • u 0 + c 1 • u 1 := by
                      calc
                        (-c 2) • v 0 = (c 0 • u 0 + c 1 • u 1) -
                            (c 0 • u 0 + c 1 • u 1 + c 2 • v 0) := by rw [neg_smul]; abel
                        _ = c 0 • u 0 + c 1 • u 1 := by rw [hc3, sub_zero]
                    rw [h1]
                    exact U.add_mem (U.smul_mem _ (hu_mem 0)) (U.smul_mem _ (hu_mem 1))
                  have hv_zero : (-c 2) • v 0 = 0 :=
                    Submodule.disjoint_def.mp hUV _ hmemU (V.smul_mem _ (hv_mem 0))
                  have hc2 : c 2 = 0 :=
                    neg_eq_zero.mp ((smul_eq_zero.mp hv_zero).resolve_right hv0_ne)
                  have hc01 := Fintype.linearIndependent_iff.mp hu_li ![c 0, c 1]
                    (by simpa [Fin.sum_univ_two, hc2] using hc3)
                  intro i; fin_cases i
                  · exact hc01 0
                  · exact hc01 1
                  · exact hc2
                refine exists_diag_three_frame_of_eigen (d := ![cu, cu, cv]) hs he_li
                  (fun i ↦ by fin_cases i <;> assumption) fun i ↦ ?_
                fin_cases i
                · exact hAU (u 0) (hu_mem 0)
                · exact hAU (u 1) (hu_mem 1)
                · exact hAV (v 0) (hv_mem 0)
              rcases hpair_cases with ⟨hma2, hmb1⟩ | ⟨hma1, hmb2⟩
              · exact htwo_one Ka Kb a b ha0 hb0 hdisj hAa_ker hAb_ker
                  (by rw [hma_eq]; exact_mod_cast hma2) (by rw [hmb_eq]; exact_mod_cast hmb1)
              · exact htwo_one Kb Ka b a hb0 ha0 hdisj.symm hAb_ker hAa_ker
                  (by rw [hmb_eq]; exact_mod_cast hmb2) (by rw [hma_eq]; exact_mod_cast hma1)

/-- If `A` is a bounded operator on a complex Banach space `X` of dimension at least `3` satisfying
`A ^ 2 ≠ 0` and `2 ≤ LinearMap.rank A`, then for every `0 < s` there exists a bounded operator `B`
with `LinearMap.rank B ≤ 3` and `LinearMap.rank (A * B ^ s + B ^ s * A) ≤ 3` whose peripheral
spectrum `σ_π(A * B ^ s + B ^ s * A)` contains more than two elements. -/
theorem exists_rank_le_three_gt_two_peripheralSpectrum_jordan_pow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {s : ℕ} (hs : 0 < s) (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X}
    (hA2 : A ^ 2 ≠ 0) (hrank : 2 ≤ LinearMap.rank (A : X →ₗ[ℂ] X)) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 ∧
      2 < (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard := by
  by_cases hr2 : LinearMap.rank (A : X →ₗ[ℂ] X) = 2
  · exact exists_gt_two_jordan_pow_of_rank_eq_two hs hX hA2 hr2
  · have hlt2 : (2 : Cardinal) < LinearMap.rank (A : X →ₗ[ℂ] X) :=
      lt_of_le_of_ne hrank (Ne.symm hr2)
    have hr3 : (3 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := by
      by_contra! hlt3
      obtain ⟨m, hm_lt, hm_eq⟩ := exists_nat_eq_of_lt_nat 3 hlt3
      rw [hm_eq] at hlt2 hr2; norm_cast at hlt2 hr2; omega
    by_cases hcyc : ∃ x : X, LinearIndependent ℂ ![x, A x, (A ^ 2) x]
    · obtain ⟨x, hx⟩ := hcyc
      exact exists_gt_two_jordan_pow_of_cyclic_three_frame hs hx
    · push Not at hcyc
      exact exists_gt_two_jordan_pow_of_locally_algebraic hs hX hA2 hr3 hcyc

/-- Peripheral-spectrum characterization of rank-one operators with nonzero square on a complex
Banach space `X` of dimension at least `3`: for `0 < s` and `A ^ 2 ≠ 0`, `A` has rank `1` if and
only if `σ_π(A * B ^ s + B ^ s * A)` has at most two elements for every bounded operator `B`
(equivalently, whenever `LinearMap.rank B ≤ 3` and `LinearMap.rank (A * B ^ s + B ^ s * A) ≤ 3`). -/
theorem tfae_rank_eq_one_jordan_pow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {s : ℕ} (hs : 0 < s) (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X} (hA2 : A ^ 2 ≠ 0) :
    [LinearMap.rank (A : X →ₗ[ℂ] X) = 1,
      ∀ B : X →L[ℂ] X,
        (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard ≤ 2,
      ∀ B : X →L[ℂ] X,
        LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 →
        LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 →
        (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard ≤ 2].TFAE := by
  tfae_have 1 → 2 := by
    intro hr1 B
    simpa [pow_zero, one_mul, mul_one] using ncard_peripheralSpectrum_pow_jordan_le_two hr1.le B 0 s
  tfae_have 2 → 3 := fun h B _ _ ↦ h B
  tfae_have 3 → 1 := by
    intro h3; by_contra hr_ne1
    have hA_ne0 : A ≠ 0 := fun h0 ↦ hA2 (by simp [h0])
    have hr_ge1 : (1 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := one_le_rank_of_ne_zero hA_ne0
    have hr_ge2 : (2 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := by
      by_contra! hlt2
      obtain ⟨m, hm_lt, hm_eq⟩ := exists_nat_eq_of_lt_nat 2 hlt2
      rw [hm_eq] at hr_ge1 hr_ne1; norm_cast at hr_ge1 hr_ne1; omega
    obtain ⟨B, hBr, hABr, hgt⟩ :=
      exists_rank_le_three_gt_two_peripheralSpectrum_jordan_pow hs hX hA2 hr_ge2
    exact (not_le_of_gt hgt) (h3 B hBr hABr)
  tfae_finish

/-! ### 4. Square-Zero Rank-Two Characterization and Positive-`r` Sharpness Counterexample -/

private lemma ncard_peripheralSpectrum_le_two_of_rank_two_sq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X}
    (hrank : LinearMap.rank (A : X →ₗ[ℂ] X) = 2) (hA2 : A ^ 2 = 0) (T : X →L[ℂ] X) :
    (peripheralSpectrum (A * T + T * A)).ncard ≤ 2 := by
  obtain ⟨M, hspec⟩ := nonzero_mem_spectrum_jordan_of_rank_two_sq_eq_zero hX hrank
    (by rwa [← sq]) T
  let c : ℂ := (M 0 0 + M 1 1) / 2
  obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (c ^ 2 - M.det)
  by_cases h0 : (0 : ℂ) ∈ peripheralSpectrum (A * T + T * A)
  · have hsr0 : spectralRadius ℂ (A * T + T * A) = 0 := by
      have h0p := (mem_peripheralSpectrum_iff.mp h0).2
      simpa using h0p.symm
    have hsub : peripheralSpectrum (A * T + T * A) ⊆ ({0} : Set ℂ) := fun z hz ↦ by
      have hzp := (mem_peripheralSpectrum_iff.mp hz).2
      rw [hsr0, ENNReal.coe_eq_zero, nnNorm_eq_zero] at hzp
      exact Set.mem_singleton_iff.mpr hzp
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (by simp)
  · have hsub : peripheralSpectrum (A * T + T * A) ⊆ ({c + w, c - w} : Set ℂ) := fun z hz ↦ by
      have hz_ne : z ≠ 0 := fun hz0 ↦ h0 (hz0 ▸ hz)
      have hzM : z ∈ spectrum ℂ M := (hspec z hz_ne).mp (mem_peripheralSpectrum_iff.mp hz).1
      have hdet0 : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det = 0 :=
        (mem_spectrum_matrix_iff_det_eq_zero M z).mp hzM
      have hfac : (z - (c + w)) * (z - (c - w)) = 0 := by
        have hid : (z - (c + w)) * (z - (c - w)) =
            (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue,
            ↓reduceIte, smul_eq_mul, mul_one]
          have h01 : ((0 : Fin 2) = (1 : Fin 2)) ↔ False := by decide
          have h10 : ((1 : Fin 2) = (0 : Fin 2)) ↔ False := by decide
          simp only [h01, h10, ↓reduceIte, mul_zero, zero_sub]
          dsimp only [c]
          rw [Matrix.det_fin_two] at hw
          linear_combination hw
        rw [hid, hdet0]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    have hfin : ({c + w, c - w} : Set ℂ).Finite := (Set.finite_singleton _).insert _
    exact (Set.ncard_le_ncard hsub hfin).trans
      ((Set.ncard_insert_le _ _).trans (by simp))

private def upperRow6 (v : Fin 3 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j : Fin 6 ↦
    if hi : i.val < 3 then
      if j.val = i.val ∨ j.val = i.val + 3 then v ⟨i.val, hi⟩ else 0
    else 0

private lemma upperRow6_mul (u v : Fin 3 → ℂ) :
    upperRow6 u * upperRow6 v = upperRow6 (u * v) := by
  ext i j; simp only [Matrix.mul_apply, upperRow6, Matrix.of_apply, Pi.mul_apply]
  by_cases hi : i.val < 3
  · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
    · simp only [hi, ↓reduceDIte, true_or, ↓reduceIte]
      split_ifs <;> simp
    · intro l _ hli
      have hne_val : l.val ≠ i.val := fun hv ↦ hli (Fin.ext hv)
      simp only [hi, ↓reduceDIte]
      split_ifs with h1 h2 h3
      · exfalso; rcases h1 with h1 | h1 <;> omega
      · simp
      · simp
      · simp
      · simp
      · simp
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · simp [hi]

private lemma upperRow6_pow (v : Fin 3 → ℂ) {s : ℕ} (hs : 0 < s) :
    (upperRow6 v) ^ s = upperRow6 (fun i ↦ v i ^ s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih (Nat.succ_pos k), upperRow6_mul]
    ext i j; rfl

private lemma exists_gt_two_jordan_pow_of_three_le_rank_sq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {s : ℕ} (hs : 0 < s) {A : X →L[ℂ] X}
    (hA2 : A ^ 2 = 0) (hrank : 3 ≤ LinearMap.rank (A : X →ₗ[ℂ] X)) :
    ∃ B : X →L[ℂ] X,
      LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 ∧
      LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 6 ∧
      2 < (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard := by
  obtain ⟨e, f, hf, hspan, hMA⟩ :=
    exists_six_frame_of_three_le_rank_of_sq_eq_zero A hrank (by rwa [← sq])
  let c : Fin 3 → ℂ := ![1, cubeRootUnity, cubeRootUnity ^ 2]
  have hex_root : ∀ i : Fin 3, ∃ z : ℂ, z ^ s = c i := fun i ↦ by
    have hdeg : (Polynomial.X ^ s - Polynomial.C (c i)).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hs (c i)]; exact_mod_cast hs.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ s - Polynomial.C (c i)) hdeg
    exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩
  choose b hb using hex_root
  let M : Matrix (Fin 6) (Fin 6) ℂ := upperRow6 b
  let C : Matrix (Fin 6) (Fin 6) ℂ := upperRow6 c
  let B : X →L[ℂ] X := blockOp e f M
  have hBrank : LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 := by
    let e3 : Fin 3 → X := ![e 0, e 1, e 2]
    let S3 : Submodule ℂ X := Submodule.span ℂ (Set.range e3)
    have : FiniteDimensional ℂ S3 := FiniteDimensional.span_of_finite ℂ (Set.finite_range e3)
    have hsub : LinearMap.range (B : X →ₗ[ℂ] X) ≤ S3 := by
      rintro _ ⟨x, rfl⟩; change blockOp e f M x ∈ S3
      rw [blockOp_apply, Fin.sum_univ_six]
      have h3 : (∑ j : Fin 6, M 3 j * (f j) x) = 0 := by simp [M, upperRow6]
      have h4 : (∑ j : Fin 6, M 4 j * (f j) x) = 0 := by simp [M, upperRow6]
      have h5 : (∑ j : Fin 6, M 5 j * (f j) x) = 0 := by simp [M, upperRow6]
      rw [h3, h4, h5, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]
      exact S3.add_mem
        (S3.add_mem (S3.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
          (S3.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
        (S3.smul_mem _ (Submodule.subset_span ⟨2, rfl⟩))
    have hfin : Module.finrank ℂ S3 ≤ 3 := by
      simpa [S3, Set.finrank] using finrank_range_le_card (R := ℂ) e3
    exact (Submodule.rank_mono hsub).trans
      ((Module.finrank_eq_rank ℂ S3).symm.trans_le (Nat.cast_le.mpr hfin))
  have hBs : B ^ s = blockOp e f C := by
    rw [← blockOp_pow hf M hs, upperRow6_pow b hs]; congr 2; exact funext hb
  obtain ⟨G, hAB_eq, hGN⟩ := jordan_pow_blockOp_factor hf A B hs C hBs fun i _ ↦ hspan i
  let N : Matrix (Fin 6) (Fin 6) ℂ := compressMat e f A * C + C * compressMat e f A
  have hN_lt : ∀ i j : Fin 6, i < j → N i j = 0 := fun i j hij ↦ by
    simp only [N, hMA, C, upperRow6, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hN_diag : ∀ k : Fin 6, N k k = c ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩ := fun k ↦ by
    simp only [N, hMA, C, upperRow6, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_six]
    fin_cases k <;> simp [c]
  have hdetN : ∀ z : ℂ, (z • (1 : Matrix (Fin 6) (Fin 6) ℂ) - N).det = 0 ↔
      z = c 0 ∨ z = c 1 ∨ z = c 2 := fun z ↦ by
    have htri : (z • (1 : Matrix (Fin 6) (Fin 6) ℂ) - N)ᵀ.IsUpperTriangular := fun i j hij ↦ by
      have hji : j < i := hij; simp [Matrix.transpose_apply, hji.ne, hN_lt j i hji]
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_six]
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hN_diag]
    dsimp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
    simp only [sub_eq_zero]; tauto
  have hc_norm : ∀ i : Fin 3, ‖c i‖ = 1 := fun i ↦ by fin_cases i <;> simp [c, norm_cubeRootUnity]
  refine ⟨B, hBrank, hAB_eq ▸ rank_embedVec_comp_le e G, ?_⟩
  rw [hAB_eq, ncard_peripheralSpectrum_embedVec_comp_eq_three e G hGN injective_one_cubeRootUnity
    zero_lt_one hc_norm hdetN]
  norm_num

/-- Peripheral-spectrum characterization of rank-one or square-zero rank-two operators on a complex
Banach space `X` of dimension at least `3`: for `0 < s` and `A ≠ 0`, `A` satisfies
`LinearMap.rank A = 1 ∨ (LinearMap.rank A = 2 ∧ A ^ 2 = 0)` if and only if
`σ_π(A * B ^ s + B ^ s * A)` has at most two elements for every bounded operator `B` (equivalently,
whenever `LinearMap.rank B ≤ 3` and `LinearMap.rank (A * B ^ s + B ^ s * A) ≤ 6`). -/
theorem tfae_rank_eq_one_or_two_sq_zero_jordan_pow
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {s : ℕ} (hs : 0 < s) (hX : 3 ≤ Module.rank ℂ X) {A : X →L[ℂ] X} (hA0 : A ≠ 0) :
    [LinearMap.rank (A : X →ₗ[ℂ] X) = 1 ∨
        (LinearMap.rank (A : X →ₗ[ℂ] X) = 2 ∧ A ^ 2 = 0),
      ∀ B : X →L[ℂ] X,
        (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard ≤ 2,
      ∀ B : X →L[ℂ] X,
        LinearMap.rank (B : X →ₗ[ℂ] X) ≤ 3 →
        LinearMap.rank ((A * B ^ s + B ^ s * A : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 6 →
        (peripheralSpectrum (A * B ^ s + B ^ s * A)).ncard ≤ 2].TFAE := by
  tfae_have 1 → 2 := by
    rintro (hr1 | ⟨hr2, hA2⟩) B
    · simpa [pow_zero, one_mul, mul_one] using
        ncard_peripheralSpectrum_pow_jordan_le_two hr1.le B 0 s
    · exact ncard_peripheralSpectrum_le_two_of_rank_two_sq_zero hX hr2 hA2 (B ^ s)
  tfae_have 2 → 3 := fun h B _ _ ↦ h B
  tfae_have 3 → 1 := by
    intro h3
    have hr_ge1 : (1 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := one_le_rank_of_ne_zero hA0
    by_cases hA2 : A ^ 2 = 0
    · by_contra! hnot; obtain ⟨hr_ne1, hr_imp⟩ := hnot
      have hr_ne2 : LinearMap.rank (A : X →ₗ[ℂ] X) ≠ 2 := fun hr2 ↦ hr_imp hr2 hA2
      have hr_ge3 : (3 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := by
        by_contra! hlt3
        obtain ⟨m, hm_lt, hm_eq⟩ := exists_nat_eq_of_lt_nat 3 hlt3
        rw [hm_eq] at hr_ge1 hr_ne1 hr_ne2; norm_cast at hr_ge1 hr_ne1 hr_ne2; omega
      obtain ⟨B, hBr, hABr, hgt⟩ :=
        exists_gt_two_jordan_pow_of_three_le_rank_sq_zero hs hA2 hr_ge3
      exact (not_le_of_gt hgt) (h3 B hBr hABr)
    · refine Or.inl ?_; by_contra hr_ne1
      have hr_ge2 : (2 : Cardinal) ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := by
        by_contra! hlt2
        obtain ⟨m, hm_lt, hm_eq⟩ := exists_nat_eq_of_lt_nat 2 hlt2
        rw [hm_eq] at hr_ge1 hr_ne1; norm_cast at hr_ge1 hr_ne1; omega
      obtain ⟨B, hBr, hABr, hgt⟩ :=
        exists_rank_le_three_gt_two_peripheralSpectrum_jordan_pow hs hX hA2 hr_ge2
      exact (not_le_of_gt hgt) (h3 B hBr (hABr.trans (by norm_num)))
  tfae_finish

private def rot3 (t : ℝ) (w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![↑(Real.cos t), -↑(Real.sin t), 0], ![↑(Real.sin t), ↑(Real.cos t), 0], ![0, 0, w]]

private lemma rot3_pow (t : ℝ) (w : ℂ) (k : ℕ) :
    (rot3 t w) ^ k = rot3 (k * t) (w ^ k) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [rot3]
  | succ k ih =>
    rw [pow_succ, ih]
    have hadd : ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t := by push_cast; ring
    have hc : Real.cos (((k + 1 : ℕ) : ℝ) * t) =
        Real.cos ((k : ℝ) * t) * Real.cos t - Real.sin ((k : ℝ) * t) * Real.sin t := by
      rw [hadd, Real.cos_add]
    have hs : Real.sin (((k + 1 : ℕ) : ℝ) * t) =
        Real.sin ((k : ℝ) * t) * Real.cos t + Real.cos ((k : ℝ) * t) * Real.sin t := by
      rw [hadd, Real.sin_add]
    ext i j
    simp only [rot3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    fin_cases i <;> fin_cases j
    · suffices (Complex.cos ((k : ℂ) * (t : ℂ)) * Complex.cos (t : ℂ) +
          -(Complex.sin ((k : ℂ) * (t : ℂ)) * Complex.sin (t : ℂ)) =
          Complex.cos (((k : ℂ) + 1) * (t : ℂ))) by simpa [pow_succ]
      exact_mod_cast hc.symm
    · suffices (-(Complex.cos ((k : ℂ) * (t : ℂ)) * Complex.sin (t : ℂ)) +
          -(Complex.sin ((k : ℂ) * (t : ℂ)) * Complex.cos (t : ℂ)) =
          -Complex.sin (((k : ℂ) + 1) * (t : ℂ))) by simpa [pow_succ]
      exact_mod_cast (by linarith [hs] :
        -(Real.cos (↑k * t) * Real.sin t) - Real.sin (↑k * t) * Real.cos t =
          -Real.sin (↑(k + 1) * t))
    · simp [pow_succ]
    · suffices (Complex.sin ((k : ℂ) * (t : ℂ)) * Complex.cos (t : ℂ) +
          Complex.cos ((k : ℂ) * (t : ℂ)) * Complex.sin (t : ℂ) =
          Complex.sin (((k : ℂ) + 1) * (t : ℂ))) by simpa [pow_succ]
      exact_mod_cast hs.symm
    · suffices (-(Complex.sin ((k : ℂ) * (t : ℂ)) * Complex.sin (t : ℂ)) +
          Complex.cos ((k : ℂ) * (t : ℂ)) * Complex.cos (t : ℂ) =
          Complex.cos (((k : ℂ) + 1) * (t : ℂ))) by simpa [pow_succ]
      exact_mod_cast (by linarith [hc] :
        -(Real.sin (↑k * t) * Real.sin t) + Real.cos (↑k * t) * Real.cos t =
          Real.cos (↑(k + 1) * t))
    · simp [pow_succ]
    · simp [pow_succ]
    · simp [pow_succ]
    · simp [pow_succ]

/-- **Sharpness counterexample for positive `r`**: for any integers `0 < r < s`, on the
four-dimensional Hilbert space `X = EuclideanSpace ℂ (Fin 4)` there exist a nonzero square-zero
rank-two operator `A : X →L[ℂ] X` and a rank-`≤ 3` operator `B : X →L[ℂ] X` such that
`LinearMap.rank (B ^ r * A * B ^ s + B ^ s * A * B ^ r) ≤ 6` while the peripheral spectrum
`σ_π(B ^ r * A * B ^ s + B ^ s * A * B ^ r)` contains strictly more than two elements. -/
theorem counterexample_corollary_2_3_pos_r {r s : ℕ} (hr : 0 < r) (hrs : r < s) :
    ∃ (A B : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)),
      A ≠ 0 ∧ LinearMap.rank (A : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) = 2 ∧
      A ^ 2 = 0 ∧
      LinearMap.rank (B : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) ≤ 3 ∧
      LinearMap.rank
        ((B ^ r * A * B ^ s + B ^ s * A * B ^ r :
          EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) :
          EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) ≤ 6 ∧
      2 < (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard := by
  let eqv := EuclideanSpace.equiv (Fin 4) ℂ
  let e4 : Fin 4 → EuclideanSpace ℂ (Fin 4) := fun i ↦ eqv.symm (Pi.single i 1)
  let f4 : Fin 4 → StrongDual ℂ (EuclideanSpace ℂ (Fin 4)) :=
    fun i ↦ (ContinuousLinearMap.proj i).comp eqv.toContinuousLinearMap
  have hf4 : ∀ i j : Fin 4, f4 i (e4 j) = if i = j then 1 else 0 := fun i j ↦ by
    simp [f4, e4, Pi.single_apply]
  let A : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
    rankOneOp (e4 0) (f4 1) + rankOneOp (e4 2 - e4 3) (f4 2 + f4 3)
  have hAe1 : A (e4 1) = e4 0 := by simp [A, rankOneOp_apply, hf4]
  have hAe2 : A (e4 2) = e4 2 - e4 3 := by simp [A, rankOneOp_apply, hf4]
  have hA0 : A ≠ 0 := fun h0 ↦ by
    have : f4 0 (A (e4 1)) = 0 := by simp [h0]
    rw [hAe1, hf4 0 0] at this; norm_num at this
  have hA2 : A ^ 2 = 0 := by
    ext x; rw [sq, mul_apply_eq_comp]
    simp [A, rankOneOp_apply, map_add, map_sub, map_smul, hf4]
  have hArank :
      LinearMap.rank (A : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) = 2 := by
    let v : Fin 2 → EuclideanSpace ℂ (Fin 4) := ![e4 0, e4 2 - e4 3]
    have hv_li : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc2 : c 0 • e4 0 + c 1 • (e4 2 - e4 3) = 0 := by simpa [Fin.sum_univ_two, v] using hc
      have h0 : c 0 = 0 := by simpa [map_add, map_sub, map_smul, hf4] using congrArg (f4 0) hc2
      have h1 : c 1 = 0 := by simpa [map_add, map_sub, map_smul, hf4] using congrArg (f4 2) hc2
      intro i; fin_cases i <;> assumption
    have hrange : LinearMap.range (A : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) =
        LinearMap.range (embedVec v : (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) := by
      rw [range_embedVec]; apply le_antisymm
      · rintro _ ⟨x, rfl⟩; change A x ∈ Submodule.span ℂ (Set.range v)
        simp only [A, add_apply, rankOneOp_apply]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
        · exact ⟨e4 1, hAe1⟩
        · exact ⟨e4 2, hAe2⟩
    have hinj : Function.Injective (embedVec v : (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      exact funext (Fintype.linearIndependent_iff.mp hv_li c (by simpa [embedVec_apply] using hc))
    rw [LinearMap.rank, hrange, rank_range_of_injective _ hinj, rank_fun']
    norm_num
  let e3 : Fin 3 → EuclideanSpace ℂ (Fin 4) := ![e4 0, e4 1, e4 2]
  let f3 : Fin 3 → StrongDual ℂ (EuclideanSpace ℂ (Fin 4)) := ![f4 0, f4 1, f4 2]
  have hf3 : ∀ i j : Fin 3, f3 i (e3 j) = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [f3, e3, hf4]
  have hMA : compressMat e3 f3 A = Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 1]] := by
    ext i j; rw [compressMat_apply]
    fin_cases i <;> fin_cases j <;> simp [e3, f3, A, rankOneOp_apply, hf4]
  let θ : ℝ := Real.pi / (r + s : ℝ)
  let φ : ℝ := ((s - r : ℕ) : ℝ) * θ
  have hrs_pos : (0 : ℝ) < (r + s : ℝ) := by positivity
  have hφ_pos : 0 < φ := mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hrs)
    (div_pos Real.pi_pos hrs_pos)
  have hφ_lt_pi : φ < Real.pi := by
    dsimp only [φ, θ]; rw [← mul_div_assoc, div_lt_iff₀ hrs_pos]
    have hlt_nat : ((s - r : ℕ) : ℝ) < (r + s : ℝ) := by exact_mod_cast (by omega : s - r < r + s)
    nlinarith [Real.pi_pos]
  let ρ : ℝ := Real.sin φ
  have hρ_pos : 0 < ρ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
  let d_real : ℝ := (ρ / 2) ^ ((r + s : ℝ)⁻¹)
  have hdrs : d_real ^ (r + s) = ρ / 2 := by
    dsimp only [d_real]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hcast : ((r + s : ℕ) : ℝ) = (r + s : ℝ) := by push_cast; rfl
    rw [hcast, inv_mul_cancel₀ hrs_pos.ne', Real.rpow_one]
  let M : Matrix (Fin 3) (Fin 3) ℂ := rot3 θ (d_real : ℂ)
  let B : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) := blockOp e3 f3 M
  have hJB := pow_jordan_blockOp hf3 A M hr (hr.trans hrs)
  let N : Matrix (Fin 3) (Fin 3) ℂ :=
    M ^ r * compressMat e3 f3 A * M ^ s + M ^ s * compressMat e3 f3 A * M ^ r
  have hsum_pi : (r : ℝ) * θ + (s : ℝ) * θ = Real.pi := by
    dsimp only [θ]; rw [← add_mul, mul_div_cancel₀ _ hrs_pos.ne']
  have hdiff_φ : (s : ℝ) * θ - (r : ℝ) * θ = φ := by
    dsimp only [φ]; rw [← sub_mul, Nat.cast_sub hrs.le]
  have hN_eq : N = Matrix.of
      ![![0, (Real.cos φ : ℂ) - 1, 0], ![(Real.cos φ : ℂ) + 1, 0, 0], ![0, 0, (ρ : ℂ)]] := by
    have h1 := Real.cos_add ((r : ℝ) * θ) ((s : ℝ) * θ)
    have h2 := Real.cos_sub ((s : ℝ) * θ) ((r : ℝ) * θ)
    have h3 := Real.sin_add ((r : ℝ) * θ) ((s : ℝ) * θ)
    rw [hsum_pi, Real.cos_pi] at h1; rw [hdiff_φ] at h2; rw [hsum_pi, Real.sin_pi] at h3
    have hd_pow : (d_real : ℂ) ^ r * (d_real : ℂ) ^ s = (ρ : ℂ) / 2 := by
      rw [← pow_add]
      exact_mod_cast hdrs
    have h00_real : Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) +
        Real.cos ((s : ℝ) * θ) * Real.sin ((r : ℝ) * θ) = 0 := by linarith [h3]
    have h01_real : Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) +
        Real.cos ((s : ℝ) * θ) * Real.cos ((r : ℝ) * θ) = Real.cos φ - 1 := by linarith [h1, h2]
    have h10_real : Real.sin ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ) +
        Real.sin ((s : ℝ) * θ) * Real.sin ((r : ℝ) * θ) = Real.cos φ + 1 := by linarith [h1, h2]
    have h11_real : Real.sin ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ) +
        Real.sin ((s : ℝ) * θ) * Real.cos ((r : ℝ) * θ) = 0 := by linarith [h3]
    dsimp only [N, M]; rw [rot3_pow, rot3_pow, hMA]
    ext i j
    simp only [rot3, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail]
    fin_cases i <;> fin_cases j
    · suffices (Complex.cos ((r : ℂ) * (θ : ℂ)) * Complex.sin ((s : ℂ) * (θ : ℂ)) +
          Complex.cos ((s : ℂ) * (θ : ℂ)) * Complex.sin ((r : ℂ) * (θ : ℂ)) = 0) by simpa
      exact_mod_cast h00_real
    · suffices (Complex.cos ((r : ℂ) * (θ : ℂ)) * Complex.cos ((s : ℂ) * (θ : ℂ)) +
          Complex.cos ((s : ℂ) * (θ : ℂ)) * Complex.cos ((r : ℂ) * (θ : ℂ)) =
          Complex.cos (φ : ℂ) - 1) by simpa
      exact_mod_cast h01_real
    · simp
    · suffices (Complex.sin ((r : ℂ) * (θ : ℂ)) * Complex.sin ((s : ℂ) * (θ : ℂ)) +
          Complex.sin ((s : ℂ) * (θ : ℂ)) * Complex.sin ((r : ℂ) * (θ : ℂ)) =
          Complex.cos (φ : ℂ) + 1) by simpa
      exact_mod_cast h10_real
    · suffices (Complex.sin ((r : ℂ) * (θ : ℂ)) * Complex.cos ((s : ℂ) * (θ : ℂ)) +
          Complex.sin ((s : ℂ) * (θ : ℂ)) * Complex.cos ((r : ℂ) * (θ : ℂ)) = 0) by simpa
      exact_mod_cast h11_real
    · simp
    · simp
    · simp
    · suffices ((d_real : ℂ) ^ r * (d_real : ℂ) ^ s +
          (d_real : ℂ) ^ s * (d_real : ℂ) ^ r = (ρ : ℂ)) by simpa
      rw [hd_pow, mul_comm ((d_real : ℂ) ^ s), hd_pow]; ring
  let μ : Fin 3 → ℂ := ![Complex.I * (ρ : ℂ), -Complex.I * (ρ : ℂ), (ρ : ℂ)]
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have hI_ne_negI : (Complex.I : ℂ) ≠ -Complex.I := fun h ↦ by
    have him := congrArg Complex.im h; norm_num at him
  have h1_ne_I : (1 : ℂ) ≠ Complex.I := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  have h1_ne_negI : (1 : ℂ) ≠ -Complex.I := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  have hμ_inj : Function.Injective μ :=
    injective_fin3_of_ne
      (fun h ↦ hI_ne_negI (mul_right_cancel₀ hρ_ne h))
      (fun h ↦ h1_ne_I (mul_right_cancel₀ hρ_ne (by linear_combination h.symm)))
      (fun h ↦ h1_ne_negI (mul_right_cancel₀ hρ_ne (by linear_combination h.symm)))
  have hμ_norm : ∀ i : Fin 3, ‖μ i‖ = ρ := fun i ↦ by
    fin_cases i <;> simp [μ, abs_of_pos hρ_pos]
  have htrig : ((Real.sin φ : ℝ) : ℂ) ^ 2 + ((Real.cos φ : ℝ) : ℂ) ^ 2 = 1 := by
    norm_cast; exact Real.sin_sq_add_cos_sq φ
  have hdetN : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det = 0 ↔
      z = μ 0 ∨ z = μ 1 ∨ z = μ 2 := fun z ↦ by
    rw [hN_eq]
    have hid : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        Matrix.of ![![0, (Real.cos φ : ℂ) - 1, 0],
          ![(Real.cos φ : ℂ) + 1, 0, 0], ![0, 0, (ρ : ℂ)]]).det =
        (z - μ 0) * (z - μ 1) * (z - μ 2) := by
      rw [Matrix.det_fin_three]
      simp only [μ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
      norm_num; dsimp only [ρ]
      rw [← Complex.ofReal_cos φ]
      ring_nf
      rw [Complex.I_sq]
      linear_combination -(z - (Real.sin φ : ℂ)) * htrig
    rw [hid, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]; tauto
  let G := (matrixAlgEquivCLM 3 N).comp (projVec f3)
  have hGN : G.comp (embedVec e3) = matrixAlgEquivCLM 3 N := by
    dsimp only [G]
    rw [ContinuousLinearMap.comp_assoc, projVec_comp_embedVec hf3, ContinuousLinearMap.comp_id]
  refine ⟨A, B, hA0, hArank, hA2, rank_blockOp_le e3 f3 M, ?_, ?_⟩
  · rw [hJB]; exact (rank_blockOp_le e3 f3 N).trans (by norm_num)
  · rw [hJB, blockOp_def]
    rw [ncard_peripheralSpectrum_embedVec_comp_eq_three e3 G hGN hμ_inj hρ_pos hμ_norm hdetN]
    norm_num

end Papers.arxiv_1402_0946
