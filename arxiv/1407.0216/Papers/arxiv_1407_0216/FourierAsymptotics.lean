module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.ConvolutionSums
public import Papers.arxiv_1407_0216.FourierIteration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Asymptotic Localization

Model-sum denominator comparisons, asymptotic eigenvalue localization
$\lambda = ((2m + \nu)\pi)^2 + q_0 + O(\rho(2m + \nu))$, sharp second- and third-order Fourier
convolution and remainder bounds, and the quadratic Fourier coefficient relation
$q_{2m + \nu} v^2 - q_{-(2m + \nu)} u^2 = O(\rho(2m + \nu) m^{-1})$ for Alp Arslan Kıraç, *On the
Riesz Basisness of Systems Composed of Root Functions of Periodic Boundary Value Problems*
(`arXiv:1407.0216v1`, https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.exists_norm_sum_sub_modelSum_le`: denominator-comparison bounds comparing
  `a1Sum`, `b1Sum`, `b1PrimeSum`, `b2Sum`, and `b2PrimeSum` against their model sums `a1ModelSum`,
  `b1ModelSum`, `b1NegModelSum`, `b2ModelSum`, and `b2NegModelSum`.
* `SturmLiouville.exists_norm_eigenvalue_sub_le_oscillatoryModulus_of_meanZero`,
  `SturmLiouville.exists_norm_eigenvalue_sub_le_oscillatoryModulus`: sharp $O(\rho(2m + \nu))$
  eigenvalue localization around $\mu_{m,\nu} + q_0$ for mean-zero and arbitrary $L^1([0, 1])$
  potentials (both non-a.e.-zero and a.e.-zero).
* `SturmLiouville.exists_norm_b1Sum_le`,
  `SturmLiouville.exists_norm_second_order_iteration_le`: sharp $O(\rho(2m + \nu) m^{-1})$ bounds
  on `b1Sum`, `b1PrimeSum`, `r2Rem`, `r2PrimeRem`, and $O(\rho(2m + \nu) m^{-2})$ bounds on
  `b2Sum` and `b2PrimeSum`.
* `SturmLiouville.exists_norm_fourier_quadratic_rel_le_of_meanZero`,
  `SturmLiouville.exists_norm_fourier_quadratic_rel_le`: quadratic resonant-mode relation
  $\|q_{2m+\nu} v^2 - q_{-(2m+\nu)} u^2\| \le C \rho(2m+\nu) / m$ for arbitrary $L^1([0, 1])$
  potentials.

## Source correspondence

* Model-sum comparison Eq. (32) and eigenvalue localization Lemma 2 (Eq. (31))
  (lines 343–433): `SturmLiouville.exists_norm_sum_sub_modelSum_le`,
  `SturmLiouville.exists_norm_eigenvalue_sub_le_oscillatoryModulus_of_meanZero`,
  `SturmLiouville.exists_norm_eigenvalue_sub_le_oscillatoryModulus`.
* Higher-order convolution and remainder bounds Lemma 3 (Eq. (45)) (lines 434–493):
  `SturmLiouville.exists_norm_b1Sum_le`,
  `SturmLiouville.exists_norm_second_order_iteration_le`.
* Quadratic Fourier coefficient relation Eqs. (49)–(51) (lines 494–510):
  `SturmLiouville.exists_norm_fourier_quadratic_rel_le_of_meanZero`,
  `SturmLiouville.exists_norm_fourier_quadratic_rel_le` (when substituting Lemma 3
  into Eqs. (49)–(50) on lines 496, 499, and 502, `arXiv:1407.0216v1` quotes
  $O(\rho(m) m^{-2})$ for $R_2, R'_2$, whereas Lemma 3 proves the sufficient bound
  $R_2, R'_2 = O(\rho(m) m^{-1})$ used directly in our proof of Eq. (51)).
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Model-sum denominator comparison (Eqs. (32) and (46)) -/

private lemma eigenvalueShift_sub_model_eq (ν : ℕ) (z : ℂ) (m k s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    eigenvalueShift ν z (m - s * k) =
      eigenvalueShift ν z m +
        4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((s * (2 * m + (ν : ℤ)) : ℤ) - k : ℂ) := by
  rw [eigenvalueShift_def, eigenvalueShift_def,
    unperturbedEigenvalue_def, unperturbedEigenvalue_def]
  rcases hs with rfl | rfl <;> push_cast <;> ring

private lemma norm_inv_sub_inv_model_le {ν m : ℕ} {z : ℂ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    {k : ℤ} (hk0 : k ≠ 0) (hkL : k ≠ s * (2 * (m : ℤ) + (ν : ℤ)))
    (hsep : 2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
      ‖eigenvalueShift ν z ((m : ℤ) - s * k)‖) :
    ‖(eigenvalueShift ν z ((m : ℤ) - s * k))⁻¹ -
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) *
          (((s * (2 * (m : ℤ) + (ν : ℤ)) : ℤ) : ℂ) - (k : ℂ)))⁻¹‖ ≤
      ‖eigenvalueShift ν z (m : ℤ)‖ /
        (8 * Real.pi ^ 4 * (((k : ℝ) ^ 2) *
          ((((s * (2 * (m : ℤ) + (ν : ℤ)) : ℤ) : ℝ) - (k : ℝ)) ^ 2))) := by
  set L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
  set D : ℂ := 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((L : ℂ) - (k : ℂ))
  set Λ : ℂ := eigenvalueShift ν z ((m : ℤ) - s * k)
  have hΛ_eq : Λ = eigenvalueShift ν z (m : ℤ) + D := by
    simpa [Λ, D, L] using eigenvalueShift_sub_model_eq ν z (m : ℤ) k s hs
  have hD_norm : ‖D‖ = 4 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|) := by
    have hsub : ‖(L : ℂ) - (k : ℂ)‖ = ((|L - k| : ℤ) : ℝ) := by
      rw [← Int.cast_sub, Complex.norm_intCast, Int.cast_abs]
    simp only [D, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, hsub]
    ring
  have hP_pos : 0 < ((|k| : ℝ) * |L - k|) := by
    have h1 : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk0)
    have h2 : 0 < ((|L - k| : ℤ) : ℝ) :=
      Int.cast_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hkL.symm))
    positivity
  have hD_ne : D ≠ 0 := norm_pos_iff.mp (by rw [hD_norm]; positivity)
  have hΛ_ne : Λ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsep)
  have hsub_inv : Λ⁻¹ - D⁻¹ = -eigenvalueShift ν z (m : ℤ) / (Λ * D) := by
    field_simp [hΛ_ne, hD_ne]
    rw [hΛ_eq]
    ring
  have hcast_sq : (((|k| : ℝ) * |L - k|) ^ 2) = ((k : ℝ) ^ 2) * (((L : ℝ) - (k : ℝ)) ^ 2) := by
    have h1 : (|(k : ℝ)|) ^ 2 = (k : ℝ) ^ 2 := sq_abs (k : ℝ)
    have h2 : ((|L - k| : ℤ) : ℝ) ^ 2 = ((L : ℝ) - (k : ℝ)) ^ 2 := by
      rw [Int.cast_abs, Int.cast_sub, sq_abs]
    calc
      ((|k| : ℝ) * |L - k|) ^ 2 = (|(k : ℝ)|) ^ 2 * ((|L - k| : ℤ) : ℝ) ^ 2 := by
        rw [mul_pow]
      _ = ((k : ℝ) ^ 2) * (((L : ℝ) - (k : ℝ)) ^ 2) := by rw [h1, h2]
  have hden_le :
      8 * Real.pi ^ 4 * (((k : ℝ) ^ 2) * (((L : ℝ) - (k : ℝ)) ^ 2)) ≤ ‖Λ * D‖ := by
    rw [norm_mul, hD_norm]
    have hmul := mul_le_mul hsep (le_refl (4 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|)))
      (by positivity) (norm_nonneg _)
    calc
      8 * Real.pi ^ 4 * (((k : ℝ) ^ 2) * (((L : ℝ) - (k : ℝ)) ^ 2))
          = (2 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|)) *
              (4 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|)) := by rw [← hcast_sq]; ring
      _ ≤ ‖Λ‖ * (4 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|)) := hmul
  change ‖Λ⁻¹ - D⁻¹‖ ≤
    ‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 4 * (((k : ℝ) ^ 2) * (((L : ℝ) - (k : ℝ)) ^ 2)))
  rw [hsub_inv, norm_div, norm_neg]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by rw [← hcast_sq]; positivity) hden_le

private lemma tsum_inv_sq_mul_sub_sq_sign {K : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (∑' k : ℤ, if k = 0 ∨ k = s * (K : ℤ) then (0 : ℝ)
      else 1 / (((k : ℝ) ^ 2) * (((s * (K : ℤ) : ℤ) - k : ℝ) ^ 2))) =
    ∑' k : ℤ, if k = 0 ∨ k = (K : ℤ) then (0 : ℝ)
      else 1 / (((k : ℝ) ^ 2) * (((K : ℤ) - k : ℝ) ^ 2)) := by
  rcases hs with rfl | rfl
  · simp
  · rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, neg_mul, one_mul]
    have hiff : (-k = 0 ∨ -k = -(K : ℤ)) ↔ (k = 0 ∨ k = (K : ℤ)) := by omega
    rw [if_congr hiff rfl rfl]
    split_ifs with h
    · rfl
    · push_cast; ring_nf

private lemma norm_oneDim_sub_model_le {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - s * k)‖)
    {C₂ : ℝ}
    (hsq : (∑' k : ℤ, if k = 0 ∨ k = ((2 * m + ν : ℕ) : ℤ) then (0 : ℝ)
      else 1 / (((k : ℝ) ^ 2) * ((((2 * m + ν : ℕ) : ℤ) - k : ℝ) ^ 2))) ≤
      C₂ / ((2 * m + ν : ℕ) : ℝ) ^ 2)
    (b : ℤ → ℂ) (hb : ∀ k : ℤ, ‖b k‖ ≤ potentialFourierSup q) :
    ‖(∑' k : ℤ, if k = 0 ∨ k = s * (2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q k * b k / eigenvalueShift ν z ((m : ℤ) - s * k)) -
      (∑' k : ℤ, if k = 0 ∨ k = s * (2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q k * b k /
          (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) *
            (((s * (2 * (m : ℤ) + (ν : ℤ)) : ℤ) : ℂ) - (k : ℂ))))‖ ≤
      (potentialFourierSup q ^ 2 * C₂ / (8 * Real.pi ^ 4)) *
        ‖eigenvalueShift ν z (m : ℤ)‖ / ((2 * m + ν : ℕ) : ℝ) ^ 2 := by
  set K : ℕ := 2 * m + ν
  set L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
  have hK_int : (K : ℤ) = 2 * (m : ℤ) + (ν : ℤ) := by omega
  have hL_eq : L = s * (K : ℤ) := by dsimp only [L]; rw [hK_int]
  set M : ℝ := potentialFourierSup q
  have hM_nn : 0 ≤ M := potentialFourierSup_nonneg q
  have hsum1 : Summable (fun k : ℤ ↦ if k = 0 ∨ k = L then (0 : ℂ) else
      potentialFourierCoeff q k * b k / eigenvalueShift ν z ((m : ℤ) - s * k)) :=
    summable_oneDim_shift hq hsep b ⟨M, hM_nn, hb⟩
  have hsum2 : Summable (fun k : ℤ ↦ if k = 0 ∨ k = L then (0 : ℂ) else
      potentialFourierCoeff q k * b k /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((L : ℂ) - (k : ℂ)))) := by
    refine Summable.of_norm_bounded
      ((summable_inv_natAbs_mul_sub L).mul_left (M ^ 2 / (4 * Real.pi ^ 2))) fun k ↦ ?_
    split_ifs with hk
    · rw [norm_zero]; exact mul_nonneg (by positivity) (by simp)
    · push Not at hk
      have hsub : ‖(L : ℂ) - (k : ℂ)‖ = ((|L - k| : ℤ) : ℝ) := by
        rw [← Int.cast_sub, Complex.norm_intCast, Int.cast_abs]
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, hsub]
      have hnum : ‖potentialFourierCoeff q k‖ * ‖b k‖ ≤ M ^ 2 := by
        rw [sq]
        exact mul_le_mul (norm_potentialFourierCoeff_le_sup hq k) (hb k) (norm_nonneg _) hM_nn
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
  rw [← hsum1.tsum_sub hsum2]
  let g : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else
    1 / (((k : ℝ) ^ 2) * (((L : ℝ) - (k : ℝ)) ^ 2))
  have hg_sum : Summable g := by
    simpa only [g, Int.cast_sub] using summable_inv_sq_mul_sub_sq L
  have hpt : ∀ k : ℤ,
      ‖(if k = 0 ∨ k = L then (0 : ℂ) else
          potentialFourierCoeff q k * b k / eigenvalueShift ν z ((m : ℤ) - s * k)) -
        (if k = 0 ∨ k = L then (0 : ℂ) else
          potentialFourierCoeff q k * b k /
            (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((L : ℂ) - (k : ℂ))))‖ ≤
        (M ^ 2 * ‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 4)) * g k := fun k ↦ by
    dsimp only [g]
    split_ifs with hk
    · simp only [norm_zero, sub_self]; positivity
    · push Not at hk
      have hfac :
          potentialFourierCoeff q k * b k / eigenvalueShift ν z ((m : ℤ) - s * k) -
            potentialFourierCoeff q k * b k /
              (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((L : ℂ) - (k : ℂ))) =
          (potentialFourierCoeff q k * b k) *
            ((eigenvalueShift ν z ((m : ℤ) - s * k))⁻¹ -
              (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((L : ℂ) - (k : ℂ)))⁻¹) := by ring
      rw [hfac, norm_mul]
      have hnum : ‖potentialFourierCoeff q k * b k‖ ≤ M ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul (norm_potentialFourierCoeff_le_sup hq k) (hb k) (norm_nonneg _) hM_nn
      have hinv := norm_inv_sub_inv_model_le hs hk.1 hk.2 (hsep k hk.1 hk.2)
      exact (mul_le_mul hnum hinv (norm_nonneg _) (sq_nonneg M)).trans_eq
        (by dsimp only [L]; rw [← div_div, mul_div_assoc', mul_div_assoc']; ring)
  have htsum_g : (∑' k : ℤ, g k) ≤ C₂ / (K : ℝ) ^ 2 := by
    have h1 := tsum_inv_sq_mul_sub_sq_sign (K := K) hs
    have h2 : (∑' k : ℤ, g k) = ∑' k : ℤ, if k = 0 ∨ k = (K : ℤ) then (0 : ℝ) else
        1 / (((k : ℝ) ^ 2) * ((((K : ℤ) : ℝ) - (k : ℝ)) ^ 2)) := by
      simpa only [g, hL_eq, Int.cast_mul, Int.cast_natCast] using h1
    rw [h2]; exact hsq
  calc
    ‖∑' k : ℤ, ((if k = 0 ∨ k = L then (0 : ℂ) else
          potentialFourierCoeff q k * b k / eigenvalueShift ν z ((m : ℤ) - s * k)) -
        (if k = 0 ∨ k = L then (0 : ℂ) else
          potentialFourierCoeff q k * b k /
            (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((L : ℂ) - (k : ℂ)))))‖
        ≤ ∑' k : ℤ, ‖(if k = 0 ∨ k = L then (0 : ℂ) else
            potentialFourierCoeff q k * b k / eigenvalueShift ν z ((m : ℤ) - s * k)) -
          (if k = 0 ∨ k = L then (0 : ℂ) else
            potentialFourierCoeff q k * b k /
              (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((L : ℂ) - (k : ℂ))))‖ :=
      norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm
    _ ≤ ∑' k : ℤ, (M ^ 2 * ‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 4)) * g k :=
      (hsum1.sub hsum2).norm.tsum_le_tsum hpt (hg_sum.mul_left _)
    _ = (M ^ 2 * ‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 4)) * ∑' k : ℤ, g k := tsum_mul_left
    _ ≤ (M ^ 2 * ‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 4)) * (C₂ / (K : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left htsum_g (by positivity)
    _ = (M ^ 2 * C₂ / (8 * Real.pi ^ 4)) * ‖eigenvalueShift ν z (m : ℤ)‖ / (K : ℝ) ^ 2 := by ring

private lemma norm_inv_prod_sub_inv_prod_le {a₁ a₂ b₁ b₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    ‖(a₁ * a₂)⁻¹ - (b₁ * b₂)⁻¹‖ ≤
      ‖a₁⁻¹ - b₁⁻¹‖ * ‖a₂⁻¹‖ + ‖b₁⁻¹‖ * ‖a₂⁻¹ - b₂⁻¹‖ := by
  have heq : (a₁ * a₂)⁻¹ - (b₁ * b₂)⁻¹ = (a₁⁻¹ - b₁⁻¹) * a₂⁻¹ + b₁⁻¹ * (a₂⁻¹ - b₂⁻¹) := by
    field_simp [ha₁, ha₂, hb₁, hb₂]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])

private lemma norm_twoDim_sub_model_term_le {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - s * k)‖) (w₁ w₂ : ℤ) :
    let L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
    let g₁ : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else 1 / ((|k| : ℝ) * |L - k|)
    let g₂ : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else
      1 / (((k : ℝ) ^ 2) * (((L : ℝ) - (k : ℝ)) ^ 2))
    ‖(if w₁ = 0 ∨ w₂ - w₁ = 0 ∨ w₁ = L ∨ w₂ = 0 ∨ w₂ = L then (0 : ℂ) else
        potentialFourierCoeff q w₁ * potentialFourierCoeff q (w₂ - w₁) *
            potentialFourierCoeff q (L - w₂) /
          (eigenvalueShift ν z ((m : ℤ) - s * w₁) * eigenvalueShift ν z ((m : ℤ) - s * w₂))) -
      (if w₁ = 0 ∨ w₂ - w₁ = 0 ∨ w₁ = L ∨ w₂ = 0 ∨ w₂ = L then (0 : ℂ) else
        potentialFourierCoeff q w₁ * potentialFourierCoeff q (w₂ - w₁) *
            potentialFourierCoeff q (L - w₂) /
          (16 * (Real.pi : ℂ) ^ 4 * (w₁ : ℂ) * ((L : ℂ) - (w₁ : ℂ)) *
            (w₂ : ℂ) * ((L : ℂ) - (w₂ : ℂ))))‖ ≤
      (potentialFourierSup q ^ 3 * ‖eigenvalueShift ν z (m : ℤ)‖ / (16 * Real.pi ^ 6)) *
        (g₂ w₁ * g₁ w₂ + g₁ w₁ * g₂ w₂) := by
  intro L g₁ g₂
  set M : ℝ := potentialFourierSup q
  have hM_nn : 0 ≤ M := potentialFourierSup_nonneg q
  have hg₁_nn : ∀ k : ℤ, 0 ≤ g₁ k := fun k ↦ by dsimp only [g₁]; split_ifs <;> positivity
  have hg₂_nn : ∀ k : ℤ, 0 ≤ g₂ k := fun k ↦ by dsimp only [g₂]; split_ifs <;> positivity
  by_cases hc : w₁ = 0 ∨ w₂ - w₁ = 0 ∨ w₁ = L ∨ w₂ = 0 ∨ w₂ = L
  · simp only [hc, ↓reduceIte, sub_self, norm_zero]
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (hg₂_nn w₁) (hg₁_nn w₂)) (mul_nonneg (hg₁_nn w₁) (hg₂_nn w₂)))
  · simp only [hc, ↓reduceIte]
    push Not at hc
    rcases hc with ⟨hw₁0, _, hw₁L, hw₂0, hw₂L⟩
    set D₁ : ℂ := 4 * (Real.pi : ℂ) ^ 2 * (w₁ : ℂ) * ((L : ℂ) - (w₁ : ℂ))
    set D₂ : ℂ := 4 * (Real.pi : ℂ) ^ 2 * (w₂ : ℂ) * ((L : ℂ) - (w₂ : ℂ))
    set Λ₁ : ℂ := eigenvalueShift ν z ((m : ℤ) - s * w₁)
    set Λ₂ : ℂ := eigenvalueShift ν z ((m : ℤ) - s * w₂)
    have hpos : ∀ k : ℤ, k ≠ 0 → k ≠ L → 0 < ((|k| : ℝ) * |L - k|) := fun k hk0 hkL ↦ by
      have h1 : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk0)
      have h2 : 0 < ((|L - k| : ℤ) : ℝ) :=
        Int.cast_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hkL.symm))
      positivity
    have hD_norm : ∀ k : ℤ,
        ‖4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((L : ℂ) - (k : ℂ))‖ =
          4 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|) := fun k ↦ by
      have hsub : ‖(L : ℂ) - (k : ℂ)‖ = ((|L - k| : ℤ) : ℝ) := by
        rw [← Int.cast_sub, Complex.norm_intCast, Int.cast_abs]
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, hsub]
      ring
    have hp1 := hpos w₁ hw₁0 hw₁L
    have hp2 := hpos w₂ hw₂0 hw₂L
    have hΛ₁_ne : Λ₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hsep w₁ hw₁0 hw₁L))
    have hΛ₂_ne : Λ₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hsep w₂ hw₂0 hw₂L))
    have hD₁_ne : D₁ ≠ 0 := norm_pos_iff.mp (by rw [hD_norm]; positivity)
    have hD₂_ne : D₂ ≠ 0 := norm_pos_iff.mp (by rw [hD_norm]; positivity)
    have hprod_eq : 16 * (Real.pi : ℂ) ^ 4 * (w₁ : ℂ) * ((L : ℂ) - (w₁ : ℂ)) *
        (w₂ : ℂ) * ((L : ℂ) - (w₂ : ℂ)) = D₁ * D₂ := by dsimp only [D₁, D₂]; ring
    rw [hprod_eq]
    have hfac :
        potentialFourierCoeff q w₁ * potentialFourierCoeff q (w₂ - w₁) *
            potentialFourierCoeff q (L - w₂) / (Λ₁ * Λ₂) -
          potentialFourierCoeff q w₁ * potentialFourierCoeff q (w₂ - w₁) *
            potentialFourierCoeff q (L - w₂) / (D₁ * D₂) =
        (potentialFourierCoeff q w₁ * potentialFourierCoeff q (w₂ - w₁) *
            potentialFourierCoeff q (L - w₂)) * ((Λ₁ * Λ₂)⁻¹ - (D₁ * D₂)⁻¹) := by ring
    rw [hfac, norm_mul]
    have hnum : ‖potentialFourierCoeff q w₁ * potentialFourierCoeff q (w₂ - w₁) *
        potentialFourierCoeff q (L - w₂)‖ ≤ M ^ 3 := by
      rw [norm_mul, norm_mul, show M ^ 3 = M * M * M by ring]
      exact mul_le_mul (mul_le_mul (norm_potentialFourierCoeff_le_sup hq w₁)
        (norm_potentialFourierCoeff_le_sup hq (w₂ - w₁)) (norm_nonneg _) hM_nn)
        (norm_potentialFourierCoeff_le_sup hq (L - w₂)) (norm_nonneg _) (mul_nonneg hM_nn hM_nn)
    have hinv₁ : ‖Λ₁⁻¹ - D₁⁻¹‖ ≤
        ‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 4) * g₂ w₁ := by
      have h := norm_inv_sub_inv_model_le hs hw₁0 hw₁L (hsep w₁ hw₁0 hw₁L)
      have hg2 : g₂ w₁ = 1 / (((w₁ : ℝ) ^ 2) * (((L : ℝ) - (w₁ : ℝ)) ^ 2)) := by
        dsimp only [g₂]; simp [hw₁0, hw₁L]
      rw [hg2]; exact h.trans_eq (by dsimp only [L]; rw [← div_div]; ring)
    have hinv₂ : ‖Λ₂⁻¹ - D₂⁻¹‖ ≤
        ‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 4) * g₂ w₂ := by
      have h := norm_inv_sub_inv_model_le hs hw₂0 hw₂L (hsep w₂ hw₂0 hw₂L)
      have hg2 : g₂ w₂ = 1 / (((w₂ : ℝ) ^ 2) * (((L : ℝ) - (w₂ : ℝ)) ^ 2)) := by
        dsimp only [g₂]; simp [hw₂0, hw₂L]
      rw [hg2]; exact h.trans_eq (by dsimp only [L]; rw [← div_div]; ring)
    have hΛ₂_inv : ‖Λ₂⁻¹‖ ≤ (1 / (2 * Real.pi ^ 2)) * g₁ w₂ := by
      have hg1 : g₁ w₂ = 1 / ((|w₂| : ℝ) * |L - w₂|) := by dsimp only [g₁]; simp [hw₂0, hw₂L]
      rw [hg1, norm_inv, ← one_div]
      exact (one_div_le_one_div_of_le (by positivity) (hsep w₂ hw₂0 hw₂L)).trans_eq
        (by dsimp only [L]; ring)
    have hD₁_inv : ‖D₁⁻¹‖ ≤ (1 / (2 * Real.pi ^ 2)) * g₁ w₁ := by
      have hg1 : g₁ w₁ = 1 / ((|w₁| : ℝ) * |L - w₁|) := by dsimp only [g₁]; simp [hw₁0, hw₁L]
      rw [hg1, norm_inv, hD_norm, ← one_div]
      have hle : 2 * Real.pi ^ 2 * ((|w₁| : ℝ) * |L - w₁|) ≤
          4 * Real.pi ^ 2 * ((|w₁| : ℝ) * |L - w₁|) := by nlinarith [sq_nonneg Real.pi]
      exact (one_div_le_one_div_of_le (by positivity) hle).trans_eq (by ring)
    have hinv_prod : ‖(Λ₁ * Λ₂)⁻¹ - (D₁ * D₂)⁻¹‖ ≤
        (‖eigenvalueShift ν z (m : ℤ)‖ / (16 * Real.pi ^ 6)) *
          (g₂ w₁ * g₁ w₂ + g₁ w₁ * g₂ w₂) := by
      have ht1 := mul_le_mul hinv₁ hΛ₂_inv (norm_nonneg _) (by positivity)
      have ht2 := mul_le_mul hD₁_inv hinv₂ (norm_nonneg _) (by positivity)
      refine (norm_inv_prod_sub_inv_prod_le hΛ₁_ne hΛ₂_ne hD₁_ne hD₂_ne).trans ?_
      linarith [show (‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 4) * g₂ w₁) *
            ((1 / (2 * Real.pi ^ 2)) * g₁ w₂) +
            ((1 / (2 * Real.pi ^ 2)) * g₁ w₁) *
            (‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 4) * g₂ w₂) =
            (‖eigenvalueShift ν z (m : ℤ)‖ / (16 * Real.pi ^ 6)) *
              (g₂ w₁ * g₁ w₂ + g₁ w₁ * g₂ w₂) by ring]
    exact (mul_le_mul hnum hinv_prod (norm_nonneg _) (pow_nonneg hM_nn 3)).trans_eq (by ring)

private lemma norm_twoDim_sub_model_le {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - s * k)‖)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hharm : (∑' k : ℤ, if k = 0 ∨ k = ((2 * m + ν : ℕ) : ℤ) then (0 : ℝ)
      else 1 / ((|k| : ℝ) * |((2 * m + ν : ℕ) : ℤ) - k|)) ≤
      C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) / ((2 * m + ν : ℕ) : ℝ))
    (hsq : (∑' k : ℤ, if k = 0 ∨ k = ((2 * m + ν : ℕ) : ℤ) then (0 : ℝ)
      else 1 / (((k : ℝ) ^ 2) * ((((2 * m + ν : ℕ) : ℤ) - k : ℝ) ^ 2))) ≤
      C₂ / ((2 * m + ν : ℕ) : ℝ) ^ 2) :
    ‖(∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = s * (2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (s * (2 * (m : ℤ) + (ν : ℤ)) - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) - s * p.1) *
              eigenvalueShift ν z ((m : ℤ) - s * (p.1 + p.2)))) -
      (∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = s * (2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (s * (2 * (m : ℤ) + (ν : ℤ)) - p.1 - p.2) /
            (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) *
              (((s * (2 * (m : ℤ) + (ν : ℤ)) : ℤ) : ℂ) - (p.1 : ℂ)) *
              (p.1 + p.2 : ℂ) *
              (((s * (2 * (m : ℤ) + (ν : ℤ)) : ℤ) : ℂ) - (p.1 : ℂ) - (p.2 : ℂ))))‖ ≤
      (potentialFourierSup q ^ 3 * C₁ * C₂ / (8 * Real.pi ^ 6)) *
        ‖eigenvalueShift ν z (m : ℤ)‖ *
        Real.log (((2 * m + ν : ℕ) : ℝ) + 2) / ((2 * m + ν : ℕ) : ℝ) ^ 3 := by
  set K : ℕ := 2 * m + ν
  set L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
  have hK_int : (K : ℤ) = 2 * (m : ℤ) + (ν : ℤ) := by omega
  have hL_eq : L = s * (K : ℤ) := by dsimp only [L]; rw [hK_int]
  set M : ℝ := potentialFourierSup q
  have hM_nn : 0 ≤ M := potentialFourierSup_nonneg q
  have hsum1 : Summable (fun p : ℤ × ℤ ↦
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then (0 : ℂ) else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
            potentialFourierCoeff q (L - p.1 - p.2) /
          (eigenvalueShift ν z ((m : ℤ) - s * p.1) *
            eigenvalueShift ν z ((m : ℤ) - s * (p.1 + p.2)))) :=
    summable_twoDim_shift hq hsep (fun p ↦ potentialFourierCoeff q (L - p.1 - p.2))
      ⟨M, hM_nn, fun p ↦ norm_potentialFourierCoeff_le_sup hq (L - p.1 - p.2)⟩
  have hsum2 : Summable (fun p : ℤ × ℤ ↦
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then (0 : ℂ) else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
            potentialFourierCoeff q (L - p.1 - p.2) /
          (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * ((L : ℂ) - (p.1 : ℂ)) *
            (p.1 + p.2 : ℂ) * ((L : ℂ) - (p.1 : ℂ) - (p.2 : ℂ)))) := by
    rcases hs with rfl | rfl
    · simpa only [L, one_mul, ← hK_int] using summable_b2ModelSum hq K
    · simpa only [L, neg_mul, one_mul, ← hK_int, Int.cast_neg] using summable_b2NegModelSum hq K
  rw [← hsum1.tsum_sub hsum2]
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1, p.2 - p.1), invFun := fun p ↦ (p.1, p.1 + p.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp, right_inv := fun ⟨a, b⟩ ↦ by simp }
  let g₁ : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else 1 / ((|k| : ℝ) * |L - k|)
  let g₂ : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else
    1 / (((k : ℝ) ^ 2) * (((L : ℝ) - (k : ℝ)) ^ 2))
  have hg₁_nn : ∀ k : ℤ, 0 ≤ g₁ k := fun k ↦ by dsimp only [g₁]; split_ifs <;> positivity
  have hg₂_nn : ∀ k : ℤ, 0 ≤ g₂ k := fun k ↦ by dsimp only [g₂]; split_ifs <;> positivity
  have hg₁_sum : Summable g₁ := summable_inv_natAbs_mul_sub L
  have hg₂_sum : Summable g₂ := by simpa only [g₂, Int.cast_sub] using summable_inv_sq_mul_sub_sq L
  have hprod21 : Summable (fun p : ℤ × ℤ ↦ g₂ p.1 * g₁ p.2) :=
    hg₂_sum.mul_of_nonneg hg₁_sum hg₂_nn hg₁_nn
  have hprod12 : Summable (fun p : ℤ × ℤ ↦ g₁ p.1 * g₂ p.2) :=
    hg₁_sum.mul_of_nonneg hg₂_sum hg₁_nn hg₂_nn
  have hdom_sum : Summable (fun p : ℤ × ℤ ↦
      (M ^ 3 * ‖eigenvalueShift ν z (m : ℤ)‖ / (16 * Real.pi ^ 6)) *
        (g₂ p.1 * g₁ p.2 + g₁ p.1 * g₂ p.2)) :=
    (hprod21.add hprod12).mul_left _
  have htsum_g₁ : (∑' k : ℤ, g₁ k) ≤ C₁ * Real.log ((K : ℝ) + 2) / (K : ℝ) := by
    have heq : (∑' k : ℤ, g₁ k) = ∑' k : ℤ,
        if k = 0 ∨ k = (K : ℤ) then (0 : ℝ) else 1 / ((|k| : ℝ) * |(K : ℤ) - k|) := by
      rcases hs with rfl | rfl
      · simp [g₁, hL_eq]
      · rw [← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun k ↦ ?_
        simp only [Equiv.neg_apply, g₁, hL_eq, neg_mul, one_mul]
        have hiff : (-k = 0 ∨ -k = -(K : ℤ)) ↔ (k = 0 ∨ k = (K : ℤ)) := by omega
        rw [if_congr hiff rfl rfl]
        split_ifs with h
        · rfl
        · rw [Int.cast_neg, abs_neg, show -(K : ℤ) - -k = -((K : ℤ) - k) by omega, abs_neg]
    rw [heq]; exact hharm
  have htsum_g₂ : (∑' k : ℤ, g₂ k) ≤ C₂ / (K : ℝ) ^ 2 := by
    have h1 := tsum_inv_sq_mul_sub_sq_sign (K := K) hs
    have h2 : (∑' k : ℤ, g₂ k) = ∑' k : ℤ, if k = 0 ∨ k = (K : ℤ) then (0 : ℝ) else
        1 / (((k : ℝ) ^ 2) * ((((K : ℤ) : ℝ) - (k : ℝ)) ^ 2)) := by
      simpa only [g₂, hL_eq, Int.cast_mul, Int.cast_natCast] using h1
    rw [h2]; exact hsq
  have hpt : ∀ p : ℤ × ℤ,
      ‖(if (shear p).1 = 0 ∨ (shear p).2 = 0 ∨ (shear p).1 = L ∨
            (shear p).1 + (shear p).2 = 0 ∨ (shear p).1 + (shear p).2 = L then (0 : ℂ) else
          potentialFourierCoeff q (shear p).1 * potentialFourierCoeff q (shear p).2 *
              potentialFourierCoeff q (L - (shear p).1 - (shear p).2) /
            (eigenvalueShift ν z ((m : ℤ) - s * (shear p).1) *
              eigenvalueShift ν z ((m : ℤ) - s * ((shear p).1 + (shear p).2)))) -
        (if (shear p).1 = 0 ∨ (shear p).2 = 0 ∨ (shear p).1 = L ∨
            (shear p).1 + (shear p).2 = 0 ∨ (shear p).1 + (shear p).2 = L then (0 : ℂ) else
          potentialFourierCoeff q (shear p).1 * potentialFourierCoeff q (shear p).2 *
              potentialFourierCoeff q (L - (shear p).1 - (shear p).2) /
            (16 * (Real.pi : ℂ) ^ 4 * ((shear p).1 : ℂ) * ((L : ℂ) - ((shear p).1 : ℂ)) *
              ((shear p).1 + (shear p).2 : ℂ) *
                ((L : ℂ) - ((shear p).1 : ℂ) - ((shear p).2 : ℂ))))‖ ≤
        (M ^ 3 * ‖eigenvalueShift ν z (m : ℤ)‖ / (16 * Real.pi ^ 6)) *
          (g₂ p.1 * g₁ p.2 + g₁ p.1 * g₂ p.2) := fun ⟨w₁, w₂⟩ ↦ by
    dsimp only [shear, Equiv.coe_fn_mk]
    have h12 : w₁ + (w₂ - w₁) = w₂ := by omega
    have hLsub : L - w₁ - (w₂ - w₁) = L - w₂ := by omega
    have h12c : (w₁ : ℂ) + ((w₂ - w₁ : ℤ) : ℂ) = (w₂ : ℂ) := by push_cast; ring
    have hLc : (L : ℂ) - (w₁ : ℂ) - ((w₂ - w₁ : ℤ) : ℂ) = (L : ℂ) - (w₂ : ℂ) := by push_cast; ring
    simp_rw [h12, hLsub, h12c, hLc]
    exact norm_twoDim_sub_model_term_le hq hs hsep w₁ w₂
  have hnorm_le :
      (∑' p : ℤ × ℤ, ‖(if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then (0 : ℂ)
          else potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (L - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) - s * p.1) *
              eigenvalueShift ν z ((m : ℤ) - s * (p.1 + p.2)))) -
        (if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then (0 : ℂ) else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (L - p.1 - p.2) /
            (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * ((L : ℂ) - (p.1 : ℂ)) *
              (p.1 + p.2 : ℂ) * ((L : ℂ) - (p.1 : ℂ) - (p.2 : ℂ))))‖) ≤
      (M ^ 3 * ‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 6)) *
        ((∑' k : ℤ, g₁ k) * ∑' k : ℤ, g₂ k) := by
    rw [← shear.tsum_eq]
    have hsum_sh := shear.summable_iff.mpr (hsum1.sub hsum2).norm
    calc
      _ ≤ ∑' p : ℤ × ℤ, (M ^ 3 * ‖eigenvalueShift ν z (m : ℤ)‖ / (16 * Real.pi ^ 6)) *
            (g₂ p.1 * g₁ p.2 + g₁ p.1 * g₂ p.2) := hsum_sh.tsum_le_tsum hpt hdom_sum
      _ = (M ^ 3 * ‖eigenvalueShift ν z (m : ℤ)‖ / (16 * Real.pi ^ 6)) *
            ((∑' p : ℤ × ℤ, g₂ p.1 * g₁ p.2) + ∑' p : ℤ × ℤ, g₁ p.1 * g₂ p.2) := by
        rw [tsum_mul_left, hprod21.tsum_add hprod12]
      _ = (M ^ 3 * ‖eigenvalueShift ν z (m : ℤ)‖ / (16 * Real.pi ^ 6)) *
            ((∑' k : ℤ, g₂ k) * (∑' k : ℤ, g₁ k) + (∑' k : ℤ, g₁ k) * (∑' k : ℤ, g₂ k)) := by
        rw [← tsum_mul_tsum_of_summable_norm hg₂_sum.norm hg₁_sum.norm,
          ← tsum_mul_tsum_of_summable_norm hg₁_sum.norm hg₂_sum.norm]
      _ = (M ^ 3 * ‖eigenvalueShift ν z (m : ℤ)‖ / (8 * Real.pi ^ 6)) *
            ((∑' k : ℤ, g₁ k) * ∑' k : ℤ, g₂ k) := by ring
  have hprod_le : (∑' k : ℤ, g₁ k) * (∑' k : ℤ, g₂ k) ≤
      (C₁ * Real.log ((K : ℝ) + 2) / (K : ℝ)) * (C₂ / (K : ℝ) ^ 2) :=
    mul_le_mul htsum_g₁ htsum_g₂ (tsum_nonneg hg₂_nn) (by
      have hlog : 0 ≤ Real.log ((K : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
      positivity)
  refine (norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm).trans (hnorm_le.trans ?_)
  exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)

/-- **Model-sum comparison** (`main.tex` Eqs. (32) and (46)):
for $m \ge N$ and $\|z - \mu_{m,\nu}\| \le R$, the exact shifted Fourier sums differ from their
model sums by $O(|\Lambda_{m,\nu}(z)| / m^2)$ at second order and
$O(|\Lambda_{m,\nu}(z)| \log(m + 2) / m^3)$ at third order. -/
theorem exists_norm_sum_sub_modelSum_le (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ‖a1Sum ν q z m - a1ModelSum q (2 * m + ν)‖ ≤
          C * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 ∧
        ‖b1Sum ν q z m - b1ModelSum q (2 * m + ν)‖ ≤
          C * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 ∧
        ‖b1PrimeSum ν q z m - b1NegModelSum q (2 * m + ν)‖ ≤
          C * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 ∧
        ‖b2Sum ν q z m - b2ModelSum q (2 * m + ν)‖ ≤
          C * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 3 ∧
        ‖b2PrimeSum ν q z m - b2NegModelSum q (2 * m + ν)‖ ≤
          C * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 3 := by
  obtain ⟨N₀, hN₀, hsep⟩ := exists_eigenvalueShift_separation ν R
  obtain ⟨C₁, hC₁, hharm⟩ := exists_tsum_inv_natAbs_mul_sub_le
  obtain ⟨C₂, hC₂, hsq⟩ := exists_tsum_inv_sq_mul_sub_sq_le
  set M : ℝ := potentialFourierSup q
  have hM_nn : 0 ≤ M := potentialFourierSup_nonneg q
  set Lν : ℝ := 1 + max (Real.log ((ν : ℝ) + 3)) 0
  have hLν_nn : 0 ≤ Lν := by positivity
  set D₁ : ℝ := M ^ 2 * C₂ / (8 * Real.pi ^ 4)
  set D₂ : ℝ := (M ^ 3 * C₁ * C₂ / (8 * Real.pi ^ 6)) * Lν
  set C : ℝ := max (max D₁ D₂) 1
  refine ⟨max N₀ 2, C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), le_max_right _ _,
    fun m hm z hz ↦ ?_⟩
  have hmN₀ : N₀ ≤ m := (le_max_left _ _).trans hm
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set K : ℕ := 2 * m + ν
  have hK1 : 1 ≤ K := by omega
  have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show m ≤ K by omega)
  have hsep_pos : ∀ k : ℤ, k ≠ 0 → k ≠ (1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - (1 : ℤ) * k)‖ := fun k hk0 hkK ↦ by
    simpa only [one_mul] using ((hsep m hmN₀ z hz).1 k hk0 (by simpa using hkK)).2.2.1
  have hsep_neg : ∀ k : ℤ, k ≠ 0 → k ≠ (-1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(-1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - (-1 : ℤ) * k)‖ := fun k hk0 hkK ↦ by
    simp only [neg_mul, one_mul, sub_neg_eq_add] at hkK ⊢
    rw [show |-(2 * (m : ℤ) + (ν : ℤ)) - k| = |(2 * (m : ℤ) + (ν : ℤ)) + k| by
      rw [← abs_neg]; congr 1; omega]
    exact ((hsep m hmN₀ z hz).2 k hk0 hkK).1
  have h1_step : ∀ {X : ℝ}, X ≤ D₁ * ‖eigenvalueShift ν z (m : ℤ)‖ / (K : ℝ) ^ 2 →
      X ≤ C * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 := fun hX ↦ by
    calc
      _ ≤ D₁ * ‖eigenvalueShift ν z (m : ℤ)‖ / (K : ℝ) ^ 2 := hX
      _ ≤ D₁ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ ≤ C * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 := by
        gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  have hlogK_le : Real.log ((K : ℝ) + 2) ≤ Lν * Real.log ((m : ℝ) + 2) := by
    have hlog_m_ge1 : 1 ≤ Real.log ((m : ℝ) + 2) := by
      have hm4 : Real.exp 1 ≤ (m : ℝ) + 2 := by
        have hm_r : (4 : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (show 4 ≤ m + 2 by omega)
        linarith [Real.exp_one_lt_d9]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hm4
    have hK_le_prod : (K : ℝ) + 2 ≤ ((m : ℝ) + 2) * ((ν : ℝ) + 3) := by
      have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hν_nn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
      have hK_eq : (K : ℝ) = 2 * (m : ℝ) + (ν : ℝ) := by push_cast [K]; ring
      nlinarith
    have hlog_prod : Real.log ((K : ℝ) + 2) ≤
        Real.log ((m : ℝ) + 2) + Real.log ((ν : ℝ) + 3) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hK_le_prod
    have h1 : Real.log ((ν : ℝ) + 3) ≤ max (Real.log ((ν : ℝ) + 3)) 0 * Real.log ((m : ℝ) + 2) :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hlog_m_ge1)
    dsimp only [Lν]; linarith
  have h2_step : ∀ {X : ℝ},
      X ≤ (M ^ 3 * C₁ * C₂ / (8 * Real.pi ^ 6)) * ‖eigenvalueShift ν z (m : ℤ)‖ *
          Real.log ((K : ℝ) + 2) / (K : ℝ) ^ 3 →
      X ≤ C * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 3 := fun hX ↦ by
    have hlog_m_nn : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc
      _ ≤ (M ^ 3 * C₁ * C₂ / (8 * Real.pi ^ 6)) * ‖eigenvalueShift ν z (m : ℤ)‖ *
            (Lν * Real.log ((m : ℝ) + 2)) / (K : ℝ) ^ 3 :=
        hX.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogK_le (by positivity)) (by positivity))
      _ = D₂ * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (K : ℝ) ^ 3 := by
        dsimp only [D₂]; ring
      _ ≤ D₂ * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ ≤ C * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 3 := by
        gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  have ha1 : ‖a1Sum ν q z m - a1ModelSum q K‖ ≤
      C * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 := by
    have h := norm_oneDim_sub_model_le hq (Or.inl rfl) hsep_pos (hsq K hK1)
      (fun k ↦ potentialFourierCoeff q (-k)) (fun k ↦ norm_potentialFourierCoeff_le_sup hq (-k))
    rw [a1Sum_def, a1ModelSum_def]
    exact h1_step (by
      simpa only [one_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, K, D₁, M] using h)
  have hb1 : ‖b1Sum ν q z m - b1ModelSum q K‖ ≤
      C * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 := by
    have h := norm_oneDim_sub_model_le hq (Or.inl rfl) hsep_pos (hsq K hK1)
      (fun k ↦ potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ) - k))
      (fun k ↦ norm_potentialFourierCoeff_le_sup hq _)
    rw [b1Sum_def, b1ModelSum_def]
    exact h1_step (by
      simpa only [one_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, K, D₁, M] using h)
  have hb1' : ‖b1PrimeSum ν q z m - b1NegModelSum q K‖ ≤
      C * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 := by
    have h := norm_oneDim_sub_model_le hq (Or.inr rfl) hsep_neg (hsq K hK1)
      (fun k ↦ potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)) - k))
      (fun k ↦ norm_potentialFourierCoeff_le_sup hq _)
    rw [b1PrimeSum_def, b1NegModelSum_def]
    exact h1_step (by
      simpa only [neg_mul, one_mul, sub_neg_eq_add, Int.cast_neg, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, K, D₁, M]
        using h)
  have hb2 : ‖b2Sum ν q z m - b2ModelSum q K‖ ≤
      C * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 3 := by
    have h := norm_twoDim_sub_model_le hq (Or.inl rfl) hsep_pos hC₁ (hharm K hK1) (hsq K hK1)
    rw [b2Sum_def, b2ModelSum_def]
    have h' : ‖(∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = 2 * (m : ℤ) + (ν : ℤ) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ) - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) - p.1) * eigenvalueShift ν z ((m : ℤ) - p.1 - p.2))) -
      (∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = (K : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = (K : ℤ) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q ((K : ℤ) - p.1 - p.2) /
            (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * ((K : ℤ) - p.1 : ℂ) *
              (p.1 + p.2 : ℂ) * ((K : ℤ) - p.1 - p.2 : ℂ)))‖ ≤
        (M ^ 3 * C₁ * C₂ / (8 * Real.pi ^ 6)) * ‖eigenvalueShift ν z (m : ℤ)‖ *
          Real.log ((K : ℝ) + 2) / (K : ℝ) ^ 3 := by
      simpa only [one_mul, sub_add_eq_sub_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, K, M] using h
    exact h2_step h'
  have hb2' : ‖b2PrimeSum ν q z m - b2NegModelSum q K‖ ≤
      C * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 3 := by
    have h := norm_twoDim_sub_model_le hq (Or.inr rfl) hsep_neg hC₁ (hharm K hK1) (hsq K hK1)
    rw [b2PrimeSum_def, b2NegModelSum_def]
    have h' : ‖(∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)) - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2))) -
      (∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(K : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -(K : ℤ) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (-(K : ℤ) - p.1 - p.2) /
            (16 * (Real.pi : ℂ) ^ 4 * (p.1 : ℂ) * (-(K : ℤ) - p.1 : ℂ) *
              (p.1 + p.2 : ℂ) * (-(K : ℤ) - p.1 - p.2 : ℂ)))‖ ≤
        (M ^ 3 * C₁ * C₂ / (8 * Real.pi ^ 6)) * ‖eigenvalueShift ν z (m : ℤ)‖ *
          Real.log ((K : ℝ) + 2) / (K : ℝ) ^ 3 := by
      simpa only [neg_mul, one_mul, sub_neg_eq_add, add_assoc, Int.cast_neg, Int.cast_add,
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, K, M] using h
    exact h2_step h'
  exact ⟨ha1, hb1, hb1', hb2, hb2'⟩

/-! ### Eigenvalue localization (Lemma 2) and second-order bounds (Lemma 3) -/

private lemma exists_log_pow_div_le_inv (k : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m →
      (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ k ≤ 1 / (m : ℝ) ^ (k - 1) := by
  by_cases hk : k = 0
  · subst hk; exact ⟨2, le_rfl, fun _ _ ↦ by simp⟩
  have hlim : Tendsto (fun x : ℝ ↦ Real.log (x + 2) / x ^ ((1 : ℝ) / (k : ℝ)))
      Filter.atTop (𝓝 0) := by
    have hk_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
    have hbase : Tendsto (fun y : ℝ ↦ Real.log y / y ^ ((1 : ℝ) / (k : ℝ)))
        Filter.atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hk_pos).tendsto_div_nhds_zero
    have h1 := hbase.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have h2 : Tendsto (fun x : ℝ ↦ ((x + 2) / x) ^ ((1 : ℝ) / (k : ℝ)))
        Filter.atTop (𝓝 1) := by
      have hrat : Tendsto (fun x : ℝ ↦ (x + 2) / x) Filter.atTop (𝓝 1) := by
        have hlim' : Tendsto (fun x : ℝ ↦ 1 + 2 / x) Filter.atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at hlim'
        exact hlim'.congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
      simpa only [Real.one_rpow, Function.comp_def] using
        (Real.continuousAt_rpow_const 1 ((1 : ℝ) / (k : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hrat
    have hmul := h1.mul h2
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, id_eq]
    rw [Real.div_rpow (by linarith) hx.le]
    have hne : (x + 2) ^ ((1 : ℝ) / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp [hne]
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.1
    (hlim.comp tendsto_natCast_atTop_atTop)).2 1 zero_lt_one).exists_forall_of_atTop
  refine ⟨max N₀ 2, le_max_right _ _, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlt1 : Real.log ((m : ℝ) + 2) / (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ 1 :=
    (hN₀ m ((le_max_left _ _).trans hm)).le
  have hlog_le : Real.log ((m : ℝ) + 2) ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    (div_le_one (Real.rpow_pos_of_pos hm_pos _)).mp hlt1
  have hpow_le : Real.log ((m : ℝ) + 2) ^ k ≤ (m : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog_le k
    rw [← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) k, ← Real.rpow_mul hm_pos.le,
      show ((1 : ℝ) / (k : ℝ)) * (k : ℝ) = 1 by field_simp [Nat.cast_ne_zero.mpr hk],
      Real.rpow_one] at h1
    exact h1
  rw [div_pow]
  calc
    Real.log ((m : ℝ) + 2) ^ k / (m : ℝ) ^ k ≤ (m : ℝ) / (m : ℝ) ^ k :=
      div_le_div_of_nonneg_right hpow_le (by positivity)
    _ = 1 / (m : ℝ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      field_simp [hm_pos.ne']

private lemma exists_log_sq_div_sq_le_oscillatoryModulus (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hq_ne : ¬ (q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m →
      (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 ≤ oscillatoryModulus q (2 * m + ν) := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_pos_oscillatoryModulus_ge_inv hq hq_ne
  have hlim : Tendsto (fun m : ℕ ↦ ((2 * (m : ℝ) + (ν : ℝ)) / c₀) *
      (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2) Filter.atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log (x + 2) / x ^ (1 / 2 : ℝ)) Filter.atTop (𝓝 0) := by
      have hbase : Tendsto (fun y : ℝ ↦ Real.log y / y ^ (1 / 2 : ℝ)) Filter.atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have hcomp := hbase.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      have hrat : Tendsto (fun x : ℝ ↦ ((x + 2) / x) ^ (1 / 2 : ℝ)) Filter.atTop (𝓝 1) := by
        have hr : Tendsto (fun x : ℝ ↦ (x + 2) / x) Filter.atTop (𝓝 1) := by
          have hl : Tendsto (fun x : ℝ ↦ 1 + 2 / x) Filter.atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
          rw [add_zero] at hl
          exact hl.congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
        simpa only [Real.one_rpow, Function.comp_def] using
          (Real.continuousAt_rpow_const 1 (1 / 2 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hr
      have hm := hcomp.mul hrat
      rw [zero_mul] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Function.comp_apply, id_eq]
      rw [Real.div_rpow (by linarith) hx.le]
      have hne : (x + 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
      field_simp [hne]
    have hsq := (h1.comp tendsto_natCast_atTop_atTop).mul (h1.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hsq
    have hcoeff : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + (ν : ℝ)) / (c₀ * (m : ℝ)))
        Filter.atTop (𝓝 (2 / c₀)) := by
      have hl : Tendsto (fun m : ℕ ↦ 2 / c₀ + ((ν : ℝ) / c₀) / (m : ℝ))
          Filter.atTop (𝓝 (2 / c₀ + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hl
      refine hl.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm0, hc₀.ne']
    have hprod := hcoeff.mul hsq
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Function.comp_apply]
    have hrpow : ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (m : ℝ) := by
      rw [sq, ← Real.rpow_add hm_pos]; norm_num
    field_simp [hm_pos.ne', hc₀.ne']
    rw [hrpow]
    ring
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.1 hlim).2 1 zero_lt_one).exists_forall_of_atTop
  refine ⟨max N₀ 2, le_max_right _ _, fun m hm ↦ ?_⟩
  have hK1 : 1 ≤ 2 * m + ν := by omega
  have hK_pos : (0 : ℝ) < ((2 * m + ν : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := (hN₀ m ((le_max_left _ _).trans hm)).le
  have h2 : (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 ≤ c₀ / ((2 * m + ν : ℕ) : ℝ) := by
    rw [le_div_iff₀ hK_pos]
    have hK_eq : ((2 * m + ν : ℕ) : ℝ) = 2 * (m : ℝ) + (ν : ℝ) := by push_cast; ring
    rw [hK_eq, mul_comm]
    have h1' := mul_le_mul_of_nonneg_left h1 hc₀.le
    rw [mul_one] at h1'
    have heq : c₀ * ((2 * (m : ℝ) + (ν : ℝ)) / c₀ * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2) =
        (2 * (m : ℝ) + (ν : ℝ)) * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 := by
      field_simp [hc₀.ne']
    linarith
  exact h2.trans (hlow (2 * m + ν) hK1)

private lemma norm_shift_le_of_dominant_mode {ν m : ℕ} {z : ℂ} {u v a b qv r : ℂ}
    {C₀ ρ : ℝ} (hC₀ : 0 < C₀) (hρ_nn : 0 ≤ ρ) (hm1 : 1 ≤ m)
    (hu_gt : (1 / 2 : ℝ) ≤ ‖u‖) (hu_le : ‖u‖ ≤ 1) (hv_le : ‖v‖ ≤ 1)
    (heq : (eigenvalueShift ν z (m : ℤ) - a) * u = (qv + b) * v + r)
    (ha : ‖a‖ ≤ C₀ * ρ / (m : ℝ) + C₀ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2)
    (hb : ‖b‖ ≤ C₀ * ρ / (m : ℝ) + C₀ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2)
    (hqv : ‖qv‖ ≤ ρ) (hr : ‖r‖ ≤ C₀ * ρ)
    (hm_big : 8 * C₀ ≤ (m : ℝ) ^ 2) :
    ‖eigenvalueShift ν z (m : ℤ)‖ ≤ (12 * C₀ + 4) * ρ := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hρ_div : C₀ * ρ / (m : ℝ) ≤ C₀ * ρ := div_le_self (by positivity) hm_ge1
  have hΛ_term : C₀ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 ≤
      (1 / 8) * ‖eigenvalueShift ν z (m : ℤ)‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (eigenvalueShift ν z (m : ℤ))]
  have ha_le : ‖a‖ ≤ C₀ * ρ + (1 / 8) * ‖eigenvalueShift ν z (m : ℤ)‖ := by linarith
  have hb_le : ‖b‖ ≤ C₀ * ρ + (1 / 8) * ‖eigenvalueShift ν z (m : ℤ)‖ := by linarith
  have h1 : eigenvalueShift ν z (m : ℤ) * u = a * u + (qv + b) * v + r := by
    linear_combination heq
  have hmain : (1 / 2) * ‖eigenvalueShift ν z (m : ℤ)‖ ≤
      ‖a‖ * ‖u‖ + (‖qv‖ + ‖b‖) * ‖v‖ + ‖r‖ := by
    have hmul : (1 / 2) * ‖eigenvalueShift ν z (m : ℤ)‖ ≤ ‖eigenvalueShift ν z (m : ℤ)‖ * ‖u‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu_gt (norm_nonneg _)
    calc
      (1 / 2) * ‖eigenvalueShift ν z (m : ℤ)‖ ≤ ‖eigenvalueShift ν z (m : ℤ)‖ * ‖u‖ := hmul
      _ = ‖eigenvalueShift ν z (m : ℤ) * u‖ := (norm_mul _ _).symm
      _ = ‖a * u + (qv + b) * v + r‖ := by rw [h1]
      _ ≤ ‖a * u‖ + ‖(qv + b) * v‖ + ‖r‖ := by
        linarith [norm_add_le (a * u + (qv + b) * v) r, norm_add_le (a * u) ((qv + b) * v)]
      _ = ‖a‖ * ‖u‖ + ‖qv + b‖ * ‖v‖ + ‖r‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖a‖ * ‖u‖ + (‖qv‖ + ‖b‖) * ‖v‖ + ‖r‖ := by gcongr; exact norm_add_le qv b
  have hau : ‖a‖ * ‖u‖ ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg _) hu_le
  have hqv_b_v : (‖qv‖ + ‖b‖) * ‖v‖ ≤ ‖qv‖ + ‖b‖ :=
    mul_le_of_le_one_right (add_nonneg (norm_nonneg _) (norm_nonneg _)) hv_le
  linarith

private lemma inner_hillMode_norm_le_one (ν : ℕ) {Ψ : HillSpace} (hnorm : ‖Ψ‖ = 1) (k : ℤ) :
    ‖⟪hillMode ν k, Ψ⟫_ℂ‖ ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (hillMode ν k) Ψ
  rwa [norm_hillMode, hnorm, mul_one] at h

private lemma exists_norm_eigenvalue_sub_le_of_ae_zero (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hq_ae : q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) (R : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        eigenvalueShift ν z (m : ℤ) = 0 := by
  obtain ⟨N₁, hN₁, hsep⟩ := exists_eigenvalueShift_separation ν R
  obtain ⟨N₂, C₂, _, _, hdec⟩ := exists_eigenfunction_mode_decomposition ν hq R
  refine ⟨max (max N₁ N₂) (Nat.ceil (Real.sqrt (2 * C₂)) + 2), by omega,
    fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
  have hmN₂ : N₂ ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hpot0 : ∀ l : ℤ, potentialModeInner ν Ψ l = 0 := fun l ↦ by
    rw [potentialModeInner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hq_ae] with x hx
    simp [hx]
  have hm_eq : eigenvalueShift ν z (m : ℤ) * ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ = 0 := by
    rw [eigenvalueShift_mul_inner_hillMode hq hΨ (m : ℤ), hpot0]
  have hn_eq : eigenvalueShift ν z (m : ℤ) *
      ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ = 0 := by
    rw [← eigenvalueShift_neg_sub ν z (m : ℤ),
      eigenvalueShift_mul_inner_hillMode hq hΨ (-(m : ℤ) - (ν : ℤ)), hpot0]
  obtain ⟨_, _, _, huv⟩ := hdec m hmN₂ z hz Ψ hΨ hnorm
  have hC₂_lt : C₂ / (m : ℝ) ^ 2 ≤ 1 / 2 := by
    have hm_ge : Real.sqrt (2 * C₂) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (Real.sqrt (2 * C₂)) ≤ m by omega))
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : 2 * C₂ ≤ (m : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm_ge 2
      have h2 : Real.sqrt (2 * C₂) ^ 2 = 2 * C₂ := Real.sq_sqrt (by positivity)
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have huv_ge : 1 / 2 ≤ ‖⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ‖ ^ 2 +
      ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ‖ ^ 2 := by
    have h1 := (abs_le.mp huv).1
    linarith
  by_contra hne
  have hu0 : ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ = 0 :=
    (mul_eq_zero.mp hm_eq).resolve_left hne
  have hv0 : ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ = 0 :=
    (mul_eq_zero.mp hn_eq).resolve_left hne
  rw [hu0, hv0, norm_zero, zero_pow two_ne_zero, add_zero] at huv_ge
  norm_num at huv_ge

/-- **Asymptotic eigenvalue localization for mean-zero potentials** (`main.tex` Lemma 2,
Eq. (31)): for $q \in L^1([0, 1])$ with $q_0 = 0$ and any radius $R \in \mathbb{R}$, every
normalized eigenpair $(z, \Psi)$ of $L_{q, (-1)^\nu}$ with $\|z - \mu_{m,\nu}\| \le R$ for
$m \ge N$ satisfies $\|z - \mu_{m,\nu}\| \le C \cdot \mathrm{oscillatoryModulus}(q, 2m + \nu)$. -/
theorem exists_norm_eigenvalue_sub_le_oscillatoryModulus_of_meanZero (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ C * oscillatoryModulus q (2 * m + ν) := by
  by_cases hq_ae : q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0
  · obtain ⟨N, hN2, hzero⟩ := exists_norm_eigenvalue_sub_le_of_ae_zero ν hq hq_ae R
    refine ⟨N, 1, zero_lt_one, hN2, fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
    have h0 := hzero m hm z hz Ψ hΨ hnorm
    rw [eigenvalueShift_def] at h0
    rw [h0, norm_zero, one_mul]
    exact oscillatoryModulus_nonneg q (2 * m + ν)
  obtain ⟨N_sep, hN_sep, hsep⟩ := exists_eigenvalueShift_separation ν R
  obtain ⟨N_dec, C_dec, hC_dec, _, hdec⟩ := exists_eigenfunction_mode_decomposition ν hq R
  obtain ⟨N_rem, C_rem, hC_rem, _, hrem⟩ := exists_norm_iteration_remainder_le ν hq R
  obtain ⟨N_mod, C_mod, hC_mod, _, hmod⟩ := exists_norm_sum_sub_modelSum_le ν hq R
  obtain ⟨C_a1, hC_a1, ha1_mod⟩ := exists_norm_a1ModelSum_le hq hq₀
  obtain ⟨C_b1, hC_b1, hb1_mod⟩ := exists_norm_b1ModelSum_le hq hq₀
  obtain ⟨C_b1', hC_b1', hb1'_mod⟩ := exists_norm_b1NegModelSum_le hq hq₀
  obtain ⟨N_log, _, hlog_rho⟩ := exists_log_sq_div_sq_le_oscillatoryModulus ν hq hq_ae
  set C₀ : ℝ := max (max (max C_a1 (max C_b1 C_b1')) C_mod) C_rem
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hC_rem (le_max_right _ _)
  set N_big : ℕ := max (Nat.ceil (Real.sqrt (8 * C₀)) + 1) (Nat.ceil (Real.sqrt (2 * C_dec)) + 1)
  set N : ℕ := max (max (max (max N_sep N_dec) (max N_rem N_mod)) (max N_log N_big)) 2
  refine ⟨N, 12 * C₀ + 4, by positivity, le_max_right _ _, fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
  have hN_l : max (max (max N_sep N_dec) (max N_rem N_mod)) (max N_log N_big) ≤ m :=
    (le_max_left _ _).trans hm
  have hm_sep : N_sep ≤ m :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN_l
  have hm_dec : N_dec ≤ m :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN_l
  have hm_rem : N_rem ≤ m :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN_l
  have hm_mod : N_mod ≤ m :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN_l
  have hm_log : N_log ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_l
  have hm_big : N_big ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_l
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  set K : ℕ := 2 * m + ν
  have hK1 : 1 ≤ K := by omega
  have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show m ≤ K by omega)
  have hρ_nn : 0 ≤ oscillatoryModulus q K := oscillatoryModulus_nonneg q K
  have h8C₀ : 8 * C₀ ≤ (m : ℝ) ^ 2 := by
    have h1 : Real.sqrt (8 * C₀) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (show Nat.ceil (Real.sqrt (8 * C₀)) ≤ m by
          have := (le_max_left (Nat.ceil (Real.sqrt (8 * C₀)) + 1) _).trans hm_big; omega))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have h2C_dec : 2 * C_dec ≤ (m : ℝ) ^ 2 := by
    have h1 : Real.sqrt (2 * C_dec) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (show Nat.ceil (Real.sqrt (2 * C_dec)) ≤ m by
          have := (le_max_right _ (Nat.ceil (Real.sqrt (2 * C_dec)) + 1)).trans hm_big; omega))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  obtain ⟨_, _, _, huv⟩ := hdec m hm_dec z hz Ψ hΨ hnorm
  have huv_ge : 1 / 2 ≤ ‖⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ‖ ^ 2 +
      ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ‖ ^ 2 := by
    have h1 : C_dec / (m : ℝ) ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith [(abs_le.mp huv).1]
  have hdom_or : (1 / 2 : ℝ) ≤ ‖⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ‖ ∨
      (1 / 2 : ℝ) ≤ ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ‖ := by
    by_contra hboth
    push Not at hboth
    have hu_sq : ‖⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ‖ ^ 2 < 1 / 4 := by
      have := mul_self_lt_mul_self (norm_nonneg _) hboth.1
      linarith [sq ‖⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ‖]
    have hv_sq : ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ‖ ^ 2 < 1 / 4 := by
      have := mul_self_lt_mul_self (norm_nonneg _) hboth.2
      linarith [sq ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ‖]
    linarith
  have hmod_m := hmod m hm_mod z hz
  have hrem_m := hrem m hm_rem z hz Ψ hΨ hnorm
  have hlog_m := hlog_rho m hm_log
  have hC_a1_le : C_a1 ≤ C₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC_b1_le : C_b1 ≤ C₀ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC_b1'_le : C_b1' ≤ C₀ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC_mod_le : C_mod ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hC_rem_le : C_rem ≤ C₀ := le_max_right _ _
  have ha1_bnd : ‖a1Sum ν q z m‖ ≤
      C₀ * oscillatoryModulus q K / (m : ℝ) + C₀ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 := by
    have h1 := norm_add_le (a1Sum ν q z m - a1ModelSum q K) (a1ModelSum q K)
    rw [sub_add_cancel] at h1
    have h2 : ‖a1ModelSum q K‖ ≤ C₀ * oscillatoryModulus q K / (m : ℝ) :=
      (ha1_mod K hK1).trans (calc
        C_a1 * oscillatoryModulus q K / (K : ℝ) ≤ C_a1 * oscillatoryModulus q K / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm_pos hm_le_K
        _ ≤ C₀ * oscillatoryModulus q K / (m : ℝ) := by gcongr)
    have h3 : ‖a1Sum ν q z m - a1ModelSum q K‖ ≤ C₀ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 :=
      hmod_m.1.trans (by gcongr)
    linarith
  have hb1_bnd : ‖b1Sum ν q z m‖ ≤
      C₀ * oscillatoryModulus q K / (m : ℝ) + C₀ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 := by
    have h1 := norm_add_le (b1Sum ν q z m - b1ModelSum q K) (b1ModelSum q K)
    rw [sub_add_cancel] at h1
    have h2 : ‖b1ModelSum q K‖ ≤ C₀ * oscillatoryModulus q K / (m : ℝ) :=
      (hb1_mod K hK1).trans (calc
        C_b1 * oscillatoryModulus q K / (K : ℝ) ≤ C_b1 * oscillatoryModulus q K / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm_pos hm_le_K
        _ ≤ C₀ * oscillatoryModulus q K / (m : ℝ) := by gcongr)
    have h3 : ‖b1Sum ν q z m - b1ModelSum q K‖ ≤ C₀ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 :=
      hmod_m.2.1.trans (by gcongr)
    linarith
  have hb1'_bnd : ‖b1PrimeSum ν q z m‖ ≤
      C₀ * oscillatoryModulus q K / (m : ℝ) + C₀ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 := by
    have h1 := norm_add_le (b1PrimeSum ν q z m - b1NegModelSum q K) (b1NegModelSum q K)
    rw [sub_add_cancel] at h1
    have h2 : ‖b1NegModelSum q K‖ ≤ C₀ * oscillatoryModulus q K / (m : ℝ) :=
      (hb1'_mod K hK1).trans (calc
        C_b1' * oscillatoryModulus q K / (K : ℝ) ≤ C_b1' * oscillatoryModulus q K / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm_pos hm_le_K
        _ ≤ C₀ * oscillatoryModulus q K / (m : ℝ) := by gcongr)
    have h3 : ‖b1PrimeSum ν q z m - b1NegModelSum q K‖ ≤
        C₀ * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 :=
      hmod_m.2.2.1.trans (by gcongr)
    linarith
  have hr1_bnd : ‖r1Rem ν z Ψ m‖ ≤ C₀ * oscillatoryModulus q K :=
    hrem_m.1.trans ((mul_le_mul_of_nonneg_left hlog_m hC_rem.le).trans (by gcongr))
  have hr1'_bnd : ‖r1PrimeRem ν z Ψ m‖ ≤ C₀ * oscillatoryModulus q K :=
    hrem_m.2.1.trans ((mul_le_mul_of_nonneg_left hlog_m hC_rem.le).trans (by gcongr))
  rw [← eigenvalueShift_def]
  rcases hdom_or with hu_dom | hv_dom
  · have hiter := fourier_iteration_first_pos hq hq₀ hΨ hm1
      (fun k hk0 hkK ↦ ⟨((hsep m hm_sep z hz).1 k hk0 hkK).2.2.1,
        ((hsep m hm_sep z hz).1 k hk0 hkK).2.2.2⟩)
    exact norm_shift_le_of_dominant_mode hC₀ hρ_nn hm1 hu_dom
      (inner_hillMode_norm_le_one ν hnorm _) (inner_hillMode_norm_le_one ν hnorm _)
      hiter ha1_bnd hb1_bnd
      (by simpa [K] using norm_potentialFourierCoeff_le_oscillatoryModulus hq K) hr1_bnd h8C₀
  · have hiter := fourier_iteration_first_neg hq hq₀ hΨ hm1 (hsep m hm_sep z hz).2
    rw [← a1Sum_eq_a1PrimeSum] at hiter
    exact norm_shift_le_of_dominant_mode hC₀ hρ_nn hm1 hv_dom
      (inner_hillMode_norm_le_one ν hnorm _) (inner_hillMode_norm_le_one ν hnorm _)
      hiter ha1_bnd hb1'_bnd
      (by simpa [K] using norm_potentialFourierCoeff_neg_le_oscillatoryModulus hq K) hr1'_bnd h8C₀

private lemma meanZero_eigenpair_of_eigenpair {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace)) :
    ∃ Ψ' : (hillOperator (meanZeroPotential q) ((-1 : ℂ) ^ ν)).domain,
      (Ψ' : HillSpace) = (Ψ : HillSpace) ∧
      hillOperator (meanZeroPotential q) ((-1 : ℂ) ^ ν) Ψ' =
        (z - potentialFourierCoeff q 0) • (Ψ' : HillSpace) := by
  have hq_sub : meanZeroPotential q = fun x ↦ q x + (-potentialFourierCoeff q 0) := by
    ext x; simp [meanZeroPotential_apply, sub_eq_add_neg]
  have hdom : (Ψ : HillSpace) ∈ (hillOperator (meanZeroPotential q) ((-1 : ℂ) ^ ν)).domain := by
    rw [hq_sub, hillOperator_add_const_domain]
    exact Ψ.2
  refine ⟨⟨(Ψ : HillSpace), hdom⟩, rfl, ?_⟩
  have hL := hillOperator_add_const q (-potentialFourierCoeff q 0) ((-1 : ℂ) ^ ν)
  have happly := hillOperator_add_const_apply q (-potentialFourierCoeff q 0) ((-1 : ℂ) ^ ν)
    ⟨(Ψ : HillSpace), (hillOperator_add_const_domain q (-potentialFourierCoeff q 0) _).symm ▸ Ψ.2⟩
  have hheq : hillOperator (meanZeroPotential q) ((-1 : ℂ) ^ ν) ⟨(Ψ : HillSpace), hdom⟩ =
      hillOperator (fun x ↦ q x + -potentialFourierCoeff q 0) ((-1 : ℂ) ^ ν)
        ⟨(Ψ : HillSpace),
          (hillOperator_add_const_domain q (-potentialFourierCoeff q 0) _).symm ▸ Ψ.2⟩ := by
    have hfun : ∀ (p₁ p₂ : ℝ → ℂ) (hp : p₁ = p₂) (x : HillSpace)
        (hx₁ : x ∈ (hillOperator p₁ ((-1 : ℂ) ^ ν)).domain)
        (hx₂ : x ∈ (hillOperator p₂ ((-1 : ℂ) ^ ν)).domain),
        hillOperator p₁ ((-1 : ℂ) ^ ν) ⟨x, hx₁⟩ = hillOperator p₂ ((-1 : ℂ) ^ ν) ⟨x, hx₂⟩ := by
      rintro p₁ _ rfl x hx₁ hx₂; rfl
    exact hfun _ _ hq_sub (Ψ : HillSpace) _ _
  rw [hheq, happly, hΨ, sub_smul, neg_smul, sub_eq_add_neg]

/-- **Asymptotic eigenvalue localization for arbitrary $L^1([0, 1])$ potentials**
(`main.tex` Lemma 2, Eq. (31) with mean shift $q_0$ restored):
for $q \in L^1([0, 1])$ and any radius $R \in \mathbb{R}$, every normalized eigenpair $(z, \Psi)$
of $L_{q, (-1)^\nu}$ with $\|z - \mu_{m,\nu}\| \le R$ for $m \ge N$ satisfies
$\|z - (\mu_{m,\nu} + q_0)\| \le C \cdot \mathrm{oscillatoryModulus}(q, 2m + \nu)$. -/
theorem exists_norm_eigenvalue_sub_le_oscillatoryModulus (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ‖z - (unperturbedEigenvalue ν (m : ℤ) + potentialFourierCoeff q 0)‖ ≤
          C * oscillatoryModulus q (2 * m + ν) := by
  have hq' := integrableOn_meanZeroPotential hq
  have hq₀' := potentialFourierCoeff_meanZeroPotential_zero hq
  obtain ⟨N, C₀, hC₀, hN2, hloc⟩ :=
    exists_norm_eigenvalue_sub_le_oscillatoryModulus_of_meanZero ν hq' hq₀'
      (R + ‖potentialFourierCoeff q 0‖)
  refine ⟨N, 4 * C₀, by positivity, hN2, fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
  obtain ⟨Ψ', hΨ'_val, hΨ'⟩ := meanZero_eigenpair_of_eigenpair Ψ hΨ
  have hz' : ‖(z - potentialFourierCoeff q 0) - unperturbedEigenvalue ν (m : ℤ)‖ ≤
      R + ‖potentialFourierCoeff q 0‖ := by
    have heq : (z - potentialFourierCoeff q 0) - unperturbedEigenvalue ν (m : ℤ) =
        (z - unperturbedEigenvalue ν (m : ℤ)) - potentialFourierCoeff q 0 := by ring
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add_left hz _)
  have hbnd := hloc m hm (z - potentialFourierCoeff q 0) hz' Ψ' hΨ' (by rwa [hΨ'_val])
  have hK1 : 1 ≤ 2 * m + ν := by omega
  have hosc := oscillatoryModulus_meanZeroPotential_le hq hK1
  have hsub_eq : z - (unperturbedEigenvalue ν (m : ℤ) + potentialFourierCoeff q 0) =
      (z - potentialFourierCoeff q 0) - unperturbedEigenvalue ν (m : ℤ) := by ring
  rw [hsub_eq]
  exact hbnd.trans ((mul_le_mul_of_nonneg_left hosc hC₀.le).trans_eq (by ring))

/-- **Second-order off-diagonal Fourier convolution bounds** (`main.tex` Eqs. (41)–(42)
after substituting Lemma 2):
for $q \in L^1([0, 1])$ with $q_0 = 0$, $\|b_1\|, \|b'_1\| \le C \cdot \rho(2m + \nu) / m$. -/
theorem exists_norm_b1Sum_le (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ‖b1Sum ν q z m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) ∧
          ‖b1PrimeSum ν q z m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
  obtain ⟨N_loc, C_loc, hC_loc, _, hloc⟩ :=
    exists_norm_eigenvalue_sub_le_oscillatoryModulus_of_meanZero ν hq hq₀ R
  obtain ⟨N_mod, C_mod, hC_mod, _, hmod⟩ := exists_norm_sum_sub_modelSum_le ν hq R
  obtain ⟨C_b1, hC_b1, hb1_mod⟩ := exists_norm_b1ModelSum_le hq hq₀
  obtain ⟨C_b1', hC_b1', hb1'_mod⟩ := exists_norm_b1NegModelSum_le hq hq₀
  set C : ℝ := max C_b1 C_b1' + C_mod * C_loc
  refine ⟨max (max N_loc N_mod) 2, C, by positivity, le_max_right _ _,
    fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
  have hm_loc : N_loc ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hm_mod : N_mod ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  set K : ℕ := 2 * m + ν
  have hK1 : 1 ≤ K := by omega
  have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show m ≤ K by omega)
  have hρ_nn : 0 ≤ oscillatoryModulus q K := oscillatoryModulus_nonneg q K
  have hΛ_le : ‖eigenvalueShift ν z (m : ℤ)‖ ≤ C_loc * oscillatoryModulus q K := by
    rw [eigenvalueShift_def]; exact hloc m hm_loc z hz Ψ hΨ hnorm
  have hmod_m := hmod m hm_mod z hz
  have herr_le : C_mod * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2 ≤
      (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) := by
    calc
      C_mod * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2
          ≤ C_mod * (C_loc * oscillatoryModulus q K) / (m : ℝ) ^ 2 := by gcongr
      _ = ((C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ)) / (m : ℝ) := by ring
      _ ≤ (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) := div_le_self (by positivity) hm_ge1
  refine ⟨?_, ?_⟩
  · have htri := norm_add_le (b1Sum ν q z m - b1ModelSum q K) (b1ModelSum q K)
    rw [sub_add_cancel] at htri
    have h1 : ‖b1ModelSum q K‖ ≤ max C_b1 C_b1' * oscillatoryModulus q K / (m : ℝ) :=
      (hb1_mod K hK1).trans (calc
        C_b1 * oscillatoryModulus q K / (K : ℝ) ≤ C_b1 * oscillatoryModulus q K / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm_pos hm_le_K
        _ ≤ max C_b1 C_b1' * oscillatoryModulus q K / (m : ℝ) := by gcongr; exact le_max_left _ _)
    have h2 : ‖b1Sum ν q z m - b1ModelSum q K‖ ≤
        (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) := hmod_m.2.1.trans herr_le
    linarith [show C * oscillatoryModulus q K / (m : ℝ) =
      max C_b1 C_b1' * oscillatoryModulus q K / (m : ℝ) +
        (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) by dsimp only [C]; ring]
  · have htri := norm_add_le (b1PrimeSum ν q z m - b1NegModelSum q K) (b1NegModelSum q K)
    rw [sub_add_cancel] at htri
    have h1 : ‖b1NegModelSum q K‖ ≤ max C_b1 C_b1' * oscillatoryModulus q K / (m : ℝ) :=
      (hb1'_mod K hK1).trans (calc
        C_b1' * oscillatoryModulus q K / (K : ℝ) ≤ C_b1' * oscillatoryModulus q K / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm_pos hm_le_K
        _ ≤ max C_b1 C_b1' * oscillatoryModulus q K / (m : ℝ) := by gcongr; exact le_max_right _ _)
    have h2 : ‖b1PrimeSum ν q z m - b1NegModelSum q K‖ ≤
        (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) := hmod_m.2.2.1.trans herr_le
    linarith [show C * oscillatoryModulus q K / (m : ℝ) =
      max C_b1 C_b1' * oscillatoryModulus q K / (m : ℝ) +
        (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) by dsimp only [C]; ring]

private lemma r2Rem_eq_zero_of_ae_zero {ν : ℕ} {q : ℝ → ℂ} {ε : ℂ}
    (hq_ae : q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0) (z : ℂ)
    (Ψ : (hillOperator q ε).domain) (m : ℕ) :
    r2Rem ν z Ψ m = 0 ∧ r2PrimeRem ν z Ψ m = 0 ∧ b2Sum ν q z m = 0 ∧ b2PrimeSum ν q z m = 0 := by
  have hq0 : ∀ k : ℤ, potentialFourierCoeff q k = 0 := fun k ↦ by
    rw [potentialFourierCoeff_eq_setIntegral]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hq_ae] with x hx
    simp [hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r2Rem_def]; simp [hq0]
  · rw [r2PrimeRem_def]; simp [hq0]
  · rw [b2Sum_def]; simp [hq0]
  · rw [b2PrimeSum_def]; simp [hq0]

/-- **Higher-order Fourier iteration bounds** (`main.tex` Lemma 3, Eq. (45)):
for $q \in L^1([0, 1])$ with $q_0 = 0$ and any radius $R \in \mathbb{R}$, every normalized
eigenpair $(z, \Psi)$ of $L_{q, (-1)^\nu}$ with $\|z - \mu_{m,\nu}\| \le R$ for $m \ge N$ satisfies
$\|b_2\|, \|b'_2\| \le C \cdot \rho(2m + \nu) / m^2$ and
$\|R_2\|, \|R'_2\| \le C \cdot \rho(2m + \nu) / m$. -/
theorem exists_norm_second_order_iteration_le (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ‖b2Sum ν q z m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) ^ 2 ∧
          ‖b2PrimeSum ν q z m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) ^ 2 ∧
          ‖r2Rem ν z Ψ m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) ∧
          ‖r2PrimeRem ν z Ψ m‖ ≤ C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
  by_cases hq_ae : q =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0
  · refine ⟨2, 1, zero_lt_one, le_rfl, fun m _ z _ Ψ _ _ ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := r2Rem_eq_zero_of_ae_zero hq_ae z Ψ m
    have hρ := oscillatoryModulus_nonneg q (2 * m + ν)
    rw [h1, h2, h3, h4]
    simp only [norm_zero, one_mul, and_self, and_self_left]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨N_loc, C_loc, hC_loc, _, hloc⟩ :=
    exists_norm_eigenvalue_sub_le_oscillatoryModulus_of_meanZero ν hq hq₀ R
  obtain ⟨N_mod, C_mod, hC_mod, _, hmod⟩ := exists_norm_sum_sub_modelSum_le ν hq R
  obtain ⟨N_rem, C_rem, hC_rem, _, hrem⟩ := exists_norm_iteration_remainder_le ν hq R
  obtain ⟨C_b2, hC_b2, hb2_mod⟩ := exists_norm_b2ModelSum_le hq hq₀
  obtain ⟨C_b2', hC_b2', hb2'_mod⟩ := exists_norm_b2NegModelSum_le hq hq₀
  obtain ⟨N_log1, _, hlog1⟩ := exists_log_pow_div_le_inv 1
  obtain ⟨N_log3, _, hlog3⟩ := exists_log_pow_div_le_inv 3
  obtain ⟨c₀, hc₀, hlow⟩ := exists_pos_oscillatoryModulus_ge_inv hq hq_ae
  set C₁ : ℝ := max C_b2 C_b2' + C_mod * C_loc
  set C₂ : ℝ := C_rem * ((2 + (ν : ℝ)) / c₀)
  set C : ℝ := max C₁ C₂
  set N : ℕ := max (max (max N_loc N_mod) (max N_rem N_log1)) (max N_log3 2)
  refine ⟨N, C, lt_of_lt_of_le (by positivity : 0 < C₁) (le_max_left _ _),
    (le_max_right _ _).trans (le_max_right _ _), fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
  have hm_loc : N_loc ≤ m :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hm
  have hm_mod : N_mod ≤ m :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hm
  have hm_rem : N_rem ≤ m :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hm
  have hm_log1 : N_log1 ≤ m :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hm
  have hm_log3 : N_log3 ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm2 : 2 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  set K : ℕ := 2 * m + ν
  have hK1 : 1 ≤ K := by omega
  have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show m ≤ K by omega)
  have hρ_nn : 0 ≤ oscillatoryModulus q K := oscillatoryModulus_nonneg q K
  have hΛ_le : ‖eigenvalueShift ν z (m : ℤ)‖ ≤ C_loc * oscillatoryModulus q K := by
    rw [eigenvalueShift_def]; exact hloc m hm_loc z hz Ψ hΨ hnorm
  have hlog_div_le1 : Real.log ((m : ℝ) + 2) / (m : ℝ) ≤ 1 := by
    simpa only [pow_one, Nat.sub_self, pow_zero, div_one] using hlog1 m hm_log1
  have herr_b2 : C_mod * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 3 ≤
      (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc
      C_mod * ‖eigenvalueShift ν z (m : ℤ)‖ * Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 3
          = (C_mod * ‖eigenvalueShift ν z (m : ℤ)‖ / (m : ℝ) ^ 2) *
              (Real.log ((m : ℝ) + 2) / (m : ℝ)) := by ring
      _ ≤ (C_mod * (C_loc * oscillatoryModulus q K) / (m : ℝ) ^ 2) * 1 :=
        mul_le_mul (by gcongr) hlog_div_le1 (by positivity) (by positivity)
      _ = (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) ^ 2 := by ring
  have hmod_m := hmod m hm_mod z hz
  have hb2 : ‖b2Sum ν q z m‖ ≤ C * oscillatoryModulus q K / (m : ℝ) ^ 2 := by
    have htri := norm_add_le (b2Sum ν q z m - b2ModelSum q K) (b2ModelSum q K)
    rw [sub_add_cancel] at htri
    have h1 : ‖b2ModelSum q K‖ ≤ max C_b2 C_b2' * oscillatoryModulus q K / (m : ℝ) ^ 2 :=
      (hb2_mod K hK1).trans (calc
        C_b2 * oscillatoryModulus q K / (K : ℝ) ^ 2
            ≤ C_b2 * oscillatoryModulus q K / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ ≤ max C_b2 C_b2' * oscillatoryModulus q K / (m : ℝ) ^ 2 := by
          gcongr; exact le_max_left _ _)
    have h2 : ‖b2Sum ν q z m - b2ModelSum q K‖ ≤
        (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) ^ 2 := hmod_m.2.2.2.1.trans herr_b2
    have hC₁_le : C₁ * oscillatoryModulus q K / (m : ℝ) ^ 2 ≤
        C * oscillatoryModulus q K / (m : ℝ) ^ 2 := by gcongr; exact le_max_left _ _
    linarith [show C₁ * oscillatoryModulus q K / (m : ℝ) ^ 2 =
      max C_b2 C_b2' * oscillatoryModulus q K / (m : ℝ) ^ 2 +
        (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) ^ 2 by dsimp only [C₁]; ring]
  have hb2' : ‖b2PrimeSum ν q z m‖ ≤ C * oscillatoryModulus q K / (m : ℝ) ^ 2 := by
    have htri := norm_add_le (b2PrimeSum ν q z m - b2NegModelSum q K) (b2NegModelSum q K)
    rw [sub_add_cancel] at htri
    have h1 : ‖b2NegModelSum q K‖ ≤ max C_b2 C_b2' * oscillatoryModulus q K / (m : ℝ) ^ 2 :=
      (hb2'_mod K hK1).trans (calc
        C_b2' * oscillatoryModulus q K / (K : ℝ) ^ 2
            ≤ C_b2' * oscillatoryModulus q K / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ ≤ max C_b2 C_b2' * oscillatoryModulus q K / (m : ℝ) ^ 2 := by
          gcongr; exact le_max_right _ _)
    have h2 : ‖b2PrimeSum ν q z m - b2NegModelSum q K‖ ≤
        (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) ^ 2 := hmod_m.2.2.2.2.trans herr_b2
    have hC₁_le : C₁ * oscillatoryModulus q K / (m : ℝ) ^ 2 ≤
        C * oscillatoryModulus q K / (m : ℝ) ^ 2 := by gcongr; exact le_max_left _ _
    linarith [show C₁ * oscillatoryModulus q K / (m : ℝ) ^ 2 =
      max C_b2 C_b2' * oscillatoryModulus q K / (m : ℝ) ^ 2 +
        (C_mod * C_loc) * oscillatoryModulus q K / (m : ℝ) ^ 2 by dsimp only [C₁]; ring]
  have hinv_m_le_ρ : 1 / (m : ℝ) ≤ ((2 + (ν : ℝ)) / c₀) * oscillatoryModulus q K := by
    have hK_le : (K : ℝ) ≤ (2 + (ν : ℝ)) * (m : ℝ) := by
      have hK_eq : (K : ℝ) = 2 * (m : ℝ) + (ν : ℝ) := by push_cast [K]; ring
      nlinarith [Nat.cast_nonneg (α := ℝ) ν]
    have hlowK := hlow K hK1
    have hstep : c₀ / ((2 + (ν : ℝ)) * (m : ℝ)) ≤ oscillatoryModulus q K :=
      (div_le_div_of_nonneg_left hc₀.le (by positivity) hK_le).trans hlowK
    have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (2 + (ν : ℝ)) / c₀ by positivity)
    refine le_trans ?_ hmul
    have hden : (2 + (ν : ℝ)) ≠ 0 := by positivity
    field_simp [hc₀.ne', hden, hm_pos.ne']
    exact le_rfl
  have hlog3_m : (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 ≤
      ((2 + (ν : ℝ)) / c₀) * oscillatoryModulus q K / (m : ℝ) := by
    have h3 : (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 ≤ 1 / (m : ℝ) ^ 2 := hlog3 m hm_log3
    calc
      (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 ≤ (1 / (m : ℝ)) / (m : ℝ) := by
        simpa only [div_div, sq] using h3
      _ ≤ (((2 + (ν : ℝ)) / c₀) * oscillatoryModulus q K) / (m : ℝ) :=
        div_le_div_of_nonneg_right hinv_m_le_ρ hm_pos.le
  have hrem_m := hrem m hm_rem z hz Ψ hΨ hnorm
  have hC₂_le : C₂ * oscillatoryModulus q K / (m : ℝ) ≤ C * oscillatoryModulus q K / (m : ℝ) := by
    gcongr; exact le_max_right _ _
  have hr2 : ‖r2Rem ν z Ψ m‖ ≤ C * oscillatoryModulus q K / (m : ℝ) :=
    hrem_m.2.2.1.trans ((mul_le_mul_of_nonneg_left hlog3_m hC_rem.le).trans
      ((le_of_eq (by dsimp only [C₂]; ring)).trans hC₂_le))
  have hr2' : ‖r2PrimeRem ν z Ψ m‖ ≤ C * oscillatoryModulus q K / (m : ℝ) :=
    hrem_m.2.2.2.trans ((mul_le_mul_of_nonneg_left hlog3_m hC_rem.le).trans
      ((le_of_eq (by dsimp only [C₂]; ring)).trans hC₂_le))
  exact ⟨hb2, hb2', hr2, hr2'⟩

/-! ### Quadratic Fourier coefficient relation (Eq. (51)) -/

/-- **Quadratic Fourier coefficient relation for mean-zero potentials** (`main.tex`
Eq. (51)): for $q \in L^1([0, 1])$ with $q_0 = 0$ and any radius $R \in \mathbb{R}$,
every normalized eigenpair $(z, \Psi)$ of $L_{q, (-1)^\nu}$ with $\|z - \mu_{m,\nu}\| \le R$ for
$m \ge N$ satisfies
$\|q_{2m+\nu} v^2 - q_{-(2m+\nu)} u^2\| \le C \cdot \mathrm{oscillatoryModulus}(q, 2m + \nu) / m$,
where $u = \langle e_{m,\nu}, \Psi \rangle$ and $v = \langle e_{-m-\nu,\nu}, \Psi \rangle$. -/
theorem exists_norm_fourier_quadratic_rel_le_of_meanZero (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)) *
            ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ ^ 2 -
          potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))) *
            ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ ^ 2‖ ≤
          C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
  obtain ⟨N_sep, _, hsep⟩ := exists_eigenvalueShift_separation ν R
  obtain ⟨N_b1, C_b1, hC_b1, _, hb1⟩ := exists_norm_b1Sum_le ν hq hq₀ R
  obtain ⟨N_b2, C_b2, hC_b2, _, hb2⟩ := exists_norm_second_order_iteration_le ν hq hq₀ R
  set C : ℝ := 2 * C_b1 + 4 * C_b2
  refine ⟨max (max (max N_sep N_b1) N_b2) 2, C, by positivity, le_max_right _ _,
    fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
  have hm_sep : N_sep ≤ m :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hm
  have hm_b1 : N_b1 ≤ m :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hm
  have hm_b2 : N_b2 ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := by omega
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  set u : ℂ := ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ
  set v : ℂ := ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ
  have hu_le : ‖u‖ ≤ 1 := inner_hillMode_norm_le_one ν hnorm _
  have hv_le : ‖v‖ ≤ 1 := inner_hillMode_norm_le_one ν hnorm _
  have hpos := fourier_iteration_second_pos hq hq₀ hΨ hm1
    (fun k hk0 hkK ↦ ⟨((hsep m hm_sep z hz).1 k hk0 hkK).2.2.1,
      ((hsep m hm_sep z hz).1 k hk0 hkK).2.2.2⟩)
  have hneg := fourier_iteration_second_neg hq hq₀ hΨ hm1 (hsep m hm_sep z hz).2
  rw [← a1Sum_eq_a1PrimeSum, ← a2Sum_eq_a2PrimeSum] at hneg
  have hquad : potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)) * v ^ 2 -
      potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))) * u ^ 2 =
      b1PrimeSum ν q z m * u ^ 2 + b2PrimeSum ν q z m * u ^ 2 + r2PrimeRem ν z Ψ m * u -
        (b1Sum ν q z m * v ^ 2 + b2Sum ν q z m * v ^ 2 + r2Rem ν z Ψ m * v) := by
    linear_combination -v * hpos + u * hneg
  have h1 := hb1 m hm_b1 z hz Ψ hΨ hnorm
  have h2 := hb2 m hm_b2 z hz Ψ hΨ hnorm
  have hρ_nn : 0 ≤ oscillatoryModulus q (2 * m + ν) := oscillatoryModulus_nonneg q (2 * m + ν)
  have hsq_u : ‖u ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg u]
  have hsq_v : ‖v ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg v]
  have hdiv_sq : C_b2 * oscillatoryModulus q (2 * m + ν) / (m : ℝ) ^ 2 ≤
      C_b2 * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
    rw [show C_b2 * oscillatoryModulus q (2 * m + ν) / (m : ℝ) ^ 2 =
      (C_b2 * oscillatoryModulus q (2 * m + ν) / (m : ℝ)) / (m : ℝ) by ring]
    exact div_le_self (by positivity) hm_ge1
  have ht1 : ‖b1PrimeSum ν q z m * u ^ 2‖ ≤ C_b1 * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hsq_u).trans h1.2
  have ht2 : ‖b2PrimeSum ν q z m * u ^ 2‖ ≤ C_b2 * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hsq_u).trans (h2.2.1.trans hdiv_sq)
  have ht3 : ‖r2PrimeRem ν z Ψ m * u‖ ≤ C_b2 * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hu_le).trans h2.2.2.2
  have ht4 : ‖b1Sum ν q z m * v ^ 2‖ ≤ C_b1 * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hsq_v).trans h1.1
  have ht5 : ‖b2Sum ν q z m * v ^ 2‖ ≤ C_b2 * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hsq_v).trans (h2.1.trans hdiv_sq)
  have ht6 : ‖r2Rem ν z Ψ m * v‖ ≤ C_b2 * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hv_le).trans h2.2.2.1
  change ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)) * v ^ 2 -
      potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))) * u ^ 2‖ ≤
      C * oscillatoryModulus q (2 * m + ν) / (m : ℝ)
  rw [hquad]
  have htri1 := norm_sub_le
    (b1PrimeSum ν q z m * u ^ 2 + b2PrimeSum ν q z m * u ^ 2 + r2PrimeRem ν z Ψ m * u)
    (b1Sum ν q z m * v ^ 2 + b2Sum ν q z m * v ^ 2 + r2Rem ν z Ψ m * v)
  have htri2 := norm_add_le
    (b1PrimeSum ν q z m * u ^ 2 + b2PrimeSum ν q z m * u ^ 2) (r2PrimeRem ν z Ψ m * u)
  have htri3 := norm_add_le (b1PrimeSum ν q z m * u ^ 2) (b2PrimeSum ν q z m * u ^ 2)
  have htri4 := norm_add_le (b1Sum ν q z m * v ^ 2 + b2Sum ν q z m * v ^ 2) (r2Rem ν z Ψ m * v)
  have htri5 := norm_add_le (b1Sum ν q z m * v ^ 2) (b2Sum ν q z m * v ^ 2)
  linarith [show C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) =
    2 * (C_b1 * oscillatoryModulus q (2 * m + ν) / (m : ℝ)) +
      4 * (C_b2 * oscillatoryModulus q (2 * m + ν) / (m : ℝ)) by dsimp only [C]; ring]

/-- **Quadratic Fourier coefficient relation for arbitrary $L^1([0, 1])$ potentials**
(`main.tex` Eq. (51) without requiring $q_0 = 0$):
for $q \in L^1([0, 1])$ and any radius $R \in \mathbb{R}$, every normalized eigenpair $(z, \Psi)$
of $L_{q, (-1)^\nu}$ with $\|z - \mu_{m,\nu}\| \le R$ for $m \ge N$ satisfies
$\|q_{2m+\nu} v^2 - q_{-(2m+\nu)} u^2\| \le C \cdot \mathrm{oscillatoryModulus}(q, 2m + \nu) / m$.
-/
theorem exists_norm_fourier_quadratic_rel_le (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ‖potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)) *
            ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ ^ 2 -
          potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))) *
            ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ ^ 2‖ ≤
          C * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by
  have hq' := integrableOn_meanZeroPotential hq
  have hq₀' := potentialFourierCoeff_meanZeroPotential_zero hq
  obtain ⟨N, C₀, hC₀, hN2, hrel⟩ :=
    exists_norm_fourier_quadratic_rel_le_of_meanZero ν hq' hq₀'
      (R + ‖potentialFourierCoeff q 0‖)
  refine ⟨N, 4 * C₀, by positivity, hN2, fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
  obtain ⟨Ψ', hΨ'_val, hΨ'⟩ := meanZero_eigenpair_of_eigenpair Ψ hΨ
  have hz' : ‖(z - potentialFourierCoeff q 0) - unperturbedEigenvalue ν (m : ℤ)‖ ≤
      R + ‖potentialFourierCoeff q 0‖ := by
    have heq : (z - potentialFourierCoeff q 0) - unperturbedEigenvalue ν (m : ℤ) =
        (z - unperturbedEigenvalue ν (m : ℤ)) - potentialFourierCoeff q 0 := by ring
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add_left hz _)
  have hbnd := hrel m hm (z - potentialFourierCoeff q 0) hz' Ψ' hΨ' (by rwa [hΨ'_val])
  have hpos_ne : (2 * (m : ℤ) + (ν : ℤ)) ≠ 0 := by omega
  have hneg_ne : -(2 * (m : ℤ) + (ν : ℤ)) ≠ 0 := by omega
  rw [hΨ'_val, potentialFourierCoeff_meanZeroPotential_of_ne_zero hq hpos_ne,
    potentialFourierCoeff_meanZeroPotential_of_ne_zero hq hneg_ne] at hbnd
  have hK1 : 1 ≤ 2 * m + ν := by omega
  have hosc := oscillatoryModulus_meanZeroPotential_le hq hK1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact hbnd.trans (by
    calc
      C₀ * oscillatoryModulus (meanZeroPotential q) (2 * m + ν) / (m : ℝ)
          ≤ C₀ * (4 * oscillatoryModulus q (2 * m + ν)) / (m : ℝ) := by gcongr
      _ = (4 * C₀) * oscillatoryModulus q (2 * m + ν) / (m : ℝ) := by ring)

end Papers.arxiv_1407_0216.SturmLiouville

end
