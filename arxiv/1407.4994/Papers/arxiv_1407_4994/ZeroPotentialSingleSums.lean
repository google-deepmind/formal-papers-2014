module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v2),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_4994.FourierAntiderivatives

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Zero-Potential Single-Sum Bounds (`arXiv:1407.4994v2`)

This module proves summability and `O(ρ(|N|) / |N|)` decay bounds for the zero-potential single
perturbation sums (Eq. (3.9) and Eq. (3.12)), together with shared summation and
integration-by-parts helpers used for double-sum remainders.

## Main declarations

- `summable_seriesCoeffA_zero`, `summable_seriesCoeffB_zero`: absolute convergence of the single
  perturbation sums with zero-potential spectral denominators `m₁ (N - m₁)`.
- `norm_sum_seriesCoeffA_zero_le`, `norm_sum_seriesCoeffB_zero_le`: single-sum zero-potential
  bounds (Eq. (3.9) and Eq. (3.12)).
- `norm_intCast_eq_natAbs`, `norm_sub_sub_add_le`, `summable_one_div_abs_mul_sub`,
  `rhoOsc_le_integral_abs`, `norm_integral_mul_q_fourier_le_of_eq_endpoints`, `sum_B_id`,
  `sum_B_neg`, `sum_B_sub`, `sum_B_rsub`: shared index-shift and integration-by-parts bounds.

## Source correspondence

- `main.tex` (`arXiv:1407.4994v2`): Section 3, equations
  Eq. (3.9) and Eq. (3.12).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Interval Real Topology

namespace Papers.arxiv_1407_4994

/-! ### 3. Zero-Potential Single-Sum Bounds (Eq. (3.9) and Eq. (3.12)) -/

section SingleSumZero

/-- Norm of an integer cast to `ℂ` equals `(n.natAbs : ℝ)`. -/
theorem norm_intCast_eq_natAbs (n : ℤ) : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast]

/-- Triangle inequality for four-term alternating sum `a - b - c + d`. -/
theorem norm_sub_sub_add_le (a b c d : ℂ) : ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)

/-- Summability of `(|m₁| |N - m₁|)⁻¹` over `m₁ ≠ 0, N`. -/
theorem summable_one_div_abs_mul_sub (N : ℤ) :
    Summable fun m₁ : ℤ ↦
      if m₁ ≠ 0 ∧ m₁ ≠ N then ((m₁.natAbs : ℝ) * ((N - m₁).natAbs : ℝ))⁻¹ else 0 := by
  have hsq1 : Summable fun m₁ : ℤ ↦ (1 : ℝ) / (m₁ : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  have hsq2 : Summable fun m₁ : ℤ ↦ (1 : ℝ) / ((N - m₁ : ℤ) : ℝ) ^ 2 :=
    (Equiv.subLeft N).summable_iff.mpr hsq1
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun m₁ ↦ ?_)
    ((hsq1.add hsq2).div_const 2)
  split_ifs with hm
  · set x : ℝ := (m₁.natAbs : ℝ)
    set y : ℝ := ((N - m₁).natAbs : ℝ)
    have hx : 0 < x := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hm.1)
    have hy : 0 < y := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr hm.2.symm))
    have hx2 : (m₁ : ℝ) ^ 2 = x ^ 2 := by
      dsimp [x]; rw [← Int.cast_pow, ← Int.natAbs_sq m₁, Int.cast_pow, Int.cast_natCast]
    have hy2 : ((N - m₁ : ℤ) : ℝ) ^ 2 = y ^ 2 := by
      dsimp [y]; rw [← Int.cast_pow, ← Int.natAbs_sq (N - m₁), Int.cast_pow, Int.cast_natCast]
    rw [hx2, hy2, ← sub_nonneg, show ((1 : ℝ) / x ^ 2 + 1 / y ^ 2) / 2 - (x * y)⁻¹ =
      (x - y) ^ 2 / (2 * x ^ 2 * y ^ 2) by field_simp [hx.ne', hy.ne']; ring]
    positivity
  · positivity

private lemma summable_zero_denom_of_bdd {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (N : ℤ)
    {c : ℤ → ℂ} {B : ℝ} (hc : ∀ k : ℤ, ‖c k‖ ≤ B) :
    Summable fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * c m₁ / ((m₁ : ℂ) * (N - m₁)) else 0 := by
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  have hB_nn : 0 ≤ B := (norm_nonneg (c 0)).trans (hc 0)
  refine ((summable_one_div_abs_mul_sub N).mul_left (Mq * B)).of_norm_bounded fun m₁ ↦ ?_
  split_ifs with hm
  · rw [norm_div, norm_mul, norm_mul, norm_intCast_eq_natAbs,
      show (N : ℂ) - (m₁ : ℂ) = ((N - m₁ : ℤ) : ℂ) by push_cast; ring,
      norm_intCast_eq_natAbs, div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul (norm_fourierCoeffQ_le ha q m₁) (hc m₁) (norm_nonneg _) hMq_nn)
      le_rfl (by positivity) (mul_nonneg hMq_nn hB_nn)
  · simp

/-- Summability of the zero-potential single sum `a⁰(N)` (Eq. (3.9)). -/
theorem summable_seriesCoeffA_zero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (N : ℤ) :
    Summable fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / ((m₁ : ℂ) * (N - m₁)) else 0 :=
  summable_zero_denom_of_bdd ha N (c := fun m₁ ↦ fourierCoeffQ a q (-m₁))
    (fun k ↦ norm_fourierCoeffQ_le ha q (-k))

/-- Summability of the zero-potential single sum `b⁰(N)` (Eq. (3.12)). -/
theorem summable_seriesCoeffB_zero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (N : ℤ) :
    Summable fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / ((m₁ : ℂ) * (N - m₁)) else 0 :=
  summable_zero_denom_of_bdd ha N (c := fun m₁ ↦ fourierCoeffQ a q (N - m₁))
    (fun k ↦ norm_fourierCoeffQ_le ha q (N - k))

private lemma tendsto_symmIcc_tsum {f : ℤ → ℂ} (hf : Summable f) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.Icc (-(K : ℤ)) K, f m) atTop (𝓝 (∑' m : ℤ, f m)) :=
  hf.hasSum.comp (Filter.tendsto_atTop_finset_of_monotone
    (fun _ _ hK _ hx ↦ Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hx).1; omega,
       by have := (Finset.mem_Icc.mp hx).2; omega⟩)
    (fun x ↦ ⟨x.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))

/-- `rhoOsc a q k ≤ ∫₀ᵃ |q t| dt` for all `k : ℕ`. -/
theorem rhoOsc_le_integral_abs {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (k : ℕ) :
    rhoOsc a q k ≤ ∫ t in (0 : ℝ)..a, |q t| := by
  rw [rhoOsc_def]; refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr ha.le, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  calc ‖∫ t in (0 : ℝ)..x, (q t : ℂ) * star (fourier (k : ℤ) (t : AddCircle a))‖
      ≤ ∫ t in (0 : ℝ)..x, ‖(q t : ℂ) * star (fourier (k : ℤ) (t : AddCircle a))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ = ∫ t in (0 : ℝ)..x, |q t| := intervalIntegral.integral_congr fun t _ ↦ by
        rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
          Circle.norm_coe, mul_one]
    _ ≤ ∫ t in (0 : ℝ)..a, |q t| := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le ha.le]
        exact setIntegral_mono_set hq.abs.1 (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Ioc_subset_Ioc_right hx.2).eventuallySubset

/-- Integration-by-parts bound on `a⁻¹ ∫₀ᵃ u q e_r` in terms of `rhoOsc a q r.natAbs`. -/
theorem norm_integral_mul_q_fourier_le_of_eq_endpoints {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {u u' : ℝ → ℂ}
    (hu_ac : AbsolutelyContinuousOnInterval u 0 a)
    (hu_der : ∀ᵐ x, x ∈ uIoc 0 a → HasDerivAt u (u' x) x)
    (hu'_int : IntervalIntegrable u' volume 0 a) {Mu : ℝ} (hu_bd : ∀ x ∈ Icc 0 a, ‖u x‖ ≤ Mu)
    (r : ℤ) :
    ‖(a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, u x * (q x : ℂ) * fourier r (x : AddCircle a)‖ ≤
      a⁻¹ * (Mu + ∫ x in (0 : ℝ)..a, ‖u' x‖) * rhoOsc a q r.natAbs := by
  set v : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, (q t : ℂ) * fourier r (t : AddCircle a)
  have hqr := intervalIntegrable_q_mul_fourier hq r
  have hv_ac := hqr.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hv_der : ∀ᵐ x, x ∈ uIoc 0 a →
      HasDerivAt v ((q x : ℂ) * fourier r (x : AddCircle a)) x := by
    filter_upwards [hqr.ae_hasDerivAt_integral] with x hx hmem
    exact hx (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
  have hibp := hu_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv_ac hu_der hv_der
  have hv_bd (x : ℝ) (hx : x ∈ Icc 0 a) : ‖v x‖ ≤ rhoOsc a q r.natAbs :=
    norm_integral_fourier_int_le_rhoOsc ha hq r hx
  have hterm1 : ‖u a * v a‖ ≤ Mu * rhoOsc a q r.natAbs := by
    rw [norm_mul]; exact mul_le_mul (hu_bd a (right_mem_Icc.mpr ha.le))
      (hv_bd a (right_mem_Icc.mpr ha.le)) (norm_nonneg _)
      ((norm_nonneg (u 0)).trans (hu_bd 0 (left_mem_Icc.mpr ha.le)))
  have hterm2 : ‖∫ x in (0 : ℝ)..a, u' x * v x‖ ≤
      (∫ x in (0 : ℝ)..a, ‖u' x‖) * rhoOsc a q r.natAbs := by
    calc ‖∫ x in (0 : ℝ)..a, u' x * v x‖ ≤ ∫ x in (0 : ℝ)..a, ‖u' x * v x‖ :=
          intervalIntegral.norm_integral_le_integral_norm ha.le
      _ ≤ ∫ x in (0 : ℝ)..a, ‖u' x‖ * rhoOsc a q r.natAbs :=
          intervalIntegral.integral_mono_on ha.le
            (hu'_int.mul_continuousOn hv_ac.continuousOn).norm (hu'_int.norm.mul_const _)
            fun x hx ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hv_bd x hx) (norm_nonneg _)
      _ = (∫ x in (0 : ℝ)..a, ‖u' x‖) * rhoOsc a q r.natAbs :=
          intervalIntegral.integral_mul_const _ _
  have hint_eq : (∫ x in (0 : ℝ)..a, u x * (q x : ℂ) * fourier r (x : AddCircle a)) =
      u a * v a - ∫ x in (0 : ℝ)..a, u' x * v x := by
    rw [show (∫ x in (0 : ℝ)..a, u x * (q x : ℂ) * fourier r (x : AddCircle a)) =
        ∫ x in (0 : ℝ)..a, u x * ((q x : ℂ) * fourier r (x : AddCircle a)) from
          intervalIntegral.integral_congr fun _ _ ↦ by ring,
      hibp, intervalIntegral.integral_same, mul_zero, sub_zero]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, hint_eq]
  calc a⁻¹ * ‖u a * v a - ∫ x in (0 : ℝ)..a, u' x * v x‖
      ≤ a⁻¹ * (‖u a * v a‖ + ‖∫ x in (0 : ℝ)..a, u' x * v x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr ha.le)
    _ ≤ a⁻¹ * (Mu * rhoOsc a q r.natAbs + (∫ x in (0 : ℝ)..a, ‖u' x‖) * rhoOsc a q r.natAbs) := by
        gcongr
    _ = a⁻¹ * (Mu + ∫ x in (0 : ℝ)..a, ‖u' x‖) * rhoOsc a q r.natAbs := by ring

private lemma sum_erased_bij {A B : Finset ℤ} (φ : ℤ → ℤ)
    (hmem : ∀ j ∈ A, φ j ∈ B) (hinj : ∀ j₁ ∈ A, ∀ j₂ ∈ A, φ j₁ = φ j₂ → j₁ = j₂)
    (hsurj : ∀ k ∈ B, ∃ j ∈ A, φ j = k) (g : ℤ → ℂ) :
    ∑ j ∈ A, g (φ j) = ∑ k ∈ B, g k :=
  Finset.sum_bij (fun j _ ↦ φ j) hmem hinj
    (fun k hk ↦ by obtain ⟨j, hj, rfl⟩ := hsurj k hk; exact ⟨j, hj, rfl⟩) (fun _ _ ↦ rfl)

/-- Reindexing `((Icc (-K) K).erase 0).erase N` to `((Icc (0-K) (0+K)).erase 0).erase N`. -/
theorem sum_B_id (K : ℕ) (N : ℤ) (g : ℤ → ℂ) :
    ∑ j ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, g j =
      ∑ k ∈ ((Finset.Icc (0 - (K : ℤ)) (0 + (K : ℤ))).erase 0).erase N, g k := by
  simp only [zero_sub, zero_add]

/-- Negation reindexing `j ↦ -j` on `((Icc (-K) K).erase 0).erase N`. -/
theorem sum_B_neg (K : ℕ) (N : ℤ) (g : ℤ → ℂ) :
    ∑ j ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, g (-j) =
      ∑ k ∈ ((Finset.Icc (0 - (K : ℤ)) (0 + (K : ℤ))).erase 0).erase (-N), g k :=
  sum_erased_bij (-·)
    (fun _ hj ↦ by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hj ⊢; exact ⟨by omega, by omega, by omega⟩)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun k hk ↦ ⟨-k, by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hk ⊢; exact ⟨by omega, by omega, by omega⟩,
      neg_neg k⟩) g

/-- Shift reindexing `j ↦ j - N` on `((Icc (-K) K).erase 0).erase N`. -/
theorem sum_B_sub (K : ℕ) (N : ℤ) (g : ℤ → ℂ) :
    ∑ j ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, g (j - N) =
      ∑ k ∈ ((Finset.Icc (-N - (K : ℤ)) (-N + (K : ℤ))).erase 0).erase (-N), g k :=
  sum_erased_bij (· - N)
    (fun _ hj ↦ by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hj ⊢; exact ⟨by omega, by omega, by omega⟩)
    (fun _ _ _ _ h ↦ sub_left_injective h)
    (fun k hk ↦ ⟨k + N, by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hk ⊢; exact ⟨by omega, by omega, by omega⟩,
      by ring⟩) g

/-- Reflection-shift reindexing `j ↦ N - j` on `((Icc (-K) K).erase 0).erase N`. -/
theorem sum_B_rsub (K : ℕ) (N : ℤ) (g : ℤ → ℂ) :
    ∑ j ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, g (N - j) =
      ∑ k ∈ ((Finset.Icc (N - (K : ℤ)) (N + (K : ℤ))).erase 0).erase N, g k :=
  sum_erased_bij (N - ·)
    (fun _ hj ↦ by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hj ⊢; exact ⟨by omega, by omega, by omega⟩)
    (fun _ _ _ _ h ↦ sub_right_injective h)
    (fun k hk ↦ ⟨N - k, by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hk ⊢; exact ⟨by omega, by omega, by omega⟩,
      by ring⟩) g

private lemma sum_single_partial_fraction {K : ℕ} {N : ℤ} (hN : N ≠ 0) (hK : N.natAbs + 1 ≤ K)
    (f : ℤ → ℂ) (hf0 : f 0 = 0) (hfN : f N = 0) (c : ℤ → ℂ)
    (hf : ∀ m₁, m₁ ≠ 0 → m₁ ≠ N → f m₁ = c m₁ / ((m₁ : ℂ) * (N - m₁))) :
    ∑ m₁ ∈ Finset.Icc (-(K : ℤ)) K, f m₁ =
      (N : ℂ)⁻¹ * (∑ m₁ ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, c m₁ / (m₁ : ℂ) +
        ∑ m₁ ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, c m₁ / (N - m₁ : ℂ)) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hN_mem : N ∈ (Finset.Icc (-(K : ℤ)) K).erase 0 :=
    Finset.mem_erase.mpr ⟨hN, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  rw [← Finset.sum_erase_add _ _ h0_mem, hf0, add_zero,
    ← Finset.sum_erase_add _ _ hN_mem, hfN, add_zero, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  have hm0_z : m₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm₁).2).1
  have hmN_z : m₁ ≠ N := (Finset.mem_erase.mp hm₁).1
  rw [hf m₁ hm0_z hmN_z]
  have hm0 : (m₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0_z
  have hmN : (N : ℂ) - m₁ ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hmN_z.symm)
  field_simp [Int.cast_ne_zero.mpr hN, hm0, hmN]; ring

/-- Zero-potential single-sum bound for `seriesCoeffA` (Eq. (3.9)). -/
theorem norm_sum_seriesCoeffA_zero_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ N : ℤ, N ≠ 0 →
      ‖∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / ((m₁ : ℂ) * (N - m₁))
        else 0‖ ≤ C * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  refine ⟨a⁻¹ * Mq + 8 * Real.pi * a⁻¹ * Mq + 1, by positivity, fun N hN ↦ ?_⟩
  set f : ℤ → ℂ := fun m₁ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
    fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / ((m₁ : ℂ) * (N - m₁)) else 0
  have hsum_lim := tendsto_symmIcc_tsum (summable_seriesCoeffA_zero ha (q := q) N)
  set uG : ℝ → ℂ := fun x ↦ auxG a q N x - auxGZero a q N
  have hI_lim := tendsto_shiftedSymmSum_fourierCoeffOn_mul ha hq
    (continuousOn_auxG_sub ha hq N) (boundedVariationOn_auxG_sub ha hq N)
    (by simp [auxG_zero, auxG_eval_a ha.ne']) (fourierCoeffOn_auxG_sub_zero ha hq N)
    (div_nonneg hMq_nn (by positivity)) (fun _ hj ↦ norm_fourierCoeffOn_auxG_sub_le ha hq N hj)
    (-N) N
  set L : ℂ := (N : ℂ)⁻¹ * (-(fourierCoeffQ a q N * fourierCoeffQ a q (-N) / (N : ℂ)) +
    (-(2 * (Real.pi : ℂ) * Complex.I)) * ((a : ℂ)⁻¹ *
      ∫ x in (0 : ℝ)..a, uG x * (q x : ℂ) * fourier N (x : AddCircle a)))
  have hL_lim : Tendsto (fun K : ℕ ↦ ∑ m₁ ∈ Finset.Icc (-(K : ℤ)) K, f m₁) atTop (𝓝 L) := by
    have hmul := ((tendsto_const_nhds (f := (atTop : Filter ℕ))
      (x := -(fourierCoeffQ a q N * fourierCoeffQ a q (-N) / (N : ℂ)))).add
      (hI_lim.const_mul (-(2 * (Real.pi : ℂ) * Complex.I)))).const_mul (N : ℂ)⁻¹
    refine hmul.congr' (eventually_atTop.mpr ⟨N.natAbs + 1, fun K hK ↦ ?_⟩)
    dsimp only
    rw [sum_single_partial_fraction hN hK f (by simp [f]) (by simp [f])
      (fun m₁ ↦ fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁))
      (fun m₁ h1 h2 ↦ by simp [f, h1, h2])]
    have hA_eq : ∑ m₁ ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N,
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / (m₁ : ℂ) =
        -(fourierCoeffQ a q N * fourierCoeffQ a q (-N) / (N : ℂ)) := by
      set T_K : Finset ℤ := (Finset.Icc (-(K : ℤ)) K).erase 0
      set Sfull : ℂ := ∑ m₁ ∈ T_K, fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / (m₁ : ℂ)
      have hN_mem : N ∈ T_K := Finset.mem_erase.mpr ⟨hN, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hneg : Sfull = -Sfull := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun m₁ _ ↦ -m₁)
          (fun _ hm₁ ↦ by
            simp only [T_K, Finset.mem_erase, Finset.mem_Icc] at hm₁ ⊢
            exact ⟨neg_ne_zero.mpr hm₁.1, by omega, by omega⟩)
          (fun _ _ _ _ h ↦ neg_inj.mp h)
          (fun m₁ hm₁ ↦ ⟨-m₁, by
            simp only [T_K, Finset.mem_erase, Finset.mem_Icc] at hm₁ ⊢
            exact ⟨neg_ne_zero.mpr hm₁.1, by omega, by omega⟩, neg_neg m₁⟩)
          (fun m₁ _ ↦ by push_cast; rw [neg_neg, mul_comm (fourierCoeffQ a q (-m₁))]; ring)
      have hS0 : Sfull = 0 :=
        (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * Sfull = 0)).resolve_left
          two_ne_zero
      have hadd := Finset.sum_erase_add T_K
        (fun m₁ ↦ fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / (m₁ : ℂ)) hN_mem
      dsimp only [Sfull] at hS0; rw [hS0] at hadd; exact eq_neg_of_add_eq_zero_left hadd
    have hB_eq : ∑ m₁ ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N,
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / (N - m₁ : ℂ) =
        -(2 * (Real.pi : ℂ) * Complex.I) *
          ∑ j ∈ (Finset.Icc (-N - (K : ℤ)) (-N + (K : ℤ))).erase 0,
            fourierCoeffOn ha uG j * fourierCoeffQ a q (-j - N) := by
      have h0_neg : (-N : ℤ) ∈ (Finset.Icc (-N - (K : ℤ)) (-N + (K : ℤ))).erase 0 :=
        Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hN, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have h0_term : fourierCoeffOn ha uG (-N) * fourierCoeffQ a q (-(-N) - N) = 0 := by
        rw [show (-(-N) - N : ℤ) = 0 by ring, fourierCoeffQ_zero_of_integral_zero q hq0, mul_zero]
      rw [← Finset.sum_erase_add _ _ h0_neg, h0_term, add_zero, Finset.mul_sum, ← sum_B_sub K N]
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      have hcoef :=
        fourierCoeffOn_auxG_sub_of_ne ha hq N (sub_ne_zero.mpr (Finset.mem_erase.mp hm₁).1)
      rw [show (m₁ - N + N : ℤ) = m₁ by ring] at hcoef
      change fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / ((N : ℂ) - (m₁ : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I) *
          (fourierCoeffOn ha uG (m₁ - N) * fourierCoeffQ a q (-(m₁ - N) - N))
      rw [hcoef, show -(m₁ - N) - N = -m₁ by ring]
      have hmj : (m₁ : ℂ) - N ≠ 0 :=
        sub_ne_zero.mpr (Int.cast_injective.ne (Finset.mem_erase.mp hm₁).1)
      have hNmj : (N : ℂ) - m₁ ≠ 0 :=
        sub_ne_zero.mpr (Int.cast_injective.ne (Finset.mem_erase.mp hm₁).1.symm)
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero, hmj, hNmj]
      ring
    rw [hA_eq, hB_eq]
  rw [tendsto_nhds_unique hsum_lim hL_lim, norm_mul, norm_inv, norm_intCast_eq_natAbs,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hnorm1 : ‖-(fourierCoeffQ a q N * fourierCoeffQ a q (-N) / (N : ℂ))‖ ≤
      a⁻¹ * Mq * rhoOsc a q N.natAbs := by
    rw [norm_neg, norm_div, norm_mul, norm_intCast_eq_natAbs]
    calc ‖fourierCoeffQ a q N‖ * ‖fourierCoeffQ a q (-N)‖ / (N.natAbs : ℝ)
        ≤ (a⁻¹ * rhoOsc a q N.natAbs) * Mq / 1 :=
          div_le_div₀
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) (rhoOsc_nonneg _ _ _)) hMq_nn)
            (mul_le_mul (norm_fourierCoeffQ_int_le_rhoOsc ha hq N)
              (norm_fourierCoeffQ_le ha q (-N)) (norm_nonneg _)
              (mul_nonneg (inv_nonneg.mpr ha.le) (rhoOsc_nonneg a q N.natAbs)))
            zero_lt_one (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hN))
      _ = a⁻¹ * Mq * rhoOsc a q N.natAbs := by ring
  have hnorm2 : ‖-(2 * (Real.pi : ℂ) * Complex.I) * ((a : ℂ)⁻¹ *
      ∫ x in (0 : ℝ)..a, uG x * (q x : ℂ) * fourier N (x : AddCircle a))‖ ≤
      8 * Real.pi * a⁻¹ * Mq * rhoOsc a q N.natAbs := by
    have h2pi : ‖-(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have huG_int : IntervalIntegrable
        (fun x ↦ uG x * (q x : ℂ) * fourier N (x : AddCircle a)) volume 0 a :=
      ((intervalIntegrable_q_mul_fourier hq N).continuousOn_mul
        (by rw [uIcc_of_le ha.le]; exact continuousOn_auxG_sub ha hq N)).congr
        fun _ _ ↦ by dsimp only [Pi.mul_apply, uG]; ring
    have hint_le : ‖(a : ℂ)⁻¹ *
        ∫ x in (0 : ℝ)..a, uG x * (q x : ℂ) * fourier N (x : AddCircle a)‖ ≤
        4 * a⁻¹ * Mq * rhoOsc a q N.natAbs := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
      calc a⁻¹ * ‖∫ x in (0 : ℝ)..a, uG x * (q x : ℂ) * fourier N (x : AddCircle a)‖
          ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, ‖uG x * (q x : ℂ) * fourier N (x : AddCircle a)‖ :=
            mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ha.le)
              (inv_nonneg.mpr ha.le)
        _ ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, (4 * a⁻¹ * rhoOsc a q N.natAbs) * |q x| :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ha.le huG_int.norm
              (hq.abs.const_mul _) fun x hx ↦ by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
                  Circle.norm_coe, mul_one]
                exact mul_le_mul_of_nonneg_right (norm_auxG_sub_auxGZero_le ha hq N hx)
                  (abs_nonneg _)) (inv_nonneg.mpr ha.le)
        _ = 4 * a⁻¹ * Mq * rhoOsc a q N.natAbs := by
            rw [intervalIntegral.integral_const_mul]; dsimp [Mq]; ring
    rw [norm_mul, h2pi]
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
  calc ‖-(fourierCoeffQ a q N * fourierCoeffQ a q (-N) / (N : ℂ)) + _‖
      ≤ ‖-(fourierCoeffQ a q N * fourierCoeffQ a q (-N) / (N : ℂ))‖ + ‖_‖ := norm_add_le _ _
    _ ≤ a⁻¹ * Mq * rhoOsc a q N.natAbs + 8 * Real.pi * a⁻¹ * Mq * rhoOsc a q N.natAbs :=
        add_le_add hnorm1 hnorm2
    _ ≤ (a⁻¹ * Mq + 8 * Real.pi * a⁻¹ * Mq + 1) * rhoOsc a q N.natAbs := by
        nlinarith [rhoOsc_nonneg a q N.natAbs]

/-- Zero-potential single-sum bound for `seriesCoeffB` (Eq. (3.12)). -/
theorem norm_sum_seriesCoeffB_zero_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ N : ℤ, N ≠ 0 →
      ‖∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / ((m₁ : ℂ) * (N - m₁))
        else 0‖ ≤ C * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  refine ⟨12 * Real.pi * a⁻¹ * Mq + 1, by positivity, fun N hN ↦ ?_⟩
  set f : ℤ → ℂ := fun m₁ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
    fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / ((m₁ : ℂ) * (N - m₁)) else 0
  have hsum_lim := tendsto_symmIcc_tsum (summable_seriesCoeffB_zero ha (q := q) N)
  set uQ : ℝ → ℂ := fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)
  have huQ_eq : uQ 0 = uQ a := by simp [uQ, auxQ_zero, auxQ_eval_a_of_integral_zero a hq0]
  have hI_lim0 := tendsto_shiftedSymmSum_fourierCoeffOn_mul ha hq (continuousOn_auxQ_sub ha hq)
    (boundedVariationOn_auxQ_sub ha hq) huQ_eq (fourierCoeffOn_auxQ_sub_zero ha hq hq0)
    (div_nonneg hMq_nn (by positivity)) (fun _ hj ↦ norm_fourierCoeffOn_auxQ_sub_le ha hq hq0 hj)
    0 (-N)
  have hI_limN := tendsto_shiftedSymmSum_fourierCoeffOn_mul ha hq (continuousOn_auxQ_sub ha hq)
    (boundedVariationOn_auxQ_sub ha hq) huQ_eq (fourierCoeffOn_auxQ_sub_zero ha hq hq0)
    (div_nonneg hMq_nn (by positivity)) (fun _ hj ↦ norm_fourierCoeffOn_auxQ_sub_le ha hq hq0 hj)
    N (-N)
  set Ival : ℂ := (a : ℂ)⁻¹ *
    ∫ x in (0 : ℝ)..a, uQ x * (q x : ℂ) * fourier (-N) (x : AddCircle a)
  set L : ℂ := (N : ℂ)⁻¹ * (2 * (2 * (Real.pi : ℂ) * Complex.I) * Ival)
  have hL_lim : Tendsto (fun K : ℕ ↦ ∑ m₁ ∈ Finset.Icc (-(K : ℤ)) K, f m₁) atTop (𝓝 L) := by
    have hmul := ((hI_lim0.const_mul (2 * (Real.pi : ℂ) * Complex.I)).add
      (hI_limN.const_mul (2 * (Real.pi : ℂ) * Complex.I))).const_mul (N : ℂ)⁻¹
    rw [show (N : ℂ)⁻¹ * ((2 * (Real.pi : ℂ) * Complex.I) * Ival +
      (2 * (Real.pi : ℂ) * Complex.I) * Ival) = L by dsimp [L]; ring] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨N.natAbs + 1, fun K hK ↦ ?_⟩)
    dsimp only
    rw [sum_single_partial_fraction hN hK f (by simp [f]) (by simp [f])
      (fun m₁ ↦ fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁))
      (fun m₁ h1 h2 ↦ by simp [f, h1, h2])]
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h0_term : fourierCoeffOn ha uQ N * fourierCoeffQ a q (-N - (-N)) = 0 := by
      rw [show (-N - (-N) : ℤ) = 0 by ring, fourierCoeffQ_zero_of_integral_zero q hq0, mul_zero]
    have hU_eq : ∑ m₁ ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N,
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / (m₁ : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          ∑ m₁ ∈ (Finset.Icc (0 - (K : ℤ)) (0 + (K : ℤ))).erase 0,
            fourierCoeffOn ha uQ m₁ * fourierCoeffQ a q (-m₁ - (-N)) := by
      have hN_mem' : N ∈ (Finset.Icc (0 - (K : ℤ)) (0 + (K : ℤ))).erase 0 :=
        Finset.mem_erase.mpr ⟨hN, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [← Finset.sum_erase_add _ _ hN_mem', h0_term, add_zero, Finset.mul_sum, ← sum_B_id K N]
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      have hm0 : m₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm₁).2).1
      rw [fourierCoeffOn_auxQ_sub_of_ne ha hq hq0 hm0, show (-m₁ - (-N) : ℤ) = N - m₁ by ring]
      field_simp [hpi_c, Complex.I_ne_zero, Int.cast_ne_zero.mpr hm0]
    have hV_eq : ∑ m₁ ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N,
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / (N - m₁ : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          ∑ j ∈ (Finset.Icc (N - (K : ℤ)) (N + (K : ℤ))).erase 0,
            fourierCoeffOn ha uQ j * fourierCoeffQ a q (-j - (-N)) := by
      have hN_mem' : N ∈ (Finset.Icc (N - (K : ℤ)) (N + (K : ℤ))).erase 0 :=
        Finset.mem_erase.mpr ⟨hN, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [← Finset.sum_erase_add _ _ hN_mem', h0_term, add_zero, Finset.mul_sum, ← sum_B_rsub K N]
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      have hj0 : N - m₁ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hm₁).1.symm
      rw [fourierCoeffOn_auxQ_sub_of_ne ha hq hq0 hj0, show -(N - m₁) - (-N) = m₁ by ring]
      have hj_c : ((N - m₁ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj0
      push_cast at hj_c ⊢; field_simp [hpi_c, Complex.I_ne_zero, hj_c]
    rw [hU_eq, hV_eq]
  have hIval_le : ‖Ival‖ ≤ 3 * a⁻¹ * Mq * rhoOsc a q N.natAbs := by
    have hu_bd : ∀ x ∈ Icc 0 a, ‖((auxQ a q x - auxQZero a q : ℝ) : ℂ)‖ ≤ 2 * Mq := fun x hx ↦ by
      rw [Complex.norm_real]
      exact (norm_auxQ_sub_auxQZero_le ha hq hx).trans_eq (by dsimp [Mq]; ring)
    have hibp := norm_integral_mul_q_fourier_le_of_eq_endpoints ha hq
      (absolutelyContinuousOnInterval_auxQ_sub hq) (ae_hasDerivAt_auxQ_sub hq)
      ((intervalIntegrable_ofReal_q hq).const_mul (a : ℂ)⁻¹) hu_bd (-N)
    have hnorm_u' : ∫ x in (0 : ℝ)..a, ‖(a : ℂ)⁻¹ * (q x : ℂ)‖ = Mq := by
      rw [show (fun x : ℝ ↦ ‖(a : ℂ)⁻¹ * (q x : ℂ)‖) = fun x ↦ a⁻¹ * |q x| from funext fun x ↦ by
        simp [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_eq_abs],
        intervalIntegral.integral_const_mul]
    rw [hnorm_u', Int.natAbs_neg] at hibp
    exact hibp.trans_eq (by ring)
  rw [tendsto_nhds_unique hsum_lim hL_lim, norm_mul, norm_inv, norm_intCast_eq_natAbs,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h4pi : ‖(2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ = 4 * Real.pi := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I]; ring
  rw [norm_mul, h4pi]
  calc 4 * Real.pi * ‖Ival‖ ≤ 4 * Real.pi * (3 * a⁻¹ * Mq * rhoOsc a q N.natAbs) :=
        mul_le_mul_of_nonneg_left hIval_le (by positivity)
    _ ≤ (12 * Real.pi * a⁻¹ * Mq + 1) * rhoOsc a q N.natAbs := by
        nlinarith [rhoOsc_nonneg a q N.natAbs]

end SingleSumZero

end Papers.arxiv_1407_4994
