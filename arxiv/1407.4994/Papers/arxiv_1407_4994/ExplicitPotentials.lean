module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v1),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_4994.AsymptoticSimplicity

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Witness Potentials and Formalization-Note Witnesses (`arXiv:1407.4994v1`)

This module establishes:

1. **Joint hypothesis non-vacuity** (`sawtoothPotential`, `sawtoothPotential_satisfies_all`):
   the zero-mean linear sawtooth potential `q(x) = x - a / 2` on `[0, a]` (`a > 0`) has exact
   Fourier coefficients `c_k = i a / (2 π k)` (`k ≠ 0`) and oscillation modulus
   `a² / (2 π N) ≤ ρ(N) ≤ a² / (π N)` (`N ≥ 1`), so it simultaneously satisfies
   `IntervalIntegrable`, `∫₀ᵃ q = 0`, `HasConditionC1`, `HasConditionC2`, `HasMainCondition`,
   `HasAntiperiodicConditionC1`, `HasAntiperiodicConditionC2`, and `HasAntiperiodicMainCondition`.
2. **Genuine-carrier disproof of literal Section 4 Remark 2 (`main.tex:563–566`)**
   (`not_hillGapLengthOn_even_literal_mainCondition`,
   `not_hillGapLengthOn_even_literal_conditionC1`,
   `not_hillGapLengthOn_even_literal_conditionC2`,
   `sawtoothPotential_refutes_literal_remark2`): refutes all three literal instability-interval
   width formulas `ℓ_{2m+2} = c_{2m+2}(1 + o(1))`, `c_{2m+2}(1 + O(m⁻¹))`, and
   `c_{2m+2}(1 + O(ρ(m)))` (as well as `‖c_{2m+2}‖(1 + o(1))` without the factor `2`).
3. **Genuine-carrier disproof of literal Eqs. (2.8)–(2.9) (`main.tex:251, 258`)**
   (`exists_real_normalized_periodic_eigenpairOn`, `trigDiscrepancyPotential`,
   `trigDiscrepancyPotential_refutes_literal_m413`): proves that on the smooth zero-mean real
   potential `q(x) = -2 sin(2πx/a) + 2 cos(4πx/a)`, for all sufficiently large `m` and both
   periodic eigenvalues `λ_{2m+1}, λ_{2m+2}`, real-valued normalized periodic eigenfunctions
   satisfy `(2m+2)² (R'_lit(m) - R'(m)) + (a⁴ / (8 π⁴)) u_m → 0` with `‖u_m‖ ≥ 1/2`, hence
   `R'_lit(m) ≠ R'(m)` and literal Eq. (2.8) fails.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_1407_4994

/-! ### 1. Sawtooth Witness Potential and Joint Non-Vacuity of Hypotheses -/

section SawtoothWitness

/-- Zero-mean linear sawtooth potential `q(x) = x - a / 2` on `[0, a]`. -/
noncomputable def sawtoothPotential (a x : ℝ) : ℝ := x - a / 2

/-- Definitional unfolding of `sawtoothPotential`. -/
theorem sawtoothPotential_def (a : ℝ) : sawtoothPotential a = fun x ↦ x - a / 2 := by
  funext x
  rw [sawtoothPotential]

theorem sawtoothPotential_apply (a x : ℝ) : sawtoothPotential a x = x - a / 2 := by
  rw [sawtoothPotential]

theorem intervalIntegrable_sawtoothPotential (a : ℝ) :
    IntervalIntegrable (sawtoothPotential a) volume 0 a := by
  rw [sawtoothPotential_def]
  exact (continuous_id.sub continuous_const).intervalIntegrable 0 a

theorem integral_sawtoothPotential_eq_zero (a : ℝ) :
    ∫ t in (0 : ℝ)..a, sawtoothPotential a t = 0 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - (a / 2) * s) (sawtoothPotential a t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hsq' : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
        (hsq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)
      exact (hsq'.div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (a / 2) * s) (a / 2) t :=
      ((hasDerivAt_id t).const_mul (a / 2)).congr_deriv (mul_one _)
    exact (h1.sub h2).congr_deriv (sawtoothPotential_apply a t).symm
  have hi := intervalIntegrable_sawtoothPotential a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

private lemma star_fourier_eq_cexp {a : ℝ} (ha : a ≠ 0) (k : ℤ) (t : ℝ) :
    star (fourier k (t : AddCircle a)) =
      Complex.exp ((-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (a : ℂ))) * (t : ℂ)) := by
  rw [← halfModeOn_two_mul_eq_fourier ha k t, ← halfModeOn_neg, halfModeOn_def,
    ODE.hillHalfMode_def]
  congr 1; push_cast; ring

private lemma integral_sawtoothPotential_mul_star_fourier {a : ℝ} (ha : 0 < a) {k : ℤ}
    (hk : k ≠ 0) (x : ℝ) :
    let ω : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (a : ℂ))
    ∫ t in (0 : ℝ)..x, (sawtoothPotential a t : ℂ) * star (fourier k (t : AddCircle a)) =
      ((((x - a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2) * star (fourier k (x : AddCircle a))) -
        ((((-a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2)) := by
  intro ω
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hω : ω ≠ 0 := by
    dsimp [ω]
    exact neg_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)) ha_c)
  let F : ℝ → ℂ := fun t ↦
    ((((t - a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2) * Complex.exp (ω * (t : ℂ)))
  have hd : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt F ((sawtoothPotential a t : ℂ) * star (fourier k (t : AddCircle a))) t :=
    fun t _ ↦ by
      have hg : HasDerivAt (fun s : ℝ ↦ (((s - a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2))
          (1 / ω) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ ((s - a / 2 : ℝ) : ℂ)) 1 t := by
          have := ((hasDerivAt_id (t : ℂ)).comp_ofReal).sub_const ((a / 2 : ℝ) : ℂ)
          exact this.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by push_cast; rfl)
        exact (hlin.div_const ω).sub_const (1 / ω ^ 2)
      have hh : HasDerivAt (fun s : ℝ ↦ Complex.exp (ω * (s : ℂ)))
          (Complex.exp (ω * (t : ℂ)) * ω) t := by
        have hmul : HasDerivAt (fun s : ℝ ↦ ω * (s : ℂ)) ω t :=
          (((hasDerivAt_id (t : ℂ)).comp_ofReal).const_mul ω).congr_deriv (mul_one _)
        exact (Complex.hasDerivAt_exp (ω * (t : ℂ))).comp t hmul
      refine (hg.mul hh).congr_deriv ?_
      have hcexp : star (fourier k (t : AddCircle a)) = Complex.exp (ω * (t : ℂ)) :=
        star_fourier_eq_cexp ha.ne' k t
      rw [sawtoothPotential_apply, hcexp]
      set E : ℂ := Complex.exp (ω * (t : ℂ))
      field_simp [hω]
      ring
  have hi : IntervalIntegrable
      (fun t ↦ (sawtoothPotential a t : ℂ) * star (fourier k (t : AddCircle a))) volume 0 x := by
    rw [sawtoothPotential_def]
    exact ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
      (continuous_star.comp ((fourier k).continuous.comp
        (AddCircle.continuous_mk' a)))).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  dsimp only [F]
  rw [← star_fourier_eq_cexp ha.ne' k x, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    zero_sub]
  congr 2; push_cast; ring

/-- Exact Fourier coefficients of `sawtoothPotential a`: for `k ≠ 0`,
`fourierCoeffQ a (sawtoothPotential a) k = i a / (2 π k)`. -/
theorem fourierCoeffQ_sawtoothPotential {a : ℝ} (ha : 0 < a) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeffQ a (sawtoothPotential a) k =
      Complex.I * (a : ℂ) / (2 * (Real.pi : ℂ) * (k : ℂ)) := by
  rw [fourierCoeffQ_def, innerOn_def, integral_sawtoothPotential_mul_star_fourier ha hk a]
  have hper : star (fourier k (a : AddCircle a)) = 1 := by
    rw [← halfModeOn_two_mul_eq_fourier ha.ne' k a, halfModeOn_eval_a ha.ne' (2 * k),
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, star_one]
  rw [hper, mul_one]
  set ω : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (a : ℂ))
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk_c : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hω : ω ≠ 0 := neg_ne_zero.mpr (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi_c) hI) hk_c) ha_c)
  have hsub : (((a - a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2) -
      (((-a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2) = (a : ℂ) / ω := by
    push_cast; field_simp [hω]; ring
  rw [hsub]
  dsimp only [ω]
  field_simp [ha_c, hpi_c, hk_c, hI]
  linear_combination -Complex.I_sq

theorem norm_fourierCoeffQ_sawtoothPotential {a : ℝ} (ha : 0 < a) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeffQ a (sawtoothPotential a) k‖ = a / (2 * Real.pi * |(k : ℝ)|) := by
  rw [fourierCoeffQ_sawtoothPotential ha hk, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_intCast]

/-- Two-sided `Θ(N⁻¹)` bounds on `rhoOsc a (sawtoothPotential a) N` for `N ≥ 1`. -/
theorem rhoOsc_sawtoothPotential_bounds {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    a ^ 2 / (2 * Real.pi * (N : ℝ)) ≤ rhoOsc a (sawtoothPotential a) N ∧
      rhoOsc a (sawtoothPotential a) N ≤ a ^ 2 / (Real.pi * (N : ℝ)) := by
  have hq := intervalIntegrable_sawtoothPotential a
  have hk : (N : ℤ) ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨?_, ?_⟩
  · have hfc := norm_fourierCoeffQ_le_rhoOsc ha hq N
    rw [norm_fourierCoeffQ_sawtoothPotential ha hk, Int.cast_natCast,
      abs_of_pos hN_pos] at hfc
    have hmul := mul_le_mul_of_nonneg_left hfc ha.le
    rwa [mul_inv_cancel_left₀ ha.ne',
      show a * (a / (2 * Real.pi * (N : ℝ))) = a ^ 2 / (2 * Real.pi * (N : ℝ)) by ring] at hmul
  · rw [rhoOsc_def]
    refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr ha.le, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [integral_sawtoothPotential_mul_star_fourier ha hk x]
    set ω : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) / (a : ℂ))
    have hω_norm : ‖ω‖ = 2 * Real.pi * (N : ℝ) / a := by
      dsimp [ω]
      rw [norm_neg, norm_div, norm_mul, norm_mul, norm_mul,
        show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
        Int.cast_natCast, abs_of_pos hN_pos, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hω_pos : 0 < ‖ω‖ := by rw [hω_norm]; positivity
    have hinv_le : 1 / ‖ω‖ ≤ a / 2 := by
      rw [hω_norm, one_div_div]
      refine div_le_div_of_nonneg_left ha.le two_pos ?_
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    have hsq_le : 1 / ‖ω‖ ^ 2 ≤ (a / 2) / ‖ω‖ := by
      rw [show 1 / ‖ω‖ ^ 2 = (1 / ‖ω‖) / ‖ω‖ by ring]
      exact div_le_div_of_nonneg_right hinv_le hω_pos.le
    have hhalf_sum : (a / 2) / ‖ω‖ + (a / 2) / ‖ω‖ = a / ‖ω‖ := by ring
    have hx_abs : |x - a / 2| ≤ a / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hst_norm : ‖star (fourier (N : ℤ) (x : AddCircle a))‖ = 1 := by
      rw [norm_star, fourier_apply, Circle.norm_coe]
    have hterm1 : ‖((((x - a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2) *
        star (fourier (N : ℤ) (x : AddCircle a)))‖ ≤ a / ‖ω‖ := by
      rw [norm_mul, hst_norm, mul_one]
      have ht := norm_sub_le (((x - a / 2 : ℝ) : ℂ) / ω) (1 / ω ^ 2)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_one, norm_pow] at ht
      have hx_div : |x - a / 2| / ‖ω‖ ≤ (a / 2) / ‖ω‖ :=
        div_le_div_of_nonneg_right hx_abs hω_pos.le
      linarith
    have hterm2 : ‖(((-a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2)‖ ≤ a / ‖ω‖ := by
      have ht := norm_sub_le (((-a / 2 : ℝ) : ℂ) / ω) (1 / ω ^ 2)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        show |-a / 2| = a / 2 by rw [neg_div, abs_neg, abs_of_pos (half_pos ha)],
        norm_div, norm_one, norm_pow] at ht
      linarith
    calc ‖((((x - a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2) *
            star (fourier (N : ℤ) (x : AddCircle a))) -
          (((-a / 2 : ℝ) : ℂ) / ω - 1 / ω ^ 2)‖
        ≤ a / ‖ω‖ + a / ‖ω‖ := (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
      _ = 2 * a / (2 * Real.pi * (N : ℝ) / a) := by rw [hω_norm]; ring
      _ = a ^ 2 / (Real.pi * (N : ℝ)) := by field_simp [ha.ne', Real.pi_ne_zero, hN_pos.ne']

/-- **Joint hypothesis non-vacuity**: for every `a > 0`, `sawtoothPotential a` simultaneously
satisfies `IntervalIntegrable`, `∫₀ᵃ q = 0`, `HasConditionC1`, `HasConditionC2`,
`HasMainCondition`, `HasAntiperiodicConditionC1`, `HasAntiperiodicConditionC2`, and
`HasAntiperiodicMainCondition`. -/
theorem sawtoothPotential_satisfies_all {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (sawtoothPotential a) volume 0 a ∧
      (∫ t in (0 : ℝ)..a, sawtoothPotential a t = 0) ∧
      HasConditionC1 a (sawtoothPotential a) ∧
      HasConditionC2 a (sawtoothPotential a) ∧
      HasMainCondition a (sawtoothPotential a) ∧
      HasAntiperiodicConditionC1 a (sawtoothPotential a) ∧
      HasAntiperiodicConditionC2 a (sawtoothPotential a) ∧
      HasAntiperiodicMainCondition a (sawtoothPotential a) := by
  have hq := intervalIntegrable_sawtoothPotential a
  have hq0 := integral_sawtoothPotential_eq_zero a
  have hc_lt : 1 / (3 * a) < 2 / a :=
    (div_lt_div_iff₀ (by positivity) ha).mpr (by linarith)
  have hc1 : HasConditionC1 a (sawtoothPotential a) := by
    rw [hasConditionC1_def, asympSim_def]
    refine ⟨1 / (3 * a), 2 / a, by positivity, hc_lt, ?_, ?_⟩
    · refine Eventually.of_forall fun m h0 ↦ ?_
      have hlo := (rhoOsc_sawtoothPotential_bounds ha (by omega : 1 ≤ 2 * m + 2)).1
      have hpos : 0 < a ^ 2 / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ)) := by positivity
      have hr0 : rhoOsc a (sawtoothPotential a) (2 * m + 2) = 0 := Complex.ofReal_eq_zero.mp h0
      linarith
    · refine Eventually.of_forall fun m ↦ ?_
      have hN1 : 1 ≤ 2 * m + 2 := by omega
      have hN_pos : (0 : ℝ) < (2 * m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨hlo, hhi⟩ := rhoOsc_sawtoothPotential_bounds ha hN1
      have hr_pos : 0 < rhoOsc a (sawtoothPotential a) (2 * m + 2) :=
        lt_of_lt_of_le (by positivity) hlo
      have hfc : ‖fourierCoeffQ a (sawtoothPotential a) (2 * m + 2 : ℤ)‖ =
          a / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ)) := by
        rw [show (2 * m + 2 : ℤ) = ((2 * m + 2 : ℕ) : ℤ) by push_cast; rfl,
          norm_fourierCoeffQ_sawtoothPotential ha (by omega), Int.cast_natCast,
          abs_of_pos hN_pos]
      rw [hfc, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      constructor
      · rw [lt_div_iff₀ hr_pos]
        calc 1 / (3 * a) * rhoOsc a (sawtoothPotential a) (2 * m + 2)
            ≤ 1 / (3 * a) * (a ^ 2 / (Real.pi * ((2 * m + 2 : ℕ) : ℝ))) := by gcongr
          _ = (1 / 3 : ℝ) * (a / (Real.pi * ((2 * m + 2 : ℕ) : ℝ))) := by field_simp [ha.ne']
          _ < (1 / 2 : ℝ) * (a / (Real.pi * ((2 * m + 2 : ℕ) : ℝ))) := by gcongr; norm_num
          _ = a / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ)) := by ring
      · rw [div_lt_iff₀ hr_pos]
        calc a / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ))
            < 2 * (a / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ))) := by
              have : 0 < a / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ)) := by positivity
              linarith
          _ = (2 / a) * (a ^ 2 / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ))) := by field_simp [ha.ne']
          _ ≤ (2 / a) * rhoOsc a (sawtoothPotential a) (2 * m + 2) := by gcongr
  have hc2 : HasConditionC2 a (sawtoothPotential a) := by
    rw [hasConditionC2_def]
    refine ⟨a / (16 * Real.pi), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hN_pos : (0 : ℝ) < (2 * m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [show (2 * m + 2 : ℤ) = ((2 * m + 2 : ℕ) : ℤ) by push_cast; rfl,
      norm_fourierCoeffQ_sawtoothPotential ha (by omega), Int.cast_natCast, abs_of_pos hN_pos]
    have hle : ((2 * m + 2 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      push_cast; linarith
    calc a / (16 * Real.pi) * (m : ℝ)⁻¹
        = a / (16 * Real.pi * (m : ℝ)) := by ring
      _ < a / (8 * Real.pi * (m : ℝ)) := by
          refine div_lt_div_of_pos_left ha (by positivity) ?_
          have : 0 < Real.pi * (m : ℝ) := by positivity
          linarith
      _ = a / (2 * Real.pi * (4 * (m : ℝ))) := by ring
      _ ≤ a / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left ha.le (by positivity) (by gcongr)
  have hac1 : HasAntiperiodicConditionC1 a (sawtoothPotential a) := by
    rw [hasAntiperiodicConditionC1_def, asympSim_def]
    refine ⟨1 / (3 * a), 2 / a, by positivity, hc_lt, ?_, ?_⟩
    · refine Eventually.of_forall fun m h0 ↦ ?_
      have hlo := (rhoOsc_sawtoothPotential_bounds ha (by omega : 1 ≤ 2 * m + 1)).1
      have hpos : 0 < a ^ 2 / (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ)) := by positivity
      have hr0 : rhoOsc a (sawtoothPotential a) (2 * m + 1) = 0 := Complex.ofReal_eq_zero.mp h0
      linarith
    · refine Eventually.of_forall fun m ↦ ?_
      have hN1 : 1 ≤ 2 * m + 1 := by omega
      have hN_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨hlo, hhi⟩ := rhoOsc_sawtoothPotential_bounds ha hN1
      have hr_pos : 0 < rhoOsc a (sawtoothPotential a) (2 * m + 1) :=
        lt_of_lt_of_le (by positivity) hlo
      have hfc : ‖fourierCoeffQ a (sawtoothPotential a) (2 * m + 1 : ℤ)‖ =
          a / (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ)) := by
        rw [show (2 * m + 1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; rfl,
          norm_fourierCoeffQ_sawtoothPotential ha (by omega), Int.cast_natCast,
          abs_of_pos hN_pos]
      rw [hfc, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      constructor
      · rw [lt_div_iff₀ hr_pos]
        calc 1 / (3 * a) * rhoOsc a (sawtoothPotential a) (2 * m + 1)
            ≤ 1 / (3 * a) * (a ^ 2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ))) := by gcongr
          _ = (1 / 3 : ℝ) * (a / (Real.pi * ((2 * m + 1 : ℕ) : ℝ))) := by field_simp [ha.ne']
          _ < (1 / 2 : ℝ) * (a / (Real.pi * ((2 * m + 1 : ℕ) : ℝ))) := by gcongr; norm_num
          _ = a / (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ)) := by ring
      · rw [div_lt_iff₀ hr_pos]
        calc a / (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ))
            < 2 * (a / (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ))) := by
              have : 0 < a / (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ)) := by positivity
              linarith
          _ = (2 / a) * (a ^ 2 / (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ))) := by field_simp [ha.ne']
          _ ≤ (2 / a) * rhoOsc a (sawtoothPotential a) (2 * m + 1) := by gcongr
  have hac2 : HasAntiperiodicConditionC2 a (sawtoothPotential a) := by
    rw [hasAntiperiodicConditionC2_def]
    refine ⟨a / (16 * Real.pi), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hN_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [show (2 * m + 1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; rfl,
      norm_fourierCoeffQ_sawtoothPotential ha (by omega), Int.cast_natCast, abs_of_pos hN_pos]
    have hle : ((2 * m + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      push_cast; linarith
    calc a / (16 * Real.pi) * (m : ℝ)⁻¹
        = a / (16 * Real.pi * (m : ℝ)) := by ring
      _ < a / (8 * Real.pi * (m : ℝ)) := by
          refine div_lt_div_of_pos_left ha (by positivity) ?_
          have : 0 < Real.pi * (m : ℝ) := by positivity
          linarith
      _ = a / (2 * Real.pi * (4 * (m : ℝ))) := by ring
      _ ≤ a / (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left ha.le (by positivity) (by gcongr)
  exact ⟨hq, hq0, hc1, hc2, hc1.hasMainCondition, hac1, hac2, hac1.hasAntiperiodicMainCondition⟩

end SawtoothWitness

/-! ### 2. Genuine-Carrier Refutation of Literal Section 4 Remark 2 (`main.tex:563–566`) -/

section Remark2Counterexample

/-- **Universal refutation of literal Section 4 Remark 2 (`main.tex:563`)**: for *every* `(a, q)`
satisfying Theorem 2's hypotheses (`a > 0`, `q ∈ L¹[0, a]`, `∫₀ᵃ q = 0`, `HasMainCondition a q`),
neither `ℓ_{2m+2} = c_{2m+2}(1 + o(1))` nor `ℓ_{2m+2} = ‖c_{2m+2}‖(1 + o(1))` holds. -/
theorem not_hillGapLengthOn_even_literal_mainCondition {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasMainCondition a q) :
    (¬ ∃ r : ℕ → ℂ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        (hillGapLengthOn a q (2 * m + 2) : ℂ) =
          fourierCoeffQ a q (2 * m + 2 : ℤ) * (1 + r m)) ∧
      (¬ ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        hillGapLengthOn a q (2 * m + 2) =
          ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ * (1 + r m)) := by
  obtain ⟨hc_ev, _⟩ := hasMainCondition_iff_norm.mp hmain
  obtain ⟨hratio_two, _⟩ := hillGapLengthOn_even_asymp_of_mainCondition ha hq hq0 hmain
  constructor
  · rintro ⟨r, hr, heq⟩
    have hnorm1 : Tendsto (fun m : ℕ ↦ ‖(1 : ℂ) + r m‖) atTop (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).add hr).norm
      simpa using h1
    have hratio_one : Tendsto (fun m : ℕ ↦
        hillGapLengthOn a q (2 * m + 2) / ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) atTop (𝓝 1) := by
      refine hnorm1.congr' ?_
      filter_upwards [hc_ev, heq] with m hcm hm_eq
      have hne : ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ ≠ 0 := norm_ne_zero_iff.mpr hcm
      have hn := congrArg norm hm_eq
      rw [Complex.norm_real, Real.norm_of_nonneg (hillGapLengthOn_nonneg a q _), norm_mul,
        mul_comm ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖] at hn
      exact eq_div_of_mul_eq hne hn.symm
    have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique hratio_two hratio_one
    norm_num at h21
  · rintro ⟨r, hr, heq⟩
    have h1 : Tendsto (fun m : ℕ ↦ 1 + r m) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hr
    have hratio_one : Tendsto (fun m : ℕ ↦
        hillGapLengthOn a q (2 * m + 2) / ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [hc_ev, heq] with m hcm hm_eq
      have hne : ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ ≠ 0 := norm_ne_zero_iff.mpr hcm
      rw [mul_comm ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖] at hm_eq
      exact eq_div_of_mul_eq hne hm_eq.symm
    have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique hratio_two hratio_one
    norm_num at h21

/-- **Universal refutation of literal `ℓ_{2m+2} = c_{2m+2}(1 + O(m⁻¹))` (`main.tex:564`)** under
condition Eq. (1.6). -/
theorem not_hillGapLengthOn_even_literal_conditionC1 {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hc1 : HasConditionC1 a q) :
    ¬ ∃ (C : ℝ) (r : ℕ → ℂ), (∀ᶠ m : ℕ in atTop, ‖r m‖ ≤ C * (m : ℝ)⁻¹) ∧
      ∀ᶠ m : ℕ in atTop,
        (hillGapLengthOn a q (2 * m + 2) : ℂ) =
          fourierCoeffQ a q (2 * m + 2 : ℤ) * (1 + r m) := by
  rintro ⟨C, r, hr_bd, heq⟩
  have hr0 : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hr_bd ?_
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hinv
  exact (not_hillGapLengthOn_even_literal_mainCondition ha hq hq0 hc1.hasMainCondition).1
    ⟨r, hr0, heq⟩

/-- **Universal refutation of literal `ℓ_{2m+2} = c_{2m+2}(1 + O(ρ(m)))` (`main.tex:566`)** under
condition Eq. (1.7). -/
theorem not_hillGapLengthOn_even_literal_conditionC2 {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hc2 : HasConditionC2 a q) :
    ¬ ∃ (C : ℝ) (r : ℕ → ℂ), (∀ᶠ m : ℕ in atTop, ‖r m‖ ≤ C * rhoOsc a q (2 * m + 2)) ∧
      ∀ᶠ m : ℕ in atTop,
        (hillGapLengthOn a q (2 * m + 2) : ℂ) =
          fourierCoeffQ a q (2 * m + 2 : ℤ) * (1 + r m) := by
  rintro ⟨C, r, hr_bd, heq⟩
  have hr0 : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hr_bd ?_
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_rhoOsc_periodic_atTop ha hq)
  exact (not_hillGapLengthOn_even_literal_mainCondition ha hq hq0 (hc2.hasMainCondition ha hq)).1
    ⟨r, hr0, heq⟩

/-- **Concrete ground-type counterexample on `sawtoothPotential a`**: `sawtoothPotential a`
satisfies all three hypotheses Eq. (1.5), Eq. (1.6), Eq. (1.7), has purely imaginary
nonzero Fourier coefficients `c_{2m+2} = i a / (2π(2m+2))`, and refutes all three literal Remark 2
formulas simultaneously. -/
theorem sawtoothPotential_refutes_literal_remark2 {a : ℝ} (ha : 0 < a) :
    (∀ m : ℕ, (fourierCoeffQ a (sawtoothPotential a) (2 * m + 2 : ℤ)).re = 0 ∧
        (fourierCoeffQ a (sawtoothPotential a) (2 * m + 2 : ℤ)).im ≠ 0) ∧
      (¬ ∃ r : ℕ → ℂ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        (hillGapLengthOn a (sawtoothPotential a) (2 * m + 2) : ℂ) =
          fourierCoeffQ a (sawtoothPotential a) (2 * m + 2 : ℤ) * (1 + r m)) ∧
      (¬ ∃ (C : ℝ) (r : ℕ → ℂ), (∀ᶠ m : ℕ in atTop, ‖r m‖ ≤ C * (m : ℝ)⁻¹) ∧
        ∀ᶠ m : ℕ in atTop,
          (hillGapLengthOn a (sawtoothPotential a) (2 * m + 2) : ℂ) =
            fourierCoeffQ a (sawtoothPotential a) (2 * m + 2 : ℤ) * (1 + r m)) ∧
      (¬ ∃ (C : ℝ) (r : ℕ → ℂ),
        (∀ᶠ m : ℕ in atTop, ‖r m‖ ≤ C * rhoOsc a (sawtoothPotential a) (2 * m + 2)) ∧
        ∀ᶠ m : ℕ in atTop,
          (hillGapLengthOn a (sawtoothPotential a) (2 * m + 2) : ℂ) =
            fourierCoeffQ a (sawtoothPotential a) (2 * m + 2 : ℤ) * (1 + r m)) := by
  obtain ⟨hq, hq0, hc1, hc2, hmain, _⟩ := sawtoothPotential_satisfies_all ha
  refine ⟨fun m ↦ ?_,
    (not_hillGapLengthOn_even_literal_mainCondition ha hq hq0 hmain).1,
    not_hillGapLengthOn_even_literal_conditionC1 ha hq hq0 hc1,
    not_hillGapLengthOn_even_literal_conditionC2 ha hq hq0 hc2⟩
  set d : ℝ := a / (2 * Real.pi * ((2 * m + 2 : ℕ) : ℝ))
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have heq : fourierCoeffQ a (sawtoothPotential a) (2 * m + 2 : ℤ) = Complex.I * (d : ℂ) := by
    rw [show (2 * m + 2 : ℤ) = ((2 * m + 2 : ℕ) : ℤ) by push_cast; rfl,
      fourierCoeffQ_sawtoothPotential ha (by omega)]
    dsimp [d]; push_cast; ring
  rw [heq]
  exact ⟨by simp, by simp [hd_pos.ne']⟩

end Remark2Counterexample

/-! ### 3. Real Periodic Eigenpairs and Refutation of Literal Eqs. (2.8)–(2.9) -/

section LiteralM413Counterexample

private lemma normalize_real_periodic_sol {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} {lam : ℝ}
    {z z' : ℝ → ℂ} (hsol : ODE.IsHillSolOn q (lam : ℂ) z z' 0 a)
    (hbcz : z a = (1 : ℂ) * z 0) (hbcz' : z' a = (1 : ℂ) * z' 0)
    (hreal : ∀ x, star (z x) = z x) (hpos : 0 < (innerOn a z z).re) :
    ∃ y y', IsTwistedHillEigenpairOn a q (lam : ℂ) 1 y y' ∧
      innerOn a y y = 1 ∧ ∀ x, star (y x) = y x := by
  set s : ℝ := Real.sqrt (innerOn a z z).re
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  let y : ℝ → ℂ := fun x ↦ (s : ℂ)⁻¹ * z x
  let y' : ℝ → ℂ := fun x ↦ (s : ℂ)⁻¹ * z' x
  have hnorm : innerOn a y y = 1 := by
    rw [innerOn_self_eq_real]
    have hre := innerOn_self_re a z
    have hint_eq : (∫ x in (0 : ℝ)..a, ‖y x‖ ^ 2) =
        s⁻¹ ^ 2 * ∫ x in (0 : ℝ)..a, ‖z x‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [y]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, mul_pow]
    rw [hint_eq, show a⁻¹ * (s⁻¹ ^ 2 * ∫ x in (0 : ℝ)..a, ‖z x‖ ^ 2) =
        s⁻¹ ^ 2 * (a⁻¹ * ∫ x in (0 : ℝ)..a, ‖z x‖ ^ 2) by ring, ← hre, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  have hnz : ∃ x ∈ Icc (0 : ℝ) a, y x ≠ 0 := by
    by_contra! hall
    have hz0 : innerOn a y y = 0 := by
      rw [innerOn_def]
      have hint0 : ∫ x in (0 : ℝ)..a, y x * star (y x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun x hx ↦ by
          rw [uIcc_of_le ha.le] at hx; simp [hall x hx]]
        simp
      rw [hint0, mul_zero]
    rw [hnorm] at hz0
    exact one_ne_zero hz0
  refine ⟨y, y', isTwistedHillEigenpairOn_iff.mpr
    ⟨hnz, hsol.const_mul (s : ℂ)⁻¹, by dsimp [y]; rw [hbcz]; ring,
      by dsimp [y']; rw [hbcz']; ring⟩, hnorm, fun x ↦ ?_⟩
  dsimp only [y]
  rw [star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hreal x,
    mul_comm]

/-- Existence of a **real-valued** (`∀ x, star (y x) = y x`) `[0, a]`-normalized periodic Hill
eigenpair at every periodic eigenvalue `hillPeriodicEigOn a q n`. -/
theorem exists_real_normalized_periodic_eigenpairOn {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (n : ℕ) :
    ∃ y y', IsTwistedHillEigenpairOn a q (hillPeriodicEigOn a q n : ℂ) 1 y y' ∧
      innerOn a y y = 1 ∧ ∀ x, star (y x) = y x := by
  obtain ⟨w, w', hw, hwn⟩ := exists_normalized_periodic_eigenpairOn ha hq n
  have hw_conj := isTwistedHillEigenpairOn_conj ha hw
  rw [star_one] at hw_conj
  obtain ⟨_, hsol, hbcw, hbcw'⟩ := isTwistedHillEigenpairOn_iff.mp hw
  obtain ⟨_, hsol_c, hbcwc, hbcwc'⟩ := isTwistedHillEigenpairOn_iff.mp hw_conj
  let w_re : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * (w x + star (w x))
  let w_re' : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * (w' x + star (w' x))
  let w_im : ℝ → ℂ := fun x ↦ -(Complex.I / 2) * (w x - star (w x))
  let w_im' : ℝ → ℂ := fun x ↦ -(Complex.I / 2) * (w' x - star (w' x))
  have hw_re_val : ∀ x, w_re x = ((w x).re : ℂ) := fun x ↦ by
    dsimp [w_re]; apply Complex.ext <;> simp; ring
  have hw_im_val : ∀ x, w_im x = ((w x).im : ℂ) := fun x ↦ by
    dsimp [w_im]; apply Complex.ext <;> simp; ring
  have hsum_sq : ∀ x, ‖w_re x‖ ^ 2 + ‖w_im x‖ ^ 2 = ‖w x‖ ^ 2 := fun x ↦ by
    rw [hw_re_val x, hw_im_val x, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hsol_re : ODE.IsHillSolOn q (hillPeriodicEigOn a q n : ℂ) w_re w_re' 0 a :=
    (hsol.add hsol_c hq).const_mul (1 / 2)
  have hsol_im : ODE.IsHillSolOn q (hillPeriodicEigOn a q n : ℂ) w_im w_im' 0 a :=
    (hsol.sub hsol_c hq).const_mul (-(Complex.I / 2))
  have hi_re : IntervalIntegrable (fun x ↦ ‖w_re x‖ ^ 2) volume 0 a :=
    (hsol_re.continuousOn.norm.pow 2).intervalIntegrable_of_Icc ha.le
  have hi_im : IntervalIntegrable (fun x ↦ ‖w_im x‖ ^ 2) volume 0 a :=
    (hsol_im.continuousOn.norm.pow 2).intervalIntegrable_of_Icc ha.le
  have hre_sum : (innerOn a w_re w_re).re + (innerOn a w_im w_im).re = 1 := by
    rw [innerOn_self_re, innerOn_self_re, ← mul_add, ← intervalIntegral.integral_add hi_re hi_im,
      intervalIntegral.integral_congr fun x _ ↦ hsum_sq x, ← innerOn_self_re, hwn, Complex.one_re]
  have hor : 0 < (innerOn a w_re w_re).re ∨ 0 < (innerOn a w_im w_im).re := by
    by_contra! hle
    linarith
  rcases hor with hpos_re | hpos_im
  · exact normalize_real_periodic_sol ha hsol_re
      (by dsimp only [w_re]; rw [hbcwc, hbcw]; ring)
      (by dsimp only [w_re']; rw [hbcwc', hbcw']; ring)
      (fun x ↦ by rw [hw_re_val, Complex.star_def, Complex.conj_ofReal]) hpos_re
  · exact normalize_real_periodic_sol ha hsol_im
      (by dsimp only [w_im]; rw [hbcwc, hbcw]; ring)
      (by dsimp only [w_im']; rw [hbcwc', hbcw']; ring)
      (fun x ↦ by rw [hw_im_val, Complex.star_def, Complex.conj_ofReal]) hpos_im

private lemma eigenCoeff_self_eq_star_zero_of_real {a : ℝ} {y : ℝ → ℂ}
    (hreal : ∀ x, star (y x) = y x) (N : ℤ) :
    eigenCoeff a y N N = star (eigenCoeff a y N 0) := by
  rw [eigenCoeff_def, eigenCoeff_def, show N - 2 * 0 = N by ring, show N - 2 * N = -N by ring,
    ← innerOn_conj_symm, innerOn_def, innerOn_def]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [hreal x, halfModeOn_neg, star_star, mul_comm]

/-- Smooth zero-mean real trigonometric potential `q(x) = -2 sin(2πx/a) + 2 cos(4πx/a)`
witnessing the failure of literal Eqs. (2.8)–(2.9). -/
noncomputable def trigDiscrepancyPotential (a x : ℝ) : ℝ :=
  -2 * Real.sin (2 * Real.pi * x / a) + 2 * Real.cos (4 * Real.pi * x / a)

/-- Definitional unfolding of `trigDiscrepancyPotential`. -/
theorem trigDiscrepancyPotential_def (a : ℝ) :
    trigDiscrepancyPotential a = fun x ↦
      -2 * Real.sin (2 * Real.pi * x / a) + 2 * Real.cos (4 * Real.pi * x / a) := by
  funext x
  rw [trigDiscrepancyPotential]

theorem trigDiscrepancyPotential_apply (a x : ℝ) :
    trigDiscrepancyPotential a x =
      -2 * Real.sin (2 * Real.pi * x / a) + 2 * Real.cos (4 * Real.pi * x / a) := by
  rw [trigDiscrepancyPotential]

theorem intervalIntegrable_trigDiscrepancyPotential (a : ℝ) :
    IntervalIntegrable (trigDiscrepancyPotential a) volume 0 a := by
  rw [trigDiscrepancyPotential_def]
  exact ((continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.mul continuous_id).div_const a))).add
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const a)))).intervalIntegrable 0 a

private lemma trigDiscrepancyPotential_eq_fourier {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    (trigDiscrepancyPotential a x : ℂ) =
      Complex.I * fourier (1 : ℤ) (x : AddCircle a) +
        (-Complex.I) * fourier (-1 : ℤ) (x : AddCircle a) +
        fourier (2 : ℤ) (x : AddCircle a) +
        fourier (-2 : ℤ) (x : AddCircle a) := by
  have hf : ∀ (k : ℤ) (θ : ℝ),
      2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (a : ℂ) = ((θ : ℂ) * Complex.I) →
      fourier k (x : AddCircle a) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    intro k θ hθ
    rw [fourier_coe_apply, hθ, Complex.exp_mul_I]
    simp
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h1 := hf 1 (2 * Real.pi * x / a) (by push_cast; field_simp [ha_c])
  have hm1 := hf (-1) (-(2 * Real.pi * x / a)) (by push_cast; field_simp [ha_c])
  have h2 := hf 2 (4 * Real.pi * x / a) (by push_cast; field_simp [ha_c]; ring)
  have hm2 := hf (-2) (-(4 * Real.pi * x / a)) (by push_cast; field_simp [ha_c]; ring)
  rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] at hm1 hm2
  rw [h1, hm1, h2, hm2, trigDiscrepancyPotential_apply]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  linear_combination -(2 * (Real.sin (2 * Real.pi * x / a) : ℂ)) * Complex.I_sq

private lemma innerOn_fourier_fourier {a : ℝ} (ha : 0 < a) (n k : ℤ) :
    innerOn a (fun x ↦ fourier n (x : AddCircle a)) (fun x ↦ fourier k (x : AddCircle a)) =
      if k = n then 1 else 0 := by
  have heq : ∀ m : ℤ, (fun x : ℝ ↦ fourier m (x : AddCircle a)) =
      halfModeOn a (0 - 2 * (-m)) := fun m ↦ funext fun x ↦ by
    rw [show (0 : ℤ) - 2 * (-m) = 2 * m by ring, halfModeOn_two_mul_eq_fourier ha.ne']
  rw [heq n, heq k, innerOn_halfModeOn_sub_two_mul ha 0 (-n) (-k)]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Exact Fourier coefficients of `trigDiscrepancyPotential a`:
`c_1 = i`, `c_{-1} = -i`, `c_2 = 1`, `c_{-2} = 1`, and `c_k = 0` otherwise. -/
theorem fourierCoeffQ_trigDiscrepancyPotential {a : ℝ} (ha : 0 < a) (k : ℤ) :
    fourierCoeffQ a (trigDiscrepancyPotential a) k =
      if k = 1 then Complex.I
      else if k = -1 then -Complex.I
      else if k = 2 then 1
      else if k = -2 then 1
      else 0 := by
  have hcont : ∀ n : ℤ, ContinuousOn (fun x : ℝ ↦ fourier n (x : AddCircle a)) (Icc 0 a) :=
    fun n ↦ ((fourier n).continuous.comp (AddCircle.continuous_mk' a)).continuousOn
  have hint : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 a) →
      IntervalIntegrable (fun x ↦ f x * star (fourier k (x : AddCircle a))) volume 0 a :=
    fun hf ↦ (hf.mul (continuous_star.comp_continuousOn (hcont k))).intervalIntegrable_of_Icc ha.le
  let f1 : ℝ → ℂ := fun x ↦ Complex.I * fourier (1 : ℤ) (x : AddCircle a)
  let fm1 : ℝ → ℂ := fun x ↦ (-Complex.I) * fourier (-1 : ℤ) (x : AddCircle a)
  let f2 : ℝ → ℂ := fun x ↦ fourier (2 : ℤ) (x : AddCircle a)
  let fm2 : ℝ → ℂ := fun x ↦ fourier (-2 : ℤ) (x : AddCircle a)
  have hf1 : ContinuousOn f1 (Icc 0 a) := continuousOn_const.mul (hcont 1)
  have hfm1 : ContinuousOn fm1 (Icc 0 a) := continuousOn_const.mul (hcont (-1))
  have hf2 : ContinuousOn f2 (Icc 0 a) := hcont 2
  have hfm2 : ContinuousOn fm2 (Icc 0 a) := hcont (-2)
  have h12 : ContinuousOn (fun x ↦ f1 x + fm1 x) (Icc 0 a) := hf1.add hfm1
  have h123 : ContinuousOn (fun x ↦ (f1 x + fm1 x) + f2 x) (Icc 0 a) := h12.add hf2
  rw [fourierCoeffQ_def,
    show (fun x : ℝ ↦ (trigDiscrepancyPotential a x : ℂ)) =
      fun x ↦ ((f1 x + fm1 x) + f2 x) + fm2 x from
        funext fun x ↦ trigDiscrepancyPotential_eq_fourier ha.ne' x,
    innerOn_add_left (hint h123) (hint hfm2),
    innerOn_add_left (hint h12) (hint hf2),
    innerOn_add_left (hint hf1) (hint hfm1)]
  dsimp only [f1, fm1, f2, fm2]
  rw [innerOn_const_mul_left, innerOn_const_mul_left,
    innerOn_fourier_fourier ha 1 k, innerOn_fourier_fourier ha (-1) k,
    innerOn_fourier_fourier ha 2 k, innerOn_fourier_fourier ha (-2) k]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · by_cases hkm1 : k = -1
    · subst hkm1; simp
    · by_cases hk2 : k = 2
      · subst hk2; simp
      · by_cases hkm2 : k = -2
        · subst hkm2; simp
        · simp [hk1, hkm1, hk2, hkm2]

theorem integral_trigDiscrepancyPotential_eq_zero {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..a, trigDiscrepancyPotential a t = 0 := by
  have h0 := fourierCoeffQ_trigDiscrepancyPotential ha 0
  norm_num at h0
  rw [fourierCoeffQ_def, innerOn_def] at h0
  simp only [fourier_zero, star_one, mul_one, intervalIntegral.integral_ofReal] at h0
  have ha_c : (a : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha_c)

private def trigModes : Finset ℤ := {-2, -1, 1, 2}

private def trigPairs : Finset (ℤ × ℤ) :=
  (trigModes ×ˢ trigModes).filter (fun p ↦ p.1 + p.2 ≠ 0)

private def trigCoeff : ℤ → ℂ := fun k ↦
  if k = 1 then Complex.I
  else if k = -1 then -Complex.I
  else if k = 2 then 1
  else if k = -2 then 1
  else 0

private lemma fourierCoeffQ_trig_eq {a : ℝ} (ha : 0 < a) (k : ℤ) :
    fourierCoeffQ a (trigDiscrepancyPotential a) k = trigCoeff k :=
  fourierCoeffQ_trigDiscrepancyPotential ha k

private lemma trigCoeff_eq_zero_of_notMem {k : ℤ} (hk : k ∉ trigModes) : trigCoeff k = 0 := by
  simp only [trigModes, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases hk with ⟨h1, h2, h3, h4⟩
  simp [trigCoeff, h1, h2, h3, h4]

private lemma sum_trigPairs_pos_eq_neg_two :
    (∑ p ∈ trigPairs,
      trigCoeff p.1 * trigCoeff p.2 * trigCoeff (p.1 + p.2) /
        ((p.1 : ℂ) * ((p.1 + p.2 : ℤ) : ℂ))) = -2 := by
  rw [trigPairs, Finset.sum_filter, Finset.sum_product]
  simp only [trigModes, Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton]
  apply Complex.ext <;> norm_num [trigCoeff]

private lemma sum_trigPairs_neg_eq_zero :
    (∑ p ∈ trigPairs,
      trigCoeff p.1 * trigCoeff p.2 * trigCoeff (-(p.1 + p.2)) /
        ((p.1 : ℂ) * ((p.1 + p.2 : ℤ) : ℂ))) = 0 := by
  rw [trigPairs, Finset.sum_filter, Finset.sum_product]
  simp only [trigModes, Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton]
  apply Complex.ext <;> norm_num [trigCoeff]

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr fun m ↦ (Finset.sum_insert ha).symm

private lemma tendsto_mul_sub_of_norm_le {d X Y : ℕ → ℂ} {d₀ : ℂ} {B : ℝ}
    (hd : Tendsto d atTop (𝓝 d₀)) (hXY : Tendsto (fun m ↦ X m - Y m) atTop (𝓝 0))
    (hY : ∀ m, ‖Y m‖ ≤ B) :
    Tendsto (fun m ↦ d m * X m - d₀ * Y m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m ↦ d m * (X m - Y m)) atTop (𝓝 0) := by
    simpa using hd.mul hXY
  have h2 : Tendsto (fun m ↦ (d m - d₀) * Y m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hd0 : Tendsto (fun m ↦ ‖d m - d₀‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hd.sub (tendsto_const_nhds (x := d₀)))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using hd0.const_mul (max B 0))
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hY m).trans (le_max_left B 0)) (norm_nonneg _)
  exact (by simpa using h1.add h2 : Tendsto (fun m ↦ d m * (X m - Y m) + (d m - d₀) * Y m)
    atTop (𝓝 0)).congr fun _ ↦ by ring

private lemma tendsto_inv_scaled_eigDiff_pair {a : ℝ} (ha : 0 < a) {lam : ℕ → ℝ}
    (hlam : Tendsto (fun m : ℕ ↦ lam m - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2) atTop (𝓝 0))
    {k₁ k₂ : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    Tendsto (fun m : ℕ ↦
      (((2 * m + 2 : ℕ) : ℂ) ^ 2) /
        (eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * k₁) *
          eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * k₂)))
      atTop (𝓝 (((a ^ 4 / (16 * Real.pi ^ 4)) / ((k₁ : ℝ) * (k₂ : ℝ)) : ℝ) : ℂ)) := by
  have hsingle : ∀ {k : ℤ}, k ≠ 0 →
      Tendsto (fun m : ℕ ↦ eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * k) / ((2 * m + 2 : ℕ) : ℂ))
        atTop (𝓝 ((-(4 * Real.pi ^ 2 / a ^ 2) * (k : ℝ) : ℝ) : ℂ)) := by
    intro k _
    have hN_atTop : Tendsto (fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun _ hm ↦ by omega⟩)
    have hinv0 : Tendsto (fun m : ℕ ↦ (((2 * m + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hN_atTop
    have ht1 : Tendsto (fun m : ℕ ↦
        (lam m - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2) * (((2 * m + 2 : ℕ) : ℝ))⁻¹)
        atTop (𝓝 0) := by simpa using hlam.mul hinv0
    have ht2 : Tendsto (fun m : ℕ ↦
        (4 * Real.pi ^ 2 / a ^ 2 * (k : ℝ) ^ 2) * (((2 * m + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 4 * Real.pi ^ 2 / a ^ 2 * (k : ℝ) ^ 2)).mul hinv0
    have hreal_lim : Tendsto (fun m : ℕ ↦
        (lam m - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2) * (((2 * m + 2 : ℕ) : ℝ))⁻¹ -
          (4 * Real.pi ^ 2 / a ^ 2) * (k : ℝ) -
          (4 * Real.pi ^ 2 / a ^ 2 * (k : ℝ) ^ 2) * (((2 * m + 2 : ℕ) : ℝ))⁻¹)
        atTop (𝓝 (-(4 * Real.pi ^ 2 / a ^ 2) * (k : ℝ))) := by
      simpa using (ht1.sub (tendsto_const_nhds (x := (4 * Real.pi ^ 2 / a ^ 2) * (k : ℝ)))).sub ht2
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim).congr fun m ↦ ?_
    rw [Function.comp_apply, eigDiff_def]
    have hN_ne : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha_ne : a ≠ 0 := ha.ne'
    have hident : (lam m - ((((2 * m + 2 : ℤ) + 2 * k : ℤ) : ℝ) * Real.pi / a) ^ 2) /
          ((2 * m + 2 : ℕ) : ℝ) =
        (lam m - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2) * (((2 * m + 2 : ℕ) : ℝ))⁻¹ -
          (4 * Real.pi ^ 2 / a ^ 2) * (k : ℝ) -
          (4 * Real.pi ^ 2 / a ^ 2 * (k : ℝ) ^ 2) * (((2 * m + 2 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp [hN_ne, ha_ne]; ring
    rw [← hident]
    push_cast; rfl
  have hprod := (hsingle hk₁).mul (hsingle hk₂)
  have hlim_ne : (((-(4 * Real.pi ^ 2 / a ^ 2) * (k₁ : ℝ) : ℝ) : ℂ) *
      ((-(4 * Real.pi ^ 2 / a ^ 2) * (k₂ : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    have hk₁_r : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₁
    have hk₂_r : (k₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₂
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hk₁_r))
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hk₂_r))
  have hinv := hprod.inv₀ hlim_ne
  have htarget : (((-(4 * Real.pi ^ 2 / a ^ 2) * (k₁ : ℝ) : ℝ) : ℂ) *
      ((-(4 * Real.pi ^ 2 / a ^ 2) * (k₂ : ℝ) : ℝ) : ℂ))⁻¹ =
      (((a ^ 4 / (16 * Real.pi ^ 4)) / ((k₁ : ℝ) * (k₂ : ℝ)) : ℝ) : ℂ) := by
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk₁_c : (k₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk₁
    have hk₂_c : (k₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk₂
    push_cast; field_simp [ha_c, hpi_c, hk₁_c, hk₂_c]; ring
  rw [htarget] at hinv
  refine hinv.congr fun m ↦ ?_
  have hN_c : ((2 * m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_c]

private lemma tendsto_trig_innerOn_pos_neg {a : ℝ} (ha : 0 < a) {lam : ℕ → ℝ} {y y' : ℕ → ℝ → ℂ}
    (hlam : Tendsto (fun m : ℕ ↦ lam m - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2) atTop (𝓝 0))
    (hy : ∀ m, IsTwistedHillEigenpairOn a (trigDiscrepancyPotential a) (lam m : ℂ) 1 (y m) (y' m))
    (hnorm : ∀ m, innerOn a (y m) (y m) = 1) {s : ℤ} (hs : |s| ≤ 4) :
    Tendsto (fun m : ℕ ↦
        innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
          (halfModeOn a ((2 * m + 2 : ℤ) + 2 * s)) -
        trigCoeff s * eigenCoeff a (y m) (2 * m + 2 : ℤ) 0) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦
        innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
          (halfModeOn a (-((2 * m + 2 : ℤ) + 2 * s))) -
        trigCoeff (-s) * eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ)) atTop (𝓝 0) := by
  have hq := intervalIntegrable_trigDiscrepancyPotential a
  obtain ⟨N₁, hN₁, hy_bd⟩ := norm_eigenpair_le ha hq
  have hrad_ev := (Metric.tendsto_nhds.mp hlam) ((Real.pi / a) ^ 2 / 4) (by positivity)
  have hpow : ∀ m : ℕ, (-1 : ℂ) ^ (2 * m + 2 : ℤ) = 1 := fun m ↦ by
    rw [show (2 * m + 2 : ℤ) = ((2 * (m + 1) : ℕ) : ℤ) by omega, zpow_natCast, pow_mul]
    norm_num
  have hc_sub_zero : ∀ {r : ℤ}, r ≠ 0 → |r| ≤ 6 →
      Tendsto (fun m : ℕ ↦ eigenCoeff a (y m) (2 * m + 2 : ℤ) r) atTop (𝓝 0) := by
    intro r hr0 hr6
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set K : ℝ := a ^ 2 / Real.pi ^ 2 *
      (5 * (a⁻¹ * ∫ x in (0 : ℝ)..a, |trigDiscrepancyPotential a x|))
    have hK_nn : 0 ≤ K := by
      have : 0 ≤ ∫ x in (0 : ℝ)..a, |trigDiscrepancyPotential a x| :=
        intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
      dsimp [K]; positivity
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := K)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hrad_ev, eventually_ge_atTop (max N₁ 10)] with m hm_rad hmN
    rw [Real.dist_eq, sub_zero] at hm_rad
    have hm_ge10 : 10 ≤ m := le_trans (le_max_right N₁ 10) hmN
    have hr_bd := abs_le.mp hr6
    have hrN : r ≠ (2 * m + 2 : ℤ) := by omega
    have hna : (2 * m + 2 : ℤ).natAbs = 2 * m + 2 := rfl
    have hcast : (((2 * m + 2 : ℤ) : ℝ) * Real.pi / a) ^ 2 =
        (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by push_cast; rfl
    have hrad : |lam m - (((2 * m + 2 : ℤ) : ℝ) * Real.pi / a) ^ 2| ≤
        (Real.pi / a) ^ 2 * (((2 * m + 2 : ℤ).natAbs : ℝ) - 1) / 4 := by
      rw [hcast, hna]
      refine hm_rad.le.trans ?_
      have h1 : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        push_cast; linarith
      calc (Real.pi / a) ^ 2 / 4 = (Real.pi / a) ^ 2 * 1 / 4 := by ring
        _ ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℕ) : ℝ) - 1) / 4 := by gcongr
    have hc_nn : 0 ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℤ).natAbs : ℝ) - 1) / 4 := by
      rw [hna]
      have h1 : (0 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        push_cast; linarith
      positivity
    have hy_tw : IsTwistedHillEigenpairOn a (trigDiscrepancyPotential a) (lam m : ℂ)
        ((-1 : ℂ) ^ (2 * m + 2 : ℤ)) (y m) (y' m) := by rw [hpow m]; exact hy m
    have hN_ge : N₁ ≤ (2 * m + 2 : ℤ).natAbs := by
      rw [hna]; have := le_trans (le_max_left N₁ 10) hmN; omega
    have hB5 := hy_bd hN_ge hrad hy_tw (hnorm m)
    have hbd := norm_eigenCoeff_sub_le ha hq (by omega : (2 * m + 2 : ℤ) ≠ 0)
      hc_nn hrad (by linarith) hy_tw hB5 hr0 hrN
    have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast hm_ge10
    have hm_pos : (0 : ℝ) < m := by linarith
    have hden_ge : (m : ℝ) ≤ |(r : ℝ) * (((2 * m + 2 : ℤ) : ℝ) - r)| := by
      rw [abs_mul]
      have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by
        have : 1 ≤ r.natAbs := Int.natAbs_pos.mpr hr0
        have hcast_abs : |(r : ℝ)| = (r.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hcast_abs]; exact_mod_cast this
      have hr2 : (m : ℝ) ≤ |((2 * m + 2 : ℤ) : ℝ) - r| := by
        have hr_hi : (r : ℝ) ≤ 6 := by exact_mod_cast hr_bd.2
        have hsub : (m : ℝ) ≤ ((2 * m + 2 : ℤ) : ℝ) - r := by push_cast; linarith
        exact hsub.trans (le_abs_self _)
      calc (m : ℝ) = 1 * (m : ℝ) := (one_mul _).symm
        _ ≤ |(r : ℝ)| * |((2 * m + 2 : ℤ) : ℝ) - r| :=
          mul_le_mul hr1 hr2 hm_pos.le (abs_nonneg _)
    calc ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) r‖
        ≤ K * |(r : ℝ) * (((2 * m + 2 : ℤ) : ℝ) - r)|⁻¹ := hbd
      _ ≤ K * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hm_pos hden_ge) hK_nn
      _ = K / (m : ℝ) := by ring
  have hs_bounds := abs_le.mp hs
  constructor
  · have hexp : ∀ m : ℕ,
        innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
          (halfModeOn a ((2 * m + 2 : ℤ) + 2 * s)) -
          trigCoeff s * eigenCoeff a (y m) (2 * m + 2 : ℤ) 0 =
        ∑ k ∈ trigModes.erase s,
          trigCoeff k * eigenCoeff a (y m) (2 * m + 2 : ℤ) (-s + k) := fun m ↦ by
      have hy_tw : IsTwistedHillEigenpairOn a (trigDiscrepancyPotential a) (lam m : ℂ)
          ((-1 : ℂ) ^ (2 * m + 2 : ℤ)) (y m) (y' m) := by rw [hpow m]; exact hy m
      have hts := (innerOn_potential_mul_eq_tsum ha hq (2 * m + 2 : ℤ) (lam m) hy_tw (-s)).tsum_eq
      rw [show (2 * m + 2 : ℤ) - 2 * (-s) = (2 * m + 2 : ℤ) + 2 * s by ring] at hts
      rw [← hts, tsum_eq_sum (s := trigModes) fun k hk ↦ by
        rw [fourierCoeffQ_trig_eq ha k, trigCoeff_eq_zero_of_notMem hk, zero_mul]]
      simp_rw [fourierCoeffQ_trig_eq ha]
      by_cases hs_mem : s ∈ trigModes
      · rw [← Finset.add_sum_erase _ _ hs_mem, neg_add_cancel]
        ring
      · rw [Finset.erase_eq_of_notMem hs_mem, trigCoeff_eq_zero_of_notMem hs_mem, zero_mul,
          sub_zero]
    refine (tendsto_sum_finset_zero (trigModes.erase s) fun k hk ↦ ?_).congr
      fun m ↦ (hexp m).symm
    have hk_ne : k ≠ s := (Finset.mem_erase.mp hk).1
    have hk_mem : k ∈ trigModes := (Finset.mem_erase.mp hk).2
    have hk_bd : -2 ≤ k ∧ k ≤ 2 := by
      simp only [trigModes, Finset.mem_insert, Finset.mem_singleton] at hk_mem
      rcases hk_mem with rfl | rfl | rfl | rfl <;> omega
    simpa using (hc_sub_zero (r := -s + k) (by omega)
      (abs_le.mpr ⟨by omega, by omega⟩)).const_mul (trigCoeff k)
  · have hexp : ∀ m : ℕ,
        innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
          (halfModeOn a (-((2 * m + 2 : ℤ) + 2 * s))) -
          trigCoeff (-s) * eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ) =
        ∑ k ∈ trigModes.erase (-s),
          trigCoeff k * eigenCoeff a (y m) (2 * m + 2 : ℤ) ((2 * m + 2 : ℤ) + s + k) := fun m ↦ by
      have hy_tw : IsTwistedHillEigenpairOn a (trigDiscrepancyPotential a) (lam m : ℂ)
          ((-1 : ℂ) ^ (2 * m + 2 : ℤ)) (y m) (y' m) := by rw [hpow m]; exact hy m
      have hts := (innerOn_potential_mul_eq_tsum ha hq (2 * m + 2 : ℤ) (lam m) hy_tw
        ((2 * m + 2 : ℤ) + s)).tsum_eq
      rw [show (2 * m + 2 : ℤ) - 2 * ((2 * m + 2 : ℤ) + s) = -((2 * m + 2 : ℤ) + 2 * s) by
        ring] at hts
      rw [← hts, tsum_eq_sum (s := trigModes) fun k hk ↦ by
        rw [fourierCoeffQ_trig_eq ha k, trigCoeff_eq_zero_of_notMem hk, zero_mul]]
      simp_rw [fourierCoeffQ_trig_eq ha]
      by_cases hs_mem : -s ∈ trigModes
      · rw [← Finset.add_sum_erase _ _ hs_mem,
          show (2 * m + 2 : ℤ) + s + -s = (2 * m + 2 : ℤ) by ring]
        ring
      · rw [Finset.erase_eq_of_notMem hs_mem, trigCoeff_eq_zero_of_notMem hs_mem, zero_mul,
          sub_zero]
    refine (tendsto_sum_finset_zero (trigModes.erase (-s)) fun k hk ↦ ?_).congr
      fun m ↦ (hexp m).symm
    have hk_ne : k ≠ -s := (Finset.mem_erase.mp hk).1
    have hk_mem : k ∈ trigModes := (Finset.mem_erase.mp hk).2
    have hk_bd : -2 ≤ k ∧ k ≤ 2 := by
      simp only [trigModes, Finset.mem_insert, Finset.mem_singleton] at hk_mem
      rcases hk_mem with rfl | rfl | rfl | rfl <;> omega
    have hshift : ∀ (m : ℕ), eigenCoeff a (y m) (2 * m + 2 : ℤ) ((2 * m + 2 : ℤ) + s + k) =
        eigenCoeff a (y m) (-(2 * m + 2 : ℤ)) (s + k) := fun m ↦ by
      rw [eigenCoeff_def, eigenCoeff_def]
      congr 2; ring
    simp_rw [hshift]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set K : ℝ := a ^ 2 / Real.pi ^ 2 *
      (5 * (a⁻¹ * ∫ x in (0 : ℝ)..a, |trigDiscrepancyPotential a x|))
    have hK_nn : 0 ≤ K := by
      have : 0 ≤ ∫ x in (0 : ℝ)..a, |trigDiscrepancyPotential a x| :=
        intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
      dsimp [K]; positivity
    have htc_le1 : ‖trigCoeff k‖ ≤ 1 := by
      simp only [trigModes, Finset.mem_insert, Finset.mem_singleton] at hk_mem
      rcases hk_mem with rfl | rfl | rfl | rfl <;> norm_num [trigCoeff]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := K)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hrad_ev, eventually_ge_atTop (max N₁ 10)] with m hm_rad hmN
    rw [Real.dist_eq, sub_zero] at hm_rad
    set Nm : ℤ := -(2 * m + 2 : ℤ)
    have hna : Nm.natAbs = 2 * m + 2 := rfl
    have hcast : ((Nm : ℝ) * Real.pi / a) ^ 2 =
        (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by dsimp [Nm]; push_cast; ring
    have hrad : |lam m - ((Nm : ℝ) * Real.pi / a) ^ 2| ≤
        (Real.pi / a) ^ 2 * ((Nm.natAbs : ℝ) - 1) / 4 := by
      rw [hcast, hna]
      refine hm_rad.le.trans ?_
      have h1 : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        push_cast; linarith
      calc (Real.pi / a) ^ 2 / 4 = (Real.pi / a) ^ 2 * 1 / 4 := by ring
        _ ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℕ) : ℝ) - 1) / 4 := by gcongr
    have hc_nn : 0 ≤ (Real.pi / a) ^ 2 * ((Nm.natAbs : ℝ) - 1) / 4 := by
      rw [hna]
      have h1 : (0 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        push_cast; linarith
      positivity
    have hy_tw : IsTwistedHillEigenpairOn a (trigDiscrepancyPotential a) (lam m : ℂ)
        ((-1 : ℂ) ^ Nm) (y m) (y' m) := by
      dsimp [Nm]; rw [zpow_neg, hpow m, inv_one]; exact hy m
    have hN_ge : N₁ ≤ Nm.natAbs := by
      rw [hna]; have := le_trans (le_max_left N₁ 10) hmN; omega
    have hB5 := hy_bd hN_ge hrad hy_tw (hnorm m)
    have hbd := norm_eigenCoeff_sub_le ha hq (by dsimp [Nm]; omega : Nm ≠ 0)
      hc_nn hrad (by linarith) hy_tw hB5 (by omega : s + k ≠ 0)
      (by dsimp [Nm]; omega : s + k ≠ Nm)
    have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right N₁ 10) hmN
    have hm_pos : (0 : ℝ) < m := by linarith
    have hden_ge : (m : ℝ) ≤ |((s + k : ℤ) : ℝ) * ((Nm : ℝ) - (s + k : ℤ))| := by
      rw [abs_mul]
      have hr1 : (1 : ℝ) ≤ |((s + k : ℤ) : ℝ)| := by
        have : 1 ≤ (s + k).natAbs := Int.natAbs_pos.mpr (by omega)
        have hcast_abs : |((s + k : ℤ) : ℝ)| = ((s + k).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hcast_abs]; exact_mod_cast this
      have hr2 : (m : ℝ) ≤ |(Nm : ℝ) - (s + k : ℤ)| := by
        have hsk : (-6 : ℝ) ≤ ((s + k : ℤ) : ℝ) := by exact_mod_cast (by omega : -6 ≤ s + k)
        push_cast at hsk
        have hneg : ((s + k : ℤ) : ℝ) - (Nm : ℝ) ≥ (m : ℝ) := by
          dsimp [Nm]; push_cast; linarith
        exact hneg.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      calc (m : ℝ) = 1 * (m : ℝ) := (one_mul _).symm
        _ ≤ |((s + k : ℤ) : ℝ)| * |(Nm : ℝ) - (s + k : ℤ)| :=
          mul_le_mul hr1 hr2 hm_pos.le (abs_nonneg _)
    rw [norm_mul]
    calc ‖trigCoeff k‖ * ‖eigenCoeff a (y m) Nm (s + k)‖
        ≤ 1 * (K * |((s + k : ℤ) : ℝ) * ((Nm : ℝ) - (s + k : ℤ))|⁻¹) :=
          mul_le_mul htc_le1 hbd (norm_nonneg _) zero_le_one
      _ ≤ K * (m : ℝ)⁻¹ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hm_pos hden_ge) hK_nn
      _ = K / (m : ℝ) := by ring

/-- **Asymptotic discrepancy along real periodic eigenpair sequences**: along any sequence of
real-valued `[0, a]`-normalized periodic eigenpairs `(y m, y' m)` at `lam m = ((2m+2)π/a)² + o(1)`
of `trigDiscrepancyPotential a`,
`(2m+2)² (seriesRemRPrimeLiteral - seriesRemR_neg) + (a⁴ / (8 π⁴)) u_m → 0`, hence
`seriesRemRPrimeLiteral ≠ seriesRemR_neg` and literal Eq. (2.8) fails for all sufficiently
large `m`. -/
theorem trigDiscrepancyPotential_sequence_discrepancy {a : ℝ} (ha : 0 < a)
    {lam : ℕ → ℝ} {y y' : ℕ → ℝ → ℂ}
    (hlam : Tendsto (fun m : ℕ ↦ lam m - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2) atTop (𝓝 0))
    (hy : ∀ m, IsTwistedHillEigenpairOn a (trigDiscrepancyPotential a) (lam m : ℂ) 1 (y m) (y' m))
    (hnorm : ∀ m, innerOn a (y m) (y m) = 1)
    (hreal : ∀ m x, star (y m x) = y m x) :
    Tendsto (fun m : ℕ ↦
        (((2 * m + 2 : ℕ) : ℂ) ^ 2) *
          (seriesRemRPrimeLiteral a (trigDiscrepancyPotential a) (y m) (lam m) (2 * m + 2 : ℤ) -
            seriesRemR a (trigDiscrepancyPotential a) (y m) (lam m) (-(2 * m + 2 : ℤ))) +
        ((a ^ 4 / (8 * Real.pi ^ 4) : ℝ) : ℂ) *
          eigenCoeff a (y m) (2 * m + 2 : ℤ) 0) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop,
        seriesRemRPrimeLiteral a (trigDiscrepancyPotential a) (y m) (lam m) (2 * m + 2 : ℤ) ≠
          seriesRemR a (trigDiscrepancyPotential a) (y m) (lam m) (-(2 * m + 2 : ℤ)) ∧
        (eigDiff a (lam m) (2 * m + 2 : ℤ) -
            seriesCoeffA a (trigDiscrepancyPotential a) (lam m) (2 * m + 2 : ℤ)) *
          eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ) ≠
          (fourierCoeffQ a (trigDiscrepancyPotential a) (-(2 * m + 2 : ℤ)) +
              seriesCoeffB a (trigDiscrepancyPotential a) (lam m) (-(2 * m + 2 : ℤ))) *
            eigenCoeff a (y m) (2 * m + 2 : ℤ) 0 +
          seriesRemRPrimeLiteral a (trigDiscrepancyPotential a) (y m) (lam m) (2 * m + 2 : ℤ) := by
  have hq := intervalIntegrable_trigDiscrepancyPotential a
  have hq0 := integral_trigDiscrepancyPotential_eq_zero ha
  have hfin_eq : ∀ m : ℕ, 3 ≤ m →
      seriesRemRPrimeLiteral a (trigDiscrepancyPotential a) (y m) (lam m) (2 * m + 2 : ℤ) -
          seriesRemR a (trigDiscrepancyPotential a) (y m) (lam m) (-(2 * m + 2 : ℤ)) =
        ∑ p ∈ trigPairs,
          trigCoeff p.1 * trigCoeff p.2 *
            (innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
                (halfModeOn a ((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))) -
              innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
                (halfModeOn a (-((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))))) /
            (eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * p.1) *
              eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))) := by
    intro m hm3
    have hp_mem : ∀ p : ℤ × ℤ, p ∉ trigPairs →
        fourierCoeffQ a (trigDiscrepancyPotential a) p.1 *
          fourierCoeffQ a (trigDiscrepancyPotential a) p.2 = 0 ∨ p.1 + p.2 = 0 := fun p hp ↦ by
      simp only [trigPairs, Finset.mem_filter, Finset.mem_product, not_and_or, not_ne_iff] at hp
      rcases hp with (hp1 | hp2) | hs0
      · left; rw [fourierCoeffQ_trig_eq ha p.1, trigCoeff_eq_zero_of_notMem hp1, zero_mul]
      · left; rw [fourierCoeffQ_trig_eq ha p.2, trigCoeff_eq_zero_of_notMem hp2, mul_zero]
      · exact Or.inr hs0
    have hp_cond : ∀ p ∈ trigPairs,
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ -(2 * m + 2 : ℤ) ∧
          p.1 + p.2 ≠ -(2 * m + 2 : ℤ) := fun p hp ↦ by
      have hp12 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hp1 := hp12.1
      have hp2 := hp12.2
      have hs0 := (Finset.mem_filter.mp hp).2
      simp only [trigModes, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with h1 | h1 | h1 | h1 <;> rcases hp2 with h2 | h2 | h2 | h2 <;> omega
    have hlit : seriesRemRPrimeLiteral a (trigDiscrepancyPotential a) (y m) (lam m)
          (2 * m + 2 : ℤ) =
        ∑ p ∈ trigPairs,
          trigCoeff p.1 * trigCoeff p.2 *
            innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
              (halfModeOn a ((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))) /
            (eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * p.1) *
              eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))) := by
      rw [seriesRemRPrimeLiteral_def, tsum_eq_sum (s := trigPairs) fun p hp ↦ by
        rcases hp_mem p hp with h0 | hs0
        · split_ifs
          · rw [h0, zero_mul, zero_div]
          · rfl
        · simp [hs0]]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨c1, c2, c3, c4, c5⟩ := hp_cond p hp
      simp only [c1, c2, c3, c4, c5, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [fourierCoeffQ_trig_eq ha p.1, fourierCoeffQ_trig_eq ha p.2]
    have hrep : seriesRemR a (trigDiscrepancyPotential a) (y m) (lam m) (-(2 * m + 2 : ℤ)) =
        ∑ p ∈ trigPairs,
          trigCoeff p.1 * trigCoeff p.2 *
            innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
              (halfModeOn a (-((2 * m + 2 : ℤ) + 2 * (p.1 + p.2)))) /
            (eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * p.1) *
              eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))) := by
      rw [seriesRemR_def, tsum_eq_sum (s := trigPairs) fun p hp ↦ by
        rcases hp_mem p hp with h0 | hs0
        · split_ifs
          · rw [h0, zero_mul, zero_div]
          · rfl
        · simp [hs0]]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨c1, c2, c3, c4, c5⟩ := hp_cond p hp
      simp only [c1, c2, c3, c4, c5, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hd1 : eigDiff a (lam m) (-(2 * m + 2 : ℤ) - 2 * p.1) =
          eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * p.1) := by
        rw [show -(2 * m + 2 : ℤ) - 2 * p.1 = -((2 * m + 2 : ℤ) + 2 * p.1) by ring, eigDiff_neg]
      have hd2 : eigDiff a (lam m) (-(2 * m + 2 : ℤ) - 2 * (p.1 + p.2)) =
          eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * (p.1 + p.2)) := by
        rw [show -(2 * m + 2 : ℤ) - 2 * (p.1 + p.2) = -((2 * m + 2 : ℤ) + 2 * (p.1 + p.2)) by
          ring, eigDiff_neg]
      rw [fourierCoeffQ_trig_eq ha p.1, fourierCoeffQ_trig_eq ha p.2, hd1, hd2,
        show -(2 * m + 2 : ℤ) - 2 * (p.1 + p.2) = -((2 * m + 2 : ℤ) + 2 * (p.1 + p.2)) by ring]
    rw [hlit, hrep, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm_lim : ∀ p ∈ trigPairs,
      Tendsto (fun m : ℕ ↦
        (((2 * m + 2 : ℕ) : ℂ) ^ 2) *
          (trigCoeff p.1 * trigCoeff p.2 *
            (innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
                (halfModeOn a ((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))) -
              innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
                (halfModeOn a (-((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))))) /
            (eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * p.1) *
              eigDiff a (lam m) ((2 * m + 2 : ℤ) + 2 * (p.1 + p.2)))) -
        ((a ^ 4 / (16 * Real.pi ^ 4) : ℝ) : ℂ) *
          (trigCoeff p.1 * trigCoeff p.2 *
            (trigCoeff (p.1 + p.2) * eigenCoeff a (y m) (2 * m + 2 : ℤ) 0 -
              trigCoeff (-(p.1 + p.2)) * eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ)) /
            ((p.1 : ℂ) * ((p.1 + p.2 : ℤ) : ℂ)))) atTop (𝓝 0) := by
    intro p hp
    have hp1_mem : p.1 ∈ trigModes := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hp2_mem : p.2 ∈ trigModes := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hs_ne : p.1 + p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    simp only [trigModes, Finset.mem_insert, Finset.mem_singleton] at hp1_mem hp2_mem
    have hp1_ne : p.1 ≠ 0 := by rcases hp1_mem with h1 | h1 | h1 | h1 <;> omega
    have hs_abs : |p.1 + p.2| ≤ 4 := by
      refine abs_le.mpr ⟨?_, ?_⟩ <;>
        (rcases hp1_mem with h1 | h1 | h1 | h1 <;>
          rcases hp2_mem with h2 | h2 | h2 | h2 <;> omega)
    have hd := tendsto_inv_scaled_eigDiff_pair ha hlam hp1_ne hs_ne
    obtain ⟨hI_pos, hI_neg⟩ := tendsto_trig_innerOn_pos_neg ha hlam hy hnorm hs_abs
    have hXY : Tendsto (fun m : ℕ ↦
        (innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
            (halfModeOn a ((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))) -
          innerOn a (fun x ↦ (trigDiscrepancyPotential a x : ℂ) * y m x)
            (halfModeOn a (-((2 * m + 2 : ℤ) + 2 * (p.1 + p.2))))) -
        (trigCoeff (p.1 + p.2) * eigenCoeff a (y m) (2 * m + 2 : ℤ) 0 -
          trigCoeff (-(p.1 + p.2)) * eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ)))
        atTop (𝓝 0) := by
      have hsub := hI_pos.sub hI_neg
      rw [sub_zero] at hsub
      exact hsub.congr fun _ ↦ by ring
    have hY_bd : ∀ m : ℕ,
        ‖trigCoeff (p.1 + p.2) * eigenCoeff a (y m) (2 * m + 2 : ℤ) 0 -
            trigCoeff (-(p.1 + p.2)) * eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ)‖ ≤
          ‖trigCoeff (p.1 + p.2)‖ + ‖trigCoeff (-(p.1 + p.2))‖ := fun m ↦ by
      obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp (hy m)
      have hu := norm_eigenCoeff_le_one ha hsol.continuousOn (hnorm m) (2 * m + 2 : ℤ) 0
      have hv := norm_eigenCoeff_le_one ha hsol.continuousOn (hnorm m) (2 * m + 2 : ℤ)
        (2 * m + 2 : ℤ)
      have ht := norm_sub_le
        (trigCoeff (p.1 + p.2) * eigenCoeff a (y m) (2 * m + 2 : ℤ) 0)
        (trigCoeff (-(p.1 + p.2)) * eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ))
      rw [norm_mul, norm_mul] at ht
      have h1 : ‖trigCoeff (p.1 + p.2)‖ * ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) 0‖ ≤
          ‖trigCoeff (p.1 + p.2)‖ :=
        (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (mul_one _)
      have h2 : ‖trigCoeff (-(p.1 + p.2))‖ *
          ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ)‖ ≤ ‖trigCoeff (-(p.1 + p.2))‖ :=
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_one _)
      linarith
    have hmul := (tendsto_mul_sub_of_norm_le hd hXY hY_bd).const_mul (trigCoeff p.1 * trigCoeff p.2)
    rw [mul_zero] at hmul
    refine hmul.congr fun m ↦ ?_
    push_cast
    ring
  have hsum_lim := tendsto_sum_finset_zero trigPairs hterm_lim
  have hmain_lim : Tendsto (fun m : ℕ ↦
      (((2 * m + 2 : ℕ) : ℂ) ^ 2) *
        (seriesRemRPrimeLiteral a (trigDiscrepancyPotential a) (y m) (lam m) (2 * m + 2 : ℤ) -
          seriesRemR a (trigDiscrepancyPotential a) (y m) (lam m) (-(2 * m + 2 : ℤ))) +
      ((a ^ 4 / (8 * Real.pi ^ 4) : ℝ) : ℂ) *
        eigenCoeff a (y m) (2 * m + 2 : ℤ) 0) atTop (𝓝 0) := by
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm3
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hfin_eq m hm3]
    have hlin : (∑ p ∈ trigPairs,
          ((a ^ 4 / (16 * Real.pi ^ 4) : ℝ) : ℂ) *
            (trigCoeff p.1 * trigCoeff p.2 *
              (trigCoeff (p.1 + p.2) * eigenCoeff a (y m) (2 * m + 2 : ℤ) 0 -
                trigCoeff (-(p.1 + p.2)) * eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ)) /
              ((p.1 : ℂ) * ((p.1 + p.2 : ℤ) : ℂ)))) =
        ((a ^ 4 / (16 * Real.pi ^ 4) : ℝ) : ℂ) *
          ((∑ p ∈ trigPairs, trigCoeff p.1 * trigCoeff p.2 * trigCoeff (p.1 + p.2) /
              ((p.1 : ℂ) * ((p.1 + p.2 : ℤ) : ℂ))) *
              eigenCoeff a (y m) (2 * m + 2 : ℤ) 0 -
            (∑ p ∈ trigPairs, trigCoeff p.1 * trigCoeff p.2 * trigCoeff (-(p.1 + p.2)) /
              ((p.1 : ℂ) * ((p.1 + p.2 : ℤ) : ℂ))) *
              eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ)) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hlin, sum_trigPairs_pos_eq_neg_two, sum_trigPairs_neg_eq_zero]
    push_cast
    ring
  refine ⟨hmain_lim, ?_⟩
  obtain ⟨N₁, hN₁, hy_bd⟩ := norm_eigenpair_le ha hq
  set Q₁ : ℝ := ∫ x in (0 : ℝ)..a, |trigDiscrepancyPotential a x|
  have hQ₁_nn : 0 ≤ Q₁ := intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
  set C_uv : ℝ := (a ^ 2 / Real.pi ^ 2 * (5 * (a⁻¹ * Q₁))) ^ 2 * Real.pi ^ 2
  set N_uv : ℕ := Nat.ceil (Real.sqrt (2 * C_uv)) + 1
  have hrad_ev := (Metric.tendsto_nhds.mp hlam) ((Real.pi / a) ^ 2 / 4) (by positivity)
  have hlim_close := (Metric.tendsto_nhds.mp hmain_lim) (a ^ 4 / (32 * Real.pi ^ 4)) (by positivity)
  filter_upwards [hrad_ev, hlim_close, eventually_ge_atTop (max N₁ N_uv)] with m hm_rad hm_cl hmN
  rw [Real.dist_eq, sub_zero] at hm_rad
  rw [dist_zero_right] at hm_cl
  have hna : (2 * m + 2 : ℤ).natAbs = 2 * m + 2 := rfl
  have hcast : (((2 * m + 2 : ℤ) : ℝ) * Real.pi / a) ^ 2 =
      (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by push_cast; rfl
  have hrad : |lam m - (((2 * m + 2 : ℤ) : ℝ) * Real.pi / a) ^ 2| ≤
      (Real.pi / a) ^ 2 * (((2 * m + 2 : ℤ).natAbs : ℝ) - 1) / 4 := by
    rw [hcast, hna]
    refine hm_rad.le.trans ?_
    have h1 : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast; linarith
    calc (Real.pi / a) ^ 2 / 4 = (Real.pi / a) ^ 2 * 1 / 4 := by ring
      _ ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℕ) : ℝ) - 1) / 4 := by gcongr
  have hc_nn : 0 ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℤ).natAbs : ℝ) - 1) / 4 := by
    rw [hna]
    have h1 : (0 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast; linarith
    positivity
  have hpow_m : (-1 : ℂ) ^ (2 * m + 2 : ℤ) = 1 := by
    rw [show (2 * m + 2 : ℤ) = ((2 * (m + 1) : ℕ) : ℤ) by omega, zpow_natCast, pow_mul]
    norm_num
  have hy_tw : IsTwistedHillEigenpairOn a (trigDiscrepancyPotential a) (lam m : ℂ)
      ((-1 : ℂ) ^ (2 * m + 2 : ℤ)) (y m) (y' m) := by rw [hpow_m]; exact hy m
  have hN_ge1 : N₁ ≤ (2 * m + 2 : ℤ).natAbs := by
    rw [hna]; have := le_trans (le_max_left N₁ N_uv) hmN; omega
  have hN_ge_uv : N_uv ≤ 2 * m + 2 := by
    have := le_trans (le_max_right N₁ N_uv) hmN; omega
  have hB5 := hy_bd hN_ge1 hrad hy_tw (hnorm m)
  have huv := norm_sq_eigenCoeff_add_sq_sub_one_le ha hq (by omega : (2 * m + 2 : ℤ) ≠ 0)
    hc_nn hrad (by linarith) hy_tw (hnorm m) hB5
  rw [hna] at huv
  have huv_half : (1 / 2 : ℝ) ≤
      ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) 0‖ ^ 2 +
        ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ)‖ ^ 2 := by
    have hN_pos : (0 : ℝ) < (2 * m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hgt : Real.sqrt (2 * C_uv) < ((2 * m + 2 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) hN_ge_uv))
    have hsq_lt : 2 * C_uv < ((2 * m + 2 : ℕ) : ℝ) ^ 2 :=
      (Real.sq_sqrt (by dsimp [C_uv]; positivity)).symm.trans_lt
        (pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero)
    have hdiv_lt : C_uv / ((2 * m + 2 : ℕ) : ℝ) ^ 2 < 1 / 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hN_pos)).mpr (by linarith)
    linarith [(abs_le.mp huv).1]
  have hv_eq_u : ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) (2 * m + 2 : ℤ)‖ =
      ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) 0‖ := by
    rw [eigenCoeff_self_eq_star_zero_of_real (hreal m), norm_star]
  have hu_half : (1 / 2 : ℝ) ≤ ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) 0‖ := by
    rw [hv_eq_u] at huv_half
    by_contra! hlt
    have hsq := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    linarith
  have hdiff_ne :
      seriesRemRPrimeLiteral a (trigDiscrepancyPotential a) (y m) (lam m) (2 * m + 2 : ℤ) ≠
        seriesRemR a (trigDiscrepancyPotential a) (y m) (lam m) (-(2 * m + 2 : ℤ)) := by
    intro heq
    rw [heq, sub_self, mul_zero, zero_add, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hm_cl
    have hlo : 2 * (a ^ 4 / (32 * Real.pi ^ 4)) ≤
        (a ^ 4 / (8 * Real.pi ^ 4)) * ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) 0‖ := by
      calc 2 * (a ^ 4 / (32 * Real.pi ^ 4)) = (a ^ 4 / (8 * Real.pi ^ 4)) * (1 / 2) := by ring
        _ ≤ (a ^ 4 / (8 * Real.pi ^ 4)) * ‖eigenCoeff a (y m) (2 * m + 2 : ℤ) 0‖ :=
          mul_le_mul_of_nonneg_left hu_half (by positivity)
    have hpos_a : 0 < a ^ 4 / (32 * Real.pi ^ 4) := by positivity
    linarith
  refine ⟨hdiff_ne, fun hlit_eq ↦ ?_⟩
  have hc_bd_m : 2 * ((Real.pi / a) ^ 2 * (((2 * m + 2 : ℤ).natAbs : ℝ) - 1) / 4) ≤
      (Real.pi / a) ^ 2 * (2 * (m : ℝ) + 1) := by
    rw [hna] at hc_nn ⊢
    have hsub_eq : (((2 * m + 2 : ℕ) : ℝ) - 1) = 2 * (m : ℝ) + 1 := by push_cast; ring
    rw [hsub_eq] at hc_nn ⊢
    linarith
  have hrep_eq := perturbation_eq_neg_repaired ha hq hq0 m hc_nn (by rwa [← hcast]) hc_bd_m (hy m)
  exact hdiff_ne (add_left_cancel (hlit_eq.symm.trans hrep_eq))

/-- **Genuine-carrier counterexample refuting literal Eqs. (2.8)–(2.9)
(`main.tex:251, 258`)**: on `trigDiscrepancyPotential a` (`a > 0`), for all sufficiently large `m`
and *both* periodic eigenvalues `λ_{2m+1}` and `λ_{2m+2}`, there exist real-valued
`[0, a]`-normalized periodic eigenfunctions `(y, y')` on which `seriesRemRPrimeLiteral ≠ seriesRemR`
and literal Eq. (2.8) is false. -/
theorem trigDiscrepancyPotential_refutes_literal_m413 {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop,
      (∀ lam : ℝ,
        (lam = hillPeriodicEigOn a (trigDiscrepancyPotential a) (2 * m + 1) ∨
          lam = hillPeriodicEigOn a (trigDiscrepancyPotential a) (2 * m + 2)) →
        ∃ y y',
          IsTwistedHillEigenpairOn a (trigDiscrepancyPotential a) (lam : ℂ) 1 y y' ∧
          innerOn a y y = 1 ∧
          (∀ x, star (y x) = y x) ∧
          seriesRemRPrimeLiteral a (trigDiscrepancyPotential a) y lam (2 * m + 2 : ℤ) ≠
            seriesRemR a (trigDiscrepancyPotential a) y lam (-(2 * m + 2 : ℤ)) ∧
          (eigDiff a lam (2 * m + 2 : ℤ) -
              seriesCoeffA a (trigDiscrepancyPotential a) lam (2 * m + 2 : ℤ)) *
            eigenCoeff a y (2 * m + 2 : ℤ) (2 * m + 2 : ℤ) ≠
            (fourierCoeffQ a (trigDiscrepancyPotential a) (-(2 * m + 2 : ℤ)) +
                seriesCoeffB a (trigDiscrepancyPotential a) lam (-(2 * m + 2 : ℤ))) *
              eigenCoeff a y (2 * m + 2 : ℤ) 0 +
            seriesRemRPrimeLiteral a (trigDiscrepancyPotential a) y lam (2 * m + 2 : ℤ)) := by
  have hq := intervalIntegrable_trigDiscrepancyPotential a
  have hq0 := integral_trigDiscrepancyPotential_eq_zero ha
  choose y₁ rest₁ using fun m ↦ exists_real_normalized_periodic_eigenpairOn ha hq (2 * m + 1)
  choose y₁' hy₁ hn₁ hr₁ using rest₁
  choose y₂ rest₂ using fun m ↦ exists_real_normalized_periodic_eigenpairOn ha hq (2 * m + 2)
  choose y₂' hy₂ hn₂ hr₂ using rest₂
  have hd₁ := (trigDiscrepancyPotential_sequence_discrepancy ha
    (tendsto_hillPeriodicEigOn_odd_sub_atTop ha hq hq0) hy₁ hn₁ hr₁).2
  have hd₂ := (trigDiscrepancyPotential_sequence_discrepancy ha
    (tendsto_hillPeriodicEigOn_even_sub_atTop ha hq hq0) hy₂ hn₂ hr₂).2
  filter_upwards [hd₁, hd₂] with m hm₁ hm₂ lam hlam_or
  rcases hlam_or with rfl | rfl
  · exact ⟨y₁ m, y₁' m, hy₁ m, hn₁ m, hr₁ m, hm₁.1, hm₁.2⟩
  · exact ⟨y₂ m, y₂' m, hy₂ m, hn₂ m, hr₂ m, hm₂.1, hm₂.2⟩

end LiteralM413Counterexample

end Papers.arxiv_1407_4994
