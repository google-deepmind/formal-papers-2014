module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trapezoidal Remainder Bounds and the Sine-Logarithmic Kernel

General trapezoidal remainder estimates for $C^2$ functions and the $2\pi$-periodic kernel
$\mathrm{sinLogKernel}(a, u) := \frac{1}{2} \log\bigl(a + \sin^2(u/2)\bigr)$ from Section 3 of
Tamás Erdélyi, *The Mahler measure of the Rudin-Shapiro polynomials*
(`main.tex`, `arXiv:1406.2233v1`).
Provides: `sum_Icc_telescope`, `sum_Icc_intervalIntegral`, `trapezoidal_sub_integral_eq`,
`trapezoidal_sub_integral_le_of_second_deriv_le`,
`trapezoidal_sub_integral_le_of_second_deriv_nonpos`; `sinLogKernel`, `sinLogKernel_def`,
`sinLogKernelDeriv`, `sinLogKernelDeriv_def`, `sinLogKernelSecondDeriv`,
`sinLogKernelSecondDeriv_def` with periodicity, derivatives, integrability, and shift lemmas
(`sinLogKernel_periodic`, `sinLogKernel_sub_two_pi`, `sinLogKernel_sub_int_mul_two_pi`,
`hasDerivAt_sinLogKernelDeriv`, `sinLogKernelSecondDeriv_le_of_pos`,
`sinLogKernelSecondDeriv_nonpos_of_sq_le`, `sinLogKernel_zero_eq_log_norm`,
`intervalIntegrable_sinLogKernel`, `intervalIntegral_sinLogKernel_shift`); monotonicity and local
trapezoidal estimates (`sinLogKernel_monotoneOn_Ioc_zero_pi`, `sinLogKernel_ge_log_div_pi`,
`sinLogKernel_le_log_div_sqrt_two`, `trapezoidal_sinLogKernel_le_of_subset_Ioc_zero_pi`,
`trapezoidal_sinLogKernel_le_of_subset_Ico_neg_pi_zero`,
`trapezoidal_sinLogKernel_le_of_straddling_zero`); `sin_half_ge_of_mem_Icc_pi_mul`, and the
global $9\delta$ full-circle trapezoidal error bound `trapErr_sum_le`.
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex MeasureTheory Real

/-! ### 1. Telescoping Sums and Trapezoidal Remainder Estimates -/

/-- Telescoping sum `∑ j ∈ Icc 1 m, (f (j + 1) - f j) = f (m + 1) - f 1`. -/
theorem sum_Icc_telescope (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (f (j + 1) - f j) = f (m + 1) - f 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

private lemma intervalIntegral_mono_on_ae {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hae : ∀ᵐ x ∂volume, x ∈ Set.Ioc a b → f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_mono_ae hf.1 hg.1
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr hae)

/-- Splitting an interval integral across `u 1, u 2, ..., u (m + 1)`. -/
theorem sum_Icc_intervalIntegral (f : ℝ → ℝ) (u : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hf : ∀ j ∈ Finset.Icc 1 m, IntervalIntegrable f volume (u j) (u (j + 1))) :
    ∑ j ∈ Finset.Icc 1 m, ∫ x in u j..u (j + 1), f x = ∫ x in u 1..u (m + 1), f x := by
  suffices h : ∀ k ≥ 1, (∀ j ∈ Finset.Icc 1 k, IntervalIntegrable f volume (u j) (u (j + 1))) →
      (∑ j ∈ Finset.Icc 1 k, ∫ x in u j..u (j + 1), f x = ∫ x in u 1..u (k + 1), f x) ∧
      IntervalIntegrable f volume (u 1) (u (k + 1)) from (h m hm hf).1
  intro k hk; induction k, hk using Nat.le_induction with
  | base => intro h1; exact ⟨by simp, h1 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)⟩
  | succ d hd ih =>
    intro hd1; have hprev := ih fun j hj ↦ hd1 j (Finset.Icc_subset_Icc_right (by omega) hj)
    have hlast := hd1 (d + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    exact ⟨by rw [Finset.sum_Icc_succ_top (by omega), hprev.1,
        intervalIntegral.integral_add_adjacent_intervals hprev.2 hlast], hprev.2.trans hlast⟩

private lemma sum_sub_le_of_window {u : ℕ → ℝ} {m : ℕ}
    (hu_mono : MonotoneOn u (Set.Icc 0 (m + 1))) {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 m)
    {L R : ℝ} (hLR : L ≤ R) (hwin : ∀ j ∈ S, L ≤ u j ∧ u (j + 1) ≤ R) :
    ∑ j ∈ S, (u (j + 1) - u j) ≤ R - L := by
  by_cases hemp : S.Nonempty
  · have hmin := Finset.min'_mem S hemp; have hmax := Finset.max'_mem S hemp
    set a0 := S.min' hemp; set b0 := S.max' hemp
    have ha1 := (Finset.mem_Icc.mp (hS_sub hmin)).1
    have hbm := (Finset.mem_Icc.mp (hS_sub hmax)).2
    have hle1 : ∑ j ∈ S, (u (j + 1) - u j) ≤ ∑ j ∈ Finset.Icc a0 b0, (u (j + 1) - u j) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩)
        fun j hj _ ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
          exact sub_nonneg.mpr (hu_mono (a := j) (b := j + 1)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
    have htel : ∀ k ≥ a0, ∑ j ∈ Finset.Icc a0 k, (u (j + 1) - u j) = u (k + 1) - u a0 := fun k hk ↦
      by induction k, hk using Nat.le_induction with
        | base => simp | succ d hd ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
    rw [htel b0 (Finset.min'_le _ _ hmax)] at hle1; linarith [(hwin a0 hmin).1, (hwin b0 hmax).2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp, hLR]

/-- Composite trapezoidal remainder identity for `C²` functions on `[a, b]`. -/
theorem trapezoidal_sub_integral_eq {g g' g'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hg''_cont : ContinuousOn g'' (Set.Icc a b)) :
    ((b - a) / 2) * (g a + g b) - ∫ t in a..b, g t =
      (1 / 2) * ∫ t in a..b, (t - a) * (b - t) * g'' t := by
  have hint_g : IntervalIntegrable g volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab fun t ht ↦
      (hg t ht).continuousAt.continuousWithinAt
  have hint_rhs : IntervalIntegrable (fun t ↦ ((t - a) * (b - t) / 2) * g'' t) volume a b :=
    ((((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)).div_const 2).mul
        hg''_cont).intervalIntegrable_of_Icc hab
  let F : ℝ → ℝ := fun t ↦ ((t - a) * (b - t) / 2) * g' t + (t - (a + b) / 2) * g t
  have hF_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F (((t - a) * (b - t) / 2) * g'' t + g t) t := by
    intro t ht; rw [Set.uIcc_of_le hab] at ht
    refine ((((((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_const t b).sub
      (hasDerivAt_id t))).div_const 2).mul (hg' t ht)).add
      (((hasDerivAt_id t).sub_const ((a + b) / 2)).mul (hg t ht))).congr_deriv ?_
    simp only [id_eq, Pi.sub_apply, Pi.mul_apply]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint_rhs.add hint_g)
  rw [intervalIntegral.integral_add hint_rhs hint_g] at hftc
  have hmul : (∫ t in a..b, ((t - a) * (b - t) / 2) * g'' t) =
      (1 / 2) * ∫ t in a..b, (t - a) * (b - t) * g'' t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  dsimp [F] at hftc; linarith

/-- Second-derivative upper bound on the trapezoidal remainder over `[a, b]`. -/
theorem trapezoidal_sub_integral_le_of_second_deriv_le {g g' g'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hg''_cont : ContinuousOn g'' (Set.Icc a b)) (hg''_le : ∀ t ∈ Set.Icc a b, g'' t ≤ M) :
    ((b - a) / 2) * (g a + g b) - ∫ t in a..b, g t ≤ M * (b - a) ^ 3 / 12 := by
  rw [trapezoidal_sub_integral_eq hab hg hg' hg''_cont]
  have hint1 : IntervalIntegrable (fun t ↦ (t - a) * (b - t) * g'' t) volume a b :=
    (((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)).mul hg''_cont).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun t ↦ (t - a) * (b - t) * M) volume a b :=
    (((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).mul
      continuousOn_const).intervalIntegrable_of_Icc hab
  have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht ↦
    mul_le_mul_of_nonneg_left (hg''_le t ht)
      (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))
  have heval : ∫ t in a..b, (t - a) * (b - t) * M = M * (b - a) ^ 3 / 6 := by
    let G : ℝ → ℝ := fun t ↦ M * ((a + b) * t ^ 2 / 2 - t ^ 3 / 3 - a * b * t)
    have hG : ∀ t ∈ Set.uIcc a b, HasDerivAt G ((t - a) * (b - t) * M) t := fun t _ ↦
      (((((hasDerivAt_pow 2 t).const_mul (a + b)).div_const 2).sub
        ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_id t).const_mul (a * b))).const_mul M
        |>.congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint2]; dsimp [G]; ring
  linarith

/-- Concavity bound (`g'' ≤ 0`) on the trapezoidal remainder over `[a, b]`. -/
theorem trapezoidal_sub_integral_le_of_second_deriv_nonpos {g g' g'' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hg''_cont : ContinuousOn g'' (Set.Icc a b)) (hg''_nonpos : ∀ t ∈ Set.Icc a b, g'' t ≤ 0) :
    ((b - a) / 2) * (g a + g b) - ∫ t in a..b, g t ≤ 0 := by
  linarith [trapezoidal_sub_integral_le_of_second_deriv_le hab hg hg' hg''_cont hg''_nonpos]

/-! ### 2. Sine-Logarithmic Kernel, Derivatives, and Local Bounds -/

/-- Logarithmic trigonometric kernel `(1 / 2) log (a + sin(u / 2)^2)`. -/
noncomputable def sinLogKernel (a u : ℝ) : ℝ := (1 / 2) * Real.log (a + Real.sin (u / 2) ^ 2)

/-- Unfolding equation for `sinLogKernel`. -/
theorem sinLogKernel_def (a u : ℝ) :
    sinLogKernel a u = (1 / 2) * Real.log (a + Real.sin (u / 2) ^ 2) := by rfl

/-- First derivative `sin u / (4 (a + sin(u / 2)^2))` of `sinLogKernel a`. -/
noncomputable def sinLogKernelDeriv (a u : ℝ) : ℝ :=
  Real.sin u / (4 * (a + Real.sin (u / 2) ^ 2))

/-- Unfolding equation for `sinLogKernelDeriv`. -/
theorem sinLogKernelDeriv_def (a u : ℝ) :
    sinLogKernelDeriv a u = Real.sin u / (4 * (a + Real.sin (u / 2) ^ 2)) := by rfl

/-- Second derivative `(a cos u - sin(u / 2)^2) / (4 (a + sin(u / 2)^2)^2)`
of `sinLogKernel a`. -/
noncomputable def sinLogKernelSecondDeriv (a u : ℝ) : ℝ :=
  (a * Real.cos u - Real.sin (u / 2) ^ 2) / (4 * (a + Real.sin (u / 2) ^ 2) ^ 2)

/-- Unfolding equation for `sinLogKernelSecondDeriv`. -/
theorem sinLogKernelSecondDeriv_def (a u : ℝ) :
    sinLogKernelSecondDeriv a u =
      (a * Real.cos u - Real.sin (u / 2) ^ 2) / (4 * (a + Real.sin (u / 2) ^ 2) ^ 2) := by rfl

/-- `2π`-periodicity of `sinLogKernel a`. -/
theorem sinLogKernel_periodic (a : ℝ) : Function.Periodic (sinLogKernel a) (2 * Real.pi) :=
  fun u ↦ by
    dsimp [sinLogKernel]; rw [show (u + 2 * Real.pi) / 2 = u / 2 + Real.pi by ring,
      Real.sin_add_pi, neg_sq]

/-- Backward `2π`-periodicity of `sinLogKernel a`. -/
theorem sinLogKernel_sub_two_pi (a u : ℝ) :
    sinLogKernel a (u - 2 * Real.pi) = sinLogKernel a u :=
  (sinLogKernel_periodic a).sub_eq u

/-- Integer-period shift invariance of `sinLogKernel a`. -/
theorem sinLogKernel_sub_int_mul_two_pi (a : ℝ) (z : ℤ) (x : ℝ) :
    sinLogKernel a (x - (z : ℝ) * (2 * Real.pi)) = sinLogKernel a x :=
  (sinLogKernel_periodic a).sub_int_mul_eq z

/-- Even symmetry of `sinLogKernel a`. -/
theorem sinLogKernel_neg (a u : ℝ) : sinLogKernel a (-u) = sinLogKernel a u := by
  dsimp [sinLogKernel]; rw [neg_div, Real.sin_neg, neg_sq]

private lemma cos_eq_one_sub_two_sin_sq (u : ℝ) : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
  have h1 := Real.cos_two_mul' (u / 2); rw [show 2 * (u / 2) = u by ring] at h1
  linarith [Real.sin_sq_add_cos_sq (u / 2)]
private lemma sin_eq_two_sin_cos (u : ℝ) :
    Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
  simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.sin_two_mul (u / 2)

/-- First derivative of `sinLogKernel a` where `a + sin(u / 2)^2 > 0`. -/
theorem hasDerivAt_sinLogKernel {a u : ℝ} (hpos : 0 < a + Real.sin (u / 2) ^ 2) :
    HasDerivAt (sinLogKernel a) (sinLogKernelDeriv a u) u := by
  have hd_sin : HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (u / 2) * (1 / 2)) u := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
  refine (((Real.hasDerivAt_log hpos.ne').comp u ((hd_sin.pow 2).const_add a)).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  dsimp [sinLogKernelDeriv]; rw [sin_eq_two_sin_cos u]; field_simp [hpos.ne']; ring

/-- Second derivative of `sinLogKernel a` where `a + sin(u / 2)^2 > 0`. -/
theorem hasDerivAt_sinLogKernelDeriv {a u : ℝ} (hpos : 0 < a + Real.sin (u / 2) ^ 2) :
    HasDerivAt (sinLogKernelDeriv a) (sinLogKernelSecondDeriv a u) u := by
  have hd_sin : HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (u / 2) * (1 / 2)) u := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
  have hden_pos : 0 < 4 * (a + Real.sin (u / 2) ^ 2) := by positivity
  refine ((Real.hasDerivAt_sin u).div (((hd_sin.pow 2).const_add a).const_mul 4)
    hden_pos.ne').congr_deriv ?_
  dsimp [sinLogKernelSecondDeriv]; rw [sin_eq_two_sin_cos u, cos_eq_one_sub_two_sin_sq u]
  have hsc := Real.sin_sq_add_cos_sq (u / 2); field_simp [hpos.ne']
  linear_combination -2 * Real.sin (u / 2) ^ 2 * hsc

/-- Global upper bound `1 / (4 a)` on the second derivative of `sinLogKernel a` for `a > 0`. -/
theorem sinLogKernelSecondDeriv_le_of_pos {a u : ℝ} (ha : 0 < a) :
    sinLogKernelSecondDeriv a u ≤ 1 / (4 * a) := by
  dsimp [sinLogKernelSecondDeriv]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcos : Real.cos u ≤ 1 := Real.cos_le_one u
  have hsin_sq : 0 ≤ Real.sin (u / 2) ^ 2 := sq_nonneg _
  have hsq : a ^ 2 ≤ (a + Real.sin (u / 2) ^ 2) ^ 2 := by nlinarith
  nlinarith

/-- Concavity (`sinLogKernelSecondDeriv a u ≤ 0`) whenever `a ≤ sin(u / 2)^2`. -/
theorem sinLogKernelSecondDeriv_nonpos_of_sq_le {a u : ℝ} (ha : 0 ≤ a)
    (hsq : a ≤ Real.sin (u / 2) ^ 2) : sinLogKernelSecondDeriv a u ≤ 0 := by
  dsimp [sinLogKernelSecondDeriv]; refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  nlinarith [Real.cos_le_one u]

/-- At `a = 0`, `sinLogKernel 0 u = log ‖e^{iu} - 1‖ - log 2` whenever `sin(u / 2) ≠ 0`. -/
theorem sinLogKernel_zero_eq_log_norm {u : ℝ} (hsne : Real.sin (u / 2) ≠ 0) :
    sinLogKernel 0 u = Real.log ‖Complex.exp (Complex.I * u) - 1‖ - Real.log 2 := by
  have hnorm_sq : ‖Complex.exp (Complex.I * u) - 1‖ ^ 2 = (2 * |Real.sin (u / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I (u : ℂ)]
    simp only [sub_re, exp_ofReal_mul_I_re, one_re, sub_im, exp_ofReal_mul_I_im, one_im, sub_zero]
    rw [cos_eq_one_sub_two_sin_sq u, sin_eq_two_sin_cos u]
    have hsq_a : |Real.sin (u / 2)| ^ 2 = Real.sin (u / 2) ^ 2 := sq_abs _
    linear_combination 4 * Real.sin (u / 2) ^ 2 * Real.sin_sq_add_cos_sq (u / 2) - 4 * hsq_a
  have hnorm : ‖Complex.exp (Complex.I * u) - 1‖ = 2 * |Real.sin (u / 2)| := by
    have h1 := congrArg Real.sqrt hnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  rw [hnorm]; dsimp [sinLogKernel]
  rw [zero_add, Real.log_pow, Nat.cast_ofNat, ← mul_assoc, one_div_mul_cancel two_ne_zero,
    one_mul, Real.log_mul two_ne_zero (abs_ne_zero.mpr hsne), Real.log_abs, add_sub_cancel_left]

private lemma ae_not_mem_of_countable {s : Set ℝ} (hs : s.Countable) : ∀ᵐ x ∂volume, x ∉ s :=
  compl_mem_ae_iff.mpr (hs.measure_zero volume)
private lemma countable_sin_half_eq_zero : Set.Countable {x : ℝ | Real.sin (x / 2) = 0} := by
  have hcov : {x : ℝ | Real.sin (x / 2) = 0} = ⋃ k : ℤ, {(k : ℝ) * (2 * Real.pi)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, Real.sin_eq_zero_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
  rw [hcov]; exact Set.countable_iUnion fun _ ↦ Set.countable_singleton _

/-- Interval integrability of `sinLogKernel a` for any `a ≥ 0`. -/
theorem intervalIntegrable_sinLogKernel {a : ℝ} (ha : 0 ≤ a) (c d : ℝ) :
    IntervalIntegrable (sinLogKernel a) volume c d := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hsub : IntervalIntegrable
        (fun t : ℝ ↦ Real.log ‖Complex.exp (Complex.I * t) - 1‖ - Real.log 2) volume c d := by
      refine IntervalIntegrable.sub ?_ intervalIntegrable_const
      have hper : Function.Periodic
          (fun t : ℝ ↦ Real.log ‖Complex.exp (Complex.I * t) - 1‖) (2 * Real.pi) := fun t ↦ by
        dsimp only; rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (t : ℂ) + (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hint0 : IntervalIntegrable
          (fun t : ℝ ↦ Real.log ‖Complex.exp (Complex.I * t) - 1‖)
          volume 0 (0 + 2 * Real.pi) := by
        rw [zero_add]; convert (X - 1 : ℂ[X]).intervalIntegrable_mahlerMeasure using 2 with t
        simp [circleMap, mul_comm]
      exact hper.intervalIntegrable Real.two_pi_pos.ne' hint0 c d
    refine hsub.congr_ae (MeasureTheory.ae_restrict_of_ae ?_)
    filter_upwards [ae_not_mem_of_countable countable_sin_half_eq_zero] with x hx
    exact (sinLogKernel_zero_eq_log_norm hx).symm
  · exact Continuous.intervalIntegrable (continuous_iff_continuousAt.mpr fun _ ↦
      (hasDerivAt_sinLogKernel (by positivity)).continuousAt) c d

/-- Periodicity shift invariance for full-period integrals of `sinLogKernel a`. -/
theorem intervalIntegral_sinLogKernel_shift {a : ℝ} (_ha : 0 ≤ a) (c : ℝ) :
    ∫ x in c..(c + 2 * Real.pi), sinLogKernel a x =
      ∫ x in (0 : ℝ)..(2 * Real.pi), sinLogKernel a x := by
  simpa using (sinLogKernel_periodic a).intervalIntegral_add_eq c 0

private lemma integral_zero_two_pi_sinLogKernel_zero :
    ∫ u in (0 : ℝ)..(2 * Real.pi), sinLogKernel 0 u = -2 * Real.pi * Real.log 2 := by
  have hae : ∫ u in (0 : ℝ)..(2 * Real.pi), sinLogKernel 0 u =
      ∫ u in (0 : ℝ)..(2 * Real.pi), (Real.log ‖Complex.exp (Complex.I * u) - 1‖ - Real.log 2) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_not_mem_of_countable countable_sin_half_eq_zero] with u hu _
      exact sinLogKernel_zero_eq_log_norm hu)
  rw [hae, intervalIntegral.integral_sub ?_ intervalIntegrable_const]
  · have hlog := Polynomial.logMahlerMeasure_X_sub_C (1 : ℂ)
    rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def, map_one, norm_one,
      Real.posLog_one, smul_eq_mul, mul_eq_zero] at hlog
    have hint0 :
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖Complex.exp (Complex.I * t) - 1‖ = 0 := by
      rcases hlog with hpi0 | hint0
      · exact absurd hpi0 (inv_ne_zero (by positivity))
      · convert hint0 using 2 with t; simp [circleMap, mul_comm]
    rw [hint0, intervalIntegral.integral_const, smul_eq_mul]; ring
  · convert (X - 1 : ℂ[X]).intervalIntegrable_mahlerMeasure using 2 with t
    simp [circleMap, mul_comm]
private lemma intervalIntegrable_log_div_pi (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.log (t / Real.pi)) volume a b := by
  refine (intervalIntegral.intervalIntegrable_log'.sub
    (intervalIntegrable_const (c := Real.log Real.pi))).congr_ae
      (MeasureTheory.ae_restrict_of_ae ?_)
  filter_upwards [ae_not_mem_of_countable (Set.countable_singleton (0 : ℝ))] with t ht
  exact (Real.log_div ht Real.pi_ne_zero).symm
private lemma integral_zero_log_div_pi {c : ℝ} (hc : 0 < c) :
    ∫ t in (0 : ℝ)..c, Real.log (t / Real.pi) = c * Real.log (c / (Real.pi * Real.exp 1)) := by
  let F : ℝ → ℝ := fun t ↦ t * Real.log (t / (Real.pi * Real.exp 1))
  have hcont : ContinuousOn F (Set.Icc 0 c) :=
    ((continuous_const (y := Real.pi * Real.exp 1)).mul (Real.continuous_mul_log.comp
      (continuous_id.div_const (Real.pi * Real.exp 1)))).continuousOn.congr fun t _ ↦ by
      dsimp [F]; field_simp [(by positivity : Real.pi * Real.exp 1 ≠ 0)]
  have hderiv : ∀ t ∈ Set.Ioo 0 c, HasDerivAt F (Real.log (t / Real.pi)) t := by
    intro t ht; have ht_pos : 0 < t := ht.1
    refine ((hasDerivAt_id t).mul ((Real.hasDerivAt_log (by positivity :
        t / (Real.pi * Real.exp 1) ≠ 0)).comp t
        ((hasDerivAt_id t).div_const (Real.pi * Real.exp 1)))).congr_deriv ?_
    simp only [id_eq, Function.comp_apply,
      show t / (Real.pi * Real.exp 1) = (t / Real.pi) / Real.exp 1 by ring, Real.log_div
        (by positivity : t / Real.pi ≠ 0) (by positivity : Real.exp 1 ≠ 0), Real.log_exp]
    field_simp [ht_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.le hcont hderiv
    (intervalIntegrable_log_div_pi 0 c)]; dsimp [F]; simp
private lemma log_pi_mul_exp_div_sqrt_two_lt :
    Real.log (Real.pi * Real.exp 1 / Real.sqrt 2) < 9 / 5 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsqrt2 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have hpoly := Real.sum_le_exp_of_nonneg (x := (9 / 20 : ℝ)) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hpoly
  have hexp_pow : Real.exp (9 / 5) = (Real.exp (9 / 20)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow_ge : (1.5681 : ℝ) ^ 4 ≤ (Real.exp (9 / 20)) ^ 4 := pow_le_pow_left₀ (by norm_num)
    (by linarith [(by norm_num : (1.5681 : ℝ) ≤ 200742383 / 128000000)]) 4
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, Real.exp_pos 1]
private lemma log_sqrt_le_sinLogKernel {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.log (Real.sqrt a) ≤ sinLogKernel a t := by
  dsimp [sinLogKernel]
  have h1 := Real.log_le_log (sq_pos_of_pos (Real.sqrt_pos.mpr ha))
    (show Real.sqrt a ^ 2 ≤ a + Real.sin (t / 2) ^ 2 by
      linarith [Real.sq_sqrt ha.le, sq_nonneg (Real.sin (t / 2))])
  rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
private lemma log_pi_mul_div_sqrt_two_sub_log_le {b : ℝ} (hb : 0 < b) :
    Real.log (Real.pi * b / Real.sqrt 2) - Real.log b ≤ 9 / 5 := by
  rw [← Real.log_div (by positivity) hb.ne',
    show (Real.pi * b / Real.sqrt 2) / b = Real.pi / Real.sqrt 2 by field_simp [hb.ne']]
  have hle_exp : Real.log (Real.pi / Real.sqrt 2) ≤
      Real.log (Real.pi * Real.exp 1 / Real.sqrt 2) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (by nlinarith [Real.pi_pos, Real.one_le_exp zero_le_one]) (by positivity))
  linarith [log_pi_mul_exp_div_sqrt_two_lt]

/-- Monotonicity of `sinLogKernel a` on `(0, π]`. -/
theorem sinLogKernel_monotoneOn_Ioc_zero_pi {a : ℝ} (ha : 0 ≤ a) :
    MonotoneOn (sinLogKernel a) (Set.Ioc 0 Real.pi) := by
  intro x hx y hy hxy; rcases eq_or_lt_of_le hxy with rfl | _; · exact le_rfl
  have hsin_pos : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hsin_le : Real.sin (x / 2) ≤ Real.sin (y / 2) := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [hx.1, Real.pi_pos]) (by linarith [hy.2]) (by linarith)
  dsimp [sinLogKernel]; gcongr

/-- Jordan lower bound `log (u / π) ≤ sinLogKernel a u` on `(0, π]`. -/
theorem sinLogKernel_ge_log_div_pi {a u : ℝ} (ha : 0 ≤ a) (hu0 : 0 < u) (hupi : u ≤ Real.pi) :
    Real.log (u / Real.pi) ≤ sinLogKernel a u := by
  dsimp [sinLogKernel]
  have hsin_ge : u / Real.pi ≤ Real.sin (u / 2) :=
    (by ring : u / Real.pi = (2 / Real.pi) * (u / 2)) ▸
      Real.mul_le_sin (by positivity) (by linarith)
  have hsq_le : (u / Real.pi) ^ 2 ≤ a + Real.sin (u / 2) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ u / Real.pi) hsin_ge 2]
  have hlog := Real.log_le_log (by positivity : 0 < (u / Real.pi) ^ 2) hsq_le
  rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith

/-- Upper bound `sinLogKernel a u ≤ log (u / √2)` on `(0, π]` when `a ≤ (u / π)^2`. -/
theorem sinLogKernel_le_log_div_sqrt_two {a u : ℝ} (ha : 0 ≤ a) (hu0 : 0 < u) (hupi : u ≤ Real.pi)
    (hb : a ≤ (u / Real.pi) ^ 2) : sinLogKernel a u ≤ Real.log (u / Real.sqrt 2) := by
  dsimp [sinLogKernel]
  have hsin_pos : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_sq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 :=
    pow_le_pow_left₀ hsin_pos.le ((Real.sin_le (by positivity)).trans (by linarith)) 2
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsum_le : a + Real.sin (u / 2) ^ 2 ≤ (u / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have hdiv_le : (u / Real.pi) ^ 2 ≤ u ^ 2 / 9 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg u]
    have hhalf : (u / 2) ^ 2 = u ^ 2 / 4 := by ring
    linarith
  have hlog := Real.log_le_log (by linarith [sq_pos_of_pos hsin_pos, ha]) hsum_le
  rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma integral_sinLogKernel_ge_sqrt {a c d : ℝ} (ha : 0 < a) (hcd : c ≤ d) :
    (d - c) * Real.log (Real.sqrt a) ≤ ∫ t in c..d, sinLogKernel a t := by
  have h1 := intervalIntegral.integral_mono_on hcd intervalIntegrable_const
    (intervalIntegrable_sinLogKernel ha.le c d) (fun t _ ↦ log_sqrt_le_sinLogKernel ha t)
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
private lemma integral_zero_sinLogKernel_ge_log {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hpi : c ≤ Real.pi) :
    c * Real.log (c / (Real.pi * Real.exp 1)) ≤ ∫ t in (0 : ℝ)..c, sinLogKernel a t := by
  have h1 := intervalIntegral_mono_on_ae hc.le (intervalIntegrable_log_div_pi 0 c)
    (intervalIntegrable_sinLogKernel ha 0 c)
    (Filter.Eventually.of_forall fun t ht ↦ sinLogKernel_ge_log_div_pi ha ht.1 (ht.2.trans hpi))
  rwa [integral_zero_log_div_pi hc] at h1

/-- One-sided trapezoidal bound for `sinLogKernel a` on `[x, y] ⊆ [0, π]` (`0 < a ∨ 0 < x`). -/
theorem trapezoidal_sinLogKernel_le_of_subset_Ioc_zero_pi {a x y : ℝ} (ha : 0 ≤ a)
    (hpos_x : 0 < a ∨ 0 < x) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hypi : y ≤ Real.pi) :
    ((y - x) / 2) * (sinLogKernel a x + sinLogKernel a y) - ∫ t in x..y, sinLogKernel a t ≤
      (9 / 5) * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt; · simp
  have hy_pos : 0 < y := lt_of_le_of_lt hx0 hxy_lt; have hpi := Real.pi_pos
  have hmono_end : sinLogKernel a x ≤ sinLogKernel a y := by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · rcases hpos_x with ha_pos | h0
      · dsimp [sinLogKernel]; rw [zero_div, Real.sin_zero]; norm_num
        exact Real.log_le_log ha_pos (by linarith [sq_nonneg (Real.sin (y / 2))])
      · exact absurd h0 (lt_irrefl 0)
    · exact sinLogKernel_monotoneOn_Ioc_zero_pi ha ⟨hx_pos, hxy.trans hypi⟩ ⟨hy_pos, hypi⟩ hxy
  by_cases hb_y : a ≤ (y / Real.pi) ^ 2
  · have hlhs_le : ((y - x) / 2) * (sinLogKernel a x + sinLogKernel a y) ≤
        (y - x) * Real.log (y / Real.sqrt 2) :=
      (by nlinarith [sub_nonneg.mpr hxy] :
        ((y - x) / 2) * (sinLogKernel a x + sinLogKernel a y) ≤ (y - x) * sinLogKernel a y).trans
        (mul_le_mul_of_nonneg_left (sinLogKernel_le_log_div_sqrt_two ha hy_pos hypi hb_y)
          (sub_nonneg.mpr hxy))
    have hint_ge : ∫ t in x..y, Real.log (t / Real.pi) ≤ ∫ t in x..y, sinLogKernel a t :=
      intervalIntegral_mono_on_ae hxy (intervalIntegrable_log_div_pi x y)
        (intervalIntegrable_sinLogKernel ha x y) (Filter.Eventually.of_forall fun t ht ↦
          sinLogKernel_ge_log_div_pi ha (lt_of_le_of_lt hx0 ht.1) (ht.2.trans hypi))
    have hint_log_ge : (y - x) * Real.log (y / (Real.pi * Real.exp 1)) ≤
        ∫ t in x..y, Real.log (t / Real.pi) := by
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · simpa using (integral_zero_log_div_pi hy_pos).ge
      · have h0y := integral_zero_log_div_pi hy_pos; have h0x := integral_zero_log_div_pi hx_pos
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_log_div_pi 0 x) (intervalIntegrable_log_div_pi x y)] at h0y
        have hlog_yx : 0 ≤ x * Real.log (y / x) :=
          mul_nonneg hx_pos.le (Real.log_nonneg ((one_le_div hx_pos).mpr hxy))
        have hld : Real.log (y / (Real.pi * Real.exp 1)) -
            Real.log (x / (Real.pi * Real.exp 1)) = Real.log (y / x) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          congr 1; field_simp [hy_pos.ne', hx_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
        nlinarith
    have hdiff_log : Real.log (y / Real.sqrt 2) - Real.log (y / (Real.pi * Real.exp 1)) =
        Real.log (Real.pi * Real.exp 1 / Real.sqrt 2) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hy_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne',
        (Real.sqrt_pos.mpr zero_lt_two).ne']
    have h1 := mul_le_mul_of_nonneg_left
      (hdiff_log ▸ log_pi_mul_exp_div_sqrt_two_lt).le (sub_nonneg.mpr hxy)
    rw [mul_sub] at h1; linarith
  · push Not at hb_y
    have ha_pos : 0 < a := by
      by_contra ha0; rw [le_antisymm (not_lt.mp ha0) ha] at hb_y
      linarith [sq_nonneg (y / Real.pi)]
    set b : ℝ := Real.sqrt a; have hb_sq : b ^ 2 = a := Real.sq_sqrt ha
    have hint_ge := integral_sinLogKernel_ge_sqrt ha_pos hxy
    have hy_bound : sinLogKernel a y ≤ Real.log b + 9 / 5 := by
      by_cases ha1 : a ≤ 1
      · have hb_le1 : b ≤ 1 := Real.sqrt_le_one.mpr ha1
        have hpib_le_pi : Real.pi * b ≤ Real.pi := by nlinarith [Real.pi_pos]
        have hy_lt_pib : y < Real.pi * b := by
          have hlt : y / Real.pi < b := by
            by_contra hge; push Not at hge
            have := pow_le_pow_left₀ (Real.sqrt_nonneg a) hge 2; linarith
          rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at hlt
        have hy_upper : sinLogKernel a y ≤ Real.log (Real.pi * b / Real.sqrt 2) :=
          (sinLogKernel_monotoneOn_Ioc_zero_pi ha ⟨hy_pos, hypi⟩
            ⟨by positivity, hpib_le_pi⟩ hy_lt_pib.le).trans
            (sinLogKernel_le_log_div_sqrt_two ha (by positivity) hpib_le_pi
              (by rw [mul_div_cancel_left₀ _ Real.pi_ne_zero, hb_sq]))
        linarith [log_pi_mul_div_sqrt_two_sub_log_le (Real.sqrt_pos.mpr ha_pos)]
      · push Not at ha1
        have hsum_le : a + Real.sin (y / 2) ^ 2 ≤ (Real.sqrt 2 * b) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), hb_sq]; linarith [Real.sin_sq_le_one (y / 2)]
        have hlog1 : sinLogKernel a y ≤ Real.log (Real.sqrt 2 * b) := by
          dsimp [sinLogKernel]; have h := Real.log_le_log (by positivity) hsum_le
          rw [Real.log_pow, Nat.cast_ofNat] at h; linarith
        rw [Real.log_mul (by positivity) (by positivity)] at hlog1
        have hlog_sqrt2 : Real.log (Real.sqrt 2) < 9 / 5 :=
          (Real.log_lt_iff_lt_exp (Real.sqrt_pos.mpr zero_lt_two)).mpr (by
            have : Real.sqrt 2 < 2 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
              exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
            linarith [Real.add_one_le_exp (9 / 5 : ℝ)])
        linarith
    nlinarith [sub_nonneg.mpr hxy]

/-- Reflected one-sided trapezoidal bound for `sinLogKernel a` on `[x, y] ⊆ [-π, 0]`. -/
theorem trapezoidal_sinLogKernel_le_of_subset_Ico_neg_pi_zero {a x y : ℝ} (ha : 0 ≤ a)
    (hpos_y : 0 < a ∨ y < 0) (hxpi : -Real.pi ≤ x) (hxy : x ≤ y) (hy0 : y ≤ 0) :
    ((y - x) / 2) * (sinLogKernel a x + sinLogKernel a y) - ∫ t in x..y, sinLogKernel a t ≤
      (9 / 5) * (y - x) := by
  have h1 := trapezoidal_sinLogKernel_le_of_subset_Ioc_zero_pi ha
    (hpos_y.imp id neg_pos.mpr) (by linarith) (by linarith : -y ≤ -x) (by linarith : -x ≤ Real.pi)
  have hint : ∫ t in (-y)..(-x), sinLogKernel a t = ∫ t in x..y, sinLogKernel a t := by
    simpa [sinLogKernel_neg] using
      (intervalIntegral.integral_comp_neg (fun t ↦ sinLogKernel a t) (a := x) (b := y)).symm
  rw [sinLogKernel_neg, sinLogKernel_neg, hint] at h1; linarith [show -x - -y = y - x by ring]

/-- One-sided trapezoidal bound for `sinLogKernel a` on an interval `[z, w]` straddling `0`. -/
theorem trapezoidal_sinLogKernel_le_of_straddling_zero {a z w : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hz : z < 0) (hw : 0 < w) (hzw : w - z ≤ Real.pi) :
    ((w - z) / 2) * (sinLogKernel a z + sinLogKernel a w) - ∫ t in z..w, sinLogKernel a t ≤
      3 * (w - z) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sinLogKernel ha0 z 0) (intervalIntegrable_sinLogKernel ha0 0 w),
    show ∫ t in z..0, sinLogKernel a t = ∫ t in (0 : ℝ)..(-z), sinLogKernel a t by
      simpa [sinLogKernel_neg] using
        intervalIntegral.integral_comp_neg (fun t ↦ sinLogKernel a t) (a := z) (b := 0)]
  set p : ℝ := -z; have hp_pos : 0 < p := neg_pos.mpr hz
  rw [show w - z = p + w by dsimp [p]; ring]
  have hM_pos : 0 < p + w := by linarith
  have hM_le_pi : p + w ≤ Real.pi := by linarith
  have hmono := sinLogKernel_monotoneOn_Ioc_zero_pi ha0
  have gz_le : sinLogKernel a z ≤ sinLogKernel a (p + w) := by
    rw [show sinLogKernel a z = sinLogKernel a p by dsimp [p]; rw [sinLogKernel_neg]]
    exact hmono ⟨hp_pos, by linarith⟩ ⟨hM_pos, hM_le_pi⟩ (by linarith)
  have gw_le : sinLogKernel a w ≤ sinLogKernel a (p + w) :=
    hmono ⟨hw, by linarith⟩ ⟨hM_pos, hM_le_pi⟩ (by linarith)
  have hlhs_le : ((p + w) / 2) * (sinLogKernel a z + sinLogKernel a w) ≤
      (p + w) * sinLogKernel a (p + w) := by nlinarith
  have hint_p := integral_zero_sinLogKernel_ge_log ha0 hp_pos (by linarith)
  have hint_w := integral_zero_sinLogKernel_ge_log ha0 hw (by linarith)
  have hlog_step : ∀ c d : ℝ, 0 < c → 0 < d →
      c * (Real.log ((c + d) / (2 * Real.pi * Real.exp 1)) -
        Real.log (c / (Real.pi * Real.exp 1))) ≤ (d - c) / 2 := fun c d hc hd ↦ by
    have h1 : Real.log ((c + d) / (2 * Real.pi * Real.exp 1)) -
        Real.log (c / (Real.pi * Real.exp 1)) ≤ (d - c) / (2 * c) := by
      rw [← Real.log_div (by positivity) (by positivity),
        show ((c + d) / (2 * Real.pi * Real.exp 1)) / (c / (Real.pi * Real.exp 1)) =
          (c + d) / (2 * c) by field_simp [hc.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (c + d) / (2 * c) by positivity),
        show (c + d) / (2 * c) - 1 = (d - c) / (2 * c) by field_simp [hc.ne']; ring]
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans_eq (by field_simp [hc.ne'])
  have hst1 := hlog_step p w hp_pos hw; have hst2 := hlog_step w p hw hp_pos
  rw [add_comm w p] at hst2
  have hlog_conv : (p + w) * Real.log ((p + w) / (2 * Real.pi * Real.exp 1)) ≤
      p * Real.log (p / (Real.pi * Real.exp 1)) + w * Real.log (w / (Real.pi * Real.exp 1)) := by
    linarith
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have hdiff_2 : (p + w) * Real.log ((p + w) / (Real.pi * Real.exp 1)) -
      (p + w) * Real.log ((p + w) / (2 * Real.pi * Real.exp 1)) = (p + w) * Real.log 2 := by
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [hM_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
  set M1 := max (Real.pi * Real.sqrt a) (p + w); have hM1_ge : p + w ≤ M1 := le_max_right _ _
  have hM1_pi : M1 ≤ Real.pi :=
    max_le (by have := Real.sqrt_le_one.mpr ha1; nlinarith [Real.pi_pos]) hM_le_pi
  have hupper_pw : sinLogKernel a (p + w) ≤ Real.log (M1 / Real.sqrt 2) :=
    (sinLogKernel_monotoneOn_Ioc_zero_pi ha0 ⟨hM_pos, hM_le_pi⟩
      ⟨hM_pos.trans_le hM1_ge, hM1_pi⟩ hM1_ge).trans
      (sinLogKernel_le_log_div_sqrt_two ha0 (hM_pos.trans_le hM1_ge) hM1_pi (by
        have h2 : Real.sqrt a ≤ M1 / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos, mul_comm]; exact le_max_left _ _
        simpa [Real.sq_sqrt ha0] using pow_le_pow_left₀ (Real.sqrt_nonneg a) h2 2))
  dsimp [M1] at hupper_pw
  by_cases hM1_case : Real.pi * Real.sqrt a ≤ p + w
  · rw [max_eq_right hM1_case] at hupper_pw
    have hdiff_pw : Real.log ((p + w) / Real.sqrt 2) -
        Real.log ((p + w) / (2 * Real.pi * Real.exp 1)) =
        Real.log (Real.pi * Real.exp 1 / Real.sqrt 2) + Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity),
        ← Real.log_mul (by positivity) two_ne_zero]
      congr 1; field_simp [hM_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne',
        (Real.sqrt_pos.mpr zero_lt_two).ne']
    have h95 := log_pi_mul_exp_div_sqrt_two_lt; nlinarith
  · push Not at hM1_case
    have ha_pos : 0 < a := by
      by_contra ha_le0
      rw [le_antisymm (not_lt.mp ha_le0) ha0, Real.sqrt_zero, mul_zero] at hM1_case; linarith
    have hint_p' := integral_sinLogKernel_ge_sqrt ha_pos hp_pos.le
    have hint_w' := integral_sinLogKernel_ge_sqrt ha_pos hw.le
    rw [sub_zero] at hint_p' hint_w'; rw [max_eq_left hM1_case.le] at hupper_pw
    have hdiff_b := log_pi_mul_div_sqrt_two_sub_log_le (Real.sqrt_pos.mpr ha_pos); nlinarith

/-! ### 3. Global Composite Trapezoidal Error Bound -/

/-- Jordan sine lower bound `b ≤ sin(t / 2)` for `π b ≤ t ≤ 2π - π b`. -/
theorem sin_half_ge_of_mem_Icc_pi_mul {b t : ℝ} (hb : 0 ≤ b)
    (ht1 : Real.pi * b ≤ t) (ht2 : t ≤ 2 * Real.pi - Real.pi * b) : b ≤ Real.sin (t / 2) := by
  have hpi_b : 0 ≤ Real.pi * b := mul_nonneg Real.pi_pos.le hb
  by_cases hmid : t ≤ Real.pi
  · refine (show b ≤ (2 / Real.pi) * (t / 2) by
      rw [show (2 / Real.pi) * (t / 2) = t / Real.pi by ring, le_div_iff₀ Real.pi_pos, mul_comm]
      exact ht1).trans (Real.mul_le_sin (by linarith) (by linarith))
  · push Not at hmid; rw [← Real.sin_pi_sub (t / 2)]
    refine (show b ≤ (2 / Real.pi) * (Real.pi - t / 2) by
      rw [show (2 / Real.pi) * (Real.pi - t / 2) = (2 * Real.pi - t) / Real.pi by ring,
        le_div_iff₀ Real.pi_pos, mul_comm]
      linarith).trans (Real.mul_le_sin (by linarith) (by linarith))

private noncomputable def trapErr (a : ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) -
    ∫ x in u j..u (j + 1), sinLogKernel a x
private lemma continuousOn_sinLogKernelSecondDeriv {a c d : ℝ}
    (hpos : ∀ t ∈ Set.Icc c d, 0 < a + Real.sin (t / 2) ^ 2) :
    ContinuousOn (sinLogKernelSecondDeriv a) (Set.Icc c d) := by
  have hs : Continuous fun t : ℝ ↦ Real.sin (t / 2) :=
    Real.continuous_sin.comp (continuous_id.div_const 2)
  exact ((continuous_const.mul Real.continuous_cos).sub (hs.pow 2)).continuousOn.div
    (continuous_const.mul ((continuous_const.add (hs.pow 2)).pow 2)).continuousOn
    fun t ht ↦ by have hp := hpos t ht; positivity
private lemma trapErr_le_of_second_deriv {a δ : ℝ} (ha : 0 < a) {c d : ℝ} (hcd : c ≤ d)
    (hmesh : d - c ≤ δ) :
    ((d - c) / 2) * (sinLogKernel a c + sinLogKernel a d) - ∫ t in c..d, sinLogKernel a t ≤
      (δ ^ 2 / (48 * a)) * (d - c) := by
  have htrap := trapezoidal_sub_integral_le_of_second_deriv_le (M := 1 / (4 * a)) hcd
    (fun t _ ↦ hasDerivAt_sinLogKernel (by positivity))
    (fun t _ ↦ hasDerivAt_sinLogKernelDeriv (by positivity))
    (continuousOn_sinLogKernelSecondDeriv fun t _ ↦ by positivity)
    (fun t _ ↦ sinLogKernelSecondDeriv_le_of_pos ha)
  have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hcd) hmesh 2
  have hcube : (d - c) ^ 3 ≤ δ ^ 2 * (d - c) := by nlinarith [sub_nonneg.mpr hcd]
  have hdiv : (1 / (4 * a)) * (d - c) ^ 3 / 12 ≤ (δ ^ 2 / (48 * a)) * (d - c) := by
    rw [show (1 / (4 * a)) * (d - c) ^ 3 / 12 = (d - c) ^ 3 / (48 * a) by ring,
      show (δ ^ 2 / (48 * a)) * (d - c) = (δ ^ 2 * (d - c)) / (48 * a) by ring]
    exact div_le_div_of_nonneg_right hcube (by positivity)
  exact htrap.trans hdiv
private lemma trapErr_sum_le_of_one_le {a δ : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ)
    (_hδ_lt : δ < Real.pi / 2) {m : ℕ} (hm : 1 ≤ m) {u : ℕ → ℝ}
    (hu_mono : MonotoneOn u (Set.Icc 0 (m + 1))) (hum1 : u (m + 1) = u 1 + 2 * Real.pi)
    (hu_mesh : ∀ j ∈ Finset.Icc 1 m, u (j + 1) - u j ≤ δ) :
    ∑ j ∈ Finset.Icc 1 m, trapErr a u j ≤ 9 * δ := by
  have hsum_le : ∑ j ∈ Finset.Icc 1 m, trapErr a u j ≤
      ∑ j ∈ Finset.Icc 1 m, (δ ^ 2 / (48 * a)) * (u (j + 1) - u j) :=
    Finset.sum_le_sum fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨_, hjm⟩
      exact trapErr_le_of_second_deriv (by positivity)
        (hu_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)) (hu_mesh j hj)
  rw [← Finset.mul_sum, sum_Icc_telescope u hm, hum1] at hsum_le
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hmul : (δ ^ 2 / (48 * a)) * (u 1 + 2 * Real.pi - u 1) =
      ((Real.pi / (24 * a)) * δ) * δ := by field_simp [(by positivity : a ≠ 0)]; ring
  have hc : (Real.pi / (24 * a)) * δ ≤ 9 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  rw [hmul] at hsum_le; nlinarith [hδ.le]
private lemma trapErr_sum_le_of_large_delta {a δ : ℝ} (ha0 : 0 ≤ a) (hδ : Real.pi / 2 ≤ δ)
    {m : ℕ} (hm : 1 ≤ m) {u : ℕ → ℝ} (hu_mono : MonotoneOn u (Set.Icc 0 (m + 1)))
    (hum1 : u (m + 1) = u 1 + 2 * Real.pi) : ∑ j ∈ Finset.Icc 1 m, trapErr a u j ≤ 9 * δ := by
  dsimp [trapErr]; rw [Finset.sum_sub_distrib]
  have hpt_le : ∀ t : ℝ, sinLogKernel a t ≤ (1 / 2) * Real.log (a + 1) := fun t ↦ by
    dsimp [sinLogKernel]; rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · rw [zero_add, zero_add, Real.log_one, mul_zero]
      rcases eq_or_ne (Real.sin (t / 2)) 0 with hs0 | hsne
      · simp [hs0]
      · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (Real.log_nonpos (sq_nonneg _) (by linarith [Real.sin_sq_le_one (t / 2)]))
    · gcongr; linarith [Real.sin_sq_le_one (t / 2)]
  have hupper : ∑ j ∈ Finset.Icc 1 m,
      ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) ≤
      Real.pi * Real.log (a + 1) :=
    (Finset.sum_le_sum (g := fun j ↦ ((u (j + 1) - u j) / 2) * Real.log (a + 1)) fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨_, hjm⟩
      have hab :=
        hu_mono (a := j) (b := j + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
      nlinarith [sub_nonneg.mpr hab, hpt_le (u j), hpt_le (u (j + 1))]).trans_eq (by
      rw [← Finset.sum_mul, ← Finset.sum_div, sum_Icc_telescope u hm, hum1]; ring)
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three; have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  rw [sum_Icc_intervalIntegral (sinLogKernel a) u hm
    (fun j _ ↦ intervalIntegrable_sinLogKernel ha0 _ _), hum1]
  by_cases ha1 : 1 ≤ a
  · have hlower : Real.pi * Real.log a ≤ ∫ x in u 1..(u 1 + 2 * Real.pi), sinLogKernel a x := by
      have h1 := intervalIntegral.integral_mono_on (f := fun _ ↦ (1 / 2) * Real.log a)
        (by linarith [Real.pi_pos]) intervalIntegrable_const
        (intervalIntegrable_sinLogKernel ha0 (u 1) (u 1 + 2 * Real.pi))
        fun t _ ↦ by dsimp [sinLogKernel]; gcongr; linarith [sq_nonneg (Real.sin (t / 2))]
      rwa [intervalIntegral.integral_const, smul_eq_mul,
        show u 1 + 2 * Real.pi - u 1 = 2 * Real.pi by ring,
        show 2 * Real.pi * ((1 / 2) * Real.log a) = Real.pi * Real.log a by ring] at h1
    have hld : Real.log (a + 1) - Real.log a ≤ Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    nlinarith [mul_le_mul_of_nonneg_left hld Real.pi_pos.le, Real.pi_pos]
  · push Not at ha1
    have hlog_a1 : Real.log (a + 1) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
    have hmono_int : ∫ x in u 1..(u 1 + 2 * Real.pi), sinLogKernel 0 x ≤
        ∫ x in u 1..(u 1 + 2 * Real.pi), sinLogKernel a x := by
      refine intervalIntegral_mono_on_ae (by linarith [Real.pi_pos])
        (intervalIntegrable_sinLogKernel le_rfl _ _) (intervalIntegrable_sinLogKernel ha0 _ _) ?_
      filter_upwards [ae_not_mem_of_countable countable_sin_half_eq_zero] with x _ _
      dsimp [sinLogKernel]; rw [zero_add]; gcongr; exact le_add_of_nonneg_left ha0
    rw [intervalIntegral_sinLogKernel_shift le_rfl (u 1),
      integral_zero_two_pi_sinLogKernel_zero] at hmono_int
    nlinarith [Real.log_pos one_lt_two]
private lemma sinLogKernel_trap_le_zero_of_sq_le {a c d : ℝ} (ha0 : 0 ≤ a) (hcd : c ≤ d)
    (hsq : ∀ t ∈ Set.Icc c d, a ≤ Real.sin (t / 2) ^ 2 ∧ 0 < a + Real.sin (t / 2) ^ 2) :
    ((d - c) / 2) * (sinLogKernel a c + sinLogKernel a d) - ∫ t in c..d, sinLogKernel a t ≤ 0 :=
  trapezoidal_sub_integral_le_of_second_deriv_nonpos hcd
    (fun t ht ↦ hasDerivAt_sinLogKernel (hsq t ht).2)
    (fun t ht ↦ hasDerivAt_sinLogKernelDeriv (hsq t ht).2)
    (continuousOn_sinLogKernelSecondDeriv fun t ht ↦ (hsq t ht).2)
    (fun t ht ↦ sinLogKernelSecondDeriv_nonpos_of_sq_le ha0 (hsq t ht).1)
private lemma sum_two_windows {u : ℕ → ℝ} {m : ℕ} (hu_mono : MonotoneOn u (Set.Icc 0 (m + 1)))
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (P : ℕ → Prop)
    {L1 R1 L2 R2 : ℝ} (h1 : L1 ≤ R1) (h2 : L2 ≤ R2)
    (hw1 : ∀ j ∈ S, P j → L1 ≤ u j ∧ u (j + 1) ≤ R1)
    (hw2 : ∀ j ∈ S, ¬ P j → L2 ≤ u j ∧ u (j + 1) ≤ R2) :
    ∑ j ∈ S, (u (j + 1) - u j) ≤ (R1 - L1) + (R2 - L2) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  exact add_le_add
    (sum_sub_le_of_window hu_mono ((Finset.filter_subset _ _).trans hS) h1 fun j hj ↦
      hw1 j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
    (sum_sub_le_of_window hu_mono ((Finset.filter_subset _ _).trans hS) h2 fun j hj ↦
      hw2 j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
private lemma trapErr_sum_le_of_medium_b {a δ : ℝ} (ha0 : 0 ≤ a) (hδ0 : 0 < δ) (ha1 : a < 1)
    (hb_big : δ / Real.pi < Real.sqrt a) {m : ℕ} (hm : 1 ≤ m) {u : ℕ → ℝ}
    (hu_mono : MonotoneOn u (Set.Icc 0 (m + 1))) (hu1_ge : -Real.pi ≤ u 1)
    (hu1_lt : u 1 < Real.pi) (hum1 : u (m + 1) = u 1 + 2 * Real.pi)
    (hu_mesh : ∀ j ∈ Finset.Icc 1 m, u (j + 1) - u j ≤ δ) :
    ∑ j ∈ Finset.Icc 1 m, trapErr a u j ≤ 9 * δ := by
  set b : ℝ := Real.sqrt a; have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg a
  have hb_le1 : b ≤ 1 := Real.sqrt_le_one.mpr ha1.le; have hb_sq : b ^ 2 = a := Real.sq_sqrt ha0
  have hb_pos : 0 < b := lt_trans (div_pos hδ0 Real.pi_pos) hb_big
  have ha_pos : 0 < a := hb_sq ▸ sq_pos_of_pos hb_pos
  have hu_le : ∀ {p q : ℕ}, p ≤ q → q ≤ m + 1 → u p ≤ u q :=
    fun hp hq ↦ hu_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hq⟩ hp
  have hstep_nn : ∀ j ∈ Finset.Icc 1 m, 0 ≤ u (j + 1) - u j := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨_, hjm⟩; exact sub_nonneg.mpr (hu_le (by omega) (by omega))
  let isGood : ℕ → Prop := fun j ↦ (-Real.pi ≤ u j ∧ u (j + 1) ≤ -Real.pi * b) ∨
    (Real.pi * b ≤ u j ∧ u (j + 1) ≤ 2 * Real.pi - Real.pi * b) ∨
    (2 * Real.pi + Real.pi * b ≤ u j ∧ u (j + 1) ≤ 3 * Real.pi)
  classical
  have hgood_bound : ∀ j ∈ Finset.Icc 1 m, isGood j → trapErr a u j ≤ 0 := fun j hj hgood ↦ by
    refine sinLogKernel_trap_le_zero_of_sq_le ha0 (sub_nonneg.mp (hstep_nn j hj)) fun t ht ↦ ?_
    refine ⟨?_, by positivity⟩; rw [← hb_sq]
    rcases hgood with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · rw [show Real.sin (t / 2) = -Real.sin ((-t) / 2) by
        rw [neg_div, Real.sin_neg]; ring, neg_sq]
      exact pow_le_pow_left₀ hb_nonneg (sin_half_ge_of_mem_Icc_pi_mul hb_nonneg
        (by linarith [ht.2]) (by nlinarith [ht.1, Real.pi_pos])) 2
    · exact pow_le_pow_left₀ hb_nonneg
        (sin_half_ge_of_mem_Icc_pi_mul hb_nonneg (hlo.trans ht.1) (ht.2.trans hhi)) 2
    · rw [show Real.sin (t / 2) = -Real.sin ((t - 2 * Real.pi) / 2) by
        rw [show t / 2 = (t - 2 * Real.pi) / 2 + Real.pi by ring, Real.sin_add_pi], neg_sq]
      exact pow_le_pow_left₀ hb_nonneg (sin_half_ge_of_mem_Icc_pi_mul hb_nonneg
        (by linarith [ht.1]) (by nlinarith [ht.2, Real.pi_pos])) 2
  have hbad_len : ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ ¬ isGood j), (u (j + 1) - u j) ≤
      8 * Real.pi * b := by
    by_cases hb_half : 1 / 2 ≤ b
    · have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun j ↦ ¬ isGood j) (Finset.Icc 1 m)) fun j hj _ ↦ hstep_nn j hj
      rw [sum_Icc_telescope u hm, hum1] at hsub_le; nlinarith [Real.pi_pos]
    · push Not at hb_half
      have hδ_lt_pib : δ < Real.pi * b := by rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at hb_big
      have hpart : ∀ j ∈ (Finset.Icc 1 m).filter (fun j ↦ ¬ isGood j),
          (-Real.pi * b - δ ≤ u j ∧ u (j + 1) ≤ Real.pi * b + δ) ∨
          (2 * Real.pi - Real.pi * b - δ ≤ u j ∧ u (j + 1) ≤ 2 * Real.pi + Real.pi * b + δ) := by
        intro j hj; rcases Finset.mem_filter.mp hj with ⟨hj_icc, hng⟩
        rcases Finset.mem_Icc.mp hj_icc with ⟨hj1, hjm⟩
        have hmesh_j := hu_mesh j hj_icc; have hu1_uj := hu_le hj1 (by omega)
        have huj1_um1 := hu_le (p := j + 1) (q := m + 1) (by omega) le_rfl
        dsimp [isGood] at hng; push Not at hng; rcases hng with ⟨h0, h1, h2⟩
        have hlo0 : -Real.pi * b < u (j + 1) := h0 (by linarith)
        have hhi2 : u j < 2 * Real.pi + Real.pi * b := by
          by_contra hge; push Not at hge; linarith [h2 hge, hum1, hu1_lt]
        by_cases hlt : u j < Real.pi * b
        · exact Or.inl ⟨by linarith, by linarith⟩
        · push Not at hlt; exact Or.inr ⟨by linarith [h1 hlt], by linarith⟩
      have hsum_w := sum_two_windows hu_mono
        (Finset.filter_subset (fun j ↦ ¬ isGood j) (Finset.Icc 1 m))
        (fun j : ℕ ↦ u (j + 1) ≤ Real.pi * b + δ)
        (by nlinarith [Real.pi_pos, hb_pos]) (by nlinarith [Real.pi_pos, hb_pos])
        (fun j hj hle ↦ (hpart j hj).resolve_right fun h1 ↦ by
          have := hstep_nn j (Finset.mem_filter.mp hj).1; nlinarith [Real.pi_pos])
        (fun j hj hnle ↦ (hpart j hj).resolve_left fun h0 ↦ hnle h0.2)
      linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) isGood]
  have hgood_sum := Finset.sum_nonpos fun j hj ↦
    hgood_bound j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  have hbad_sum : ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ ¬ isGood j), trapErr a u j ≤
      (δ ^ 2 / (48 * a)) * (8 * Real.pi * b) :=
    (Finset.sum_le_sum fun j hj ↦
      trapErr_le_of_second_deriv ha_pos (sub_nonneg.mp (hstep_nn j (Finset.mem_filter.mp hj).1))
        (hu_mesh j (Finset.mem_filter.mp hj).1)).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hbad_len (by positivity)))
  have heq_const : (δ ^ 2 / (48 * a)) * (8 * Real.pi * b) = (Real.pi / 6) * (δ / b) * δ := by
    rw [← hb_sq]; field_simp [hb_pos.ne']; ring
  have hdb : δ / b < Real.pi := by
    rw [div_lt_iff₀ Real.pi_pos] at hb_big; rw [div_lt_iff₀ hb_pos]; linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hprod : (Real.pi / 6) * (δ / b) ≤ 9 := by nlinarith [Real.pi_pos]
  rw [heq_const] at hbad_sum; nlinarith [hδ0.le]
private lemma trapErr_sum_le_of_small_b {a δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hδ0 : 0 < δ)
    (hδ_lt : δ < Real.pi / 2) (hb_small : Real.sqrt a ≤ δ / Real.pi) {m : ℕ} (_hm : 1 ≤ m)
    {u : ℕ → ℝ} (hu_mono : MonotoneOn u (Set.Icc 0 (m + 1))) (hu1_ge : -Real.pi ≤ u 1)
    (hu1_lt : u 1 < Real.pi) (hum1 : u (m + 1) = u 1 + 2 * Real.pi)
    (hu_mesh : ∀ j ∈ Finset.Icc 1 m, u (j + 1) - u j ≤ δ)
    (hno_zero : ∀ j ∈ Finset.Icc 0 (m + 1), a = 0 → Real.sin (u j / 2) ≠ 0) :
    ∑ j ∈ Finset.Icc 1 m, trapErr a u j ≤ 9 * δ := by
  set b : ℝ := Real.sqrt a; have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg a
  have hb_sq : b ^ 2 = a := Real.sq_sqrt ha0
  have hpi_b_le_δ : Real.pi * b ≤ δ := by linarith [(le_div_iff₀ Real.pi_pos).mp hb_small]
  have hu_le : ∀ {p q : ℕ}, p ≤ q → q ≤ m + 1 → u p ≤ u q :=
    fun hp hq ↦ hu_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hq⟩ hp
  let x : ℕ → ℝ := fun j ↦ if u j < Real.pi then u j else u j - 2 * Real.pi
  let y : ℕ → ℝ := fun j ↦ if u j < Real.pi then u (j + 1) else u (j + 1) - 2 * Real.pi
  have hterm_eq : ∀ j ∈ Finset.Icc 1 m, trapErr a u j =
      ((y j - x j) / 2) * (sinLogKernel a (x j) + sinLogKernel a (y j)) -
        ∫ t in x j..y j, sinLogKernel a t := fun j _ ↦ by
    dsimp [trapErr, x, y]; split_ifs with hlt
    · rfl
    · have hc := intervalIntegral.integral_comp_sub_right (fun t ↦ sinLogKernel a t) (2 * Real.pi)
        (a := u j) (b := u (j + 1))
      have hcongr : ∫ t in u j..u (j + 1), sinLogKernel a (t - 2 * Real.pi) =
          ∫ t in u j..u (j + 1), sinLogKernel a t :=
        intervalIntegral.integral_congr fun t _ ↦ sinLogKernel_sub_two_pi a t
      rw [sinLogKernel_sub_two_pi, sinLogKernel_sub_two_pi, ← hc, hcongr]; ring
  have hxy_len : ∀ j ∈ Finset.Icc 1 m, y j - x j = u (j + 1) - u j := fun j _ ↦ by
    dsimp [x, y]; split_ifs <;> ring
  have hxy_le : ∀ j ∈ Finset.Icc 1 m, x j ≤ y j ∧ y j - x j ≤ δ := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨_, hjm⟩
    exact ⟨by dsimp [x, y]; have := hu_le (p := j) (q := j + 1) (by omega) (by omega)
              split_ifs <;> linarith, by rw [hxy_len j hj]; exact hu_mesh j hj⟩
  have hx_bounds : ∀ j ∈ Finset.Icc 1 m, -Real.pi ≤ x j ∧ x j < Real.pi := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩; dsimp [x]; split_ifs with hlt
    · exact ⟨hu1_ge.trans (hu_le hj1 (by omega)), hlt⟩
    · have hum := hu_le (p := j) (q := m + 1) (by omega) le_rfl
      exact ⟨by linarith, by linarith [hum1, hu1_lt]⟩
  let isGood : ℕ → Prop := fun j ↦ (δ ≤ x j) ∨ (y j ≤ -δ); classical
  have hgood_le : ∀ j ∈ Finset.Icc 1 m, isGood j →
      ((y j - x j) / 2) * (sinLogKernel a (x j) + sinLogKernel a (y j)) -
        ∫ t in x j..y j, sinLogKernel a t ≤ 0 := fun j hj hgood ↦ by
    have ⟨hab, hlen⟩ := hxy_le j hj; have ⟨hxpi, hxlt⟩ := hx_bounds j hj
    refine sinLogKernel_trap_le_zero_of_sq_le ha0 hab fun t ht ↦ ?_
    have hsin_ge : b ≤ |Real.sin (t / 2)| := by
      rcases hgood with hpos_x | hneg_y
      · exact (sin_half_ge_of_mem_Icc_pi_mul hb_nonneg (hpi_b_le_δ.trans (hpos_x.trans ht.1))
          (by linarith [ht.2, hxlt, hlen, hδ_lt])).trans (le_abs_self _)
      · rw [show Real.sin (t / 2) = -Real.sin ((t + 2 * Real.pi) / 2) by
          rw [show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring, Real.sin_add_pi]; ring,
          abs_neg]
        exact (sin_half_ge_of_mem_Icc_pi_mul hb_nonneg
          (by linarith [hxpi, ht.1, hpi_b_le_δ, hδ_lt])
          (by linarith [ht.2, hneg_y, hpi_b_le_δ])).trans (le_abs_self _)
    refine ⟨by simpa [hb_sq, sq_abs] using pow_le_pow_left₀ hb_nonneg hsin_ge 2, ?_⟩
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · have hne : Real.sin (t / 2) ≠ 0 := by
        rcases hgood with hpos_x | hneg_y
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hpos_x, hδ0])
            (by linarith [ht.2, hxlt, hlen, hδ_lt])).ne'
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2, hneg_y, hδ0])
            (by linarith [hxpi, ht.1])).ne
      linarith [sq_pos_of_ne_zero hne]
    · linarith [sq_nonneg (Real.sin (t / 2))]
  let B_bad := (Finset.Icc 1 m).filter (fun j ↦ ¬ isGood j)
  have hbad_bound : ∀ j ∈ B_bad,
      ((y j - x j) / 2) * (sinLogKernel a (x j) + sinLogKernel a (y j)) -
        ∫ t in x j..y j, sinLogKernel a t ≤
      (9 / 5) * (y j - x j) + (6 / 5) * (if x j < 0 ∧ 0 < y j then y j - x j else 0) := by
    intro j hj; rcases Finset.mem_filter.mp hj with ⟨hj_icc, hng⟩
    rcases Finset.mem_Icc.mp hj_icc with ⟨hj1, hjm⟩; have ⟨hab, _⟩ := hxy_le j hj_icc
    dsimp [isGood] at hng; push Not at hng
    have hnn : 0 ≤ (6 / 5 : ℝ) * (if x j < 0 ∧ 0 < y j then y j - x j else 0) := by
      split_ifs <;> linarith [sub_nonneg.mpr hab]
    by_cases hx0 : 0 ≤ x j
    · have hpos_x : 0 < a ∨ 0 < x j := by
        rcases eq_or_lt_of_le ha0 with rfl | ha_pos
        · right; refine lt_of_le_of_ne hx0 fun hx_eq ↦
            hno_zero j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) rfl ?_
          dsimp [x] at hx_eq; split_ifs at hx_eq
          · rw [← hx_eq, zero_div, Real.sin_zero]
          · rw [show u j = 2 * Real.pi by linarith]; simp
        · exact Or.inl ha_pos
      linarith [trapezoidal_sinLogKernel_le_of_subset_Ioc_zero_pi ha0 hpos_x hx0 hab
        (by linarith [hng.1])]
    · push Not at hx0; by_cases hy0 : y j ≤ 0
      · have hpos_y : 0 < a ∨ y j < 0 := by
          rcases eq_or_lt_of_le ha0 with rfl | ha_pos
          · right; refine lt_of_le_of_ne hy0 fun hy_eq ↦
              hno_zero (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) rfl ?_
            dsimp [y] at hy_eq; split_ifs at hy_eq
            · rw [hy_eq, zero_div, Real.sin_zero]
            · rw [show u (j + 1) = 2 * Real.pi by linarith]; simp
          · exact Or.inl ha_pos
        linarith [trapezoidal_sinLogKernel_le_of_subset_Ico_neg_pi_zero ha0 hpos_y
          (by linarith [hng.2]) hab hy0]
      · push Not at hy0; simp only [hx0, hy0, and_self, ↓reduceIte]
        linarith [trapezoidal_sinLogKernel_le_of_straddling_zero ha0 ha1 hx0 hy0 (by linarith)]
  have hlen_bad : ∑ j ∈ B_bad, (y j - x j) ≤ 4 * δ := by
    rw [Finset.sum_congr rfl fun j hj ↦ hxy_len j (Finset.mem_filter.mp hj).1]
    let L1 := min (max (u 1) (-2 * δ)) (2 * δ)
    let R2 := max (min (u 1 + 2 * Real.pi) (2 * Real.pi + 2 * δ)) (2 * Real.pi - 2 * δ)
    have hsum_w := sum_two_windows hu_mono
      (Finset.filter_subset (fun j ↦ ¬ isGood j) (Finset.Icc 1 m))
      (P := fun j : ℕ ↦ u j < Real.pi) (L1 := L1) (R1 := 2 * δ)
      (L2 := 2 * Real.pi - 2 * δ) (R2 := R2)
      (min_le_right _ _) (le_max_right _ _) (fun j hj (hlt : u j < Real.pi) ↦ by
        rcases Finset.mem_filter.mp hj with ⟨hj_icc, hng⟩
        rcases Finset.mem_Icc.mp hj_icc with ⟨hj1, _⟩; dsimp only [isGood, x, y] at hng
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn] at hng; push Not at hng
        exact ⟨(min_le_left _ _).trans
          (max_le (hu_le hj1 (by omega)) (by linarith [hu_mesh j hj_icc])),
          by linarith [hng.1, hu_mesh j hj_icc]⟩) (fun j hj (hnlt : ¬ u j < Real.pi) ↦ by
        rcases Finset.mem_filter.mp hj with ⟨hj_icc, hng⟩
        rcases Finset.mem_Icc.mp hj_icc with ⟨_, hjm⟩; dsimp only [isGood, x, y] at hng
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnlt,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp hnlt] at hng; push Not at hng
        have hum := hu_le (p := j + 1) (q := m + 1) (by omega) le_rfl
        exact ⟨by linarith [hu_mesh j hj_icc],
          (le_min (by linarith [hum1]) (by linarith [hng.1, hu_mesh j hj_icc])).trans
            (le_max_left _ _)⟩)
    have hLR : (2 * δ - L1) + (R2 - (2 * Real.pi - 2 * δ)) ≤ 4 * δ := by
      dsimp [L1, R2]; rcases le_total (u 1) (-2 * δ) with hle1 | hge1
      · rw [max_eq_right hle1, min_eq_left (by linarith), min_eq_left (by linarith),
          max_eq_right (by linarith)]; linarith
      · rcases le_total (u 1) (2 * δ) with hle2 | hge2
        · rw [max_eq_left hge1, min_eq_left hle2, min_eq_left (by linarith),
            max_eq_left (by linarith)]; linarith
        · rw [max_eq_left (by linarith), min_eq_right hge2, min_eq_right (by linarith),
            max_eq_left (by linarith)]; linarith
    linarith
  have hlen_str : ∑ j ∈ B_bad, (if x j < 0 ∧ 0 < y j then y j - x j else 0) ≤ δ := by
    rw [← Finset.sum_filter (s := B_bad) (p := fun j ↦ x j < 0 ∧ 0 < y j)]
    by_cases hemp : (B_bad.filter (fun j ↦ x j < 0 ∧ 0 < y j)).Nonempty
    · have hcard1 : (B_bad.filter (fun j ↦ x j < 0 ∧ 0 < y j)).card ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb; by_contra hne
        wlog hlt_ab : a < b generalizing a b
        · exact @this b hb a ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt_ab) (Ne.symm hne))
        rcases Finset.mem_filter.mp ha with ⟨haB, hxa, hya⟩
        rcases Finset.mem_filter.mp hb with ⟨hbB, hxb, hyb⟩
        have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp haB).1).1
        have hbm := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbB).1).2
        have hua1_le_ub := hu_le (p := a + 1) (q := b) (by omega) (by omega)
        have hu1_le_ua := hu_le ha1 (by omega)
        have hub1_um1 := hu_le (p := b + 1) (q := m + 1) (by omega) le_rfl
        dsimp only [x, y] at hxa hya hxb hyb; split_ifs at hxa hya hxb hyb <;> linarith
      obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard1 (Finset.card_pos.mpr hemp))
      rw [hj0_eq, Finset.sum_singleton]
      exact (hxy_le j0 (Finset.mem_filter.mp (Finset.mem_filter.mp
        (hj0_eq ▸ Finset.mem_singleton_self j0)).1).1).2
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Finset.sum_empty]; exact hδ0.le
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) isGood]
  have hgood_sum := Finset.sum_nonpos fun j hj ↦
    hgood_le j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  have hbad_sum : ∑ j ∈ B_bad,
      (((y j - x j) / 2) * (sinLogKernel a (x j) + sinLogKernel a (y j)) -
        ∫ t in x j..y j, sinLogKernel a t) ≤ (9 / 5) * (4 * δ) + (6 / 5) * δ := by
    have h1 := (Finset.sum_le_sum hbad_bound).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    linarith
  change _ + ∑ j ∈ B_bad, _ ≤ _; linarith

/-- Full-circle composite trapezoidal remainder bound for `sinLogKernel a`: over any monotone
periodic partition `u` with `u 1 ∈ [-π, π)`, `u (m + 1) = u 1 + 2π`, and mesh `≤ δ`, the total
trapezoidal excess over `∫ t in u j..u (j + 1), sinLogKernel a t` is at most `9 δ`. -/
theorem trapErr_sum_le {a δ : ℝ} (ha0 : 0 ≤ a) (hδ0 : 0 < δ) {m : ℕ} (hm : 1 ≤ m)
    {u : ℕ → ℝ} (hu_mono : MonotoneOn u (Set.Icc 0 (m + 1)))
    (hu1_ge : -Real.pi ≤ u 1) (hu1_lt : u 1 < Real.pi) (hum1 : u (m + 1) = u 1 + 2 * Real.pi)
    (hu_mesh : ∀ j ∈ Finset.Icc 1 m, u (j + 1) - u j ≤ δ)
    (hno_zero : ∀ j ∈ Finset.Icc 0 (m + 1), a = 0 → Real.sin (u j / 2) ≠ 0) :
    ∑ j ∈ Finset.Icc 1 m,
        ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) ≤
      (∑ j ∈ Finset.Icc 1 m, ∫ x in u j..u (j + 1), sinLogKernel a x) + 9 * δ := by
  suffices hsub : ∑ j ∈ Finset.Icc 1 m, trapErr a u j ≤ 9 * δ by
    dsimp [trapErr] at hsub
    linarith [Finset.sum_sub_distrib (s := Finset.Icc 1 m)
      (f := fun j ↦ ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))))
      (g := fun j ↦ ∫ x in u j..u (j + 1), sinLogKernel a x)]
  by_cases hδ_big : Real.pi / 2 ≤ δ
  · exact trapErr_sum_le_of_large_delta ha0 hδ_big hm hu_mono hum1
  · push Not at hδ_big; by_cases ha1 : 1 ≤ a
    · exact trapErr_sum_le_of_one_le ha1 hδ0 hδ_big hm hu_mono hum1 hu_mesh
    · push Not at ha1; by_cases hb_big : δ / Real.pi < Real.sqrt a
      · exact trapErr_sum_le_of_medium_b ha0 hδ0 ha1 hb_big hm hu_mono
          hu1_ge hu1_lt hum1 hu_mesh
      · push Not at hb_big
        exact trapErr_sum_le_of_small_b ha0 ha1.le hδ0 hδ_big hb_big hm hu_mono
          hu1_ge hu1_lt hum1 hu_mesh hno_zero

end Papers.arxiv_1406_2233
