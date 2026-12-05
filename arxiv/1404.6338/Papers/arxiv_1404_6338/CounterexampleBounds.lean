module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Pleshakov, "One Counterexample of
   Comonotone Approximation of $2\pi$-periodic Function on Trigonometric Polynomials",
   arXiv:1404.6338 (v1), https://arxiv.org/abs/1404.6338. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_6338.TroughConstruction

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexample Function $g_b$, Polynomial $Q_b$, and Quantitative Estimates (14)–(20)

This module constructs Pleshakov's counterexample function `g_b` (`counterexampleFun`, eq. (14))
and its companion trigonometric polynomial `Q_b` (`counterexamplePoly`, eq. (15)), and proves all
analytic, shape-preserving, and uniform estimates (16)–(20) together with the uniform
$b$-independent bound on `‖Q_b^{(k+1)}‖`:

* **Periodicity, smoothness, and degree**: `g_b` and `Q_b` are $2\pi$-periodic and $C^\infty$, and
  `Q_b ∈ 𝕋_{2N + s - 1}`.
* **Flatness near `0` (eq. (16))**: `g_b(x) = 0` for `x ∈ [-b, b]`.
* **Comonotonicity (eq. (17))**: `g_b ∈ C^{(5)} ∩ △^{(1)}(Y)`.
* **Uniform derivative and value bounds (eq. (18))**: `‖g_b'‖ < M̃` and `‖g_b‖ < 1`.
* **Approximation by `Q_b` (eq. (19))**: `g_b'(x) = Q_b'(x)` for `M̄ b ≤ |x| ≤ π`,
  `‖g_b' - Q_b'‖ ≤ M̃ ((M̄ - 1)b / 2) ((M̄ + 1)b / 2) (M̄ b / 2) ≤ M̃ M̄^3 b^3 / 8`, and
  `‖g_b - Q_b‖ ≤ M̄ b ‖g_b' - Q_b'‖ ≤ M̃ M̄^4 b^4 / 8`.
* **Second derivative at `0` (eq. (20))**:
  `Q_b''(0) = -(1 / 2) sin^2(b / 2) (Π_*(0) / M) (1 / π) J_N(d^*) < -(1 / (2 π^2)) (m m̃ / M) b^2`.
* **Uniform higher-derivative bound**: `∃ M_k > 0` independent of `b` with `‖Q_b^{(k+1)}‖ < M_k`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Real

namespace Papers.arxiv_1404_6338

private lemma two_pi_pos_cb : 0 < 2 * Real.pi := by positivity

private lemma neg_pi_le_pi_cb : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

/-! ### 1. Definitions of `g_b` and `Q_b` (Equations (14)–(15)) -/

section CounterexampleDefs

/-- Three-sine factor `q_b(x) = sin((x - b) / 2) * sin((x + b) / 2) * sin(x / 2)`. -/
def counterexampleKernelFactor (b x : ℝ) : ℝ :=
  Real.sin ((x - b) / 2) * Real.sin ((x + b) / 2) * Real.sin (x / 2)

/-- Definitional formula for `counterexampleKernelFactor`. -/
theorem counterexampleKernelFactor_def (b x : ℝ) :
    counterexampleKernelFactor b x =
      Real.sin ((x - b) / 2) * Real.sin ((x + b) / 2) * Real.sin (x / 2) :=
  rfl

/-- Integrand `g_b'(t)` defining the counterexample function `g_b` in eq. (14). -/
def counterexampleIntegrand (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b t : ℝ) : ℝ :=
  (1 / Real.pi) * (counterexampleKernelFactor b t * balancedCutoffFun s i₀ y b t *
    (prodSinHalfPunctured s i₀ y t / gridPuncturedMax s i₀ y) *
    (gridAlpha s i₀ y b * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
     (1 - gridAlpha s i₀ y b) *
       jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)))

/-- Definitional formula for `counterexampleIntegrand`. -/
theorem counterexampleIntegrand_def (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b t : ℝ) :
    counterexampleIntegrand s i₀ y b t =
      (1 / Real.pi) * (counterexampleKernelFactor b t * balancedCutoffFun s i₀ y b t *
        (prodSinHalfPunctured s i₀ y t / gridPuncturedMax s i₀ y) *
        (gridAlpha s i₀ y b *
          jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
         (1 - gridAlpha s i₀ y b) *
          jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y))) :=
  rfl

/-- Integrand `Q_b'(t)` defining the companion trigonometric polynomial `Q_b` in eq. (15). -/
def counterexamplePolyIntegrand (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b t : ℝ) : ℝ :=
  (1 / Real.pi) * (counterexampleKernelFactor b t *
    (prodSinHalfPunctured s i₀ y t / gridPuncturedMax s i₀ y) *
    (gridAlpha s i₀ y b * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
     (1 - gridAlpha s i₀ y b) *
       jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)))

/-- Counterexample function `g_b(x)` (eq. (14)). -/
def counterexampleFun (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, counterexampleIntegrand s i₀ y b t

/-- Companion trigonometric polynomial `Q_b(x)` (eq. (15)). -/
def counterexamplePoly (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, counterexamplePolyIntegrand s i₀ y b t

/-- Definitional formula for `counterexampleFun`. -/
theorem counterexampleFun_def (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b x : ℝ) :
    counterexampleFun s i₀ y b x =
      (1 / Real.pi) * (∫ t in (0 : ℝ)..x,
        counterexampleKernelFactor b t * balancedCutoffFun s i₀ y b t *
          (prodSinHalfPunctured s i₀ y t / gridPuncturedMax s i₀ y) *
          (gridAlpha s i₀ y b *
            jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
           (1 - gridAlpha s i₀ y b) *
            jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y))) := by
  simp only [counterexampleFun, counterexampleIntegrand, intervalIntegral.integral_const_mul]

/-- Definitional formula for `counterexamplePoly`. -/
theorem counterexamplePoly_def (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b x : ℝ) :
    counterexamplePoly s i₀ y b x =
      (1 / Real.pi) * (∫ t in (0 : ℝ)..x,
        counterexampleKernelFactor b t *
          (prodSinHalfPunctured s i₀ y t / gridPuncturedMax s i₀ y) *
          (gridAlpha s i₀ y b *
            jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
           (1 - gridAlpha s i₀ y b) *
            jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y))) := by
  simp only [counterexamplePoly, counterexamplePolyIntegrand, intervalIntegral.integral_const_mul]

/-- Identification of `counterexamplePolyIntegrand` with `(1 / (π M)) * troughIntegrand`. -/
theorem counterexamplePolyIntegrand_eq {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (b t : ℝ) :
    counterexamplePolyIntegrand s i₀ y b t =
      (1 / (Real.pi * gridPuncturedMax s i₀ y)) *
        troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t := by
  simp only [counterexamplePolyIntegrand, counterexampleKernelFactor, troughIntegrand_def,
    prodSinHalf_eq_punctured_mul_sin_half hy t]
  ring

/-- Factorization
`counterexampleIntegrand s i₀ y b t = K_b(t) * counterexamplePolyIntegrand s i₀ y b t`. -/
theorem counterexampleIntegrand_eq {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (_hy : IsNormalizedGrid s i₀ y) (b t : ℝ) :
    counterexampleIntegrand s i₀ y b t =
      balancedCutoffFun s i₀ y b t * counterexamplePolyIntegrand s i₀ y b t := by
  simp only [counterexampleIntegrand, counterexamplePolyIntegrand]
  ring

end CounterexampleDefs

/-! ### 2. Periodicity, Smoothness, and Degree of `g_b` and `Q_b` -/

section SmoothnessAndPeriodicity

private lemma counterexampleKernelFactor_contDiff (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (counterexampleKernelFactor b) := by
  unfold counterexampleKernelFactor
  exact ((Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)).mul
    (Real.contDiff_sin.comp ((contDiff_id.add contDiff_const).div_const 2))).mul
    (Real.contDiff_sin.comp (contDiff_id.div_const 2))

/-- Smoothness (`C^∞`) of `counterexamplePolyIntegrand`. -/
theorem counterexamplePolyIntegrand_contDiff (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (counterexamplePolyIntegrand s i₀ y b) := by
  unfold counterexamplePolyIntegrand
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ prodSinHalfPunctured s i₀ y t / gridPuncturedMax s i₀ y) :=
    (prodSinHalfPunctured_contDiff s i₀ y).div_const _
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦
      gridAlpha s i₀ y b * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
      (1 - gridAlpha s i₀ y b) *
        jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) :=
    (contDiff_const.mul ((contDiff_jacksonKernel _).comp (contDiff_id.sub contDiff_const))).add
      (contDiff_const.mul ((contDiff_jacksonKernel _).comp (contDiff_id.add contDiff_const)))
  exact contDiff_const.mul (((counterexampleKernelFactor_contDiff b).mul h1).mul h2)

/-- Smoothness (`C^∞`) of `counterexampleIntegrand`. -/
theorem counterexampleIntegrand_contDiff {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    ContDiff ℝ (⊤ : ℕ∞) (counterexampleIntegrand s i₀ y b) := by
  have heq : counterexampleIntegrand s i₀ y b =
      fun t ↦ balancedCutoffFun s i₀ y b t * counterexamplePolyIntegrand s i₀ y b t :=
    funext (counterexampleIntegrand_eq hy b)
  rw [heq]
  exact (balancedCutoffFun_contDiff hy hb_pos hb_lt).mul
    (counterexamplePolyIntegrand_contDiff s i₀ y b)

/-- Periodicity (`2π`) of `counterexamplePolyIntegrand`. -/
theorem counterexamplePolyIntegrand_periodic {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (b : ℝ) :
    Function.Periodic (counterexamplePolyIntegrand s i₀ y b) (2 * Real.pi) := by
  intro t
  rw [counterexamplePolyIntegrand_eq hy b (t + 2 * Real.pi),
    counterexamplePolyIntegrand_eq hy b t, troughIntegrand_periodic s i₀ y b _ t]

/-- Periodicity (`2π`) of `counterexampleIntegrand`. -/
theorem counterexampleIntegrand_periodic {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (b : ℝ) :
    Function.Periodic (counterexampleIntegrand s i₀ y b) (2 * Real.pi) := by
  intro t
  rw [counterexampleIntegrand_eq hy b (t + 2 * Real.pi), counterexampleIntegrand_eq hy b t,
    balancedCutoffFun_periodic s i₀ y b t, counterexamplePolyIntegrand_periodic hy b t]

private lemma periodic_antideriv_of_integral_two_pi_eq_zero {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f)
    (hint : ∫ t in (0 : ℝ)..(2 * Real.pi), f t = 0) :
    Function.Periodic (fun x ↦ ∫ t in (0 : ℝ)..x, f t) (2 * Real.pi) := by
  intro x
  dsimp only
  have hi1 : IntervalIntegrable f volume 0 x := hcont.intervalIntegrable 0 x
  have hi2 : IntervalIntegrable f volume x (x + 2 * Real.pi) :=
    hcont.intervalIntegrable x (x + 2 * Real.pi)
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hshift : ∫ t in x..(x + 2 * Real.pi), f t = ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
    simpa [zero_add] using hper.intervalIntegral_add_eq x 0
  rw [← hadj, hshift, hint, add_zero]

private lemma integral_troughIntegrand_gridAlpha_eq_zero {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t = 0 := by
  have hqr := integral_troughIntegrand_one_pos hy hb_pos hb_lt
  have hql := integral_troughIntegrand_zero_neg hy hb_pos hb_lt
  exact integral_troughIntegrand_gridAlpha s i₀ y b (sub_ne_zero.mpr (hql.trans hqr).ne')

/-- Periodicity (`2π`) of `counterexamplePoly`. -/
theorem counterexamplePoly_periodic {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    Function.Periodic (counterexamplePoly s i₀ y b) (2 * Real.pi) := by
  refine periodic_antideriv_of_integral_two_pi_eq_zero (counterexamplePolyIntegrand_periodic hy b)
    (counterexamplePolyIntegrand_contDiff s i₀ y b).continuous ?_
  have heq : counterexamplePolyIntegrand s i₀ y b = fun t ↦
      (1 / (Real.pi * gridPuncturedMax s i₀ y)) *
        troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t :=
    funext (counterexamplePolyIntegrand_eq hy b)
  rw [heq, intervalIntegral.integral_const_mul,
    integral_troughIntegrand_gridAlpha_eq_zero hy hb_pos hb_lt, mul_zero]

/-- Periodicity (`2π`) of `counterexampleFun`. -/
theorem counterexampleFun_periodic {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    Function.Periodic (counterexampleFun s i₀ y b) (2 * Real.pi) := by
  refine periodic_antideriv_of_integral_two_pi_eq_zero (counterexampleIntegrand_periodic hy b)
    (counterexampleIntegrand_contDiff hy hb_pos hb_lt).continuous ?_
  have heq : counterexampleIntegrand s i₀ y b = fun t ↦
      (1 / (Real.pi * gridPuncturedMax s i₀ y)) *
        (balancedCutoffFun s i₀ y b t * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t) := by
    ext t
    rw [counterexampleIntegrand_eq hy b t, counterexamplePolyIntegrand_eq hy b t]
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    integral_balancedCutoffFun_eq_zero hy hb_pos hb_lt, mul_zero]

/-- Derivative formula `deriv (counterexampleFun s i₀ y b) = counterexampleIntegrand s i₀ y b`. -/
theorem deriv_counterexampleFun {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    deriv (counterexampleFun s i₀ y b) = counterexampleIntegrand s i₀ y b := by
  ext x
  have hcont := (counterexampleIntegrand_contDiff hy hb_pos hb_lt).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).deriv

/-- Derivative formula
`deriv (counterexamplePoly s i₀ y b) = counterexamplePolyIntegrand s i₀ y b`. -/
theorem deriv_counterexamplePoly (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) :
    deriv (counterexamplePoly s i₀ y b) = counterexamplePolyIntegrand s i₀ y b := by
  ext x
  have hcont := (counterexamplePolyIntegrand_contDiff s i₀ y b).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).deriv

/-- Smoothness (`C^∞`) of `counterexampleFun` (and hence `C^{(5)}`, first half of eq. (17)). -/
theorem counterexampleFun_contDiff {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    ContDiff ℝ (⊤ : ℕ∞) (counterexampleFun s i₀ y b) := by
  rw [contDiff_infty_iff_deriv]
  have hcont := (counterexampleIntegrand_contDiff hy hb_pos hb_lt).continuous
  refine ⟨fun x ↦ (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).differentiableAt,
    ?_⟩
  rw [deriv_counterexampleFun hy hb_pos hb_lt]
  exact counterexampleIntegrand_contDiff hy hb_pos hb_lt

/-- Smoothness (`C^∞`) of `counterexamplePoly`. -/
theorem counterexamplePoly_contDiff (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (counterexamplePoly s i₀ y b) := by
  rw [contDiff_infty_iff_deriv]
  have hcont := (counterexamplePolyIntegrand_contDiff s i₀ y b).continuous
  refine ⟨fun x ↦ (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).differentiableAt,
    ?_⟩
  rw [deriv_counterexamplePoly]
  exact counterexamplePolyIntegrand_contDiff s i₀ y b

/-- Degree membership `Q_b ∈ 𝕋_{2N + s - 1}`. -/
theorem isTrigPoly_counterexamplePoly {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    IsTrigPoly (2 * gridJacksonDegree s i₀ y + s - 1) (counterexamplePoly s i₀ y b) := by
  have hint0 := integral_troughIntegrand_gridAlpha_eq_zero hy hb_pos hb_lt
  have hpoly := (isTrigPoly_troughAntideriv hy b (gridAlpha s i₀ y b) hint0).smul
    (1 / gridPuncturedMax s i₀ y)
  have heq : (fun x : ℝ ↦ (1 / gridPuncturedMax s i₀ y) *
      ((1 / Real.pi) * ∫ t in (0 : ℝ)..x, troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t)) =
      counterexamplePoly s i₀ y b := by
    ext x
    dsimp only [counterexamplePoly]
    have hfn : counterexamplePolyIntegrand s i₀ y b = fun t ↦
        (1 / gridPuncturedMax s i₀ y) *
          ((1 / Real.pi) * troughIntegrand s i₀ y b (gridAlpha s i₀ y b) t) := by
      ext t
      rw [counterexamplePolyIntegrand_eq hy b t]
      ring
    rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rwa [heq] at hpoly

end SmoothnessAndPeriodicity

/-! ### 3. Flatness (16) and Comonotonicity (17) of `g_b` -/

section FlatnessAndComonotonicity

/-- **Equation (16)**: `g_b(x) = 0` for all `x ∈ [-b, b]`. -/
theorem counterexampleFun_eq_zero_of_abs_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {x : ℝ} (hx : |x| ≤ b) :
    counterexampleFun s i₀ y b x = 0 := by
  dsimp only [counterexampleFun]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
    intervalIntegral.integral_zero
  have ht_abs : |t| ≤ b := by
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h0, htx⟩ | ⟨hxt, h0⟩
    · rw [abs_of_nonneg h0]; exact htx.trans ((le_abs_self x).trans hx)
    · rw [abs_of_nonpos h0]; exact (neg_le_neg hxt).trans ((neg_le_abs x).trans hx)
  rw [counterexampleIntegrand_eq hy b t, balancedCutoffFun_eq_zero hy hb_pos hb_lt ht_abs, zero_mul]

private lemma sin_pair_nonneg_of_abs_gt {b t : ℝ} (hb_pos : 0 < b) (hb_lt : b < t)
    (ht_lt : t < 2 * Real.pi - b) :
    0 ≤ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) := by
  have h1 : 0 < Real.sin ((t - b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have h2 : 0 < Real.sin ((t + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact mul_nonneg h1.le h2.le

private lemma prodSinHalf_sign_on_grid_interval {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {i : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * (s : ℤ))
    {t : ℝ} (ht : t ∈ Set.Icc (y i) (y (i - 1))) :
    ∃ P : ℝ, 0 ≤ P ∧ prodSinHalf s y t = (-1 : ℝ) ^ (i - 1).toNat * P := by
  have hanti : StrictAnti y := hy.strictAnti
  have hspan : y 1 - y (2 * (s : ℤ)) < 2 * Real.pi := hy.2.2.2.2.2.2.2.1
  have hper0 : y 0 = y (2 * (s : ℤ)) + 2 * Real.pi := by simpa using hy.2.2.2.2.2.2.2.2.2 0
  set S₁ : Finset ℤ := (Finset.Icc (1 : ℤ) (2 * (s : ℤ))).filter (· < i)
  set S₂ : Finset ℤ := (Finset.Icc (1 : ℤ) (2 * (s : ℤ))).filter (i ≤ ·)
  have hunion : Finset.Icc (1 : ℤ) (2 * (s : ℤ)) = S₁ ∪ S₂ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, S₁, S₂]; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, S₁, S₂] at h1 h2; omega
  have hS₁_eq : S₁ = Finset.Icc (1 : ℤ) (i - 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, S₁]; omega
  have hS₁_nonneg : ∀ j ∈ S₁, 0 ≤ -Real.sin ((t - y j) / 2) := by
    intro j hj
    rw [hS₁_eq, Finset.mem_Icc] at hj
    have hyj_ge : y (i - 1) ≤ y j := hanti.antitone hj.2
    have hyj_le : y j ≤ y 1 := hanti.antitone hj.1
    have hyi_ge : y (2 * (s : ℤ)) ≤ y i := hanti.antitone hi2
    have hnonneg : 0 ≤ Real.sin ((y j - t) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
    have hsin_eq : -Real.sin ((t - y j) / 2) = Real.sin ((y j - t) / 2) := by
      rw [← Real.sin_neg, show -((t - y j) / 2) = (y j - t) / 2 by ring]
    rw [hsin_eq]
    exact hnonneg
  have hS₂_nonneg : ∀ j ∈ S₂, 0 ≤ Real.sin ((t - y j) / 2) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, S₂] at hj
    have hyj_le : y j ≤ y i := hanti.antitone hj.2
    have hyj_ge : y (2 * (s : ℤ)) ≤ y j := hanti.antitone hj.1.2
    have hyim1_le : y (i - 1) ≤ y 0 := hanti.antitone (by omega : 0 ≤ i - 1)
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨(∏ j ∈ S₁, (-Real.sin ((t - y j) / 2))) * (∏ j ∈ S₂, Real.sin ((t - y j) / 2)),
    mul_nonneg (Finset.prod_nonneg hS₁_nonneg) (Finset.prod_nonneg hS₂_nonneg), ?_⟩
  rw [prodSinHalf_def, hunion, Finset.prod_union hdisj]
  have hprod_S₁ : (∏ j ∈ S₁, Real.sin ((t - y j) / 2)) =
      (-1 : ℝ) ^ S₁.card * ∏ j ∈ S₁, (-Real.sin ((t - y j) / 2)) := by
    calc (∏ j ∈ S₁, Real.sin ((t - y j) / 2))
        = ∏ j ∈ S₁, ((-1 : ℝ) * (-Real.sin ((t - y j) / 2))) := by
            refine Finset.prod_congr rfl fun j _ ↦ by ring
      _ = (∏ _j ∈ S₁, (-1 : ℝ)) * (∏ j ∈ S₁, (-Real.sin ((t - y j) / 2))) := Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ S₁.card * ∏ j ∈ S₁, (-Real.sin ((t - y j) / 2)) := by simp
  have hcard : S₁.card = (i - 1).toNat := by rw [hS₁_eq, Int.card_Icc]; omega
  rw [hprod_S₁, hcard]
  ring

private lemma deriv_counterexampleFun_sign_on_grid_interval {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {i : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * (s : ℤ))
    {t : ℝ} (ht : t ∈ Set.Icc (y i) (y (i - 1))) :
    (Odd i → 0 ≤ deriv (counterexampleFun s i₀ y b) t) ∧
    (Even i → deriv (counterexampleFun s i₀ y b) t ≤ 0) := by
  have hanti : StrictAnti y := hy.strictAnti
  have hy0 : y i₀ = 0 := hy.2.2.2.2.1
  have hper0 : y 0 = y (2 * (s : ℤ)) + 2 * Real.pi := by simpa using hy.2.2.2.2.2.2.2.2.2 0
  have hd_gt := gridHalfNearestDist_gt_forty_div hy
  have hMbar_gt := two_lt_gridMbar hy
  have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y :=
    by exact_mod_cast one_le_gridJacksonDegree hy
  have hb_lt_d : b < gridHalfNearestDist i₀ y := by
    have hd_pos := gridHalfNearestDist_pos hy
    have hb_lt' : b * (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y) < Real.pi :=
      (lt_div_iff₀ (by positivity)).mp hb_lt
    have hd_gt' : 40 < gridHalfNearestDist i₀ y * (gridJacksonDegree s i₀ y : ℝ) :=
      (div_lt_iff₀ hN_pos).mp hd_gt
    have hbN_pos : 0 < b * (gridJacksonDegree s i₀ y : ℝ) := mul_pos hb_pos hN_pos
    have h1 : 4 * (b * (gridJacksonDegree s i₀ y : ℝ)) <
        b * (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y) := by
      calc 4 * (b * (gridJacksonDegree s i₀ y : ℝ))
          = (b * (gridJacksonDegree s i₀ y : ℝ)) * 4 := by ring
        _ < (b * (gridJacksonDegree s i₀ y : ℝ)) * (2 * gridMbar s i₀ y) :=
            mul_lt_mul_of_pos_left (by linarith) hbN_pos
        _ = b * (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y) := by ring
    have h2 : b * (gridJacksonDegree s i₀ y : ℝ) < 1 := by linarith [Real.pi_lt_d2]
    nlinarith
  have hd_le1 : 2 * gridHalfNearestDist i₀ y ≤ y (i₀ - 1) := by
    rw [gridHalfNearestDist_def]; linarith [min_le_left (y (i₀ - 1)) (-y (i₀ + 1))]
  have hd_le2 : 2 * gridHalfNearestDist i₀ y ≤ -y (i₀ + 1) := by
    rw [gridHalfNearestDist_def]; linarith [min_le_right (y (i₀ - 1)) (-y (i₀ + 1))]
  obtain ⟨P, hP_nn, hPi_eq⟩ := prodSinHalf_sign_on_grid_interval hy hi1 hi2 ht
  have hbase_nn : 0 ≤ (1 / (Real.pi * gridPuncturedMax s i₀ y)) * balancedCutoffFun s i₀ y b t *
      (Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)) *
      (gridAlpha s i₀ y b * jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
       (1 - gridAlpha s i₀ y b) *
         jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) * P := by
    by_cases htb : |t| ≤ b
    · rw [balancedCutoffFun_eq_zero hy hb_pos hb_lt htb, mul_zero, zero_mul, zero_mul, zero_mul]
    · rw [not_le] at htb
      have hM_pos : 0 < gridPuncturedMax s i₀ y :=
        (gridPuncturedMin_pos hy).trans_le (gridPuncturedMin_le_max hy)
      have hK_nn : 0 ≤ balancedCutoffFun s i₀ y b t :=
        (balancedCutoffFun_bounds hy hb_pos hb_lt t).1
      have hW_nn : 0 ≤ gridAlpha s i₀ y b *
          jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
          (1 - gridAlpha s i₀ y b) *
          jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) :=
        (kernel_convex_bounds (gridAlpha_pos hy hb_pos hb_lt).le
          (gridAlpha_lt_one hy hb_pos hb_lt).le t).1
      have hq_nn : 0 ≤ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) := by
        have hi2_lt : i₀ + 1 ≤ 2 * (s : ℤ) := by
          obtain ⟨m₀, hm₀⟩ := hy.2.2.2.1
          have := hy.2.2.1
          omega
        have hi1_ge : 0 ≤ i₀ - 1 := by
          have := hy.2.1
          omega
        have hy2s_le : y (2 * (s : ℤ)) ≤ y (i₀ + 1) := hanti.antitone hi2_lt
        have hyim1_le : y (i - 1) ≤ y 0 := hanti.antitone (by omega : 0 ≤ i - 1)
        have hhi : t ≤ 2 * Real.pi - 2 * gridHalfNearestDist i₀ y := by linarith [ht.2]
        have hy0_gt : y (i₀ - 1) ≤ y 0 := hanti.antitone hi1_ge
        have hy2s_le_i : y (2 * (s : ℤ)) ≤ y i := hanti.antitone hi2
        have hlo : -2 * Real.pi + 2 * gridHalfNearestDist i₀ y ≤ t := by linarith [ht.1]
        by_cases ht0 : t = 0
        · exfalso; rw [ht0, abs_zero] at htb; linarith
        · rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
          · have ht_lt_neg_b : t < -b := by rw [abs_of_neg ht_neg] at htb; linarith
            have h1 := sin_pair_nonneg_of_abs_gt hb_pos (by linarith : b < -t) (by linarith)
            have h2 : Real.sin (((-t) - b) / 2) * Real.sin (((-t) + b) / 2) =
                Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) := by
              rw [show ((-t) - b) / 2 = -((t + b) / 2) by ring,
                show ((-t) + b) / 2 = -((t - b) / 2) by ring, Real.sin_neg, Real.sin_neg]
              ring
            rwa [h2] at h1
          · have hb_lt_t : b < t := by rw [abs_of_pos ht_pos] at htb; exact htb
            exact sin_pair_nonneg_of_abs_gt hb_pos hb_lt_t (by linarith)
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK_nn) hq_nn) hW_nn) hP_nn
  have hderiv_eq : deriv (counterexampleFun s i₀ y b) t =
      (-1 : ℝ) ^ (i - 1).toNat *
        ((1 / (Real.pi * gridPuncturedMax s i₀ y)) * balancedCutoffFun s i₀ y b t *
          (Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)) *
          (gridAlpha s i₀ y b *
            jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
           (1 - gridAlpha s i₀ y b) *
             jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) * P) := by
    rw [deriv_counterexampleFun hy hb_pos hb_lt, counterexampleIntegrand_eq hy b t,
      counterexamplePolyIntegrand_eq hy b t, troughIntegrand_def, hPi_eq]
    ring
  rw [hderiv_eq]
  constructor
  · rintro ⟨m, rfl⟩
    have heven : (2 * m + 1 - 1).toNat = 2 * m.toNat := by omega
    rw [heven, pow_mul, neg_one_sq, one_pow, one_mul]
    exact hbase_nn
  · rintro ⟨m, rfl⟩
    have hodd : (m + m - 1).toNat = 2 * (m.toNat - 1) + 1 := by omega
    rw [hodd, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    linarith

private lemma isComonotone_counterexampleFun_base {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {i : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * (s : ℤ)) :
    (Odd i → MonotoneOn (counterexampleFun s i₀ y b) (Set.Icc (y i) (y (i - 1)))) ∧
    (Even i → AntitoneOn (counterexampleFun s i₀ y b) (Set.Icc (y i) (y (i - 1)))) := by
  have hf_cd := counterexampleFun_contDiff hy hb_pos hb_lt
  have hf_cont : ContinuousOn (counterexampleFun s i₀ y b) (Set.Icc (y i) (y (i - 1))) :=
    hf_cd.continuous.continuousOn
  have hf_diff : DifferentiableOn ℝ (counterexampleFun s i₀ y b)
      (interior (Set.Icc (y i) (y (i - 1)))) :=
    (hf_cd.differentiable (by decide)).differentiableOn
  refine ⟨fun hi_odd ↦ monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf_cont hf_diff
      fun t ht ↦ (deriv_counterexampleFun_sign_on_grid_interval hy hb_pos hb_lt hi1 hi2
        (interior_subset ht)).1 hi_odd,
    fun hi_even ↦ antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf_cont hf_diff
      fun t ht ↦ (deriv_counterexampleFun_sign_on_grid_interval hy hb_pos hb_lt hi1 hi2
        (interior_subset ht)).2 hi_even⟩

private lemma periodic_shift_nat_add (f : ℝ → ℝ) (T : ℝ) (hf : Function.Periodic f T)
    (k : ℕ) (x : ℝ) : f (x + (k : ℝ) * T) = f x := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    rw [show x + ((m + 1 : ℕ) : ℝ) * T = (x + T) + (m : ℝ) * T by push_cast; ring, ih, hf x]

private lemma periodic_shift_int (f : ℝ → ℝ) (T : ℝ) (hf : Function.Periodic f T)
    (q : ℤ) (x : ℝ) : f (x + (q : ℝ) * T) = f x := by
  obtain ⟨k₀, hk₀⟩ := Int.eq_nat_or_neg q
  rcases hk₀ with rfl | rfl
  · exact periodic_shift_nat_add f T hf k₀ x
  · have h := periodic_shift_nat_add f T hf k₀ (x + ((-(k₀ : ℤ) : ℤ) : ℝ) * T)
    have harg : x + ((-(k₀ : ℤ) : ℤ) : ℝ) * T + (k₀ : ℝ) * T = x := by push_cast; ring
    rw [harg] at h
    exact h.symm

private lemma normalizedGrid_shift_nat {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (k : ℕ) (r : ℤ) :
    y (r + (k : ℤ) * (2 * (s : ℤ))) = y r - (k : ℝ) * (2 * Real.pi) := by
  have hper := hy.2.2.2.2.2.2.2.2.2
  induction k generalizing r with
  | zero => simp
  | succ m ih =>
    have hstep := hper r
    rw [show r + ((m + 1 : ℕ) : ℤ) * (2 * (s : ℤ)) =
        (r + 2 * (s : ℤ)) + (m : ℤ) * (2 * (s : ℤ)) by push_cast; ring, ih (r + 2 * (s : ℤ))]
    push_cast
    linarith

private lemma normalizedGrid_shift_period {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (q r : ℤ) :
    y (r + q * (2 * (s : ℤ))) = y r - (q : ℝ) * (2 * Real.pi) := by
  obtain ⟨k₀, hk₀⟩ := Int.eq_nat_or_neg q
  rcases hk₀ with rfl | rfl
  · exact normalizedGrid_shift_nat hy k₀ r
  · have h := normalizedGrid_shift_nat hy k₀ (r + (-(k₀ : ℤ)) * (2 * (s : ℤ)))
    have hidx : r + (-(k₀ : ℤ)) * (2 * (s : ℤ)) + (k₀ : ℤ) * (2 * (s : ℤ)) = r := by ring
    rw [hidx] at h
    push_cast at h ⊢
    linarith

/-- **Second half of eq. (17)**: `g_b ∈ △^{(1)}(Y)` for every normalized alternation grid `Y`. -/
theorem isComonotone_counterexampleFun {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    IsComonotone y (counterexampleFun s i₀ y b) := by
  have hper := counterexampleFun_periodic hy hb_pos hb_lt
  have hcont := (counterexampleFun_contDiff hy hb_pos hb_lt).continuous
  refine ⟨hper, hcont, fun i ↦ ?_⟩
  have hs_pos : 0 < s := hy.1
  set m : ℤ := 2 * (s : ℤ)
  have hm_pos : 0 < m := by dsimp only [m]; omega
  obtain ⟨q, r, hqr, hr1, hrm⟩ : ∃ q r : ℤ, i = r + q * m ∧ 1 ≤ r ∧ r ≤ m := by
    refine ⟨(i - 1) / m, (i - 1) % m + 1, ?_, ?_, ?_⟩
    · have hdiv := Int.mul_ediv_add_emod (i - 1) m
      rw [mul_comm ((i - 1) / m) m]
      linarith
    · exact by have := Int.emod_nonneg (i - 1) hm_pos.ne'; omega
    · exact by have := Int.emod_lt_of_pos (i - 1) hm_pos; omega
  have hbase := isComonotone_counterexampleFun_base hy hb_pos hb_lt hr1 hrm
  have hyi_eq : y i = y r - (q : ℝ) * (2 * Real.pi) := by
    rw [hqr, normalizedGrid_shift_period hy q r]
  have hyim1_eq : y (i - 1) = y (r - 1) - (q : ℝ) * (2 * Real.pi) := by
    rw [show i - 1 = (r - 1) + q * m by rw [hqr]; ring, normalizedGrid_shift_period hy q (r - 1)]
  have hshift_eq : (fun x ↦ counterexampleFun s i₀ y b x) =
      fun x ↦ counterexampleFun s i₀ y b (x + (q : ℝ) * (2 * Real.pi)) :=
    funext fun x ↦ (periodic_shift_int (counterexampleFun s i₀ y b) (2 * Real.pi) hper q x).symm
  have hodd_iff : Odd i ↔ Odd r := by
    rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd, hqr]
    simp [m, Int.even_add]
  have heven_iff : Even i ↔ Even r := by
    rw [← Int.not_odd_iff_even, ← Int.not_odd_iff_even, hodd_iff]
  constructor
  · intro hi_odd u hu v hv huv
    rw [hyi_eq, hyim1_eq] at hu hv
    change counterexampleFun s i₀ y b u ≤ counterexampleFun s i₀ y b v
    rw [congrFun hshift_eq u, congrFun hshift_eq v]
    exact hbase.1 (hodd_iff.mp hi_odd)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
      (by linarith)
  · intro hi_even u hu v hv huv
    rw [hyi_eq, hyim1_eq] at hu hv
    change counterexampleFun s i₀ y b v ≤ counterexampleFun s i₀ y b u
    rw [congrFun hshift_eq u, congrFun hshift_eq v]
    exact hbase.2 (heven_iff.mp hi_even)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
      (by linarith)

end FlatnessAndComonotonicity

/-! ### 4. Uniform Bounds (18)–(20) and Uniform Bound on `‖Q_b^{(k+1)}‖` -/

section QuantitativeBounds

private lemma sin_half_sub_mul_add_eq (b t : ℝ) :
    Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) = (Real.cos b - Real.cos t) / 2 := by
  have h1 : Real.cos b = Real.cos ((t + b) / 2 - (t - b) / 2) := by ring_nf
  have h2 : Real.cos t = Real.cos ((t + b) / 2 + (t - b) / 2) := by ring_nf
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

private lemma abs_sin_half_sub_mul_add_le {b : ℝ} (hcos_nn : 0 ≤ Real.cos b) (t : ℝ) :
    |Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)| ≤ (1 + Real.cos b) / 2 := by
  rw [sin_half_sub_mul_add_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)

private lemma cos_nonneg_of_regime {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    0 ≤ Real.cos b := by
  have hN1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y := by exact_mod_cast one_le_gridJacksonDegree hy
  have hMbar_gt := two_lt_gridMbar hy
  have h2NM : (2 : ℝ) ≤ 2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y := by nlinarith
  have hb_pi2 : b ≤ Real.pi / 2 :=
    (hb_lt.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2NM)).le
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb_pi2⟩

private lemma half_one_add_cos_lt_one {b : ℝ} (hb_pos : 0 < b) (hb_pi : b < Real.pi) :
    (1 + Real.cos b) / 2 < 1 := by
  have hcos : Real.cos b < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hb_pos.le, hb_pi.le⟩ hb_pos
  linarith

private lemma deriv_counterexampleFun_abs_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) (t : ℝ) :
    |deriv (counterexampleFun s i₀ y b) t| ≤
      ((1 + Real.cos b) / 2) * gridKernelMax s i₀ y := by
  have hM_pos : 0 < gridPuncturedMax s i₀ y :=
    (gridPuncturedMin_pos hy).trans_le (gridPuncturedMin_le_max hy)
  have hMT_nn : 0 ≤ gridKernelMax s i₀ y :=
    ((gridKernelMin_pos hy).trans_le (gridKernelMin_le_max hy)).le
  have hK_abs : |balancedCutoffFun s i₀ y b t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(balancedCutoffFun_bounds hy hb_pos hb_lt t).1],
      (balancedCutoffFun_bounds hy hb_pos hb_lt t).2⟩
  have hPi_abs : |prodSinHalfPunctured s i₀ y t| / gridPuncturedMax s i₀ y ≤ 1 :=
    (div_le_one hM_pos).mpr (abs_prodSinHalfPunctured_le hy t)
  have hW_bnd := kernel_convex_bounds (s := s) (i₀ := i₀) (y := y)
    (gridAlpha_pos hy hb_pos hb_lt).le (gridAlpha_lt_one hy hb_pos hb_lt).le t
  have hW_abs : |(1 / Real.pi) * (gridAlpha s i₀ y b *
      jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
      (1 - gridAlpha s i₀ y b) *
      jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y))| ≤
      gridKernelMax s i₀ y := by
    have hnn : 0 ≤ (1 / Real.pi) * (gridAlpha s i₀ y b *
        jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
        (1 - gridAlpha s i₀ y b) *
        jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) :=
      mul_nonneg (by positivity) hW_bnd.1
    rw [abs_of_nonneg hnn]
    calc (1 / Real.pi) * _ ≤ (1 / Real.pi) * (Real.pi * gridKernelMax s i₀ y) :=
          mul_le_mul_of_nonneg_left hW_bnd.2 (by positivity)
      _ = gridKernelMax s i₀ y := by field_simp [Real.pi_ne_zero]
  have heq : deriv (counterexampleFun s i₀ y b) t =
      (Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)) *
      Real.sin (t / 2) * balancedCutoffFun s i₀ y b t *
      (prodSinHalfPunctured s i₀ y t / gridPuncturedMax s i₀ y) *
      ((1 / Real.pi) * (gridAlpha s i₀ y b *
        jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
        (1 - gridAlpha s i₀ y b) *
        jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y))) := by
    rw [deriv_counterexampleFun hy hb_pos hb_lt]
    simp only [counterexampleIntegrand, counterexampleKernelFactor]
    ring
  rw [heq, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hM_pos]
  have hcos_nn := cos_nonneg_of_regime hy hb_pos hb_lt
  have h1 := abs_sin_half_sub_mul_add_le hcos_nn t
  have h2 : |Real.sin (t / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h12 : |Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| ≤
      (1 + Real.cos b) / 2 := by
    calc _ ≤ ((1 + Real.cos b) / 2) * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (1 + Real.cos b) / 2 := mul_one _
  have h123 : |Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
      |balancedCutoffFun s i₀ y b t| ≤ (1 + Real.cos b) / 2 := by
    calc _ ≤ ((1 + Real.cos b) / 2) * 1 :=
          mul_le_mul h12 hK_abs (abs_nonneg _) (by positivity)
      _ = (1 + Real.cos b) / 2 := mul_one _
  have h1234 : |Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
      |balancedCutoffFun s i₀ y b t| * (|prodSinHalfPunctured s i₀ y t| / gridPuncturedMax s i₀ y) ≤
      (1 + Real.cos b) / 2 := by
    calc _ ≤ ((1 + Real.cos b) / 2) * 1 :=
          mul_le_mul h123 hPi_abs (by positivity) (by positivity)
      _ = (1 + Real.cos b) / 2 := mul_one _
  exact mul_le_mul h1234 hW_abs (abs_nonneg _) (by positivity)

private lemma hb_lt_pi_of_regime {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ}
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    b < Real.pi := by
  have hN1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y := by exact_mod_cast one_le_gridJacksonDegree hy
  have hMbar_gt := two_lt_gridMbar hy
  have h2NM : (2 : ℝ) ≤ 2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y := by nlinarith
  calc b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y) := hb_lt
    _ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2NM
    _ < Real.pi := by linarith [Real.pi_pos]

/-- **Second half of eq. (18)**: `‖g_b'‖ < M̃`. -/
theorem supNormPeriodic_deriv_counterexampleFun_lt {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    supNormPeriodic (deriv (counterexampleFun s i₀ y b)) < gridKernelMax s i₀ y := by
  have hb_pi := hb_lt_pi_of_regime hy hb_lt
  have hMT_pos : 0 < gridKernelMax s i₀ y :=
    (gridKernelMin_pos hy).trans_le (gridKernelMin_le_max hy)
  calc supNormPeriodic (deriv (counterexampleFun s i₀ y b))
      ≤ ((1 + Real.cos b) / 2) * gridKernelMax s i₀ y :=
        supNormPeriodic_le (deriv_counterexampleFun_abs_le hy hb_pos hb_lt)
    _ < 1 * gridKernelMax s i₀ y :=
        mul_lt_mul_of_pos_right (half_one_add_cos_lt_one hb_pos hb_pi) hMT_pos
    _ = gridKernelMax s i₀ y := one_mul _

/-- **First half of eq. (18)**: `‖g_b‖ < 1`. -/
theorem supNormPeriodic_counterexampleFun_lt {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    supNormPeriodic (counterexampleFun s i₀ y b) < 1 := by
  have hN1 := one_le_gridJacksonDegree hy
  have hb_pi := hb_lt_pi_of_regime hy hb_lt
  have hcos_nn := cos_nonneg_of_regime hy hb_pos hb_lt
  have hM_pos : 0 < gridPuncturedMax s i₀ y :=
    (gridPuncturedMin_pos hy).trans_le (gridPuncturedMin_le_max hy)
  set c_b : ℝ := (1 + Real.cos b) / 2
  have hcb_lt : c_b < 1 := half_one_add_cos_lt_one hb_pos hb_pi
  have hcb_nn : 0 ≤ c_b := by dsimp only [c_b]; positivity
  set W : ℝ → ℝ := fun t ↦ (1 / Real.pi) * (gridAlpha s i₀ y b *
    jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
    (1 - gridAlpha s i₀ y b) *
      jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y))
  have hc1 : Continuous
      (fun t ↦ jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y)) :=
    (continuous_jacksonKernel _).comp (continuous_id.sub continuous_const)
  have hc2 : Continuous
      (fun t ↦ jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) :=
    (continuous_jacksonKernel _).comp (continuous_id.add continuous_const)
  have hW_cont : Continuous W :=
    continuous_const.mul ((continuous_const.mul hc1).add (continuous_const.mul hc2))
  have hW_int : IntervalIntegrable W volume (-Real.pi) Real.pi := hW_cont.intervalIntegrable _ _
  have hint_W : ∫ t in (-Real.pi)..Real.pi, W t = 1 := by
    have hi1 : IntervalIntegrable
        (fun t ↦ jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y))
        volume (-Real.pi) Real.pi := hc1.intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun t ↦ jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y))
        volume (-Real.pi) Real.pi := hc2.intervalIntegrable _ _
    have hj1 : ∫ t in (-Real.pi)..Real.pi,
        jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) = Real.pi := by
      have hsh := intervalIntegral_periodic_sub_const
        (jacksonKernel_periodic (gridJacksonDegree s i₀ y))
        (continuous_jacksonKernel (gridJacksonDegree s i₀ y)) (-Real.pi) (gridTargetDist s i₀ y)
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh
      have hpi := integral_jacksonKernel_eq_pi hN1
      rw [hsh]
      field_simp [Real.pi_ne_zero] at hpi ⊢
      exact hpi
    have hj2 : ∫ t in (-Real.pi)..Real.pi,
        jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) = Real.pi := by
      have heq : (fun t ↦ jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y)) =
          fun t ↦ jacksonKernel (gridJacksonDegree s i₀ y) (t - (-gridTargetDist s i₀ y)) := by
        ext t; rw [sub_neg_eq_add]
      have hsh := intervalIntegral_periodic_sub_const
        (jacksonKernel_periodic (gridJacksonDegree s i₀ y))
        (continuous_jacksonKernel (gridJacksonDegree s i₀ y)) (-Real.pi) (-gridTargetDist s i₀ y)
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh
      have hpi := integral_jacksonKernel_eq_pi hN1
      rw [heq, hsh]
      field_simp [Real.pi_ne_zero] at hpi ⊢
      exact hpi
    have hfun : W = fun t ↦
        (gridAlpha s i₀ y b / Real.pi) *
          jacksonKernel (gridJacksonDegree s i₀ y) (t - gridTargetDist s i₀ y) +
        ((1 - gridAlpha s i₀ y b) / Real.pi) *
          jacksonKernel (gridJacksonDegree s i₀ y) (t + gridTargetDist s i₀ y) := by
      ext t; dsimp only [W]; ring
    rw [hfun, intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hj1, hj2]
    field_simp [Real.pi_ne_zero]
    ring
  have hpt : ∀ t : ℝ, |counterexampleIntegrand s i₀ y b t| ≤ c_b * W t := by
    intro t
    have h1 := abs_sin_half_sub_mul_add_le hcos_nn t
    have h2 : |Real.sin (t / 2)| ≤ 1 := Real.abs_sin_le_one _
    have hK_abs : |balancedCutoffFun s i₀ y b t| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(balancedCutoffFun_bounds hy hb_pos hb_lt t).1],
        (balancedCutoffFun_bounds hy hb_pos hb_lt t).2⟩
    have hPi_abs : |prodSinHalfPunctured s i₀ y t| / gridPuncturedMax s i₀ y ≤ 1 :=
      (div_le_one hM_pos).mpr (abs_prodSinHalfPunctured_le hy t)
    have hW_nn : 0 ≤ W t := mul_nonneg (by positivity)
      (kernel_convex_bounds (gridAlpha_pos hy hb_pos hb_lt).le
        (gridAlpha_lt_one hy hb_pos hb_lt).le t).1
    have hfac_le : |Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
        |balancedCutoffFun s i₀ y b t| *
        (|prodSinHalfPunctured s i₀ y t| / gridPuncturedMax s i₀ y) ≤ c_b := by
      have ha : |Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| ≤ c_b :=
        (mul_le_mul h1 h2 (abs_nonneg _) hcb_nn).trans_eq (mul_one _)
      have hb : |Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
          |balancedCutoffFun s i₀ y b t| ≤ c_b :=
        (mul_le_mul ha hK_abs (abs_nonneg _) hcb_nn).trans_eq (mul_one _)
      exact (mul_le_mul hb hPi_abs (by positivity) hcb_nn).trans_eq (mul_one _)
    have heq : counterexampleIntegrand s i₀ y b t =
        (Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2)) *
        Real.sin (t / 2) * balancedCutoffFun s i₀ y b t *
        (prodSinHalfPunctured s i₀ y t / gridPuncturedMax s i₀ y) * W t := by
      simp only [counterexampleIntegrand, counterexampleKernelFactor, W]
      ring
    rw [heq, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hM_pos, abs_of_nonneg hW_nn]
    exact mul_le_mul_of_nonneg_right hfac_le hW_nn
  refine (supNormPeriodic_le fun x ↦ ?_).trans_lt hcb_lt
  obtain ⟨z, hz_mem, hz_eq⟩ := (counterexampleFun_periodic hy hb_pos hb_lt).exists_mem_Ico
    two_pi_pos_cb x (-Real.pi)
  have hz_icc : z ∈ Set.Icc (-Real.pi) Real.pi := ⟨hz_mem.1, by linarith [hz_mem.2]⟩
  have hf_cont := (counterexampleIntegrand_contDiff hy hb_pos hb_lt).continuous
  have hsub_int : ∀ a u v d : ℝ, a ≤ u → u ≤ v → v ≤ d →
      ∫ t in u..v, |counterexampleIntegrand s i₀ y b t| ≤
        ∫ t in a..d, |counterexampleIntegrand s i₀ y b t| := by
    intro a u v d hau huv hvd
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.abs.intervalIntegrable a u) (hf_cont.abs.intervalIntegrable u v)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.abs.intervalIntegrable a v) (hf_cont.abs.intervalIntegrable v d)
    have hn1 : 0 ≤ ∫ t in a..u, |counterexampleIntegrand s i₀ y b t| :=
      intervalIntegral.integral_nonneg (μ := volume) hau fun t _ ↦ abs_nonneg _
    have hn2 : 0 ≤ ∫ t in v..d, |counterexampleIntegrand s i₀ y b t| :=
      intervalIntegral.integral_nonneg (μ := volume) hvd fun t _ ↦ abs_nonneg _
    linarith
  have habs_z : |counterexampleFun s i₀ y b z| ≤
      ∫ t in (-Real.pi)..Real.pi, |counterexampleIntegrand s i₀ y b t| := by
    dsimp only [counterexampleFun]
    rcases le_or_gt 0 z with hz0 | hz0
    · exact (intervalIntegral.abs_integral_le_integral_abs hz0).trans
        (hsub_int (-Real.pi) 0 z Real.pi (by linarith [Real.pi_pos]) hz0 hz_icc.2)
    · rw [intervalIntegral.integral_symm z 0, abs_neg]
      exact (intervalIntegral.abs_integral_le_integral_abs hz0.le).trans
        (hsub_int (-Real.pi) z 0 Real.pi hz_icc.1 hz0.le Real.pi_pos.le)
  have hint_mono : ∫ t in (-Real.pi)..Real.pi, |counterexampleIntegrand s i₀ y b t| ≤
      ∫ t in (-Real.pi)..Real.pi, c_b * W t :=
    intervalIntegral.integral_mono_on neg_pi_le_pi_cb
      (hf_cont.abs.intervalIntegrable (-Real.pi) Real.pi)
      (hW_int.const_mul c_b) fun t _ ↦ hpt t
  rw [intervalIntegral.integral_const_mul, hint_W, mul_one] at hint_mono
  calc |counterexampleFun s i₀ y b x|
      = |counterexampleFun s i₀ y b z| := by rw [hz_eq]
    _ ≤ ∫ t in (-Real.pi)..Real.pi, |counterexampleIntegrand s i₀ y b t| := habs_z
    _ ≤ c_b := hint_mono

/-- **First part of eq. (19)**: `g_b'(x) = Q_b'(x)` for all `x` with `M̄ b ≤ |x| ≤ π`. -/
theorem deriv_counterexampleFun_eq_deriv_counterexamplePoly {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y))
    {x : ℝ} (hx1 : gridMbar s i₀ y * b ≤ |x|) (hx2 : |x| ≤ Real.pi) :
    deriv (counterexampleFun s i₀ y b) x = deriv (counterexamplePoly s i₀ y b) x := by
  rw [deriv_counterexampleFun hy hb_pos hb_lt, deriv_counterexamplePoly,
    counterexampleIntegrand_eq hy b x, balancedCutoffFun_eq_one hy hb_pos hb_lt hx1 hx2, one_mul]

/-- **Second part of eq. (19)**:
`‖g_b' - Q_b'‖ ≤ M̃ ((M̄ - 1) b / 2) ((M̄ + 1) b / 2) (M̄ b / 2) ≤ M̃ M̄^3 b^3 / 8`. -/
theorem supNormPeriodic_deriv_sub_le {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    supNormPeriodic (fun x ↦ deriv (counterexampleFun s i₀ y b) x -
        deriv (counterexamplePoly s i₀ y b) x) ≤
      gridKernelMax s i₀ y *
        (((gridMbar s i₀ y - 1) * b) / 2) *
        (((gridMbar s i₀ y + 1) * b) / 2) *
        ((gridMbar s i₀ y * b) / 2) ∧
    gridKernelMax s i₀ y *
        (((gridMbar s i₀ y - 1) * b) / 2) *
        (((gridMbar s i₀ y + 1) * b) / 2) *
        ((gridMbar s i₀ y * b) / 2) ≤
      gridKernelMax s i₀ y * gridMbar s i₀ y ^ 3 * b ^ 3 / 8 := by
  set Mbar : ℝ := gridMbar s i₀ y
  set MT : ℝ := gridKernelMax s i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  have hMbar_gt := two_lt_gridMbar hy
  have hMT_nn : 0 ≤ MT := ((gridKernelMin_pos hy).trans_le (gridKernelMin_le_max hy)).le
  have hM_pos : 0 < M := (gridPuncturedMin_pos hy).trans_le (gridPuncturedMin_le_max hy)
  set B : ℝ := MT * (((Mbar - 1) * b) / 2) * (((Mbar + 1) * b) / 2) * ((Mbar * b) / 2)
  have hB_nn : 0 ≤ B := by
    have h1 : 0 ≤ (Mbar - 1) * b := mul_nonneg (by linarith) hb_pos.le
    have h2 : 0 ≤ (Mbar + 1) * b := mul_nonneg (by linarith) hb_pos.le
    have h3 : 0 ≤ Mbar * b := mul_nonneg (by linarith) hb_pos.le
    dsimp only [B]; positivity
  refine ⟨supNormPeriodic_le fun x ↦ ?_, ?_⟩
  · obtain ⟨z, hz_mem, hz_eq⟩ := ((counterexampleIntegrand_periodic hy b).sub
      (counterexamplePolyIntegrand_periodic hy b)).exists_mem_Ico two_pi_pos_cb x (-Real.pi)
    have hz_icc : z ∈ Set.Icc (-Real.pi) Real.pi := ⟨hz_mem.1, by linarith [hz_mem.2]⟩
    change |deriv (counterexampleFun s i₀ y b) x - deriv (counterexamplePoly s i₀ y b) x| ≤ B
    rw [deriv_counterexampleFun hy hb_pos hb_lt, deriv_counterexamplePoly]
    change counterexampleIntegrand s i₀ y b x - counterexamplePolyIntegrand s i₀ y b x =
      counterexampleIntegrand s i₀ y b z - counterexamplePolyIntegrand s i₀ y b z at hz_eq
    rw [hz_eq]
    by_cases hz_big : Mbar * b ≤ |z|
    · have hzero :
          counterexampleIntegrand s i₀ y b z - counterexamplePolyIntegrand s i₀ y b z = 0 := by
        rw [counterexampleIntegrand_eq hy b z,
          balancedCutoffFun_eq_one hy hb_pos hb_lt hz_big (abs_le.mpr hz_icc), one_mul, sub_self]
      rwa [hzero, abs_zero]
    · rw [not_le] at hz_big
      have hK_bnd := balancedCutoffFun_bounds hy hb_pos hb_lt z
      have h1K : |balancedCutoffFun s i₀ y b z - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hK_bnd.1, hK_bnd.2]
      have hMbar1 : 0 ≤ Mbar - 1 := by dsimp only [Mbar]; linarith
      have hM1_nn : 0 ≤ ((Mbar - 1) * b) / 2 := by positivity
      have hM2_nn : 0 ≤ ((Mbar + 1) * b) / 2 := by dsimp only [Mbar]; positivity
      have h12 : |Real.sin ((z - b) / 2)| * |Real.sin ((z + b) / 2)| ≤
          (((Mbar - 1) * b) / 2) * (((Mbar + 1) * b) / 2) := by
        obtain ⟨hz1, hz2⟩ := abs_lt.mp hz_big
        rcases le_or_gt 0 z with hz0 | hz0
        · have hs1 : |Real.sin ((z - b) / 2)| ≤ ((Mbar - 1) * b) / 2 := by
            refine (Real.abs_sin_le_abs).trans ?_
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by norm_num)
            · dsimp only [Mbar]; nlinarith
            · linarith
          have hs2 : |Real.sin ((z + b) / 2)| ≤ ((Mbar + 1) * b) / 2 := by
            refine (Real.abs_sin_le_abs).trans ?_
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by norm_num)
            · dsimp only [Mbar]; nlinarith
            · linarith
          exact mul_le_mul hs1 hs2 (abs_nonneg _) hM1_nn
        · have hs1 : |Real.sin ((z - b) / 2)| ≤ ((Mbar + 1) * b) / 2 := by
            refine (Real.abs_sin_le_abs).trans ?_
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by norm_num)
            · linarith
            · dsimp only [Mbar]; nlinarith
          have hs2 : |Real.sin ((z + b) / 2)| ≤ ((Mbar - 1) * b) / 2 := by
            refine (Real.abs_sin_le_abs).trans ?_
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by norm_num)
            · linarith
            · dsimp only [Mbar]; nlinarith
          exact (mul_le_mul hs1 hs2 (abs_nonneg _) hM2_nn).trans_eq (mul_comm _ _)
      have hsin3 : |Real.sin (z / 2)| ≤ (Mbar * b) / 2 := by
        refine (Real.abs_sin_le_abs).trans ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right hz_big.le (by norm_num)
      have hPi_abs : |prodSinHalfPunctured s i₀ y z| / M ≤ 1 :=
        (div_le_one hM_pos).mpr (abs_prodSinHalfPunctured_le hy z)
      have hW_bnd := kernel_convex_bounds (s := s) (i₀ := i₀) (y := y)
        (gridAlpha_pos hy hb_pos hb_lt).le (gridAlpha_lt_one hy hb_pos hb_lt).le z
      set Wz : ℝ := (1 / Real.pi) * (gridAlpha s i₀ y b *
          jacksonKernel (gridJacksonDegree s i₀ y) (z - gridTargetDist s i₀ y) +
          (1 - gridAlpha s i₀ y b) *
          jacksonKernel (gridJacksonDegree s i₀ y) (z + gridTargetDist s i₀ y))
      have hW_abs : |Wz| ≤ MT := by
        have hnn : 0 ≤ Wz := mul_nonneg (by positivity) hW_bnd.1
        rw [abs_of_nonneg hnn]
        calc Wz ≤ (1 / Real.pi) * (Real.pi * MT) :=
              mul_le_mul_of_nonneg_left hW_bnd.2 (by positivity)
          _ = MT := by field_simp [Real.pi_ne_zero]
      have hprod_eq : counterexampleIntegrand s i₀ y b z - counterexamplePolyIntegrand s i₀ y b z =
          Wz * Real.sin ((z - b) / 2) * Real.sin ((z + b) / 2) * Real.sin (z / 2) *
          (balancedCutoffFun s i₀ y b z - 1) * (prodSinHalfPunctured s i₀ y z / M) := by
        simp only [counterexampleIntegrand, counterexamplePolyIntegrand, counterexampleKernelFactor,
          Wz, M]
        ring
      rw [hprod_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hM_pos]
      have hW12 : |Wz| * |Real.sin ((z - b) / 2)| * |Real.sin ((z + b) / 2)| ≤
          MT * (((Mbar - 1) * b) / 2) * (((Mbar + 1) * b) / 2) := by
        have ha : |Wz| * (|Real.sin ((z - b) / 2)| * |Real.sin ((z + b) / 2)|) ≤
            MT * ((((Mbar - 1) * b) / 2) * (((Mbar + 1) * b) / 2)) :=
          mul_le_mul hW_abs h12 (by positivity) hMT_nn
        linarith
      have hW123 : |Wz| * |Real.sin ((z - b) / 2)| * |Real.sin ((z + b) / 2)| *
          |Real.sin (z / 2)| ≤ B :=
        mul_le_mul hW12 hsin3 (abs_nonneg _) (by positivity)
      have hW1234 : |Wz| * |Real.sin ((z - b) / 2)| * |Real.sin ((z + b) / 2)| *
          |Real.sin (z / 2)| * |balancedCutoffFun s i₀ y b z - 1| ≤ B :=
        (mul_le_mul hW123 h1K (abs_nonneg _) hB_nn).trans_eq (mul_one B)
      exact (mul_le_mul hW1234 hPi_abs (by positivity) hB_nn).trans_eq (mul_one B)
  · have hpoly_le : (Mbar - 1) * (Mbar + 1) * Mbar ≤ Mbar ^ 3 := by nlinarith
    have hb3_nn : 0 ≤ b ^ 3 := pow_nonneg hb_pos.le 3
    calc MT * (((Mbar - 1) * b) / 2) * (((Mbar + 1) * b) / 2) * ((Mbar * b) / 2)
        = MT * ((Mbar - 1) * (Mbar + 1) * Mbar) * b ^ 3 / 8 := by ring
      _ ≤ MT * Mbar ^ 3 * b ^ 3 / 8 := by gcongr

/-- **Third part of eq. (19)**:
`‖g_b - Q_b‖ ≤ M̄ b ‖g_b' - Q_b'‖ ≤ M̃ M̄^4 b^4 / 8`. -/
theorem supNormPeriodic_sub_le_mbar_mul {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    supNormPeriodic (fun x ↦ counterexampleFun s i₀ y b x - counterexamplePoly s i₀ y b x) ≤
      (gridMbar s i₀ y * b) * supNormPeriodic (fun x ↦
        deriv (counterexampleFun s i₀ y b) x - deriv (counterexamplePoly s i₀ y b) x) ∧
    (gridMbar s i₀ y * b) * supNormPeriodic (fun x ↦
        deriv (counterexampleFun s i₀ y b) x - deriv (counterexamplePoly s i₀ y b) x) ≤
      gridKernelMax s i₀ y * gridMbar s i₀ y ^ 4 * b ^ 4 / 8 := by
  set Mbar : ℝ := gridMbar s i₀ y
  set D : ℝ := supNormPeriodic (fun x ↦
    deriv (counterexampleFun s i₀ y b) x - deriv (counterexamplePoly s i₀ y b) x)
  have hMbar_gt := two_lt_gridMbar hy
  have hMb_pos : 0 < Mbar * b := mul_pos (by linarith) hb_pos
  have hN1 := one_le_gridJacksonDegree hy
  have hMb_pi : Mbar * b ≤ Real.pi := by
    have h1 : (1 : ℝ) ≤ gridJacksonDegree s i₀ y := by exact_mod_cast hN1
    have hN_pos : (0 : ℝ) < gridJacksonDegree s i₀ y := by exact_mod_cast hN1
    rw [lt_div_iff₀ (by positivity)] at hb_lt
    nlinarith [Real.pi_pos]
  have hD_nn : 0 ≤ D := supNormPeriodic_nonneg _
  have hdiff_per : Function.Periodic (fun t ↦ counterexampleIntegrand s i₀ y b t -
      counterexamplePolyIntegrand s i₀ y b t) (2 * Real.pi) :=
    (counterexampleIntegrand_periodic hy b).sub (counterexamplePolyIntegrand_periodic hy b)
  have hdiff_cont : Continuous (fun t ↦ counterexampleIntegrand s i₀ y b t -
      counterexamplePolyIntegrand s i₀ y b t) :=
    (counterexampleIntegrand_contDiff hy hb_pos hb_lt).continuous.sub
      (counterexamplePolyIntegrand_contDiff s i₀ y b).continuous
  have hder_per : Function.Periodic (fun u ↦ deriv (counterexampleFun s i₀ y b) u -
      deriv (counterexamplePoly s i₀ y b) u) (2 * Real.pi) := by
    rw [deriv_counterexampleFun hy hb_pos hb_lt, deriv_counterexamplePoly]
    exact hdiff_per
  have hder_cont : Continuous (fun u ↦ deriv (counterexampleFun s i₀ y b) u -
      deriv (counterexamplePoly s i₀ y b) u) := by
    rw [deriv_counterexampleFun hy hb_pos hb_lt, deriv_counterexamplePoly]
    exact hdiff_cont
  have hpt_D : ∀ t : ℝ, |counterexampleIntegrand s i₀ y b t -
      counterexamplePolyIntegrand s i₀ y b t| ≤ D := by
    intro t
    have heq : counterexampleIntegrand s i₀ y b t - counterexamplePolyIntegrand s i₀ y b t =
        (fun u ↦ deriv (counterexampleFun s i₀ y b) u -
          deriv (counterexamplePoly s i₀ y b) u) t := by
      rw [deriv_counterexampleFun hy hb_pos hb_lt, deriv_counterexamplePoly]
    rw [heq]
    exact abs_le_supNormPeriodic hder_per hder_cont t
  have hsub_per : Function.Periodic
      (fun x ↦ counterexampleFun s i₀ y b x - counterexamplePoly s i₀ y b x) (2 * Real.pi) :=
    (counterexampleFun_periodic hy hb_pos hb_lt).sub (counterexamplePoly_periodic hy hb_pos hb_lt)
  refine ⟨supNormPeriodic_le fun x ↦ ?_, ?_⟩
  · obtain ⟨z, hz_mem, hz_eq⟩ := hsub_per.exists_mem_Ico two_pi_pos_cb x (-Real.pi)
    have hz_icc : z ∈ Set.Icc (-Real.pi) Real.pi := ⟨hz_mem.1, by linarith [hz_mem.2]⟩
    change |counterexampleFun s i₀ y b x - counterexamplePoly s i₀ y b x| ≤ (Mbar * b) * D
    rw [hz_eq]
    have hdiff_int : ∀ u v : ℝ, counterexampleFun s i₀ y b v - counterexamplePoly s i₀ y b v -
        (counterexampleFun s i₀ y b u - counterexamplePoly s i₀ y b u) =
        ∫ t in u..v, (counterexampleIntegrand s i₀ y b t -
          counterexamplePolyIntegrand s i₀ y b t) := by
      intro u v
      have h1_cont := (counterexampleIntegrand_contDiff hy hb_pos hb_lt).continuous
      have h2_cont := (counterexamplePolyIntegrand_contDiff s i₀ y b).continuous
      have hiu : (∫ t in (0 : ℝ)..u, counterexampleIntegrand s i₀ y b t) -
          (∫ t in (0 : ℝ)..u, counterexamplePolyIntegrand s i₀ y b t) =
          ∫ t in (0 : ℝ)..u, (counterexampleIntegrand s i₀ y b t -
            counterexamplePolyIntegrand s i₀ y b t) :=
        (intervalIntegral.integral_sub (h1_cont.intervalIntegrable 0 u)
          (h2_cont.intervalIntegrable 0 u)).symm
      have hiv : (∫ t in (0 : ℝ)..v, counterexampleIntegrand s i₀ y b t) -
          (∫ t in (0 : ℝ)..v, counterexamplePolyIntegrand s i₀ y b t) =
          ∫ t in (0 : ℝ)..v, (counterexampleIntegrand s i₀ y b t -
            counterexamplePolyIntegrand s i₀ y b t) :=
        (intervalIntegral.integral_sub (h1_cont.intervalIntegrable 0 v)
          (h2_cont.intervalIntegrable 0 v)).symm
      change (∫ t in (0 : ℝ)..v, counterexampleIntegrand s i₀ y b t) -
          (∫ t in (0 : ℝ)..v, counterexamplePolyIntegrand s i₀ y b t) -
          ((∫ t in (0 : ℝ)..u, counterexampleIntegrand s i₀ y b t) -
            (∫ t in (0 : ℝ)..u, counterexamplePolyIntegrand s i₀ y b t)) = _
      rw [hiu, hiv, sub_eq_iff_eq_add, add_comm]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hdiff_cont.intervalIntegrable 0 u) (hdiff_cont.intervalIntegrable u v)).symm
    have habs_int_nonneg : ∀ a c : ℝ, a ≤ c →
        |∫ t in a..c, (counterexampleIntegrand s i₀ y b t -
          counterexamplePolyIntegrand s i₀ y b t)| ≤ D * (c - a) := by
      intro a c hac
      calc |∫ t in a..c, (counterexampleIntegrand s i₀ y b t -
              counterexamplePolyIntegrand s i₀ y b t)|
          ≤ ∫ t in a..c, |counterexampleIntegrand s i₀ y b t -
              counterexamplePolyIntegrand s i₀ y b t| :=
            intervalIntegral.abs_integral_le_integral_abs hac
        _ ≤ ∫ _t in a..c, D :=
            intervalIntegral.integral_mono_on hac (hdiff_cont.abs.intervalIntegrable a c)
              (continuous_const.intervalIntegrable a c) fun t _ ↦ hpt_D t
        _ = D * (c - a) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hzero0 : counterexampleFun s i₀ y b 0 - counterexamplePoly s i₀ y b 0 = 0 := by
      simp [counterexampleFun, counterexamplePoly]
    have hzero_pi : ∀ t : ℝ, Mbar * b ≤ |t| → |t| ≤ Real.pi →
        counterexampleIntegrand s i₀ y b t - counterexamplePolyIntegrand s i₀ y b t = 0 := by
      intro t ht1 ht2
      rw [counterexampleIntegrand_eq hy b t, balancedCutoffFun_eq_one hy hb_pos hb_lt ht1 ht2,
        one_mul, sub_self]
    rcases le_or_gt |z| (Mbar * b) with hz_le | hz_gt
    · have h0z := hdiff_int 0 z
      rw [hzero0, sub_zero] at h0z
      rw [h0z]
      rcases le_or_gt 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0] at hz_le
        calc |∫ t in (0 : ℝ)..z, (counterexampleIntegrand s i₀ y b t -
                counterexamplePolyIntegrand s i₀ y b t)|
            ≤ D * (z - 0) := habs_int_nonneg 0 z hz0
          _ ≤ D * (Mbar * b) := mul_le_mul_of_nonneg_left (by linarith) hD_nn
          _ = (Mbar * b) * D := mul_comm _ _
      · rw [abs_of_neg hz0] at hz_le
        rw [intervalIntegral.integral_symm z 0, abs_neg]
        calc |∫ t in z..0, (counterexampleIntegrand s i₀ y b t -
                counterexamplePolyIntegrand s i₀ y b t)|
            ≤ D * (0 - z) := habs_int_nonneg z 0 hz0.le
          _ ≤ D * (Mbar * b) := mul_le_mul_of_nonneg_left (by linarith) hD_nn
          _ = (Mbar * b) * D := mul_comm _ _
    · rcases le_or_gt 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0] at hz_gt
        have h1 := hdiff_int 0 (Mbar * b)
        rw [hzero0, sub_zero] at h1
        have h2 := hdiff_int (Mbar * b) z
        have htail : ∫ t in (Mbar * b)..z, (counterexampleIntegrand s i₀ y b t -
            counterexamplePolyIntegrand s i₀ y b t) = 0 := by
          refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [Set.uIcc_of_le hz_gt.le] at ht
          exact hzero_pi t (by rw [abs_of_nonneg (hMb_pos.le.trans ht.1)]; exact ht.1)
            (by rw [abs_of_nonneg (hMb_pos.le.trans ht.1)]; exact ht.2.trans hz_icc.2)
        rw [htail] at h2
        have heq_Mb : counterexampleFun s i₀ y b z - counterexamplePoly s i₀ y b z =
            counterexampleFun s i₀ y b (Mbar * b) - counterexamplePoly s i₀ y b (Mbar * b) := by
          linarith
        rw [heq_Mb, h1]
        calc |∫ t in (0 : ℝ)..(Mbar * b), (counterexampleIntegrand s i₀ y b t -
                counterexamplePolyIntegrand s i₀ y b t)|
            ≤ D * (Mbar * b - 0) := habs_int_nonneg 0 (Mbar * b) hMb_pos.le
          _ = (Mbar * b) * D := by rw [sub_zero, mul_comm]
      · rw [abs_of_neg hz0] at hz_gt
        have h1 := hdiff_int 0 (-(Mbar * b))
        rw [hzero0, sub_zero] at h1
        have h2 := hdiff_int (-(Mbar * b)) z
        have htail : ∫ t in (-(Mbar * b))..z, (counterexampleIntegrand s i₀ y b t -
            counterexamplePolyIntegrand s i₀ y b t) = 0 := by
          refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [Set.uIcc_of_ge (by linarith : z ≤ -(Mbar * b))] at ht
          have ht_neg : t ≤ 0 := ht.2.trans (by linarith)
          exact hzero_pi t (by rw [abs_of_nonpos ht_neg]; linarith [ht.2])
            (by rw [abs_of_nonpos ht_neg]; linarith [hz_icc.1, ht.1])
        rw [htail] at h2
        have heq_Mb : counterexampleFun s i₀ y b z - counterexamplePoly s i₀ y b z =
            counterexampleFun s i₀ y b (-(Mbar * b)) -
              counterexamplePoly s i₀ y b (-(Mbar * b)) := by
          linarith
        rw [heq_Mb, h1, intervalIntegral.integral_symm (-(Mbar * b)) 0, abs_neg]
        calc |∫ t in (-(Mbar * b))..0, (counterexampleIntegrand s i₀ y b t -
                counterexamplePolyIntegrand s i₀ y b t)|
            ≤ D * (0 - -(Mbar * b)) := habs_int_nonneg (-(Mbar * b)) 0 (by linarith)
          _ = (Mbar * b) * D := by rw [sub_neg_eq_add, zero_add, mul_comm]
  · have hder := supNormPeriodic_deriv_sub_le hy hb_pos hb_lt
    have hD_le : D ≤ gridKernelMax s i₀ y * Mbar ^ 3 * b ^ 3 / 8 := hder.1.trans hder.2
    calc (Mbar * b) * D
        ≤ (Mbar * b) * (gridKernelMax s i₀ y * Mbar ^ 3 * b ^ 3 / 8) :=
          mul_le_mul_of_nonneg_left hD_le hMb_pos.le
      _ = gridKernelMax s i₀ y * Mbar ^ 4 * b ^ 4 / 8 := by ring

/-- **Equation (20)**:
`Q_b''(0) = -(1 / 2) sin^2(b / 2) (Π_*(0) / M) (1 / π) J_N(d^*) < -(1 / (2 π^2)) (m m̃ / M) b^2`. -/
theorem iteratedDeriv_two_counterexamplePoly_zero {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y)) :
    iteratedDeriv 2 (counterexamplePoly s i₀ y b) 0 =
      -(1 / 2 : ℝ) * Real.sin (b / 2) ^ 2 *
        (prodSinHalfPunctured s i₀ y 0 / gridPuncturedMax s i₀ y) *
        ((1 / Real.pi) * jacksonKernel (gridJacksonDegree s i₀ y) (gridTargetDist s i₀ y)) ∧
    iteratedDeriv 2 (counterexamplePoly s i₀ y b) 0 <
      -(1 / (2 * Real.pi ^ 2)) *
        ((gridPuncturedMin s i₀ y * gridKernelMin s i₀ y) / gridPuncturedMax s i₀ y) * b ^ 2 := by
  set N : ℕ := gridJacksonDegree s i₀ y
  set dStar : ℝ := gridTargetDist s i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  set m : ℝ := gridPuncturedMin s i₀ y
  set mT : ℝ := gridKernelMin s i₀ y
  set Mbar : ℝ := gridMbar s i₀ y
  set α : ℝ := gridAlpha s i₀ y b
  set H : ℝ → ℝ := fun x ↦ (1 / Real.pi) *
    (Real.sin ((x - b) / 2) * Real.sin ((x + b) / 2) *
      (prodSinHalfPunctured s i₀ y x / M) *
      (α * jacksonKernel N (x - dStar) + (1 - α) * jacksonKernel N (x + dStar)))
  have hH_cd : ContDiff ℝ 1 H := by
    have hs1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.sin ((x - b) / 2)) :=
      Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)
    have hs2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.sin ((x + b) / 2)) :=
      Real.contDiff_sin.comp ((contDiff_id.add contDiff_const).div_const 2)
    have h1 : ContDiff ℝ (⊤ : ℕ∞) H :=
      contDiff_const.mul (((hs1.mul hs2).mul
        ((prodSinHalfPunctured_contDiff s i₀ y).div_const M)).mul
        ((contDiff_const.mul ((contDiff_jacksonKernel N).comp (contDiff_id.sub contDiff_const))).add
         (contDiff_const.mul ((contDiff_jacksonKernel N).comp (contDiff_id.add contDiff_const)))))
    exact h1.of_le (by exact_mod_cast le_top)
  have hsin_half : HasDerivAt (fun x : ℝ ↦ Real.sin (x / 2)) (1 / 2 : ℝ) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).div_const 2).sin
    simpa using h1
  have hprod_deriv : HasDerivAt (deriv (counterexamplePoly s i₀ y b))
      ((1 / 2 : ℝ) * H 0 + Real.sin (0 / 2) * deriv H 0) 0 := by
    have heq : deriv (counterexamplePoly s i₀ y b) = fun x ↦ Real.sin (x / 2) * H x := by
      ext x
      rw [deriv_counterexamplePoly]
      simp only [counterexamplePolyIntegrand, counterexampleKernelFactor, H, N, dStar, M, α]
      ring
    rw [heq]
    exact hsin_half.mul (hH_cd.differentiable (by decide) 0).hasDerivAt
  have hQ2_eq : iteratedDeriv 2 (counterexamplePoly s i₀ y b) 0 =
      -(1 / 2 : ℝ) * Real.sin (b / 2) ^ 2 *
        (prodSinHalfPunctured s i₀ y 0 / M) * ((1 / Real.pi) * jacksonKernel N dStar) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hprod_deriv.deriv]
    dsimp only [H]
    rw [zero_div, Real.sin_zero, zero_mul, add_zero,
      show (0 - b) / 2 = -(b / 2) by ring, show (0 + b) / 2 = b / 2 by ring,
      zero_sub dStar, zero_add dStar, Real.sin_neg, jacksonKernel_even N dStar]
    ring
  refine ⟨hQ2_eq, ?_⟩
  rw [hQ2_eq]
  have hN1 := one_le_gridJacksonDegree hy
  have hN_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hMbar_gt := two_lt_gridMbar hy
  have hb2_pos : 0 < b / 2 := half_pos hb_pos
  have hb2_lt : b / 2 < Real.pi / 2 := by
    have h2NM : (2 : ℝ) ≤ 2 * (N : ℝ) * Mbar := by nlinarith
    have hb_pi4 : b < Real.pi / 2 := by
      calc b < Real.pi / (2 * (N : ℝ) * Mbar) := hb_lt
        _ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2NM
    linarith
  have hjordan : b / Real.pi < Real.sin (b / 2) := by
    have h := Real.mul_lt_sin hb2_pos hb2_lt
    rw [show (2 / Real.pi) * (b / 2) = b / Real.pi by ring] at h
    exact h
  have hsin_sq : b ^ 2 / Real.pi ^ 2 < Real.sin (b / 2) ^ 2 := by
    have h := pow_lt_pow_left₀ hjordan (by positivity) (by norm_num : 2 ≠ 0)
    rwa [div_pow] at h
  have hd_pos := gridHalfNearestDist_pos hy
  have hm_pos : 0 < m := gridPuncturedMin_pos hy
  have hm_le : m ≤ prodSinHalfPunctured s i₀ y 0 :=
    gridPuncturedMin_le hy ⟨by linarith, by linarith⟩
  have hM_pos : 0 < M := hm_pos.trans_le (gridPuncturedMin_le_max hy)
  have hmT_pos : 0 < mT := gridKernelMin_pos hy
  have hmT_le : mT ≤ (1 / Real.pi) * jacksonKernel N dStar := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))))
        (Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ))) :=
      ⟨by linarith [show 0 < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ)) by positivity],
       by positivity⟩
    have h0 := gridKernelMin_le_sub hy h0_mem
    dsimp only [mT, N, dStar]
    rw [zero_sub, jacksonKernel_even] at h0
    exact h0
  have hpos_prod : (b ^ 2 / Real.pi ^ 2) * (m / M) * mT <
      Real.sin (b / 2) ^ 2 * (prodSinHalfPunctured s i₀ y 0 / M) *
        ((1 / Real.pi) * jacksonKernel N dStar) := by
    have hmM_pos : 0 < m / M := div_pos hm_pos hM_pos
    have hmM_le : m / M ≤ prodSinHalfPunctured s i₀ y 0 / M :=
      div_le_div_of_nonneg_right hm_le hM_pos.le
    have hA : (b ^ 2 / Real.pi ^ 2) * (m / M) <
        Real.sin (b / 2) ^ 2 * (prodSinHalfPunctured s i₀ y 0 / M) := by
      have h1 : (b ^ 2 / Real.pi ^ 2) * (m / M) < Real.sin (b / 2) ^ 2 * (m / M) :=
        mul_lt_mul_of_pos_right hsin_sq hmM_pos
      have h2 : Real.sin (b / 2) ^ 2 * (m / M) ≤
          Real.sin (b / 2) ^ 2 * (prodSinHalfPunctured s i₀ y 0 / M) :=
        mul_le_mul_of_nonneg_left hmM_le (sq_nonneg _)
      exact h1.trans_le h2
    have hA_pos : 0 < (b ^ 2 / Real.pi ^ 2) * (m / M) := mul_pos (by positivity) hmM_pos
    have h1 : ((b ^ 2 / Real.pi ^ 2) * (m / M)) * mT <
        (Real.sin (b / 2) ^ 2 * (prodSinHalfPunctured s i₀ y 0 / M)) * mT :=
      mul_lt_mul_of_pos_right hA hmT_pos
    have h2 : (Real.sin (b / 2) ^ 2 * (prodSinHalfPunctured s i₀ y 0 / M)) * mT ≤
        (Real.sin (b / 2) ^ 2 * (prodSinHalfPunctured s i₀ y 0 / M)) *
          ((1 / Real.pi) * jacksonKernel N dStar) :=
      mul_le_mul_of_nonneg_left hmT_le (hA_pos.trans hA).le
    exact h1.trans_le h2
  have hpos_half := mul_lt_mul_of_pos_left hpos_prod (by positivity : (0 : ℝ) < 1 / 2)
  rw [show (1 / 2 : ℝ) * (b ^ 2 / Real.pi ^ 2 * (m / M) * mT) =
      (1 / (2 * Real.pi ^ 2)) * (m * mT / M) * b ^ 2 by ring] at hpos_half
  linarith

private lemma iteratedDeriv_linear_comb_le {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂)
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    (c₁ c₂ d₁ d₂ : ℝ) (hc₁ : |c₁| ≤ 1) (hc₂ : |c₂| ≤ 1) (hd₁ : |d₁| ≤ 1) (hd₂ : |d₂| ≤ 1)
    (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (fun t ↦ c₁ * f₁ t + c₂ * f₂ t + d₁ * g₁ t + d₂ * g₂ t) x| ≤
      |iteratedDeriv k f₁ x| + |iteratedDeriv k f₂ x| +
        |iteratedDeriv k g₁ x| + |iteratedDeriv k g₂ x| := by
  have hf₁k : ContDiffAt ℝ k f₁ x := (hf₁.of_le (by exact_mod_cast le_top)).contDiffAt
  have hf₂k : ContDiffAt ℝ k f₂ x := (hf₂.of_le (by exact_mod_cast le_top)).contDiffAt
  have hg₁k : ContDiffAt ℝ k g₁ x := (hg₁.of_le (by exact_mod_cast le_top)).contDiffAt
  have hg₂k : ContDiffAt ℝ k g₂ x := (hg₂.of_le (by exact_mod_cast le_top)).contDiffAt
  set F₁ : ℝ → ℝ := fun t ↦ c₁ * f₁ t
  set F₂ : ℝ → ℝ := fun t ↦ c₂ * f₂ t
  set G₁ : ℝ → ℝ := fun t ↦ d₁ * g₁ t
  set G₂ : ℝ → ℝ := fun t ↦ d₂ * g₂ t
  have hF₁ : ContDiffAt ℝ k F₁ x := contDiffAt_const.mul hf₁k
  have hF₂ : ContDiffAt ℝ k F₂ x := contDiffAt_const.mul hf₂k
  have hG₁ : ContDiffAt ℝ k G₁ x := contDiffAt_const.mul hg₁k
  have hG₂ : ContDiffAt ℝ k G₂ x := contDiffAt_const.mul hg₂k
  set H₂ : ℝ → ℝ := fun t ↦ F₁ t + F₂ t
  set H₃ : ℝ → ℝ := fun t ↦ H₂ t + G₁ t
  have hH₂ : ContDiffAt ℝ k H₂ x := hF₁.add hF₂
  have hH₃ : ContDiffAt ℝ k H₃ x := hH₂.add hG₁
  have hfun_eq : (fun t ↦ c₁ * f₁ t + c₂ * f₂ t + d₁ * g₁ t + d₂ * g₂ t) = H₃ + G₂ := rfl
  rw [hfun_eq, iteratedDeriv_add hH₃ hG₂]
  change |iteratedDeriv k (H₂ + G₁) x + iteratedDeriv k G₂ x| ≤ _
  rw [iteratedDeriv_add hH₂ hG₁]
  change |iteratedDeriv k (F₁ + F₂) x + iteratedDeriv k G₁ x + iteratedDeriv k G₂ x| ≤ _
  rw [iteratedDeriv_add hF₁ hF₂]
  have hF₁_eq : iteratedDeriv k F₁ x = c₁ * iteratedDeriv k f₁ x :=
    iteratedDeriv_const_mul c₁ hf₁k
  have hF₂_eq : iteratedDeriv k F₂ x = c₂ * iteratedDeriv k f₂ x :=
    iteratedDeriv_const_mul c₂ hf₂k
  have hG₁_eq : iteratedDeriv k G₁ x = d₁ * iteratedDeriv k g₁ x :=
    iteratedDeriv_const_mul d₁ hg₁k
  have hG₂_eq : iteratedDeriv k G₂ x = d₂ * iteratedDeriv k g₂ x :=
    iteratedDeriv_const_mul d₂ hg₂k
  rw [hF₁_eq, hF₂_eq, hG₁_eq, hG₂_eq]
  have ha1 : |c₁ * iteratedDeriv k f₁ x| ≤ |iteratedDeriv k f₁ x| :=
    by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hc₁ (abs_nonneg _)).trans_eq (one_mul _)
  have ha2 : |c₂ * iteratedDeriv k f₂ x| ≤ |iteratedDeriv k f₂ x| :=
    by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hc₂ (abs_nonneg _)).trans_eq (one_mul _)
  have hb1 : |d₁ * iteratedDeriv k g₁ x| ≤ |iteratedDeriv k g₁ x| :=
    by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hd₁ (abs_nonneg _)).trans_eq (one_mul _)
  have hb2 : |d₂ * iteratedDeriv k g₂ x| ≤ |iteratedDeriv k g₂ x| :=
    by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hd₂ (abs_nonneg _)).trans_eq (one_mul _)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha1 ha2)) hb1)) hb2)

private lemma continuous_iteratedDeriv_of_top {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    Continuous (iteratedDeriv k f) := by
  have hk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  exact hk.continuous_iteratedDeriv k le_rfl

private lemma periodic_iteratedDeriv_of_top {f : ℝ → ℝ} {T : ℝ}
    (hper : Function.Periodic f T) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) T := by
  induction k generalizing f with
  | zero => simpa using hper
  | succ n ih =>
    have hcd := contDiff_infty_iff_deriv.mp hf
    have hderiv_per : Function.Periodic (deriv f) T := fun x ↦ by
      have hd := (hcd.1 (x + T)).hasDerivAt.comp_add_const x T
      have heq : (fun y ↦ f (y + T)) = f := funext hper
      rw [heq] at hd
      exact hd.deriv.symm
    rw [iteratedDeriv_succ']
    exact ih hderiv_per hcd.2

/-- Uniform $b$-independent bound on the $(k + 1)$-st derivative norm of `Q_b`:
there exists `M_k > 0` depending only on `s, i₀, y, k` such that `‖Q_b^{(k+1)}‖ < M_k` for
all `b` in regime (9). -/
theorem exists_uniform_iteratedDeriv_bound {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (k : ℕ) :
    ∃ Mk : ℝ, 0 < Mk ∧ ∀ {b : ℝ}, 0 < b →
      b < Real.pi / (2 * (gridJacksonDegree s i₀ y : ℝ) * gridMbar s i₀ y) →
      supNormPeriodic (iteratedDeriv (k + 1) (counterexamplePoly s i₀ y b)) < Mk := by
  set N : ℕ := gridJacksonDegree s i₀ y
  set dStar : ℝ := gridTargetDist s i₀ y
  set M : ℝ := gridPuncturedMax s i₀ y
  set phiP : ℝ → ℝ := fun x ↦ (1 / (Real.pi * M)) * prodSinHalf s y x * jacksonKernel N (x - dStar)
  set phiM : ℝ → ℝ := fun x ↦ (1 / (Real.pi * M)) * prodSinHalf s y x * jacksonKernel N (x + dStar)
  set psiP : ℝ → ℝ := fun x ↦ Real.cos x * phiP x
  set psiM : ℝ → ℝ := fun x ↦ Real.cos x * phiM x
  have hphiP_cd : ContDiff ℝ (⊤ : ℕ∞) phiP :=
    (contDiff_const.mul (prodSinHalf_contDiff s y)).mul
      ((contDiff_jacksonKernel N).comp (contDiff_id.sub contDiff_const))
  have hphiM_cd : ContDiff ℝ (⊤ : ℕ∞) phiM :=
    (contDiff_const.mul (prodSinHalf_contDiff s y)).mul
      ((contDiff_jacksonKernel N).comp (contDiff_id.add contDiff_const))
  have hpsiP_cd : ContDiff ℝ (⊤ : ℕ∞) psiP := Real.contDiff_cos.mul hphiP_cd
  have hpsiM_cd : ContDiff ℝ (⊤ : ℕ∞) psiM := Real.contDiff_cos.mul hphiM_cd
  have hphiP_per : Function.Periodic phiP (2 * Real.pi) := fun x ↦ by
    dsimp only [phiP]
    rw [prodSinHalf_periodic s y x,
      show x + 2 * Real.pi - dStar = (x - dStar) + 2 * Real.pi by ring,
      jacksonKernel_periodic N (x - dStar)]
  have hphiM_per : Function.Periodic phiM (2 * Real.pi) := fun x ↦ by
    dsimp only [phiM]
    rw [prodSinHalf_periodic s y x,
      show x + 2 * Real.pi + dStar = (x + dStar) + 2 * Real.pi by ring,
      jacksonKernel_periodic N (x + dStar)]
  have hpsiP_per : Function.Periodic psiP (2 * Real.pi) := Real.cos_periodic.mul hphiP_per
  have hpsiM_per : Function.Periodic psiM (2 * Real.pi) := Real.cos_periodic.mul hphiM_per
  set Mk : ℝ :=
    supNormPeriodic (iteratedDeriv k phiP) + supNormPeriodic (iteratedDeriv k phiM) +
    supNormPeriodic (iteratedDeriv k psiP) + supNormPeriodic (iteratedDeriv k psiM) + 1
  have hMk_pos : 0 < Mk := by
    have h1 := supNormPeriodic_nonneg (iteratedDeriv k phiP)
    have h2 := supNormPeriodic_nonneg (iteratedDeriv k phiM)
    have h3 := supNormPeriodic_nonneg (iteratedDeriv k psiP)
    have h4 := supNormPeriodic_nonneg (iteratedDeriv k psiM)
    dsimp only [Mk]
    linarith
  refine ⟨Mk, hMk_pos, fun {b} hb_pos hb_lt ↦ ?_⟩
  set α : ℝ := gridAlpha s i₀ y b
  have hα0 := gridAlpha_pos hy hb_pos hb_lt
  have hα1 := gridAlpha_lt_one hy hb_pos hb_lt
  have hα_sub_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hα_sub_le : 1 - α ≤ 1 := sub_le_self 1 hα0.le
  set c₁ : ℝ := (Real.cos b / 2) * α
  set c₂ : ℝ := (Real.cos b / 2) * (1 - α)
  set d₁ : ℝ := -(1 / 2 : ℝ) * α
  set d₂ : ℝ := -(1 / 2 : ℝ) * (1 - α)
  have hcos_half : |Real.cos b / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one b]
  have hc₁ : |c₁| ≤ 1 := by
    rw [abs_mul, abs_of_pos hα0]
    exact (mul_le_mul hcos_half hα1.le hα0.le zero_le_one).trans_eq (mul_one _)
  have hc₂ : |c₂| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hα_sub_nn]
    exact (mul_le_mul hcos_half hα_sub_le hα_sub_nn zero_le_one).trans_eq (mul_one _)
  have hd₁ : |d₁| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hα0]
    exact (mul_le_mul (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hα1.le hα0.le zero_le_one).trans_eq (mul_one _)
  have hd₂ : |d₂| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hα_sub_nn]
    exact (mul_le_mul (by norm_num : (1 / 2 : ℝ) ≤ 1) hα_sub_le hα_sub_nn
      zero_le_one).trans_eq (mul_one _)
  have hderiv_eq : deriv (counterexamplePoly s i₀ y b) =
      fun x ↦ c₁ * phiP x + c₂ * phiM x + d₁ * psiP x + d₂ * psiM x := by
    ext x
    rw [deriv_counterexamplePoly, counterexamplePolyIntegrand_eq hy b x, troughIntegrand_def,
      sin_half_sub_mul_add_eq b x]
    dsimp only [phiP, phiM, psiP, psiM, c₁, c₂, d₁, d₂, M, N, dStar, α]
    ring
  have hpt : ∀ x : ℝ, |iteratedDeriv (k + 1) (counterexamplePoly s i₀ y b) x| ≤ Mk - 1 := by
    intro x
    rw [iteratedDeriv_succ', hderiv_eq]
    have hcomb := iteratedDeriv_linear_comb_le hphiP_cd hphiM_cd hpsiP_cd hpsiM_cd
      c₁ c₂ d₁ d₂ hc₁ hc₂ hd₁ hd₂ k x
    have hp1 := abs_le_supNormPeriodic (periodic_iteratedDeriv_of_top hphiP_per hphiP_cd k)
      (continuous_iteratedDeriv_of_top hphiP_cd k) x
    have hp2 := abs_le_supNormPeriodic (periodic_iteratedDeriv_of_top hphiM_per hphiM_cd k)
      (continuous_iteratedDeriv_of_top hphiM_cd k) x
    have hp3 := abs_le_supNormPeriodic (periodic_iteratedDeriv_of_top hpsiP_per hpsiP_cd k)
      (continuous_iteratedDeriv_of_top hpsiP_cd k) x
    have hp4 := abs_le_supNormPeriodic (periodic_iteratedDeriv_of_top hpsiM_per hpsiM_cd k)
      (continuous_iteratedDeriv_of_top hpsiM_cd k) x
    dsimp only [Mk]
    linarith
  exact (supNormPeriodic_le hpt).trans_lt (by linarith)

end QuantitativeBounds

end Papers.arxiv_1404_6338
