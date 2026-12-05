module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1404_4325.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Complex and Real Principal-Value Dispersion Identities

Section 4 dispersion calculus and principal-value identities in
`main.tex` (`arXiv:1404.4325v1`), proved under standard Lean axioms:

- Continuity, $C^\infty$ smoothness, derivatives, and strict monotonicity of `realDispersion`.
- Exact complex-shift principal-value cancellation `complexDispersionPV_eq_zero` and
  `tendsto_complexDispersionPV_zero` (Eq. (4.20)) via Cauchy's theorem on the unit circle.
- Real symmetric principal-value vanishing with momentum cutoffs $|q - k| \ge \varepsilon$ and
  dispersion cutoffs $|\omega(q) - \omega(k)| \ge \varepsilon$, together with uniform
  $O((\sin k)^{-1})$ truncation bounds for all $k \in (0, \pi)$ and $\varepsilon > 0$.

## Main declarations

- `continuous_realDispersion`, `contDiff_realDispersion`, `hasDerivAt_realDispersion`,
  `deriv_realDispersion`, `strictMonoOn_realDispersion`: dispersion calculus API.
- `complexDispersionPV_eq_zero`, `tendsto_complexDispersionPV_zero`: complex-shift cancellation
  (Eq. (4.20)).
- `realDispersion_sub_eq_four_sin_mul_sin`, `abs_integral_inv_realDispersion_sub_le`,
  `tendsto_symmetric_inv_realDispersion_sub`,
  `abs_integral_dispersion_inv_realDispersion_sub_le`,
  `tendsto_symmetric_dispersion_inv_realDispersion_sub`: real symmetric principal values and
  uniform $O((\sin k)^{-1})$ bounds.

## Source correspondence

Corresponds to Section 4 (Eq. (4.20), lines 522–544) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Papers.arxiv_1404_4325

/-! ### 1. Dispersion Calculus and Complex Principal-Value Cancellation -/

/-- Continuity of `realDispersion` on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_realDispersion : Continuous realDispersion := by
  rw [show realDispersion = fun p : ℝ ↦ 2 - 2 * Real.cos p from funext realDispersion_def]
  fun_prop

/-- Smoothness ($C^\infty$) of `realDispersion` on $\mathbb{R}$. -/
theorem contDiff_realDispersion : ContDiff ℝ (⊤ : ℕ∞) realDispersion := by
  rw [show realDispersion = fun p : ℝ ↦ 2 - 2 * Real.cos p from funext realDispersion_def]
  exact contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)

/-- Differentiability of `realDispersion` with derivative $2\sin p$. -/
theorem hasDerivAt_realDispersion (p : ℝ) : HasDerivAt realDispersion (2 * Real.sin p) p := by
  simpa only [zero_sub, mul_neg, neg_neg] using
    ((hasDerivAt_const p (2 : ℝ)).sub ((Real.hasDerivAt_cos p).const_mul 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by rw [realDispersion_def]; rfl)

/-- Derivative formula $\omega'(p) = 2\sin p$ on $\mathbb{R}$. -/
@[simp] theorem deriv_realDispersion (p : ℝ) : deriv realDispersion p = 2 * Real.sin p :=
  (hasDerivAt_realDispersion p).deriv

/-- Strict monotonicity of `realDispersion` on $[0, \pi]$. -/
theorem strictMonoOn_realDispersion : StrictMonoOn realDispersion (Set.Icc 0 Real.pi) :=
  fun _ hx _ hy hxy ↦ by
    rw [realDispersion_def, realDispersion_def]; linarith [Real.strictAntiOn_cos hx hy hxy]

private lemma quad_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) (k : ℝ) :
    w ^ 2 - 2 * (Real.cos k : ℂ) * w + 1 ≠ 0 := by
  have hsum : Complex.exp (Complex.I * (k : ℂ)) + Complex.exp (-Complex.I * (k : ℂ)) =
      2 * (Real.cos k : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos,
      show Complex.I * (k : ℂ) = (k : ℂ) * Complex.I by ring,
      show -Complex.I * (k : ℂ) = (-((k : ℂ))) * Complex.I by ring]
    ring
  have hprod : Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [show w ^ 2 - 2 * (Real.cos k : ℂ) * w + 1 = (w - Complex.exp (Complex.I * (k : ℂ))) *
      (w - Complex.exp (-Complex.I * (k : ℂ))) by linear_combination w * hsum - hprod]
  refine mul_ne_zero (fun h0 ↦ ?_) (fun h0 ↦ ?_)
  · have : ‖Complex.exp (Complex.I * (k : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    linarith [sub_eq_zero.mp h0 ▸ hw]
  · have : ‖Complex.exp (-Complex.I * (k : ℂ))‖ = 1 := by
      rw [show -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    linarith [sub_eq_zero.mp h0 ▸ hw]

/-- Exact complex-shift principal-value cancellation for $(\omega(q \pm \mathrm{i}\varepsilon) -
\omega(k))^{-\nu}$ on $[0, \pi]$ for all $\nu \ge 1$, $k \in \mathbb{R}$, and $\varepsilon > 0$
(Eq. (4.20)). -/
theorem complexDispersionPV_eq_zero {ν : ℕ} (hν : 1 ≤ ν) (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ q in (0 : ℝ)..Real.pi,
        (dispersion (Complex.exp (Complex.I * ((q : ℂ) + Complex.I * (ε : ℂ)))) -
          (realDispersion k : ℂ))⁻¹ ^ ν) +
      (∫ q in (0 : ℝ)..Real.pi,
        (dispersion (Complex.exp (Complex.I * ((q : ℂ) - Complex.I * (ε : ℂ)))) -
          (realDispersion k : ℂ))⁻¹ ^ ν) = 0 := by
  let g : ℝ → ℂ := fun q ↦
    (dispersion (Complex.exp (Complex.I * ((q : ℂ) + Complex.I * (ε : ℂ)))) -
      (realDispersion k : ℂ))⁻¹ ^ ν
  have hr_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  let r : ℂ := (Real.exp (-ε) : ℂ)
  have hrC_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let f : ℂ → ℂ := fun z ↦
    Complex.I⁻¹ * (-r) ^ ν * z ^ (ν - 1) / (r ^ 2 * z ^ 2 - 2 * (Real.cos k : ℂ) * r * z + 1) ^ ν
  have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (r ^ 2 * z ^ 2 - 2 * (Real.cos k : ℂ) * r * z + 1) ^ ν ≠ 0 := fun z hz ↦ by
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hr_lt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnorm_w : ‖r * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; nlinarith
    rw [show r ^ 2 * z ^ 2 - 2 * (Real.cos k : ℂ) * r * z + 1 =
      (r * z) ^ 2 - 2 * (Real.cos k : ℂ) * (r * z) + 1 by ring]
    exact pow_ne_zero ν (quad_ne_zero_of_norm_lt_one hnorm_w k)
  have hcb : DifferentiableOn ℂ f (Metric.closedBall 0 1) :=
    ((by fun_prop : Differentiable ℂ _).differentiableOn).div
      ((by fun_prop : Differentiable ℂ _).differentiableOn) hden_ne
  have hcircle : ∮ z in C(0, 1), f z = 0 :=
    (⟨hcb.mono Metric.ball_subset_closedBall,
      by rw [closure_ball 0 one_ne_zero]; exact hcb.continuousOn⟩ :
      DiffContOnCl ℂ f (Metric.ball 0 1)).circleIntegral_eq_zero zero_le_one
  have hg_eq : ∀ q : ℝ, g q = deriv (circleMap 0 1) q • f (circleMap 0 1 q) := fun q ↦ by
    let z : ℂ := circleMap 0 1 q
    have hzne : z ≠ 0 := by simp [z, circleMap_zero, Complex.exp_ne_zero]
    have hzeq : Complex.exp (Complex.I * ((q : ℂ) + Complex.I * (ε : ℂ))) = r * z := by
      have hzc : z = Complex.exp (Complex.I * (q : ℂ)) := by simp [z, circleMap_zero, mul_comm]
      rw [hzc, show Complex.I * ((q : ℂ) + Complex.I * (ε : ℂ)) = ((-ε : ℝ) : ℂ) +
        Complex.I * (q : ℂ) by push_cast; linear_combination Complex.I_sq * (ε : ℂ),
        Complex.exp_add, ← Complex.ofReal_exp]
    have hsub : dispersion (r * z) - (realDispersion k : ℂ) =
        -(r ^ 2 * z ^ 2 - 2 * (Real.cos k : ℂ) * r * z + 1) / (r * z) := by
      rw [dispersion_def, realDispersion_def]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hrC_ne, hzne]; ring
    have hpow : z * z ^ (ν - 1) = z ^ ν := by conv_rhs => rw [← Nat.sub_add_cancel hν, pow_succ']
    dsimp only [g]; change _ = deriv (circleMap 0 1) q • f z; dsimp only [f]
    rw [deriv_circleMap, smul_eq_mul, hzeq, hsub, inv_div, div_neg, ← neg_div, div_pow,
      show (-(r * z)) ^ ν = (-r) ^ ν * z ^ ν by ring]
    change _ = z * Complex.I * (Complex.I⁻¹ * (-r) ^ ν * z ^ (ν - 1) / _)
    rw [← hpow]; field_simp [Complex.I_ne_zero]
  have hcont_g : Continuous g := by
    rw [show g = fun q ↦ (circleMap 0 1 q * Complex.I) • f (circleMap 0 1 q) from
      (funext fun q ↦ by rw [hg_eq q, deriv_circleMap])]
    exact ((continuous_circleMap 0 1).mul continuous_const).smul
      (hcb.continuousOn.comp_continuous (continuous_circleMap 0 1) fun q ↦ by
        simp [Metric.mem_closedBall, dist_zero_right, circleMap_zero,
          Complex.norm_exp_ofReal_mul_I])
  have hg_per : Function.Periodic g (2 * Real.pi) := fun q ↦ by
    dsimp only [g]
    have he : Complex.exp (Complex.I * (((q + 2 * Real.pi : ℝ) : ℂ) + Complex.I * (ε : ℂ))) =
        Complex.exp (Complex.I * ((q : ℂ) + Complex.I * (ε : ℂ))) := by
      push_cast
      rw [show Complex.I * ((q : ℂ) + 2 * Real.pi + Complex.I * (ε : ℂ)) =
          Complex.I * ((q : ℂ) + Complex.I * (ε : ℂ)) + 2 * Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [he]
  have hneg : (∫ q in (0 : ℝ)..Real.pi,
      (dispersion (Complex.exp (Complex.I * ((q : ℂ) - Complex.I * (ε : ℂ)))) -
        (realDispersion k : ℂ))⁻¹ ^ ν) = ∫ q in (-Real.pi)..(0 : ℝ), g q := by
    have h1 : (∫ q in (0 : ℝ)..Real.pi,
        (dispersion (Complex.exp (Complex.I * ((q : ℂ) - Complex.I * (ε : ℂ)))) -
          (realDispersion k : ℂ))⁻¹ ^ ν) = ∫ q in (0 : ℝ)..Real.pi, g (-q) :=
      intervalIntegral.integral_congr fun q _ ↦ by
        dsimp only [g]
        rw [Complex.ofReal_neg, show Complex.exp (Complex.I * ((-q : ℂ) + Complex.I * (ε : ℂ))) =
            (Complex.exp (Complex.I * ((q : ℂ) - Complex.I * (ε : ℂ))))⁻¹ by
          rw [← Complex.exp_neg]; congr 1; ring, dispersion_inv]
    rw [h1, intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) (f := g), neg_zero]
  have hadd : (∫ q in (0 : ℝ)..Real.pi, g q) + ∫ q in Real.pi..(2 * Real.pi), g q =
      ∫ q in (0 : ℝ)..(2 * Real.pi), g q :=
    intervalIntegral.integral_add_adjacent_intervals (hcont_g.intervalIntegrable 0 Real.pi)
      (hcont_g.intervalIntegrable Real.pi (2 * Real.pi))
  have hper : ∫ q in (-Real.pi)..(0 : ℝ), g q = ∫ q in Real.pi..(2 * Real.pi), g q := by
    have hshift : ∫ q in Real.pi..(2 * Real.pi), g q =
        ∫ q in Real.pi..(2 * Real.pi), g (q - 2 * Real.pi) :=
      intervalIntegral.integral_congr fun q _ ↦ by
        have h := hg_per (q - 2 * Real.pi)
        rwa [sub_add_cancel] at h
    rw [hshift, intervalIntegral.integral_comp_sub_right g (2 * Real.pi),
      show Real.pi - 2 * Real.pi = -Real.pi by ring, sub_self]
  change (∫ q in (0 : ℝ)..Real.pi, g q) + _ = 0
  rw [hneg, hper, hadd, ← hcircle, circleIntegral]
  exact intervalIntegral.integral_congr fun q _ ↦ hg_eq q

/-- Limit as $\varepsilon \to 0^+$ of the complex-shifted dispersion principal-value sum on
$[0, \pi]$ (Eq. (4.20)). -/
theorem tendsto_complexDispersionPV_zero {ν : ℕ} (hν : 1 ≤ ν) (k : ℝ) :
    Tendsto (fun ε : ℝ ↦
      (∫ q in (0 : ℝ)..Real.pi,
          (dispersion (Complex.exp (Complex.I * ((q : ℂ) + Complex.I * (ε : ℂ)))) -
            (realDispersion k : ℂ))⁻¹ ^ ν) +
        (∫ q in (0 : ℝ)..Real.pi,
          (dispersion (Complex.exp (Complex.I * ((q : ℂ) - Complex.I * (ε : ℂ)))) -
            (realDispersion k : ℂ))⁻¹ ^ ν))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (complexDispersionPV_eq_zero hν k hε).symm

/-! ### 2. Real Symmetric Principal-Value Limits and Uniform Bounds -/

/-- Trigonometric factorization
$\omega(q) - \omega(k) = 4 \sin\frac{q - k}{2} \sin\frac{q + k}{2}$. -/
theorem realDispersion_sub_eq_four_sin_mul_sin (q k : ℝ) :
    realDispersion q - realDispersion k =
      4 * Real.sin ((q - k) / 2) * Real.sin ((q + k) / 2) := by
  rw [realDispersion_def, realDispersion_def]
  have h1 := Real.cos_add ((q + k) / 2) ((q - k) / 2)
  have h2 := Real.cos_sub ((q + k) / 2) ((q - k) / 2)
  rw [show (q + k) / 2 + (q - k) / 2 = q by ring] at h1
  rw [show (q + k) / 2 - (q - k) / 2 = k by ring] at h2
  linarith

private lemma log_neg_eq (x : ℝ) : Real.log (-x) = Real.log x := by
  rw [← Real.log_abs (-x), abs_neg, Real.log_abs]

private def dispersionInvAntideriv (k q : ℝ) : ℝ :=
  (2 * Real.sin k)⁻¹ * Real.log (Real.sin ((q - k) / 2) / Real.sin ((q + k) / 2))

private lemma dispersionInvAntideriv_pi (k : ℝ) : dispersionInvAntideriv k Real.pi = 0 := by
  rw [dispersionInvAntideriv,
    show (Real.pi - k) / 2 = Real.pi / 2 - k / 2 by ring, Real.sin_pi_div_two_sub,
    show (Real.pi + k) / 2 = k / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  by_cases hc : Real.cos (k / 2) = 0 <;> simp [hc]

private lemma sin_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2

private lemma sin_sub_half_ne_zero {k q : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (hq : q ∈ Set.Icc 0 Real.pi) (hqk : q ≠ k) : Real.sin ((q - k) / 2) ≠ 0 := by
  rcases lt_or_gt_of_ne hqk with hlt | hgt
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (k - q) / 2)
      (by linarith [hk.2, hq.1])
    rw [show (q - k) / 2 = -((k - q) / 2) by ring, Real.sin_neg]; linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hk.1, hq.2])).ne'

private lemma sin_add_half_pos {k q : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (hq : q ∈ Set.Icc 0 Real.pi) : 0 < Real.sin ((q + k) / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hk.1, hq.1]) (by linarith [hk.2, hq.2])

private lemma hasDerivAt_dispersionInvAntideriv {k q : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (hq : q ∈ Set.Icc 0 Real.pi) (hqk : q ≠ k) :
    HasDerivAt (dispersionInvAntideriv k) (realDispersion q - realDispersion k)⁻¹ q := by
  have hs1 := sin_sub_half_ne_zero hk hq hqk
  have hs2 := (sin_add_half_pos hk hq).ne'; have hsk := (sin_pos_of_mem_Ioo hk).ne'
  refine (((((hasDerivAt_id' q).sub_const k).div_const 2).sin.div
    (((hasDerivAt_id' q).add_const k).div_const 2).sin hs2).log
    (div_ne_zero hs1 hs2)).const_mul (2 * Real.sin k)⁻¹ |>.congr_deriv ?_
  have hsin_sub : Real.sin ((q + k) / 2) * Real.cos ((q - k) / 2) -
      Real.sin ((q - k) / 2) * Real.cos ((q + k) / 2) = Real.sin k := by
    have h := Real.sin_sub ((q + k) / 2) ((q - k) / 2)
    rw [show (q + k) / 2 - (q - k) / 2 = k by ring] at h; linarith
  have hqdiv : ((fun t ↦ Real.sin ((t - k) / 2)) / fun t ↦ Real.sin ((t + k) / 2)) q =
      Real.sin ((q - k) / 2) / Real.sin ((q + k) / 2) := rfl
  rw [hqdiv, realDispersion_sub_eq_four_sin_mul_sin]
  calc (2 * Real.sin k)⁻¹ *
        ((Real.cos ((q - k) / 2) * (1 / 2) * Real.sin ((q + k) / 2) -
          Real.sin ((q - k) / 2) * (Real.cos ((q + k) / 2) * (1 / 2))) /
          Real.sin ((q + k) / 2) ^ 2 / (Real.sin ((q - k) / 2) / Real.sin ((q + k) / 2)))
      = (Real.sin ((q + k) / 2) * Real.cos ((q - k) / 2) -
          Real.sin ((q - k) / 2) * Real.cos ((q + k) / 2)) /
          (4 * Real.sin k * Real.sin ((q - k) / 2) * Real.sin ((q + k) / 2)) := by
          field_simp [hsk, hs1, hs2]; ring
    _ = _ := by rw [hsin_sub]; field_simp [hsk, hs1, hs2]

private lemma intervalIntegrable_inv_realDispersion_sub {k a b : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) (hk_not : ∀ q ∈ Set.Icc a b, q ≠ k) :
    IntervalIntegrable (fun q ↦ (realDispersion q - realDispersion k)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]; intro q hq
  refine (ContinuousAt.inv₀ (by fun_prop) ?_).continuousWithinAt
  rw [realDispersion_sub_eq_four_sin_mul_sin]
  have hqIcc : q ∈ Set.Icc 0 Real.pi := ⟨ha.trans hq.1, hq.2.trans hb⟩
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sin_sub_half_ne_zero hk hqIcc (hk_not q hq)))
    (sin_add_half_pos hk hqIcc).ne'

private lemma abs_log_sin_div_sin_le {x y c : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) (hc : 1 ≤ c)
    (h1 : min x (Real.pi - x) ≤ c * min y (Real.pi - y))
    (h2 : min y (Real.pi - y) ≤ c * min x (Real.pi - x)) :
    |Real.log (Real.sin x / Real.sin y)| ≤ Real.log (c * Real.pi / 2) := by
  have hsin_bound : ∀ z ∈ Set.Ioo 0 Real.pi,
      2 / Real.pi * min z (Real.pi - z) ≤ Real.sin z ∧ Real.sin z ≤ min z (Real.pi - z) :=
    fun z hz ↦ by
      have hm0 : 0 ≤ min z (Real.pi - z) := le_min hz.1.le (sub_nonneg.mpr hz.2.le)
      have hmpi : min z (Real.pi - z) ≤ Real.pi / 2 :=
        if h : z ≤ Real.pi / 2 then (min_le_left _ _).trans h
        else (min_le_right _ _).trans (by linarith)
      have hsin_eq : Real.sin z = Real.sin (min z (Real.pi - z)) := by
        rcases le_total z (Real.pi - z) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, Real.sin_pi_sub]
      rw [hsin_eq]; exact ⟨Real.mul_le_sin hm0 hmpi, Real.sin_le hm0⟩
  obtain ⟨hx_lo, hx_hi⟩ := hsin_bound x hx; obtain ⟨hy_lo, hy_hi⟩ := hsin_bound y hy
  have hsx := sin_pos_of_mem_Ioo hx; have hsy := sin_pos_of_mem_Ioo hy
  have hup : Real.sin x / Real.sin y ≤ c * Real.pi / 2 := by
    rw [div_le_iff₀ hsy]
    calc Real.sin x ≤ min x (Real.pi - x) := hx_hi
      _ ≤ c * min y (Real.pi - y) := h1
      _ = (c * Real.pi / 2) * (2 / Real.pi * min y (Real.pi - y)) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (c * Real.pi / 2) * Real.sin y := mul_le_mul_of_nonneg_left hy_lo (by positivity)
  have hlo : (c * Real.pi / 2)⁻¹ ≤ Real.sin x / Real.sin y := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hsy, one_mul]
    calc Real.sin y ≤ min y (Real.pi - y) := hy_hi
      _ ≤ c * min x (Real.pi - x) := h2
      _ = (c * Real.pi / 2) * (2 / Real.pi * min x (Real.pi - x)) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (c * Real.pi / 2) * Real.sin x := mul_le_mul_of_nonneg_left hx_lo (by positivity)
      _ = Real.sin x * (c * Real.pi / 2) := by ring
  rw [abs_le, ← Real.log_inv]
  exact ⟨Real.log_le_log (inv_pos.mpr (by positivity)) hlo, Real.log_le_log (div_pos hsx hsy) hup⟩

private lemma min_le_mul_min {x y c : ℝ} (hc : 0 ≤ c)
    (h1 : x ≤ c * y ∨ Real.pi - x ≤ c * y)
    (h2 : x ≤ c * (Real.pi - y) ∨ Real.pi - x ≤ c * (Real.pi - y)) :
    min x (Real.pi - x) ≤ c * min y (Real.pi - y) := by
  rw [mul_min_of_nonneg _ _ hc, le_min_iff]
  exact ⟨h1.elim (fun h ↦ (min_le_left _ _).trans h) (fun h ↦ (min_le_right _ _).trans h),
    h2.elim (fun h ↦ (min_le_left _ _).trans h) (fun h ↦ (min_le_right _ _).trans h)⟩

private lemma abs_dispersionInvAntideriv_le {k q : ℝ} (c : ℝ) (hk : k ∈ Set.Ioo 0 Real.pi)
    (hq : q ∈ Set.Ioo 0 Real.pi) (hqk : q ≠ k) (hc : 1 ≤ c)
    (h1 : min (|q - k| / 2) (Real.pi - |q - k| / 2) ≤
      c * min ((q + k) / 2) (Real.pi - (q + k) / 2))
    (h2 : min ((q + k) / 2) (Real.pi - (q + k) / 2) ≤
      c * min (|q - k| / 2) (Real.pi - |q - k| / 2)) :
    |dispersionInvAntideriv k q| ≤ Real.log (c * Real.pi / 2) / (2 * Real.sin k) := by
  have hsk := sin_pos_of_mem_Ioo hk
  have hlt : |q - k| < Real.pi :=
    abs_sub_lt_iff.mpr ⟨by linarith [hq.2, hk.1], by linarith [hk.2, hq.1]⟩
  have hx : |q - k| / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨div_pos (abs_pos.mpr (sub_ne_zero.mpr hqk)) two_pos, by linarith [Real.pi_pos]⟩
  have hy : (q + k) / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hk.1, hq.1], by linarith [hk.2, hq.2]⟩
  have hlog : Real.log (Real.sin ((q - k) / 2) / Real.sin ((q + k) / 2)) =
      Real.log (Real.sin (|q - k| / 2) / Real.sin ((q + k) / 2)) := by
    rcases lt_or_gt_of_ne hqk with hlt' | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt'), show (q - k) / 2 = -((k - q) / 2) by ring,
        Real.sin_neg, neg_div, log_neg_eq, show -(q - k) = k - q by ring]
    · rw [abs_of_pos (sub_pos.mpr hgt)]
  rw [dispersionInvAntideriv, hlog, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)),
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_log_sin_div_sin_le hx hy hc h1 h2) (by positivity)

private lemma integral_cutoff_mono_eq {k ε : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (hε : 0 ≤ ε)
    {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Icc 0 Real.pi))
    {a b : ℝ} (ha_mem : a ∈ Set.Ico 0 k) (hb_mem : b ∈ Set.Ioc k Real.pi)
    (ha_eq : 0 < a → φ a = φ k - ε) (ha0 : a = 0 → φ k - ε ≤ φ 0)
    (hb_eq : b < Real.pi → φ b = φ k + ε) (hbpi : b = Real.pi → φ Real.pi ≤ φ k + ε) :
    ∫ q in (0 : ℝ)..Real.pi,
        (if ε ≤ |φ q - φ k| then (realDispersion q - realDispersion k)⁻¹ else 0) =
      (if 0 < a then dispersionInvAntideriv k a else 0) +
        (if b < Real.pi then -dispersionInvAntideriv k b else 0) := by
  let f : ℝ → ℝ := fun q ↦ (realDispersion q - realDispersion k)⁻¹
  let P : ℝ → Prop := fun q ↦ ε ≤ |φ q - φ k|
  let g : ℝ → ℝ := fun q ↦ if P q then f q else 0
  have haIcc : a ∈ Set.Icc 0 Real.pi := ⟨ha_mem.1, ha_mem.2.le.trans hk.2.le⟩
  have hbIcc : b ∈ Set.Icc 0 Real.pi := ⟨hk.1.le.trans hb_mem.1.le, hb_mem.2⟩
  have hf1 := intervalIntegrable_inv_realDispersion_sub hk le_rfl ha_mem.1 haIcc.2
    fun q hq ↦ by linarith [hq.2, ha_mem.2]
  have hf3 := intervalIntegrable_inv_realDispersion_sub hk hbIcc.1 hb_mem.2 le_rfl
    fun q hq ↦ by linarith [hq.1, hb_mem.1]
  have h1 : ∀ q ∈ Set.Ioo 0 a, P q := fun q hq ↦ by
    have hlt := hφ ⟨hq.1.le, hq.2.le.trans haIcc.2⟩ haIcc hq.2
    rw [ha_eq (hq.1.trans hq.2)] at hlt
    dsimp only [P]; rw [abs_of_neg (by linarith)]; linarith
  have h2 : ∀ q ∈ Set.Ioo a b, ¬ P q := fun q hq ↦ by
    have hqIcc : q ∈ Set.Icc 0 Real.pi := ⟨ha_mem.1.trans hq.1.le, hq.2.le.trans hb_mem.2⟩
    have hlo : φ k - ε < φ q := by
      rcases eq_or_lt_of_le ha_mem.1 with h0 | ha
      · linarith [ha0 h0.symm, hφ ⟨le_rfl, Real.pi_pos.le⟩ hqIcc (by linarith [h0, hq.1])]
      · linarith [ha_eq ha, hφ haIcc hqIcc hq.1]
    have hhi : φ q < φ k + ε := by
      rcases eq_or_lt_of_le hb_mem.2 with hpi | hb
      · linarith [hbpi hpi, hφ hqIcc ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [hpi, hq.2])]
      · linarith [hb_eq hb, hφ hqIcc hbIcc hq.2]
    dsimp only [P]; rw [not_le, abs_lt]; exact ⟨by linarith, by linarith⟩
  have h3 : ∀ q ∈ Set.Ioo b Real.pi, P q := fun q hq ↦ by
    have hgt := hφ hbIcc ⟨hbIcc.1.trans hq.1.le, hq.2.le⟩ hq.1
    rw [hb_eq (hq.1.trans hq.2)] at hgt
    dsimp only [P]; rw [abs_of_pos (by linarith)]; linarith
  have mk_int : ∀ {u v : ℝ}, u ≤ v → (∀ q ∈ Set.Ioo u v, P q) →
      IntervalIntegrable f volume u v → IntervalIntegrable g volume u v := fun huv hp hfuv ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv,
      ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    exact ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp hfuv)).congr_fun
      (fun q hq ↦ (ite_eq_left_iff.mpr fun hn ↦ absurd (hp q hq) hn).symm) measurableSet_Ioo
  have hg2 : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_mem.2.le.trans hb_mem.1.le),
      ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    exact (integrableOn_zero (μ := volume) (s := Set.Ioo a b)).congr_fun
      (fun q hq ↦ (ite_eq_right_iff.mpr fun hp ↦ absurd hp (h2 q hq)).symm) measurableSet_Ioo
  have mk_val : ∀ {u v : ℝ}, u ≤ v → (∀ q ∈ Set.Ioo u v, P q) →
      ∫ q in u..v, g q = ∫ q in u..v, f q := fun huv hp ↦ by
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo
      fun q hq ↦ ite_eq_left_iff.mpr fun hn ↦ absurd (hp q hq) hn
  have hval2 : ∫ q in a..b, g q = 0 := by
    rw [intervalIntegral.integral_of_le (ha_mem.2.le.trans hb_mem.1.le),
      integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo
        fun q hq ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp (h2 q hq)]
    simp
  change ∫ q in (0 : ℝ)..Real.pi, g q = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (mk_int ha_mem.1 h1 hf1) (hg2.trans (mk_int hb_mem.2 h3 hf3)),
    ← intervalIntegral.integral_add_adjacent_intervals hg2 (mk_int hb_mem.2 h3 hf3),
    mk_val ha_mem.1 h1, hval2, mk_val hb_mem.2 h3, zero_add]
  congr 1
  · split_ifs with ha
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := dispersionInvAntideriv k) _ hf1,
        show dispersionInvAntideriv k 0 = 0 by simp [dispersionInvAntideriv, Real.sin_neg, neg_div],
        sub_zero]
      intro q hq; rw [Set.uIcc_of_le ha_mem.1] at hq
      exact hasDerivAt_dispersionInvAntideriv hk ⟨hq.1, hq.2.trans haIcc.2⟩
        (by linarith [hq.2, ha_mem.2])
    · rw [le_antisymm (not_lt.mp ha) ha_mem.1, intervalIntegral.integral_same]
  · split_ifs with hb
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := dispersionInvAntideriv k) _ hf3,
        dispersionInvAntideriv_pi, zero_sub]
      intro q hq; rw [Set.uIcc_of_le hb_mem.2] at hq
      exact hasDerivAt_dispersionInvAntideriv hk ⟨hbIcc.1.trans hq.1, hq.2⟩
        (by linarith [hq.1, hb_mem.1])
    · rw [le_antisymm hb_mem.2 (not_lt.mp hb), intervalIntegral.integral_same]

private lemma integral_cutoff_q_eq {k ε : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (hε : 0 < ε) :
    ∫ q in (0 : ℝ)..Real.pi,
        (if ε ≤ |q - k| then (realDispersion q - realDispersion k)⁻¹ else 0) =
      (if 0 < k - ε then dispersionInvAntideriv k (k - ε) else 0) +
        (if k + ε < Real.pi then -dispersionInvAntideriv k (k + ε) else 0) := by
  let a := if 0 < k - ε then k - ε else 0
  let b := if k + ε < Real.pi then k + ε else Real.pi
  have ha_mem : a ∈ Set.Ico 0 k := by
    dsimp [a]; split_ifs with h
    · exact ⟨h.le, by linarith⟩
    · exact ⟨le_rfl, hk.1⟩
  have hb_mem : b ∈ Set.Ioc k Real.pi := by
    dsimp [b]; split_ifs with h
    · exact ⟨by linarith, h.le⟩
    · exact ⟨hk.2, le_rfl⟩
  have heq := integral_cutoff_mono_eq (φ := id) hk hε.le strictMonoOn_id ha_mem hb_mem
    (fun ha ↦ by simp only [a, id] at ha ⊢; split_ifs at ha ⊢ <;> first | rfl | linarith)
    (fun h0 ↦ by simp only [a, id] at h0 ⊢; split_ifs at h0 <;> linarith)
    (fun hb ↦ by simp only [b, id] at hb ⊢; split_ifs at hb ⊢ <;> first | rfl | linarith)
    (fun hpi ↦ by simp only [b, id] at hpi ⊢; split_ifs at hpi <;> linarith)
  dsimp only [id] at heq; rw [heq]; congr 1
  · by_cases ha : 0 < k - ε <;> simp [a, ha]
  · by_cases hb : k + ε < Real.pi <;> simp [b, hb]

/-- Uniform $O((\sin k)^{-1})$ bound for the $|q - k| \ge \varepsilon$ truncated dispersion
integral on $[0, \pi]$ for all $k \in (0, \pi)$ and $\varepsilon > 0$. -/
theorem abs_integral_inv_realDispersion_sub_le {k ε : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (hε : 0 < ε) :
    |∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |q - k| then (realDispersion q - realDispersion k)⁻¹ else 0| ≤
      Real.log (3 * Real.pi / 2) / (2 * Real.sin k) := by
  rw [integral_cutoff_q_eq hk hε]
  have hsk := sin_pos_of_mem_Ioo hk
  have hlog3 : 0 ≤ Real.log (3 * Real.pi / 2) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
  by_cases ha : 0 < k - ε <;> by_cases hb : k + ε < Real.pi
  · simp only [ha, hb, ↓reduceIte]
    have hε_lt : ε < Real.pi := by linarith [hk.1, hk.2]
    have hx : k + ε / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hk.1], by linarith⟩
    have hy : k - ε / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith [hk.2]⟩
    have hs_pos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < ε / 2) (by linarith)
    have hs1 := sin_pos_of_mem_Ioo hx; have hs2 := sin_pos_of_mem_Ioo hy
    rw [dispersionInvAntideriv, dispersionInvAntideriv,
      show (k - ε - k) / 2 = -(ε / 2) by ring, show (k - ε + k) / 2 = k - ε / 2 by ring,
      show (k + ε - k) / 2 = ε / 2 by ring, show (k + ε + k) / 2 = k + ε / 2 by ring,
      Real.sin_neg, neg_div, log_neg_eq, Real.log_div hs_pos.ne' hs2.ne',
      Real.log_div hs_pos.ne' hs1.ne', show (2 * Real.sin k)⁻¹ * (Real.log (Real.sin (ε / 2)) -
        Real.log (Real.sin (k - ε / 2))) + -((2 * Real.sin k)⁻¹ * (Real.log (Real.sin (ε / 2)) -
        Real.log (Real.sin (k + ε / 2)))) =
        (2 * Real.sin k)⁻¹ * Real.log (Real.sin (k + ε / 2) / Real.sin (k - ε / 2)) by
        rw [Real.log_div hs1.ne' hs2.ne']; ring,
      abs_mul, abs_of_pos (inv_pos.mpr (by positivity)), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (abs_log_sin_div_sin_le hx hy (by norm_num)
        (min_le_mul_min (by norm_num) (Or.inl (by linarith)) (Or.inr (by linarith)))
        (min_le_mul_min (by norm_num) (Or.inl (by linarith)) (Or.inr (by linarith))))
      (by positivity)
  · simp only [ha, hb, ↓reduceIte, add_zero]
    have hb' : Real.pi ≤ k + ε := not_lt.mp hb; have hε_lt : ε < Real.pi := by linarith [hk.1, hk.2]
    refine abs_dispersionInvAntideriv_le 3 hk ⟨ha, by linarith [hk.2]⟩ (by linarith) (by norm_num)
      (by
        rw [abs_of_neg (by linarith)]
        exact min_le_mul_min (by norm_num) (Or.inl (by linarith)) (Or.inl (by linarith [hk.2])))
      (by
        rw [abs_of_neg (by linarith)]
        exact min_le_mul_min (by norm_num) (Or.inr (by linarith)) (Or.inr (by linarith)))
  · simp only [ha, hb, ↓reduceIte, zero_add, abs_neg]
    have ha' : k - ε ≤ 0 := not_lt.mp ha
    refine abs_dispersionInvAntideriv_le 3 hk ⟨by linarith [hk.1], hb⟩ (by linarith) (by norm_num)
      (by
        rw [abs_of_pos (by linarith)]
        exact min_le_mul_min (by norm_num) (Or.inl (by linarith [hk.1])) (Or.inl (by linarith)))
      (by
        rw [abs_of_pos (by linarith)]
        exact min_le_mul_min (by norm_num) (Or.inl (by linarith)) (Or.inl (by linarith [hk.1])))
  · simp only [ha, hb, ↓reduceIte, add_zero, abs_zero]; exact div_nonneg hlog3 (by positivity)

/-- Real symmetric principal value $\mathcal{P}\!\int_0^\pi (\omega(q) - \omega(k))^{-1}\,
\mathrm{d}q = 0$ with momentum cutoff $|q - k| \ge \varepsilon$ for $k \in (0, \pi)$. -/
theorem tendsto_symmetric_inv_realDispersion_sub {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) :
    Tendsto (fun ε : ℝ ↦
      ∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |q - k| then (realDispersion q - realDispersion k)⁻¹ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun ε : ℝ ↦
      (2 * Real.sin k)⁻¹ * Real.log (Real.sin (k + ε / 2) / Real.sin (k - ε / 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ Real.sin (k + ε / 2) / Real.sin (k - ε / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.sin (k + ε / 2) / Real.sin (k - ε / 2)) 0 :=
        ((Real.continuous_sin.comp
          (continuous_const.add (continuous_id.div_const 2))).continuousAt).div
          ((Real.continuous_sin.comp
            (continuous_const.sub (continuous_id.div_const 2))).continuousAt)
          (by simpa using (sin_pos_of_mem_Ioo hk).ne')
      simpa [div_self (sin_pos_of_mem_Ioo hk).ne'] using hc.tendsto
    have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (2 * Real.sin k)⁻¹
    rw [Real.log_one, mul_zero] at h2; exact h2
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hk.1 (sub_pos.mpr hk.2))] with ε hε
  have ha : 0 < k - ε := by linarith [hε.2, min_le_left k (Real.pi - k)]
  have hb : k + ε < Real.pi := by linarith [hε.2, min_le_right k (Real.pi - k)]
  rw [integral_cutoff_q_eq hk hε.1, ite_eq_left_iff.mpr fun hn ↦ absurd ha hn,
    ite_eq_left_iff.mpr fun hn ↦ absurd hb hn]
  have hs_pos : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1])
    (by linarith [hk.1, hk.2, hε.2, min_le_left k (Real.pi - k)])
  have hs1 : 0 < Real.sin (k + ε / 2) :=
    sin_pos_of_mem_Ioo ⟨by linarith [hk.1, hε.1], by linarith [hk.2, hb]⟩
  have hs2 : 0 < Real.sin (k - ε / 2) :=
    sin_pos_of_mem_Ioo ⟨by linarith [ha, hε.1], by linarith [hk.2, hε.1]⟩
  rw [dispersionInvAntideriv, dispersionInvAntideriv,
    show (k - ε - k) / 2 = -(ε / 2) by ring, show (k - ε + k) / 2 = k - ε / 2 by ring,
    show (k + ε - k) / 2 = ε / 2 by ring, show (k + ε + k) / 2 = k + ε / 2 by ring,
    Real.sin_neg, neg_div, log_neg_eq, Real.log_div hs_pos.ne' hs2.ne',
    Real.log_div hs_pos.ne' hs1.ne', Real.log_div hs1.ne' hs2.ne']; ring

private lemma cos_mem_Ioo_of_mem_Ioo {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) :
    Real.cos k ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hk.1.le, hk.2.le⟩ hk.1
  have h2 := Real.strictAntiOn_cos ⟨hk.1.le, hk.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hk.2
  rw [Real.cos_zero] at h1; rw [Real.cos_pi] at h2; exact ⟨h2, h1⟩

private lemma arccos_cos_add_mem_Ioo {k ε : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (hε : 0 < ε)
    (ha : 0 < realDispersion k - ε) :
    Real.arccos (Real.cos k + ε / 2) ∈ Set.Ioo 0 k ∧
      realDispersion (Real.arccos (Real.cos k + ε / 2)) = realDispersion k - ε := by
  have hcos_lt : Real.cos k + ε / 2 < 1 := by rw [realDispersion_def] at ha; linarith
  have hcos_gt : -1 < Real.cos k + ε / 2 := by linarith [(cos_mem_Ioo_of_mem_Ioo hk).1]
  refine ⟨⟨Real.arccos_pos.mpr hcos_lt, ?_⟩, ?_⟩
  · conv_rhs => rw [← Real.arccos_cos hk.1.le hk.2.le]
    exact Real.strictAntiOn_arccos ⟨(cos_mem_Ioo_of_mem_Ioo hk).1.le,
      (cos_mem_Ioo_of_mem_Ioo hk).2.le⟩ ⟨hcos_gt.le, hcos_lt.le⟩ (by linarith)
  · rw [realDispersion_def, Real.cos_arccos hcos_gt.le hcos_lt.le, realDispersion_def]; ring

private lemma arccos_cos_sub_mem_Ioo {k ε : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (hε : 0 < ε)
    (hb : realDispersion k + ε < 4) :
    Real.arccos (Real.cos k - ε / 2) ∈ Set.Ioo k Real.pi ∧
      realDispersion (Real.arccos (Real.cos k - ε / 2)) = realDispersion k + ε := by
  have hcos_gt : -1 < Real.cos k - ε / 2 := by rw [realDispersion_def] at hb; linarith
  have hcos_lt : Real.cos k - ε / 2 < 1 := by linarith [(cos_mem_Ioo_of_mem_Ioo hk).2]
  refine ⟨⟨?_, Real.arccos_lt_pi.mpr hcos_gt⟩, ?_⟩
  · conv_lhs => rw [← Real.arccos_cos hk.1.le hk.2.le]
    exact Real.strictAntiOn_arccos ⟨hcos_gt.le, hcos_lt.le⟩
      ⟨(cos_mem_Ioo_of_mem_Ioo hk).1.le, (cos_mem_Ioo_of_mem_Ioo hk).2.le⟩ (by linarith)
  · rw [realDispersion_def, Real.cos_arccos hcos_gt.le hcos_lt.le, realDispersion_def]; ring

private lemma integral_cutoff_omega_eq {k ε : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) (hε : 0 < ε) :
    ∫ q in (0 : ℝ)..Real.pi,
        (if ε ≤ |realDispersion q - realDispersion k|
          then (realDispersion q - realDispersion k)⁻¹ else 0) =
      (if 0 < realDispersion k - ε
        then dispersionInvAntideriv k (Real.arccos (Real.cos k + ε / 2)) else 0) +
      (if realDispersion k + ε < 4
        then -dispersionInvAntideriv k (Real.arccos (Real.cos k - ε / 2)) else 0) := by
  let a := if 0 < realDispersion k - ε then Real.arccos (Real.cos k + ε / 2) else 0
  let b := if realDispersion k + ε < 4 then Real.arccos (Real.cos k - ε / 2) else Real.pi
  have ha_mem : a ∈ Set.Ico 0 k := by
    dsimp [a]; split_ifs with ha
    · have h := (arccos_cos_add_mem_Ioo hk hε ha).1; exact ⟨h.1.le, h.2⟩
    · exact ⟨le_rfl, hk.1⟩
  have hb_mem : b ∈ Set.Ioc k Real.pi := by
    dsimp [b]; split_ifs with hb
    · have h := (arccos_cos_sub_mem_Ioo hk hε hb).1; exact ⟨h.1, h.2.le⟩
    · exact ⟨hk.2, le_rfl⟩
  have heq := integral_cutoff_mono_eq (φ := realDispersion) hk hε.le strictMonoOn_realDispersion
    ha_mem hb_mem
    (fun h ↦ by
      dsimp [a] at h ⊢; split_ifs at h ⊢ with ha
      · exact (arccos_cos_add_mem_Ioo hk hε ha).2
      · linarith)
    (fun h0 ↦ by
      dsimp [a] at h0; split_ifs at h0 with ha
      · linarith [(arccos_cos_add_mem_Ioo hk hε ha).1.1]
      · rw [realDispersion_zero]; linarith [not_lt.mp ha])
    (fun h ↦ by
      dsimp [b] at h ⊢; split_ifs at h ⊢ with hb
      · exact (arccos_cos_sub_mem_Ioo hk hε hb).2
      · linarith)
    (fun hpi ↦ by
      dsimp [b] at hpi; split_ifs at hpi with hb
      · linarith [(arccos_cos_sub_mem_Ioo hk hε hb).1.2]
      · rw [realDispersion_pi]; linarith [not_lt.mp hb])
  rw [heq]; congr 1
  · by_cases ha : 0 < realDispersion k - ε
    · simp [a, ha, (arccos_cos_add_mem_Ioo hk hε ha).1.1]
    · simp [a, ha]
  · by_cases hb : realDispersion k + ε < 4
    · simp [b, hb, (arccos_cos_sub_mem_Ioo hk hε hb).1.2]
    · simp [b, hb]

private lemma four_sub_realDispersion_eq (x : ℝ) :
    4 - realDispersion x = 4 * Real.sin ((Real.pi - x) / 2) ^ 2 := by
  rw [realDispersion_def, show (Real.pi - x) / 2 = Real.pi / 2 - x / 2 by ring,
    Real.sin_pi_div_two_sub]
  have hcos : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    simpa [show 2 * (x / 2) = x by ring] using Real.cos_two_mul (x / 2)
  linarith

private lemma two_sq_sin_lt_imp_lt_three_mul {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ Real.pi)
    (hv₀ : 0 < v) (hvπ : v ≤ Real.pi) (hsin : Real.sin (u / 2) ^ 2 < 2 * Real.sin (v / 2) ^ 2) :
    u < 3 * v := by
  have hsq : Real.sin (u / 2) ^ 2 < (Real.sqrt 2 * Real.sin (v / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsin
  have hsu_lt : Real.sin (u / 2) < Real.sqrt 2 * Real.sin (v / 2) :=
    (abs_lt_of_sq_lt_sq' hsq (mul_nonneg (Real.sqrt_nonneg 2)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))).2
  have h1 : (2 / Real.pi) * (u / 2) < Real.sqrt 2 * (v / 2) := by
    calc (2 / Real.pi) * (u / 2) ≤ Real.sin (u / 2) := Real.mul_le_sin (by linarith) (by linarith)
      _ < Real.sqrt 2 * Real.sin (v / 2) := hsu_lt
      _ ≤ Real.sqrt 2 * (v / 2) :=
          mul_le_mul_of_nonneg_left (Real.sin_le (by linarith)) (Real.sqrt_nonneg 2)
  have hu_lt : u < (Real.sqrt 2 * Real.pi / 2) * v := by
    have h2 := mul_lt_mul_of_pos_left h1 Real.pi_pos
    field_simp [Real.pi_ne_zero] at h2 ⊢; linarith
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_pi : Real.sqrt 2 * Real.pi / 2 < 3 := by
    have hm := mul_lt_mul' hs2_lt.le Real.pi_lt_d2 Real.pi_pos.le (by norm_num); linarith
  nlinarith

private lemma two_sq_sin_le_imp_add_le_six_sub {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hv : v < Real.pi) (hsin : 2 * Real.sin (u / 2) ^ 2 ≤ Real.sin (v / 2) ^ 2) :
    v + u ≤ 6 * (v - u) := by
  have hsu := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < u / 2) (by linarith)
  have hsv := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < v / 2) (by linarith)
  have hsq : (Real.sqrt 2 * Real.sin (u / 2)) ^ 2 ≤ Real.sin (v / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsin
  have hsec : (u / 2) * Real.sin (v / 2) ≤ (v / 2) * Real.sin (u / 2) := by
    have hv0 : 0 < v / 2 := by linarith
    have hv_ne : v ≠ 0 := by linarith
    have ht0 : 0 ≤ (u / 2) / (v / 2) := div_nonneg (by linarith) hv0.le
    have ht1 : (u / 2) / (v / 2) ≤ 1 := (div_le_one hv0).mpr (by linarith)
    have hle := strictConcaveOn_sin_Icc.concaveOn.2 (x := (0 : ℝ)) (y := v / 2)
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hv0.le, by linarith⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
    have hpt : (1 - (u / 2) / (v / 2)) • (0 : ℝ) + ((u / 2) / (v / 2)) • (v / 2) = u / 2 := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hv_ne]
    rw [hpt, Real.sin_zero, smul_zero, zero_add, smul_eq_mul] at hle
    calc (u / 2) * Real.sin (v / 2)
        = (v / 2) * ((u / 2) / (v / 2) * Real.sin (v / 2)) := by field_simp [hv_ne]
      _ ≤ (v / 2) * Real.sin (u / 2) := mul_le_mul_of_nonneg_left hle hv0.le
  have h1 : (u / 2 * Real.sqrt 2) * Real.sin (u / 2) ≤ (v / 2) * Real.sin (u / 2) := by
    calc (u / 2 * Real.sqrt 2) * Real.sin (u / 2)
        = (u / 2) * (Real.sqrt 2 * Real.sin (u / 2)) := by ring
      _ ≤ (u / 2) * Real.sin (v / 2) :=
          mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' hsq hsv.le).2 (by linarith)
      _ ≤ (v / 2) * Real.sin (u / 2) := hsec
  have hv_ge : Real.sqrt 2 * u ≤ v := by linarith [le_of_mul_le_mul_right h1 hsu]
  have hs2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hv75 := (mul_le_mul_of_nonneg_right hs2 hu.le).trans hv_ge; linarith

private lemma dispersionInvAntideriv_sub_arccos_eq {k ε : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (hε : 0 < ε) (ha : 0 < realDispersion k - ε) (hb : realDispersion k + ε < 4) :
    dispersionInvAntideriv k (Real.arccos (Real.cos k + ε / 2)) +
        -dispersionInvAntideriv k (Real.arccos (Real.cos k - ε / 2)) =
      (Real.sin k)⁻¹ * Real.log
        (Real.sin ((Real.arccos (Real.cos k - ε / 2) + k) / 2) /
         Real.sin ((Real.arccos (Real.cos k + ε / 2) + k) / 2)) := by
  let a := Real.arccos (Real.cos k + ε / 2); let b := Real.arccos (Real.cos k - ε / 2)
  obtain ⟨ha_mem, ha_disp⟩ := arccos_cos_add_mem_Ioo hk hε ha
  obtain ⟨hb_mem, hb_disp⟩ := arccos_cos_sub_mem_Ioo hk hε hb
  have ha_fac : 4 * Real.sin ((k - a) / 2) * Real.sin ((k + a) / 2) = ε := by
    linarith [realDispersion_sub_eq_four_sin_mul_sin k a, ha_disp]
  have hb_fac : 4 * Real.sin ((b - k) / 2) * Real.sin ((b + k) / 2) = ε := by
    linarith [realDispersion_sub_eq_four_sin_mul_sin b k, hb_disp]
  have hs1 : 0 < Real.sin ((k - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ha_mem.2])
      (by linarith [ha_mem.1, hk.2, Real.pi_pos])
  have hs2 : 0 < Real.sin ((k + a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ha_mem.1, hk.1]) (by linarith [ha_mem.2, hk.2])
  have hs3 : 0 < Real.sin ((b - k) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hb_mem.1])
      (by linarith [hb_mem.2, hk.1, Real.pi_pos])
  have hs4 : 0 < Real.sin ((b + k) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hb_mem.1, hk.1]) (by linarith [hb_mem.2, hk.2])
  have hrat : (Real.sin ((k - a) / 2) / Real.sin ((k + a) / 2)) /
      (Real.sin ((b - k) / 2) / Real.sin ((b + k) / 2)) =
      (Real.sin ((b + k) / 2) / Real.sin ((a + k) / 2)) ^ 2 := by
    have h1 : Real.sin ((k - a) / 2) = ε / (4 * Real.sin ((k + a) / 2)) := by
      field_simp [hs2.ne']; linarith [ha_fac]
    have h2 : Real.sin ((b - k) / 2) = ε / (4 * Real.sin ((b + k) / 2)) := by
      field_simp [hs4.ne']; linarith [hb_fac]
    rw [h1, h2, show (a + k) / 2 = (k + a) / 2 by ring]; field_simp [hε.ne', hs2.ne', hs4.ne']
  rw [dispersionInvAntideriv, dispersionInvAntideriv,
    show (a - k) / 2 = -((k - a) / 2) by ring, show (a + k) / 2 = (k + a) / 2 by ring,
    Real.sin_neg, neg_div, log_neg_eq, ← sub_eq_add_neg, ← mul_sub,
    ← Real.log_div (div_pos hs1 hs2).ne' (div_pos hs3 hs4).ne',
    hrat, Real.log_pow, Nat.cast_ofNat, show (a + k) / 2 = (k + a) / 2 by ring]; ring

/-- Uniform $O((\sin k)^{-1})$ bound for the $|\omega(q) - \omega(k)| \ge \varepsilon$ truncated
dispersion integral on $[0, \pi]$ for all $k \in (0, \pi)$ and $\varepsilon > 0$. -/
theorem abs_integral_dispersion_inv_realDispersion_sub_le {k ε : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (hε : 0 < ε) :
    |∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |realDispersion q - realDispersion k|
          then (realDispersion q - realDispersion k)⁻¹ else 0| ≤
      Real.log (3 * Real.pi) / Real.sin k := by
  rw [integral_cutoff_omega_eq hk hε]
  have hsk := sin_pos_of_mem_Ioo hk
  have hlog_pos : 0 ≤ Real.log (3 * Real.pi) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
  by_cases ha : 0 < realDispersion k - ε <;> by_cases hb : realDispersion k + ε < 4
  · simp only [ha, hb, ↓reduceIte, dispersionInvAntideriv_sub_arccos_eq hk hε ha hb]
    obtain ⟨ha_mem, ha_disp⟩ := arccos_cos_add_mem_Ioo hk hε ha
    obtain ⟨hb_mem, hb_disp⟩ := arccos_cos_sub_mem_Ioo hk hε hb
    let a := Real.arccos (Real.cos k + ε / 2); let b := Real.arccos (Real.cos k - ε / 2)
    have ha0 := ha_mem.1; have hak := ha_mem.2; have hkb := hb_mem.1; have hbpi := hb_mem.2
    change |(Real.sin k)⁻¹ * Real.log (Real.sin ((b + k) / 2) / Real.sin ((a + k) / 2))| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsk), inv_mul_eq_div]
    have hb_lt_3k : b < 3 * k := by
      have hωb : realDispersion b < 2 * realDispersion k := by linarith [hb_disp, ha]
      rw [realDispersion_eq_four_sin_sq_half, realDispersion_eq_four_sin_sq_half] at hωb
      exact two_sq_sin_lt_imp_lt_three_mul (by linarith [hk.1]) hbpi.le hk.1 hk.2.le (by linarith)
    have ha_pi_lt : Real.pi - a < 3 * (Real.pi - k) := by
      have h4a : 4 - realDispersion a < 2 * (4 - realDispersion k) := by linarith [ha_disp, hb]
      rw [four_sub_realDispersion_eq a, four_sub_realDispersion_eq k] at h4a
      exact two_sq_sin_lt_imp_lt_three_mul (by linarith) (by linarith) (sub_pos.mpr hk.2)
        (by linarith [hk.1]) (by linarith)
    have hx : (b + k) / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hy : (a + k) / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hk.1], by linarith [hk.2]⟩
    exact div_le_div_of_nonneg_right
      ((abs_log_sin_div_sin_le hx hy (c := 4) (by norm_num)
        (min_le_mul_min (by norm_num) (Or.inl (by linarith)) (Or.inr (by linarith)))
        (min_le_mul_min (by norm_num) (Or.inl (by linarith)) (Or.inr (by linarith)))).trans
        (Real.log_le_log (by positivity)
          (show 4 * Real.pi / 2 ≤ 3 * Real.pi by nlinarith [Real.pi_pos]))) hsk.le
  · simp only [ha, hb, ↓reduceIte, add_zero]
    obtain ⟨ha_mem, ha_disp⟩ := arccos_cos_add_mem_Ioo hk hε ha
    let a := Real.arccos (Real.cos k + ε / 2); have ha0 := ha_mem.1; have hak := ha_mem.2
    have h4a : 2 * (4 - realDispersion k) ≤ 4 - realDispersion a := by
      linarith [ha_disp, not_lt.mp hb]
    rw [four_sub_realDispersion_eq k, four_sub_realDispersion_eq a] at h4a
    have hak_ratio := two_sq_sin_le_imp_add_le_six_sub (u := Real.pi - k) (v := Real.pi - a)
      (sub_pos.mpr hk.2) (by linarith) (by linarith) (by linarith)
    have hbound := abs_dispersionInvAntideriv_le 6 hk ⟨ha0, hak.trans hk.2⟩ hak.ne (by norm_num)
      (by
        rw [abs_of_neg (by linarith)]
        exact min_le_mul_min (by norm_num) (Or.inl (by linarith)) (Or.inl (by linarith [hk.2])))
      (by
        rw [abs_of_neg (by linarith)]
        exact min_le_mul_min (by norm_num) (Or.inr (by linarith)) (Or.inr (by linarith [hk.2])))
    rw [show 6 * Real.pi / 2 = 3 * Real.pi by ring] at hbound
    exact hbound.trans (div_le_div_of_nonneg_left hlog_pos hsk (by linarith))
  · simp only [ha, hb, ↓reduceIte, zero_add, abs_neg]
    obtain ⟨hb_mem, hb_disp⟩ := arccos_cos_sub_mem_Ioo hk hε hb
    let b := Real.arccos (Real.cos k - ε / 2); have hkb := hb_mem.1; have hbpi := hb_mem.2
    have hωb : 2 * realDispersion k ≤ realDispersion b := by linarith [hb_disp, not_lt.mp ha]
    rw [realDispersion_eq_four_sin_sq_half, realDispersion_eq_four_sin_sq_half] at hωb
    have hbk_ratio := two_sq_sin_le_imp_add_le_six_sub hk.1 hkb hbpi (by linarith)
    have hbound := abs_dispersionInvAntideriv_le 6 hk ⟨hk.1.trans hkb, hbpi⟩ hkb.ne' (by norm_num)
      (by
        rw [abs_of_pos (by linarith)]
        exact min_le_mul_min (by norm_num) (Or.inl (by linarith [hk.1]))
          (Or.inl (by linarith [hk.2])))
      (by
        rw [abs_of_pos (by linarith)]
        exact min_le_mul_min (by norm_num) (Or.inl (by linarith)) (Or.inl (by linarith [hk.1])))
    rw [show 6 * Real.pi / 2 = 3 * Real.pi by ring] at hbound
    exact hbound.trans (div_le_div_of_nonneg_left hlog_pos hsk (by linarith))
  · simp only [ha, hb, ↓reduceIte, add_zero, abs_zero]; exact div_nonneg hlog_pos hsk.le

/-- Real symmetric principal value $\mathcal{P}\!\int_0^\pi (\omega(q) - \omega(k))^{-1}\,
\mathrm{d}q = 0$ with dispersion cutoff $|\omega(q) - \omega(k)| \ge \varepsilon$ for
$k \in (0, \pi)$. -/
theorem tendsto_symmetric_dispersion_inv_realDispersion_sub {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) :
    Tendsto (fun ε : ℝ ↦
      ∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |realDispersion q - realDispersion k|
          then (realDispersion q - realDispersion k)⁻¹ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ha_tend : Tendsto (fun ε : ℝ ↦ Real.arccos (Real.cos k + ε / 2)) (𝓝[>] (0 : ℝ)) (𝓝 k) :=
    Tendsto.mono_left (by simpa [Real.arccos_cos hk.1.le hk.2.le] using
      ((by fun_prop : Continuous fun ε : ℝ ↦ Real.arccos (Real.cos k + ε / 2)).continuousAt
        (x := 0)).tendsto) nhdsWithin_le_nhds
  have hb_tend : Tendsto (fun ε : ℝ ↦ Real.arccos (Real.cos k - ε / 2)) (𝓝[>] (0 : ℝ)) (𝓝 k) :=
    Tendsto.mono_left (by simpa [Real.arccos_cos hk.1.le hk.2.le] using
      ((by fun_prop : Continuous fun ε : ℝ ↦ Real.arccos (Real.cos k - ε / 2)).continuousAt
        (x := 0)).tendsto) nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ ↦ (Real.sin k)⁻¹ * Real.log
      (Real.sin ((Real.arccos (Real.cos k - ε / 2) + k) / 2) /
       Real.sin ((Real.arccos (Real.cos k + ε / 2) + k) / 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum : Tendsto (fun ε : ℝ ↦ Real.sin ((Real.arccos (Real.cos k - ε / 2) + k) / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sin k)) := by
      simpa [Function.comp_def, show (k + k) / 2 = k by ring] using
        Real.continuous_sin.continuousAt.tendsto.comp ((hb_tend.add_const k).div_const 2)
    have hden : Tendsto (fun ε : ℝ ↦ Real.sin ((Real.arccos (Real.cos k + ε / 2) + k) / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sin k)) := by
      simpa [Function.comp_def, show (k + k) / 2 = k by ring] using
        Real.continuous_sin.continuousAt.tendsto.comp ((ha_tend.add_const k).div_const 2)
    have hdiv := hnum.div hden (sin_pos_of_mem_Ioo hk).ne'
    rw [div_self (sin_pos_of_mem_Ioo hk).ne'] at hdiv
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hdiv).const_mul (Real.sin k)⁻¹
    rw [Real.log_one, mul_zero] at hlog; exact hlog
  refine hlim.congr' ?_
  have hω_mem : realDispersion k ∈ Set.Ioo (0 : ℝ) 4 := by
    rw [realDispersion_def]
    exact ⟨by linarith [(cos_mem_Ioo_of_mem_Ioo hk).2], by linarith [(cos_mem_Ioo_of_mem_Ioo hk).1]⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hω_mem.1 (sub_pos.mpr hω_mem.2))] with ε hε
  have ha : 0 < realDispersion k - ε := by
    linarith [hε.2, min_le_left (realDispersion k) (4 - realDispersion k)]
  have hb : realDispersion k + ε < 4 := by
    linarith [hε.2, min_le_right (realDispersion k) (4 - realDispersion k)]
  rw [integral_cutoff_omega_eq hk hε.1, ite_eq_left_iff.mpr fun hn ↦ absurd ha hn,
    ite_eq_left_iff.mpr fun hn ↦ absurd hb hn, dispersionInvAntideriv_sub_arccos_eq hk hε.1 ha hb]

end Papers.arxiv_1404_4325
