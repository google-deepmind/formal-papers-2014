module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Shi, Zu-Guo Yu, Hai-Lan Huang, Zhi
   Mao, Ai-Guo Xiao, "The subordinated processes controlled by a family of subordinators and
   corresponding Fokker-Planck type equations", arXiv:1411.3488 (v1),
   https://arxiv.org/abs/1411.3488, DOI: https://doi.org/10.1088/1742-5468/2014/12/P12002.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_1411_3488.ParentProcess
public import Papers.arxiv_1411_3488.PowerScaledSubordination

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_1411_3488.Subordinator
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Section 4 Laplace-Space Convolution, Eq. (40), Eq. (41) Lines 1–2, and Prabhakar Kernel

Formalization of the sound Laplace-space core of Section 4 (Eqs. (40)–(41) lines 1–2 and the
Prabhakar contour kernel $k(t, s)$) of Shi, Yu, Huang, Mao, and Xiao (`arXiv:1411.3488v1`):
- Multiplier $q(\tau) = \frac{\beta}{\alpha} \tau^{\beta/\alpha - 1}$ and its right-half-plane
  Laplace transform $\widetilde{q}(z) = \Gamma(\beta/\alpha + 1) / z^{\beta/\alpha}$.
- Bromwich convolution Fubini identity connecting $\mathcal{L}\{g \cdot q\}(z)$ with the
  vertical contour integral $\frac{1}{2\pi i} \int_{a - i\infty}^{a + i\infty}
  H(s)\,\widetilde{q}(z - s)\,ds$ for `HasHalfPlaneDecay σ₀ 0 H`.
- Eq. (40) for the scaled parent PDF $f_1(x, \tau) = f(x, \tau^{\beta/\alpha})$ and the
  convergent lines 1–2 of Eq. (41) for $W(x, t) = \int_0^\infty f(x, \tau) g(\tau, t)\,d\tau$.
- Prabhakar contour kernel $k(t, s) = s^{(1-\alpha)/\alpha} \Gamma(\beta/\alpha + 1)\,
  e_{\alpha, \beta}^{\beta/\alpha}(s; t)$ and its Laplace transform
  $\widetilde{k}(u, s) = s^{(1-\alpha)/\alpha} \Gamma(\beta/\alpha + 1) /
  (u^\alpha - s)^{\beta/\alpha}$ on $\{u : \mathrm{Re}(u) > 0, \|s\| < (\mathrm{Re}(u))^\alpha\}$.
- Global non-vacuity witness on `freeParentPDF` (`F = 0`, `x ≠ 0`) verifying
  `HasHalfPlaneDecay 0 0` and all hypotheses of Eqs. (40) and (41) lines 1–2.

## Formalization Notes

See `Papers/arxiv-1411.3488/README.md` (`## Formalization Notes`) and `ContourRefutation.lean`
for the Section 4 vertical-contour divergence/branch-cut discrepancies in Eq. (41) lines 3–4
and Eq. (43).
-/

public section

noncomputable section

open Filter MeasureTheory Set LaplaceTransform
open scoped Real Topology

namespace Papers.arxiv_1411_3488

/-! ### Part 1: Section 4 Multiplier `q(τ)` and Its Laplace Transform `q̃(z)` -/

/-- Power-law time-rescaling multiplier $q(\tau) = \frac{\beta}{\alpha} \tau^{\beta/\alpha - 1}$
from Section 4 of `arXiv:1411.3488v1`. -/
def section4Multiplier (α β τ : ℝ) : ℝ := (β / α) * τ ^ (β / α - 1)

/-- Pointwise evaluation of `section4Multiplier`. -/
@[simp]
theorem section4Multiplier_apply (α β τ : ℝ) :
    section4Multiplier α β τ = (β / α) * τ ^ (β / α - 1) := by
  rw [section4Multiplier]

/-- Function-level unfolding of `section4Multiplier`. -/
theorem section4Multiplier_def :
    section4Multiplier = fun α β τ ↦ (β / α) * τ ^ (β / α - 1) :=
  funext fun α ↦ funext fun β ↦ funext (section4Multiplier_apply α β)

/-- Nonnegativity of `section4Multiplier α β τ` for `0 ≤ α`, `0 ≤ β`, and `0 ≤ τ`. -/
theorem section4Multiplier_nonneg {α β τ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) :
    0 ≤ section4Multiplier α β τ := by
  rw [section4Multiplier_apply]
  exact mul_nonneg (div_nonneg hβ hα) (Real.rpow_nonneg hτ _)

/-- Continuity of `τ ↦ section4Multiplier α β τ` on `(0, ∞)`. -/
theorem continuousOn_section4Multiplier (α β : ℝ) :
    ContinuousOn (section4Multiplier α β) (Ioi 0) := by
  rw [section4Multiplier_def]
  exact continuousOn_const.mul (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (mem_Ioi.mp hτ).ne')

/-- Measurability of `τ ↦ section4Multiplier α β τ`. -/
@[fun_prop]
theorem measurable_section4Multiplier (α β : ℝ) : Measurable (section4Multiplier α β) := by
  rw [section4Multiplier_def]
  exact measurable_const.mul (measurable_id.pow_const _)

/-- Right-half-plane Laplace transform
$\widetilde{q}(z) = \Gamma(\beta/\alpha + 1) / z^{\beta/\alpha}$ of `section4Multiplier α β`. -/
def section4MultiplierLaplace (α β : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) / z ^ ((β / α : ℝ) : ℂ)

/-- Pointwise evaluation of `section4MultiplierLaplace`. -/
@[simp]
theorem section4MultiplierLaplace_apply (α β : ℝ) (z : ℂ) :
    section4MultiplierLaplace α β z =
      Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) / z ^ ((β / α : ℝ) : ℂ) := by
  rw [section4MultiplierLaplace]

/-- Function-level unfolding of `section4MultiplierLaplace`. -/
theorem section4MultiplierLaplace_def :
    section4MultiplierLaplace = fun α β z ↦
      Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) / z ^ ((β / α : ℝ) : ℂ) :=
  funext fun α ↦ funext fun β ↦ funext (section4MultiplierLaplace_apply α β)

/-- Half-line complex Laplace integrability of `section4Multiplier α β` on `{z | 0 < z.re}`. -/
theorem integrableOn_cexp_neg_mul_section4Multiplier {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun τ : ℝ ↦ Complex.exp (-z * (τ : ℂ)) * (section4Multiplier α β τ : ℂ))
      (Ioi 0) := by
  have hq : 0 < (((β / α : ℝ) : ℂ)).re := by simpa using div_pos hβ hα
  have hbase := (Complex.integrableOn_cexp_neg_mul_cpow_Ioi hq hz).const_mul ((β / α : ℝ) : ℂ)
  refine IntegrableOn.congr_fun hbase (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  rw [section4Multiplier_apply, Complex.ofReal_mul, Complex.ofReal_cpow hτ.le,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Complex right-half-plane Laplace transform of `section4Multiplier α β`:
$\widetilde{q}(z) = \Gamma(\beta/\alpha + 1) / z^{\beta/\alpha}$ for `0 < z.re`. -/
theorem laplaceTransform_section4Multiplier {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℂ} (hz : 0 < z.re) :
    laplaceTransform (section4Multiplier α β) z = section4MultiplierLaplace α β z := by
  have hq_pos : 0 < β / α := div_pos hβ hα
  have hq_re : 0 < (((β / α : ℝ) : ℂ)).re := by simpa using hq_pos
  have hq_ne : ((β / α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  rw [laplaceTransform_def]
  have heq : (∫ τ in Ioi (0 : ℝ), Complex.exp (-z * (τ : ℂ)) * (section4Multiplier α β τ : ℂ)) =
      ((β / α : ℝ) : ℂ) *
        ∫ τ in Ioi (0 : ℝ), Complex.exp (-z * (τ : ℂ)) * (τ : ℂ) ^ (((β / α : ℝ) : ℂ) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    rw [section4Multiplier_apply, Complex.ofReal_mul, Complex.ofReal_cpow hτ.le,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [heq, Complex.integral_cexp_neg_mul_cpow_Ioi hq_re hz, section4MultiplierLaplace_apply,
    ← mul_assoc, ← Complex.Gamma_add_one _ hq_ne, Complex.cpow_neg, div_eq_mul_inv]
  push_cast; rfl

/-- Real half-line Laplace integrability of `section4Multiplier α β` for `0 < u`. -/
theorem integrableOn_exp_neg_mul_section4Multiplier {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : 0 < u) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-u * τ) * section4Multiplier α β τ) (Ioi 0) := by
  have hc := (integrableOn_cexp_neg_mul_section4Multiplier hα hβ (z := (u : ℂ))
    (by simpa using hu)).re
  refine hc.congr (Eventually.of_forall fun τ ↦ ?_)
  simp [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

/-- Real Laplace transform of `section4Multiplier α β` for `0 < u`. -/
theorem realLaplaceTransform_section4Multiplier {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : 0 < u) :
    realLaplaceTransform (section4Multiplier α β) u =
      Real.Gamma (β / α + 1) / u ^ (β / α) := by
  apply Complex.ofReal_inj.mp
  rw [← laplaceTransform_ofReal, laplaceTransform_section4Multiplier hα hβ (by simpa using hu),
    section4MultiplierLaplace_apply, Complex.Gamma_ofReal, ← Complex.ofReal_cpow hu.le,
    ← Complex.ofReal_div]

/-! ### Part 2: Bromwich Convolution Fubini Identity (Eq. (40) Core) -/

private lemma norm_bromwichHalfPlane_mul_section4Multiplier_le {α β σ₀ a : ℝ} {H : ℂ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hH : HasHalfPlaneDecay σ₀ 0 H) (ha : σ₀ < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioi (0 : ℝ),
      ‖bromwichHalfPlane a H τ * (section4Multiplier α β τ : ℂ)‖ ≤
        C * Real.exp (a * τ) * section4Multiplier α β τ := by
  obtain ⟨C, hC, hb⟩ := hH.2 a ha
  refine ⟨C / 2, by positivity, fun τ (hτ : 0 < τ) ↦ ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (section4Multiplier_nonneg hα.le hβ.le hτ.le)]
  exact mul_le_mul_of_nonneg_right (norm_bromwichHalfPlane_le hH ha ha hC hb τ)
    (section4Multiplier_nonneg hα.le hβ.le hτ.le)

/-- Exponential-weighted half-line integrability of `bromwichHalfPlane a H τ * q τ` for
`σ₀ < a < z.re`. -/
theorem integrableOn_cexp_neg_mul_bromwichHalfPlane_mul_section4Multiplier
    {α β σ₀ a : ℝ} {H : ℂ → ℂ} {z : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hH : HasHalfPlaneDecay σ₀ 0 H) (ha : σ₀ < a) (hz : a < z.re) :
    IntegrableOn (fun τ : ℝ ↦
        Complex.exp (-z * (τ : ℂ)) * (bromwichHalfPlane a H τ * (section4Multiplier α β τ : ℂ)))
      (Ioi 0) := by
  obtain ⟨K, _, hK⟩ := norm_bromwichHalfPlane_mul_section4Multiplier_le hα hβ hH ha
  have hcont : ContinuousOn (fun τ : ℝ ↦
      Complex.exp (-z * (τ : ℂ)) * (bromwichHalfPlane a H τ * (section4Multiplier α β τ : ℂ)))
      (Ioi 0) :=
    ((by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (-z * (τ : ℂ))).continuousOn.mul
      ((continuous_bromwichHalfPlane hH ha).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_section4Multiplier α β))))
  have hmaj : IntegrableOn (fun τ : ℝ ↦ K * (Real.exp (-(z.re - a) * τ) *
      section4Multiplier α β τ)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_section4Multiplier hα hβ (sub_pos.mpr hz)).const_mul K
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (-z * (τ : ℂ)).re = -z.re * τ by simp]
  calc Real.exp (-z.re * τ) * ‖bromwichHalfPlane a H τ * (section4Multiplier α β τ : ℂ)‖
      ≤ Real.exp (-z.re * τ) * (K * Real.exp (a * τ) * section4Multiplier α β τ) :=
        mul_le_mul_of_nonneg_left (hK τ hτ) (Real.exp_pos _).le
    _ = K * (Real.exp (-(z.re - a) * τ) * section4Multiplier α β τ) := by
        rw [show -(z.re - a) * τ = -z.re * τ + a * τ by ring, Real.exp_add]; ring

/-- Bromwich convolution Fubini identity: for `HasHalfPlaneDecay σ₀ 0 H` and `σ₀ < a < z.re`,
the Laplace transform of `bromwichHalfPlane a H τ * section4Multiplier α β τ` equals the vertical
contour integral $\frac{1}{2\pi i} \int_{a - i\infty}^{a + i\infty} H(s)\,\widetilde{q}(z - s)\,ds$.
-/
theorem complexLaplace_bromwichHalfPlane_mul_section4Multiplier
    {α β σ₀ a : ℝ} {H : ℂ → ℂ} {z : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hH : HasHalfPlaneDecay σ₀ 0 H) (ha : σ₀ < a) (hz : a < z.re) :
    complexLaplace (fun τ ↦ bromwichHalfPlane a H τ * (section4Multiplier α β τ : ℂ)) z =
      verticalLineIntegral a (fun s ↦ H s * section4MultiplierLaplace α β (z - s)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (-(z - ((a : ℂ) + (p.2 : ℂ) * Complex.I)) * (p.1 : ℂ)) *
      (section4Multiplier α β p.1 : ℂ) * H ((a : ℂ) + (p.2 : ℂ) * Complex.I)
  have hH_cont : Continuous (fun y : ℝ ↦ H ((a : ℂ) + (y : ℂ) * Complex.I)) :=
    hH.1.continuousOn.comp_continuous (by fun_prop) fun _ ↦ by simpa using ha
  have hF_meas : AEStronglyMeasurable F (μ₀.prod volume) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦
        Complex.exp (-(z - ((a : ℂ) + (p.2 : ℂ) * Complex.I)) * (p.1 : ℂ))) := by fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦ (section4Multiplier α β p.1 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_section4Multiplier α β).comp measurable_fst)
    have h3 : Continuous (fun p : ℝ × ℝ ↦ H ((a : ℂ) + (p.2 : ℂ) * Complex.I)) :=
      hH_cont.comp continuous_snd
    exact (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
  have hf1_int : Integrable (fun τ : ℝ ↦
      Real.exp (-(z.re - a) * τ) * |section4Multiplier α β τ|) μ₀ :=
    (integrableOn_exp_neg_mul_section4Multiplier hα hβ (sub_pos.mpr hz)).congr_fun
      (fun τ (hτ : 0 < τ) ↦ by
        rw [abs_of_nonneg (section4Multiplier_nonneg hα.le hβ.le hτ.le)]) measurableSet_Ioi
  have hf2_int : Integrable (fun y : ℝ ↦ ‖H ((a : ℂ) + (y : ℂ) * Complex.I)‖) volume :=
    (hH.verticalIntegrable ha).norm
  have hF_int : Integrable F (μ₀.prod volume) := by
    refine (hf1_int.mul_prod hf2_int).mono' hF_meas ?_
    refine Eventually.of_forall fun p ↦ ?_
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      show (-(z - ((a : ℂ) + (p.2 : ℂ) * Complex.I)) * (p.1 : ℂ)).re = -(z.re - a) * p.1 by
        simp]
  have h_eq1 : complexLaplace (fun τ ↦ bromwichHalfPlane a H τ * (section4Multiplier α β τ : ℂ)) z =
      (1 / (2 * (Real.pi : ℂ))) * ∫ τ in Ioi (0 : ℝ), ∫ y : ℝ, F (τ, y) := by
    rw [complexLaplace_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [bromwichHalfPlane_def, verticalLineIntegral_def]
    have heq_y : (fun y : ℝ ↦ Complex.exp (-z * (τ : ℂ)) * ((1 / (2 * (Real.pi : ℂ))) *
        (Complex.exp (((a : ℂ) + (y : ℂ) * Complex.I) * (τ : ℂ)) *
          H ((a : ℂ) + (y : ℂ) * Complex.I))) * (section4Multiplier α β τ : ℂ)) =
        fun y : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * F (τ, y) := by
      ext y
      dsimp only [F]
      have hexp : Complex.exp (-z * (τ : ℂ)) *
          Complex.exp (((a : ℂ) + (y : ℂ) * Complex.I) * (τ : ℂ)) =
          Complex.exp (-(z - ((a : ℂ) + (y : ℂ) * Complex.I)) * (τ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [← hexp]; ring
    have heq_mul : Complex.exp (-z * (τ : ℂ)) * (((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
        Complex.exp (((a : ℂ) + (y : ℂ) * Complex.I) * (τ : ℂ)) *
          H ((a : ℂ) + (y : ℂ) * Complex.I)) * (section4Multiplier α β τ : ℂ)) =
        ∫ y : ℝ, (1 / (2 * (Real.pi : ℂ))) * F (τ, y) := by
      calc Complex.exp (-z * (τ : ℂ)) * (((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
            Complex.exp (((a : ℂ) + (y : ℂ) * Complex.I) * (τ : ℂ)) *
              H ((a : ℂ) + (y : ℂ) * Complex.I)) * (section4Multiplier α β τ : ℂ))
          = (Complex.exp (-z * (τ : ℂ)) * (1 / (2 * (Real.pi : ℂ))) *
              (section4Multiplier α β τ : ℂ)) * ∫ y : ℝ,
                Complex.exp (((a : ℂ) + (y : ℂ) * Complex.I) * (τ : ℂ)) *
                  H ((a : ℂ) + (y : ℂ) * Complex.I) := by ring
        _ = ∫ y : ℝ, (Complex.exp (-z * (τ : ℂ)) * (1 / (2 * (Real.pi : ℂ))) *
              (section4Multiplier α β τ : ℂ)) *
                (Complex.exp (((a : ℂ) + (y : ℂ) * Complex.I) * (τ : ℂ)) *
                  H ((a : ℂ) + (y : ℂ) * Complex.I)) := (integral_const_mul _ _).symm
        _ = ∫ y : ℝ, (1 / (2 * (Real.pi : ℂ))) * F (τ, y) := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            have hsub := congrFun heq_y y
            dsimp only at hsub ⊢
            rw [← hsub]
            ring
    rw [heq_mul, integral_const_mul]
  rw [h_eq1, integral_integral_swap hF_int, verticalLineIntegral_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hre_sub : 0 < (z - ((a : ℂ) + (y : ℂ) * Complex.I)).re := by
    rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    linarith
  have hinner : ∫ τ in Ioi (0 : ℝ), F (τ, y) =
      (∫ τ in Ioi (0 : ℝ), Complex.exp (-(z - ((a : ℂ) + (y : ℂ) * Complex.I)) * (τ : ℂ)) *
        (section4Multiplier α β τ : ℂ)) * H ((a : ℂ) + (y : ℂ) * Complex.I) := by
    simpa only [F] using integral_mul_const (H ((a : ℂ) + (y : ℂ) * Complex.I)) _
  rw [hinner, ← laplaceTransform_def, laplaceTransform_section4Multiplier hα hβ hre_sub, mul_comm]

/-- Identification of a real function `g` with `bromwichHalfPlaneReal a H` on `(0, ∞)` via
Lerch uniqueness. -/
theorem eqOn_bromwichHalfPlaneReal_of_laplace {σ₀ a r₀ : ℝ} {g : ℝ → ℝ} {H : ℂ → ℂ}
    (hH : HasHalfPlaneDecay σ₀ 0 H) (ha : σ₀ < a) (hr₀ : σ₀ < r₀)
    (hg_cont : ContinuousOn g (Ioi 0))
    (hg_int : IntegrableOn (fun τ ↦ Real.exp (-r₀ * τ) * g τ) (Ioi 0))
    (hg_lap : ∀ r : ℝ, r₀ ≤ r → realLaplaceTransform g r = (H r).re) :
    EqOn g (bromwichHalfPlaneReal a H) (Ioi 0) := by
  have hg_int' : IntegrableOn (fun τ ↦ Real.exp (-(r₀ * τ)) * g τ) (Ioi 0) := by
    simpa only [neg_mul] using hg_int
  have hb_int' : IntegrableOn
      (fun τ ↦ Real.exp (-(r₀ * τ)) * bromwichHalfPlaneReal a H τ) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_neg_mul_bromwichHalfPlaneReal hH ha hr₀
  refine eq_of_laplace_eq_of_continuousOn hg_cont
    (continuous_bromwichHalfPlaneReal hH ha).continuousOn hg_int' hb_int' fun r hr ↦ ?_
  have h1 := hg_lap r hr
  have h2 := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hH ha (hr₀.trans_le hr)
  rw [realLaplaceTransform_def] at h1
  simpa only [neg_mul] using h1.trans h2.symm

/-- Half-line complex Laplace integrability of `τ ↦ g τ * section4Multiplier α β τ` for a real
function recovered by Bromwich inversion on `σ₀ < a < z.re`. -/
theorem integrableOn_cexp_neg_mul_mul_section4Multiplier {α β σ₀ a r₀ : ℝ} {g : ℝ → ℝ}
    {H : ℂ → ℂ} {z : ℂ} (hα : 0 < α) (hβ : 0 < β) (hH : HasHalfPlaneDecay σ₀ 0 H)
    (ha : σ₀ < a) (hr₀ : σ₀ < r₀) (hz : a < z.re)
    (hconj : ∀ w : ℂ, σ₀ < w.re → H (star w) = star (H w))
    (hg_cont : ContinuousOn g (Ioi 0))
    (hg_int : IntegrableOn (fun τ ↦ Real.exp (-r₀ * τ) * g τ) (Ioi 0))
    (hg_lap : ∀ r : ℝ, r₀ ≤ r → realLaplaceTransform g r = (H r).re) :
    IntegrableOn (fun τ : ℝ ↦
        Complex.exp (-z * (τ : ℂ)) * ((g τ * section4Multiplier α β τ : ℝ) : ℂ))
      (Ioi 0) := by
  have heq := eqOn_bromwichHalfPlaneReal_of_laplace hH ha hr₀ hg_cont hg_int hg_lap
  refine (integrableOn_cexp_neg_mul_bromwichHalfPlane_mul_section4Multiplier
    hα hβ hH ha hz).congr_fun (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Complex.ofReal_mul, heq hτ, ofReal_bromwichHalfPlaneReal_eq ha hconj τ]

/-- Real-profile Bromwich convolution theorem (Eq. (40) core):
$\mathcal{L}\{g \cdot q\}(z) = \frac{1}{2\pi i} \int_{a - i\infty}^{a + i\infty}
H(s)\,\widetilde{q}(z - s)\,ds$ for `σ₀ < a < z.re`. -/
theorem laplaceTransform_mul_section4Multiplier_eq_verticalLineIntegral
    {α β σ₀ a r₀ : ℝ} {g : ℝ → ℝ} {H : ℂ → ℂ} {z : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hH : HasHalfPlaneDecay σ₀ 0 H) (ha : σ₀ < a) (hr₀ : σ₀ < r₀) (hz : a < z.re)
    (hconj : ∀ w : ℂ, σ₀ < w.re → H (star w) = star (H w))
    (hg_cont : ContinuousOn g (Ioi 0))
    (hg_int : IntegrableOn (fun τ ↦ Real.exp (-r₀ * τ) * g τ) (Ioi 0))
    (hg_lap : ∀ r : ℝ, r₀ ≤ r → realLaplaceTransform g r = (H r).re) :
    laplaceTransform (fun τ ↦ g τ * section4Multiplier α β τ) z =
      verticalLineIntegral a (fun s ↦ H s * section4MultiplierLaplace α β (z - s)) := by
  have heq := eqOn_bromwichHalfPlaneReal_of_laplace hH ha hr₀ hg_cont hg_int hg_lap
  rw [laplaceTransform_def,
    ← complexLaplace_bromwichHalfPlane_mul_section4Multiplier hα hβ hH ha hz,
    complexLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  rw [Complex.ofReal_mul, heq hτ, ofReal_bromwichHalfPlaneReal_eq ha hconj τ]

/-! ### Part 3: Section 4 Eqs. (40) and (41) Lines 1–2 -/

private lemma conj_of_complexLaplace_ofReal {g : ℝ → ℝ} {H : ℂ → ℂ} {σ₀ : ℝ}
    (hH_eq : ∀ w : ℂ, σ₀ < w.re → H w = complexLaplace (fun τ ↦ (g τ : ℂ)) w) :
    ∀ w : ℂ, σ₀ < w.re → H (star w) = star (H w) := by
  intro w hw
  have hw' : σ₀ < (star w).re := by simpa using hw
  rw [hH_eq (star w) hw', hH_eq w hw]
  change laplaceTransform g (starRingEnd ℂ w) = starRingEnd ℂ (laplaceTransform g w)
  exact laplaceTransform_conj g w

private lemma realLaplace_of_complexLaplace_ofReal {g : ℝ → ℝ} {H : ℂ → ℂ} {σ₀ : ℝ}
    (hH_eq : ∀ w : ℂ, σ₀ < w.re → H w = complexLaplace (fun τ ↦ (g τ : ℂ)) w) :
    ∀ r : ℝ, σ₀ < r → realLaplaceTransform g r = (H r).re := by
  intro r hr
  have h1 : H (r : ℂ) = complexLaplace (fun τ ↦ (g τ : ℂ)) (r : ℂ) := hH_eq (r : ℂ) (by simpa)
  have h2 : complexLaplace (fun τ ↦ (g τ : ℂ)) (r : ℂ) = laplaceTransform g (r : ℂ) := rfl
  rw [h1, h2, laplaceTransform_ofReal, Complex.ofReal_re]

/-- **Section 4 Eq. (40)**: for $f_1(x, \tau) = f(x, \tau^{\beta/\alpha})$ with parent Fokker–Planck
evolution $\partial_\tau f_1 = (L_{\mathrm{FP}} f_1)\,q$,
$z \widetilde{f}_1(x, z) - f_1(x, 0) = \mathcal{L}\{(L_{\mathrm{FP}} f_1)\,q\}(z)
= \frac{1}{2\pi i} \int_{a - i\infty}^{a + i\infty}
L_{\mathrm{FP}} \widetilde{f}_1(x, s)\,\widetilde{q}(z - s)\,ds$
for `0 ≤ σ₀ < a < z.re`. -/
theorem complexLaplace_section4_eq40 {α β σ₀ a r₀ : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {x : ℝ} {z : ℂ} (hα : 0 < α) (hβ : 0 < β) (hH : HasHalfPlaneDecay σ₀ 0
      (fun s ↦ complexFokkerPlanck1D F (fun y ↦ laplaceTransform (scaledParentPDF α β f y) s) x))
    (ha : σ₀ < a) (hr₀ : σ₀ < r₀) (hz : a < z.re)
    (hf₁_cont : ContinuousOn (scaledParentPDF α β f x) (Ici 0))
    (hf_fpe : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt (f x) (fokkerPlanck1D F (fun y ↦ f y (τ ^ (β / α))) x) (τ ^ (β / α)))
    (hf₁_int : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-z * (τ : ℂ)) * (scaledParentPDF α β f x τ : ℂ)) (Ioi 0))
    (hg_cont : ContinuousOn (fun τ ↦ fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x)
      (Ioi 0))
    (hg_int : IntegrableOn (fun τ ↦ Real.exp (-r₀ * τ) *
      fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x) (Ioi 0))
    (hH_eq : ∀ w : ℂ, σ₀ < w.re →
      complexFokkerPlanck1D F (fun y ↦ laplaceTransform (scaledParentPDF α β f y) w) x =
        complexLaplace (fun τ ↦ (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x : ℂ))
          w) :
    let f₁ := scaledParentPDF α β f
    let H := fun s ↦ complexFokkerPlanck1D F (fun y ↦ laplaceTransform (f₁ y) s) x
    z * laplaceTransform (f₁ x) z - (f₁ x 0 : ℂ) =
        laplaceTransform (fun τ ↦ fokkerPlanck1D F (fun y ↦ f₁ y τ) x * section4Multiplier α β τ)
          z ∧
      laplaceTransform (fun τ ↦ fokkerPlanck1D F (fun y ↦ f₁ y τ) x * section4Multiplier α β τ) z =
        verticalLineIntegral a (fun s ↦ H s * section4MultiplierLaplace α β (z - s)) := by
  intro f₁ H
  let g : ℝ → ℝ := fun τ ↦ fokkerPlanck1D F (fun y ↦ f₁ y τ) x
  have hconj : ∀ w : ℂ, σ₀ < w.re → H (star w) = star (H w) :=
    conj_of_complexLaplace_ofReal hH_eq
  have hrl : ∀ r : ℝ, r₀ ≤ r → realLaplaceTransform g r = (H r).re := fun r hr ↦ by
    dsimp only [g, H, f₁]
    exact realLaplace_of_complexLaplace_ofReal hH_eq r (hr₀.trans_le hr)
  have hq_int : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-z * (τ : ℂ)) * ((g τ * section4Multiplier α β τ : ℝ) : ℂ)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_mul_section4Multiplier hα hβ hH ha hr₀ hz hconj hg_cont hg_int hrl
  have hd_f1 : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt (fun τ ↦ (f₁ x τ : ℂ)) ((g τ * section4Multiplier α β τ : ℝ) : ℂ) τ := by
    intro τ hτ
    simpa only [g, section4Multiplier_apply] using
      (hasDerivAt_scaledParentPDF hτ (hf_fpe τ hτ)).ofReal_comp
  have hibp := complexLaplace_deriv_eq (Complex.continuous_ofReal.comp_continuousOn hf₁_cont)
    hd_f1 hf₁_int hq_int
  have hline1 : z * laplaceTransform (f₁ x) z - (f₁ x 0 : ℂ) =
      laplaceTransform (fun τ ↦ g τ * section4Multiplier α β τ) z := by
    change _ = complexLaplace (fun τ ↦ ((g τ * section4Multiplier α β τ : ℝ) : ℂ)) z
    rw [hibp]; rfl
  have hline2 := laplaceTransform_mul_section4Multiplier_eq_verticalLineIntegral hα hβ hH ha hr₀ hz
    hconj hg_cont hg_int hrl
  exact ⟨hline1, hline2⟩

/-- **Section 4 Eq. (41) lines 1–2**: for `0 < α < 1`, `0 < β`, `0 ≤ σ₀ < a`, `0 < u.re`, and
`a < u.re ^ α`,
$u \widetilde{W}(x, u) - f_1(x, 0) = u^\alpha \widetilde{f}_1(x, u^\alpha) - f_1(x, 0)
= \frac{1}{2\pi i} \int_{a - i\infty}^{a + i\infty}
L_{\mathrm{FP}} \widetilde{f}_1(x, s)\,\widetilde{q}(u^\alpha - s)\,ds$. -/
theorem complexLaplace_section4_eq41_lines1_2 {α β σ₀ a r₀ : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {x : ℝ} {u : ℂ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hH : HasHalfPlaneDecay σ₀ 0
      (fun s ↦ complexFokkerPlanck1D F (fun y ↦ laplaceTransform (scaledParentPDF α β f y) s) x))
    (ha : σ₀ < a) (hr₀ : σ₀ < r₀) (hu : 0 < u.re) (hua : a < u.re ^ α)
    (hu_sub_int : IntegrableOn
      (fun s ↦ Real.exp (-u.re ^ α * s) * scaledParentPDF α β f x s) (Ioi 0))
    (hf₁_cont : ContinuousOn (scaledParentPDF α β f x) (Ici 0))
    (hf_fpe : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt (f x) (fokkerPlanck1D F (fun y ↦ f y (τ ^ (β / α))) x) (τ ^ (β / α)))
    (hg_cont : ContinuousOn (fun τ ↦ fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x)
      (Ioi 0))
    (hg_int : IntegrableOn (fun τ ↦ Real.exp (-r₀ * τ) *
      fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x) (Ioi 0))
    (hH_eq : ∀ w : ℂ, σ₀ < w.re →
      complexFokkerPlanck1D F (fun y ↦ laplaceTransform (scaledParentPDF α β f y) w) x =
        complexLaplace (fun τ ↦ (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x : ℂ))
          w) :
    let W := subordinatedPDF f (section4PDF α β)
    let f₁ := scaledParentPDF α β f
    let H := fun s ↦ complexFokkerPlanck1D F (fun y ↦ laplaceTransform (f₁ y) s) x
    u * laplaceTransform (W x) u - (f₁ x 0 : ℂ) =
        u ^ (α : ℂ) * laplaceTransform (f₁ x) (u ^ (α : ℂ)) - (f₁ x 0 : ℂ) ∧
      u ^ (α : ℂ) * laplaceTransform (f₁ x) (u ^ (α : ℂ)) - (f₁ x 0 : ℂ) =
        verticalLineIntegral a (fun s ↦ H s * section4MultiplierLaplace α β (u ^ (α : ℂ) - s)) := by
  intro W f₁ H
  have hle_re : u.re ^ α ≤ (u ^ (α : ℂ)).re := real_rpow_le_cpow_re_of_re_pos hα0 hα1 hu
  have hz : a < (u ^ (α : ℂ)).re := hua.trans_le hle_re
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hsub := laplaceTransform_subordinatedPDF_section4 hα0 hα1 hβ hu hu_sub_int
  have hline1 : u * laplaceTransform (W x) u - (f₁ x 0 : ℂ) =
      u ^ (α : ℂ) * laplaceTransform (f₁ x) (u ^ (α : ℂ)) - (f₁ x 0 : ℂ) := by
    change u * laplaceTransform (subordinatedPDF f (section4PDF α β) x) u - (f₁ x 0 : ℂ) = _
    rw [hsub, ← mul_assoc]
    congr 2
    nth_rw 1 [← Complex.cpow_one u]
    rw [← Complex.cpow_add _ _ hu_ne]
    congr 1; push_cast; ring
  have hf₁_cint : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(u ^ (α : ℂ)) * (τ : ℂ)) * (f₁ x τ : ℂ)) (Ioi 0) := by
    have hcont_c : Continuous fun τ : ℝ ↦ Complex.exp (-(u ^ (α : ℂ)) * (τ : ℂ)) := by fun_prop
    refine hu_sub_int.norm.mono'
      (hcont_c.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp_continuousOn
          (hf₁_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _),
      show (-(u ^ (α : ℂ)) * (τ : ℂ)).re = -((u ^ (α : ℂ)).re) * τ by simp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
  have heq40 := complexLaplace_section4_eq40 hα0 hβ
    hH ha hr₀ hz hf₁_cont hf_fpe hf₁_cint hg_cont hg_int hH_eq
  exact ⟨hline1, heq40.1.trans heq40.2⟩

/-! ### Part 4: Prabhakar Contour Kernel `k(t, s)` and Laplace Transform `k̃(u, s)` -/

/-- Frequency-domain contour kernel $\widetilde{k}(u, s) = s^{(1-\alpha)/\alpha}
\frac{\Gamma(\beta/\alpha + 1)}{(u^\alpha - s)^{\beta/\alpha}}$ from Section 4 of
`arXiv:1411.3488v1`. -/
def section4ContourKernelTilde (α β : ℝ) (u s : ℂ) : ℂ :=
  s ^ (((1 - α) / α : ℝ) : ℂ) * Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) /
    (u ^ (α : ℂ) - s) ^ ((β / α : ℝ) : ℂ)

/-- Pointwise evaluation of `section4ContourKernelTilde`. -/
@[simp]
theorem section4ContourKernelTilde_apply (α β : ℝ) (u s : ℂ) :
    section4ContourKernelTilde α β u s =
      s ^ (((1 - α) / α : ℝ) : ℂ) * Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) /
        (u ^ (α : ℂ) - s) ^ ((β / α : ℝ) : ℂ) := by
  rw [section4ContourKernelTilde]

/-- Function-level unfolding of `section4ContourKernelTilde`. -/
theorem section4ContourKernelTilde_def :
    section4ContourKernelTilde = fun α β u s ↦
      s ^ (((1 - α) / α : ℝ) : ℂ) * Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) /
        (u ^ (α : ℂ) - s) ^ ((β / α : ℝ) : ℂ) :=
  funext fun α ↦ funext fun β ↦ funext fun u ↦
    funext (section4ContourKernelTilde_apply α β u)

/-- Factoring `section4ContourKernelTilde` in terms of `section4MultiplierLaplace`. -/
theorem section4ContourKernelTilde_eq (α β : ℝ) (u s : ℂ) :
    section4ContourKernelTilde α β u s =
      s ^ (((1 - α) / α : ℝ) : ℂ) * section4MultiplierLaplace α β (u ^ (α : ℂ) - s) := by
  rw [section4ContourKernelTilde_apply, section4MultiplierLaplace_apply, mul_div_assoc]

/-- Physical-time Prabhakar contour kernel
$k(t, s) = s^{(1-\alpha)/\alpha} \Gamma(\beta/\alpha + 1)
e_{\alpha, \beta}^{\beta/\alpha}(s; t)$ whose Laplace transform in $t$ is $\widetilde{k}(u, s)$. -/
def section4ContourKernel (α β : ℝ) (t : ℝ) (s : ℂ) : ℂ :=
  s ^ (((1 - α) / α : ℝ) : ℂ) * Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) *
    Complex.prabhakarKernel (α : ℂ) (β : ℂ) s ((β / α : ℝ) : ℂ) t

/-- Pointwise evaluation of `section4ContourKernel`. -/
@[simp]
theorem section4ContourKernel_apply (α β : ℝ) (t : ℝ) (s : ℂ) :
    section4ContourKernel α β t s =
      s ^ (((1 - α) / α : ℝ) : ℂ) * Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) *
        Complex.prabhakarKernel (α : ℂ) (β : ℂ) s ((β / α : ℝ) : ℂ) t := by
  rw [section4ContourKernel]

/-- Function-level unfolding of `section4ContourKernel`. -/
theorem section4ContourKernel_def :
    section4ContourKernel = fun α β t s ↦
      s ^ (((1 - α) / α : ℝ) : ℂ) * Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) *
        Complex.prabhakarKernel (α : ℂ) (β : ℂ) s ((β / α : ℝ) : ℂ) t :=
  funext fun α ↦ funext fun β ↦ funext fun t ↦
    funext (section4ContourKernel_apply α β t)

/-- Half-line complex Laplace integrability of `t ↦ section4ContourKernel α β t s` when `0 < α`,
`0 < β`, `0 < u.re`, and `‖s‖ < u.re ^ α`. -/
theorem integrableOn_cexp_neg_mul_section4ContourKernel {α β : ℝ} {u s : ℂ} (hα : 0 < α)
    (hβ : 0 < β) (hu : 0 < u.re) (hdom : ‖s‖ < u.re ^ α) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-u * (t : ℂ)) * section4ContourKernel α β t s)
      (Ioi 0) := by
  have hdom' : ‖s‖ * Real.exp (Real.pi * |(α : ℂ).im| / 2) < u.re ^ (α : ℂ).re := by
    simpa using hdom
  have hbase := (Complex.integrableOn_cexp_neg_mul_prabhakarKernel (ρ := (α : ℂ)) (μ := (β : ℂ))
    (ω := s) (γ := ((β / α : ℝ) : ℂ)) (s := u) (by simpa using hα) (by simpa using hβ) hu
    hdom').const_mul (s ^ (((1 - α) / α : ℝ) : ℂ) * Complex.Gamma (((β / α + 1 : ℝ) : ℂ)))
  refine IntegrableOn.congr_fun hbase (fun t _ ↦ ?_) measurableSet_Ioi
  rw [section4ContourKernel_apply]
  ring

/-- Complex unilateral Laplace transform of `t ↦ section4ContourKernel α β t s` equals
$\widetilde{k}(u, s)$ whenever `0 < α < 1`, `0 < β`, `0 < u.re`, and `‖s‖ < u.re ^ α`. -/
theorem oneSidedLaplace_section4ContourKernel {α β : ℝ} {u s : ℂ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hu : 0 < u.re) (hdom : ‖s‖ < u.re ^ α) :
    PaleyWiener.oneSidedLaplace (fun t ↦ section4ContourKernel α β t s) u =
      section4ContourKernelTilde α β u s := by
  have hdom' : ‖s‖ * Real.exp (Real.pi * |(α : ℂ).im| / 2) < u.re ^ (α : ℂ).re := by
    simpa using hdom
  have hprab := PaleyWiener.oneSidedLaplace_prabhakarKernel (ρ := (α : ℂ)) (μ := (β : ℂ))
    (ω := s) (γ := ((β / α : ℝ) : ℂ)) (s := u) (by simpa using hα0) (by simpa using hβ) hu hdom'
  have hlin : PaleyWiener.oneSidedLaplace (fun t ↦ section4ContourKernel α β t s) u =
      s ^ (((1 - α) / α : ℝ) : ℂ) * Complex.Gamma (((β / α + 1 : ℝ) : ℂ)) *
        PaleyWiener.oneSidedLaplace (Complex.prabhakarKernel (α : ℂ) (β : ℂ) s
          ((β / α : ℝ) : ℂ)) u := by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [section4ContourKernel_apply]; ring
  have hw_re : 0 < (u ^ (α : ℂ)).re := cpow_re_pos_of_re_pos hα0 hα1 hu
  have hw_ne : u ^ (α : ℂ) ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hu_arg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have hlog_im : -Real.pi < (Complex.log u * (α : ℂ)).im ∧
      (Complex.log u * (α : ℂ)).im ≤ Real.pi := by
    have him : (Complex.log u * (α : ℂ)).im = α * u.arg := by
      simp [Complex.mul_im, Complex.log_im, mul_comm]
    have hprod : |α * u.arg| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hα0]; nlinarith [Real.pi_pos]
    have hlt := abs_lt.mp hprod
    rw [him]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpow_mul : (u ^ (α : ℂ)) ^ (-((β / α : ℝ) : ℂ)) = u ^ (-(β : ℂ)) := by
    rw [← Complex.cpow_mul (-((β / α : ℝ) : ℂ)) hlog_im.1 hlog_im.2]
    congr 1; push_cast; field_simp [hα0.ne']
  have hw_norm_gt : ‖s‖ < ‖u ^ (α : ℂ)‖ :=
    hdom.trans_le ((real_rpow_le_cpow_re_of_re_pos hα0 hα1 hu).trans (Complex.re_le_norm _))
  have hq_norm : ‖s * u ^ (-(α : ℂ))‖ < 1 := by
    rw [Complex.cpow_neg, norm_mul, norm_inv, ← div_eq_mul_inv]
    exact (div_lt_one (norm_pos_iff.mpr hw_ne)).mpr hw_norm_gt
  have hq_re : 0 < (1 - s * u ^ (-(α : ℂ))).re := by
    have hre_le : (s * u ^ (-(α : ℂ))).re ≤ ‖s * u ^ (-(α : ℂ))‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hsplit : (u ^ (α : ℂ) - s) ^ (-((β / α : ℝ) : ℂ)) =
      u ^ (-(β : ℂ)) * (1 - s * u ^ (-(α : ℂ))) ^ (-((β / α : ℝ) : ℂ)) := by
    have hfac : u ^ (α : ℂ) - s = u ^ (α : ℂ) * (1 - s * u ^ (-(α : ℂ))) := by
      rw [Complex.cpow_neg]; field_simp [hw_ne]
    rw [hfac, TauCeti.mul_cpow_of_re_pos hw_re hq_re, hpow_mul]
  rw [hlin, hprab, ← hsplit, Complex.cpow_neg, section4ContourKernelTilde_apply, div_eq_mul_inv]
  ring

/-- Formulation of `oneSidedLaplace_section4ContourKernel` using
`LaplaceTransform.complexLaplace`. -/
theorem complexLaplace_section4ContourKernel {α β : ℝ} {u s : ℂ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hu : 0 < u.re) (hdom : ‖s‖ < u.re ^ α) :
    complexLaplace (fun t ↦ section4ContourKernel α β t s) u =
      section4ContourKernelTilde α β u s := by
  simpa [complexLaplace_def, PaleyWiener.oneSidedLaplace_def] using
    oneSidedLaplace_section4ContourKernel hα0 hα1 hβ hu hdom

/-! ### Part 5: Non-Vacuity Witness on `freeParentPDF` (`F = 0`, `x ≠ 0`) -/

private noncomputable def expInvRpowAtom (q p c τ : ℝ) : ℝ :=
  if 0 < τ then τ ^ q * Real.exp (-c * τ ^ (-p)) else 0

private lemma expInvRpowAtom_of_pos {q p c τ : ℝ} (hτ : 0 < τ) :
    expInvRpowAtom q p c τ = τ ^ q * Real.exp (-c * τ ^ (-p)) := by
  rw [expInvRpowAtom, ite_eq_left_iff]
  exact fun h ↦ absurd hτ h

private lemma expInvRpowAtom_of_nonpos {q p c τ : ℝ} (hτ : τ ≤ 0) :
    expInvRpowAtom q p c τ = 0 := by
  rw [expInvRpowAtom, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_lt.mpr hτ)

private lemma expInvRpowAtom_nonneg {q p c τ : ℝ} : 0 ≤ expInvRpowAtom q p c τ := by
  by_cases hτ : 0 < τ
  · rw [expInvRpowAtom_of_pos hτ]
    exact mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le
  · rw [expInvRpowAtom_of_nonpos (not_lt.mp hτ)]

private lemma tendsto_rpow_neg_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun τ : ℝ ↦ τ ^ (-p)) (𝓝[>] 0) atTop := by
  refine ((tendsto_rpow_atTop hp).comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [Function.comp_apply, Real.inv_rpow hτ.le, Real.rpow_neg hτ.le]

private lemma tendsto_expInvRpowAtom_nhdsGT_zero {q p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (expInvRpowAtom q p c) (𝓝[>] 0) (𝓝 0) := by
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-(q / p)) c hc).comp
    (tendsto_rpow_neg_nhdsGT_zero hp)
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [Function.comp_apply, expInvRpowAtom_of_pos hτ, ← Real.rpow_mul hτ.le,
    show (-p) * (-(q / p)) = q by field_simp [hp.ne'], neg_mul]

private lemma continuousOn_expInvRpowAtom_Ici {q p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ContinuousOn (expInvRpowAtom q p c) (Ici 0) := by
  intro τ hτ
  rcases eq_or_lt_of_le (mem_Ici.mp hτ) with rfl | hτ_pos
  · rw [ContinuousWithinAt, expInvRpowAtom_of_nonpos le_rfl,
      show 𝓝[Ici (0 : ℝ)] 0 = pure 0 ⊔ 𝓝[>] 0 by rw [← insert_Ioi, nhdsWithin_insert], tendsto_sup]
    exact ⟨tendsto_const_nhds.congr' (eventually_pure.mpr (by simp [expInvRpowAtom_of_nonpos])),
      tendsto_expInvRpowAtom_nhdsGT_zero hp hc⟩
  · have hcont : ContinuousAt (fun s : ℝ ↦ s ^ q * Real.exp (-c * s ^ (-p))) τ :=
      (continuousAt_id.rpow_const (Or.inl hτ_pos.ne')).mul
        (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hτ_pos.ne'))))
    have hev : (fun s : ℝ ↦ s ^ q * Real.exp (-c * s ^ (-p))) =ᶠ[𝓝 τ] expInvRpowAtom q p c :=
      eventually_of_mem (Ioi_mem_nhds hτ_pos) fun s hs ↦ (expInvRpowAtom_of_pos hs).symm
    exact (hcont.congr hev).continuousWithinAt

private lemma hasDerivAt_expInvRpowAtom {q p c τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (expInvRpowAtom q p c)
      (q * expInvRpowAtom (q - 1) p c τ + (c * p) * expInvRpowAtom (q - p - 1) p c τ) τ := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * τ ^ (q - 1)) τ := by
    simpa using (hasDerivAt_id' τ).rpow_const (p := q) (Or.inl hτ.ne')
  have hd_in : HasDerivAt (fun s : ℝ ↦ -c * s ^ (-p)) (c * p * τ ^ (-p - 1)) τ := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (-p)) (-p * τ ^ (-p - 1)) τ := by
      simpa using (hasDerivAt_id' τ).rpow_const (p := -p) (Or.inl hτ.ne')
    exact (hpow.const_mul (-c)).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s ^ (-p)))
      (Real.exp (-c * τ ^ (-p)) * (c * p * τ ^ (-p - 1))) τ := hd_in.exp
  have hev : (fun s : ℝ ↦ s ^ q * Real.exp (-c * s ^ (-p))) =ᶠ[𝓝 τ] expInvRpowAtom q p c :=
    eventually_of_mem (Ioi_mem_nhds hτ) fun s hs ↦ (expInvRpowAtom_of_pos hs).symm
  refine ((hd1.mul hd_exp).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [expInvRpowAtom_of_pos hτ, expInvRpowAtom_of_pos hτ]
  have hpow_add : τ ^ q * τ ^ (-p - 1) = τ ^ (q - p - 1) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  linear_combination (c * p * Real.exp (-c * τ ^ (-p))) * hpow_add

private lemma bdd_expInvRpowAtom {q p c : ℝ} (hq : q ≤ 0) (hp : 0 < p) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, |expInvRpowAtom q p c τ| ≤ B := by
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_expInvRpowAtom_Ici hp hc).mono Icc_subset_Ici_self)
  refine ⟨max B₁ 1, le_trans zero_le_one (le_max_right _ _), fun τ ↦ ?_⟩
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [expInvRpowAtom_of_nonpos hτ, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · rcases le_or_gt τ 1 with hτ1 | hτ1
    · simpa [Real.norm_eq_abs] using (hB₁ τ ⟨hτ.le, hτ1⟩).trans (le_max_left _ _)
    · rw [abs_of_nonneg expInvRpowAtom_nonneg, expInvRpowAtom_of_pos hτ]
      have h1 : τ ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ1.le hq
      have h2 : Real.exp (-c * τ ^ (-p)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg hτ.le _))
      exact ((mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)).trans
        (le_max_right _ _)

private lemma integrableOn_expInvRpowAtom {q p c : ℝ} (hq : q < -1) (hp : 0 < p) (hc : 0 < c) :
    IntegrableOn (expInvRpowAtom q p c) (Ioi 0) := by
  have h_occ : IntegrableOn (expInvRpowAtom q p c) (Ioc 0 1) :=
    ((continuousOn_expInvRpowAtom_Ici hp hc).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have h_rpow : IntegrableOn (fun τ : ℝ ↦ τ ^ q) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hq zero_lt_one
  have h_oi : IntegrableOn (expInvRpowAtom q p c) (Ioi 1) := by
    refine h_rpow.mono' (((continuousOn_expInvRpowAtom_Ici hp hc).mono
      (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 1 < τ)
    have hτ0 : 0 < τ := zero_lt_one.trans hτ
    rw [Real.norm_eq_abs, abs_of_nonneg expInvRpowAtom_nonneg, expInvRpowAtom_of_pos hτ0]
    have hexp : Real.exp (-c * τ ^ (-p)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg hτ0.le _))
    exact mul_le_of_le_one_right (Real.rpow_nonneg hτ0.le _) hexp
  exact (h_occ.union h_oi).mono_set (by
    rw [Ioc_union_Ioi_eq_Ioi zero_le_one])

private lemma freeParentPDF_scaled_eq {α β x τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) :
    scaledParentPDF α β freeParentPDF x τ =
      (4 * Real.pi) ^ (-1 / 2 : ℝ) * expInvRpowAtom (-(β / α) / 2) (β / α) (x ^ 2 / 4) τ := by
  set p : ℝ := β / α
  have hp : 0 < p := div_pos hβ hα
  have hτp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ p
  rw [scaledParentPDF_apply, freeParentPDF_apply, expInvRpowAtom_of_pos hτ,
    Real.mul_rpow (by positivity) hτp.le, ← Real.rpow_mul hτ.le,
    show p * (-1 / 2 : ℝ) = -p / 2 by ring,
    show -x ^ 2 / (4 * τ ^ (β / α)) = -(x ^ 2 / 4) * τ ^ (-p) by
      dsimp only [p]; rw [Real.rpow_neg hτ.le]; ring]
  ring

private lemma fokkerPlanck1D_freeParentPDF_scaled_eq {α β x τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) :
    fokkerPlanck1D 0 (fun y ↦ scaledParentPDF α β freeParentPDF y τ) x =
      ((x ^ 2 / 4) * (4 * Real.pi) ^ (-1 / 2 : ℝ)) *
          expInvRpowAtom (-5 * (β / α) / 2) (β / α) (x ^ 2 / 4) τ -
        ((1 / 2) * (4 * Real.pi) ^ (-1 / 2 : ℝ)) *
          expInvRpowAtom (-3 * (β / α) / 2) (β / α) (x ^ 2 / 4) τ := by
  set p : ℝ := β / α
  have hτp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ p
  rw [fokkerPlanck1D_scaledParentPDF, fokkerPlanck1D_zero_force, deriv_deriv_freeParentPDF_space,
    (scaledParentPDF_apply α β freeParentPDF x τ).symm,
    freeParentPDF_scaled_eq hα hβ hτ, expInvRpowAtom_of_pos hτ,
    expInvRpowAtom_of_pos hτ, expInvRpowAtom_of_pos hτ]
  have hpow5 : τ ^ (-5 * p / 2) = (τ ^ p) ^ (-2 : ℝ) * τ ^ (-p / 2) := by
    rw [← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]; congr 1; ring
  have hpow3 : τ ^ (-3 * p / 2) = (τ ^ p) ^ (-1 : ℝ) * τ ^ (-p / 2) := by
    rw [← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]; congr 1; ring
  rw [hpow5, hpow3, Real.rpow_neg hτp.le, Real.rpow_neg_one, Real.rpow_two]
  norm_num; ring

private lemma deriv_ofReal_comp (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ (g y : ℂ)) x = ((deriv g x : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact hg.hasDerivAt.ofReal_comp.deriv
  · simp [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt
      (fun hc ↦ hg (Complex.reCLM.differentiableAt.comp x hc) :
        ¬DifferentiableAt ℝ (fun y ↦ (g y : ℂ)) x)]

private lemma freeParentPDF_hasHalfPlaneDecay_witness {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ≠ 0) :
    let f₁ := scaledParentPDF α β freeParentPDF
    let H := fun s ↦ complexFokkerPlanck1D 0 (fun y ↦ laplaceTransform (f₁ y) s) x
    (∀ w : ℂ, 0 < w.re → H w = complexLaplace (fun τ ↦
      (fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x : ℂ)) w) ∧
      HasHalfPlaneDecay 0 0 H ∧
      ContinuousOn (fun τ ↦ fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x) (Ioi 0) ∧
      IntegrableOn (fun τ ↦ Real.exp (-1 * τ) *
        fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x) (Ioi 0) := by
  intro f₁ H
  set p : ℝ := β / α
  set c : ℝ := x ^ 2 / 4
  set c₀ : ℝ := x ^ 2 / 16
  set K : ℝ := (4 * Real.pi) ^ (-1 / 2 : ℝ)
  set A₁ : ℝ := c * K
  set A₂ : ℝ := (1 / 2) * K
  have hp : 0 < p := div_pos hβ hα
  have hc : 0 < c := by positivity
  have hc₀ : 0 < c₀ := by positivity
  have hK : 0 < K := by positivity
  let g₀ : ℝ → ℝ := fun τ ↦
    A₁ * expInvRpowAtom (-5 * p / 2) p c τ - A₂ * expInvRpowAtom (-3 * p / 2) p c τ
  let g₁ : ℝ → ℝ := fun τ ↦
    A₁ * ((-5 * p / 2) * expInvRpowAtom (-5 * p / 2 - 1) p c τ +
      (c * p) * expInvRpowAtom (-5 * p / 2 - p - 1) p c τ) -
    A₂ * ((-3 * p / 2) * expInvRpowAtom (-3 * p / 2 - 1) p c τ +
      (c * p) * expInvRpowAtom (-3 * p / 2 - p - 1) p c τ)
  let g₂ : ℝ → ℝ := fun τ ↦
    A₁ * ((-5 * p / 2) * ((-5 * p / 2 - 1) * expInvRpowAtom (-5 * p / 2 - 2) p c τ +
        (c * p) * expInvRpowAtom (-5 * p / 2 - p - 2) p c τ) +
      (c * p) * ((-5 * p / 2 - p - 1) * expInvRpowAtom (-5 * p / 2 - p - 2) p c τ +
        (c * p) * expInvRpowAtom (-5 * p / 2 - 2 * p - 2) p c τ)) -
    A₂ * ((-3 * p / 2) * ((-3 * p / 2 - 1) * expInvRpowAtom (-3 * p / 2 - 2) p c τ +
        (c * p) * expInvRpowAtom (-3 * p / 2 - p - 2) p c τ) +
      (c * p) * ((-3 * p / 2 - p - 1) * expInvRpowAtom (-3 * p / 2 - p - 2) p c τ +
        (c * p) * expInvRpowAtom (-3 * p / 2 - 2 * p - 2) p c τ))
  have hg₀_eq : ∀ τ ∈ Ioi (0 : ℝ), fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x = g₀ τ := fun τ hτ ↦
    fokkerPlanck1D_freeParentPDF_scaled_eq hα hβ hτ
  have hg₀_cont : ContinuousOn g₀ (Ici 0) :=
    (continuousOn_const.mul (continuousOn_expInvRpowAtom_Ici hp hc)).sub
      (continuousOn_const.mul (continuousOn_expInvRpowAtom_Ici hp hc))
  have hg₁_cont : ContinuousOn g₁ (Ici 0) :=
    (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_expInvRpowAtom_Ici hp hc)).add
      (continuousOn_const.mul (continuousOn_expInvRpowAtom_Ici hp hc)))).sub
      (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_expInvRpowAtom_Ici hp hc)).add
        (continuousOn_const.mul (continuousOn_expInvRpowAtom_Ici hp hc))))
  have hg₀_0 : g₀ 0 = 0 := by simp [g₀, expInvRpowAtom_of_nonpos]
  have hg₁_0 : g₁ 0 = 0 := by simp [g₁, expInvRpowAtom_of_nonpos]
  have hg₀_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt g₀ (g₁ τ) τ := fun τ hτ ↦
    (((hasDerivAt_expInvRpowAtom hτ).const_mul A₁).sub
      ((hasDerivAt_expInvRpowAtom hτ).const_mul A₂))
  have hg₁_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt g₁ (g₂ τ) τ := fun τ hτ ↦ by
    have d1 := ((hasDerivAt_expInvRpowAtom (q := -5 * p / 2 - 1) (p := p) (c := c) hτ).const_mul
      (-5 * p / 2)).add ((hasDerivAt_expInvRpowAtom (q := -5 * p / 2 - p - 1) (p := p) (c := c)
        hτ).const_mul (c * p))
    have d2 := ((hasDerivAt_expInvRpowAtom (q := -3 * p / 2 - 1) (p := p) (c := c) hτ).const_mul
      (-3 * p / 2)).add ((hasDerivAt_expInvRpowAtom (q := -3 * p / 2 - p - 1) (p := p) (c := c)
        hτ).const_mul (c * p))
    refine (((d1.const_mul A₁).sub (d2.const_mul A₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [g₂]
    rw [show -5 * p / 2 - 1 - 1 = -5 * p / 2 - 2 by ring,
      show -5 * p / 2 - 1 - p - 1 = -5 * p / 2 - p - 2 by ring,
      show -5 * p / 2 - p - 1 - 1 = -5 * p / 2 - p - 2 by ring,
      show -5 * p / 2 - p - 1 - p - 1 = -5 * p / 2 - 2 * p - 2 by ring,
      show -3 * p / 2 - 1 - 1 = -3 * p / 2 - 2 by ring,
      show -3 * p / 2 - 1 - p - 1 = -3 * p / 2 - p - 2 by ring,
      show -3 * p / 2 - p - 1 - 1 = -3 * p / 2 - p - 2 by ring,
      show -3 * p / 2 - p - 1 - p - 1 = -3 * p / 2 - 2 * p - 2 by ring]
  obtain ⟨B₅, _, hB₅⟩ := bdd_expInvRpowAtom (q := -5 * p / 2) (by linarith) hp hc
  obtain ⟨B₃, _, hB₃⟩ := bdd_expInvRpowAtom (q := -3 * p / 2) (by linarith) hp hc
  let B₀ : ℝ := |A₁| * B₅ + |A₂| * B₃
  have hg₀_bdd : ∀ τ : ℝ, |g₀ τ| ≤ B₀ := fun τ ↦ by
    calc |g₀ τ| ≤ |A₁ * expInvRpowAtom (-5 * p / 2) p c τ| +
            |A₂ * expInvRpowAtom (-3 * p / 2) p c τ| := abs_sub _ _
      _ = |A₁| * |expInvRpowAtom (-5 * p / 2) p c τ| +
            |A₂| * |expInvRpowAtom (-3 * p / 2) p c τ| := by rw [abs_mul A₁, abs_mul A₂]
      _ ≤ |A₁| * B₅ + |A₂| * B₃ := add_le_add
            (mul_le_mul_of_nonneg_left (hB₅ τ) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hB₃ τ) (abs_nonneg _))
  have hg₀_int : ∀ {w : ℂ}, 0 < w.re →
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-w * (τ : ℂ)) * (g₀ τ : ℂ)) (Ioi 0) := by
    intro w hw
    have hmaj : IntegrableOn (fun τ : ℝ ↦ B₀ * Real.exp (-w.re * τ)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hw).const_mul B₀
    refine hmaj.mono' ((by fun_prop : Continuous fun τ : ℝ ↦
        Complex.exp (-w * (τ : ℂ))).aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp_continuousOn
        (hg₀_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      show (-w * (τ : ℂ)).re = -w.re * τ by simp, mul_comm B₀]
    exact mul_le_mul_of_nonneg_left (hg₀_bdd τ) (Real.exp_pos _).le
  have hg₁_L1 : IntegrableOn g₁ (Ioi 0) := by
    have i1 := (integrableOn_expInvRpowAtom (q := -5 * p / 2 - 1) (by linarith) hp hc).const_mul
      (-5 * p / 2)
    have i2 := (integrableOn_expInvRpowAtom (q := -5 * p / 2 - p - 1) (by linarith) hp hc).const_mul
      (c * p)
    have i3 := (integrableOn_expInvRpowAtom (q := -3 * p / 2 - 1) (by linarith) hp hc).const_mul
      (-3 * p / 2)
    have i4 := (integrableOn_expInvRpowAtom (q := -3 * p / 2 - p - 1) (by linarith) hp hc).const_mul
      (c * p)
    exact IntegrableOn.congr_fun (((i1.add i2).const_mul A₁).sub ((i3.add i4).const_mul A₂))
      (fun _ _ ↦ rfl) measurableSet_Ioi
  have hg₂_L1 : IntegrableOn g₂ (Ioi 0) := by
    have j1 := (integrableOn_expInvRpowAtom (q := -5 * p / 2 - 2) (by linarith) hp hc).const_mul
      (-5 * p / 2 - 1)
    have j2 := (integrableOn_expInvRpowAtom (q := -5 * p / 2 - p - 2) (by linarith) hp hc).const_mul
      (c * p)
    have j2' := (integrableOn_expInvRpowAtom (q := -5 * p / 2 - p - 2) (by linarith) hp
      hc).const_mul (-5 * p / 2 - p - 1)
    have j3 := (integrableOn_expInvRpowAtom (q := -5 * p / 2 - 2 * p - 2) (by linarith) hp
      hc).const_mul (c * p)
    have j4 := (integrableOn_expInvRpowAtom (q := -3 * p / 2 - 2) (by linarith) hp hc).const_mul
      (-3 * p / 2 - 1)
    have j5 := (integrableOn_expInvRpowAtom (q := -3 * p / 2 - p - 2) (by linarith) hp hc).const_mul
      (c * p)
    have j5' := (integrableOn_expInvRpowAtom (q := -3 * p / 2 - p - 2) (by linarith) hp
      hc).const_mul (-3 * p / 2 - p - 1)
    have j6 := (integrableOn_expInvRpowAtom (q := -3 * p / 2 - 2 * p - 2) (by linarith) hp
      hc).const_mul (c * p)
    have hA1 :=
      (((j1.add j2).const_mul (-5 * p / 2)).add ((j2'.add j3).const_mul (c * p))).const_mul A₁
    have hA2 :=
      (((j4.add j5).const_mul (-3 * p / 2)).add ((j5'.add j6).const_mul (c * p))).const_mul A₂
    exact IntegrableOn.congr_fun (hA1.sub hA2) (fun _ _ ↦ rfl) measurableSet_Ioi
  have hg₁_int : ∀ {w : ℂ}, 0 < w.re →
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-w * (τ : ℂ)) * (g₁ τ : ℂ)) (Ioi 0) := by
    intro w hw
    refine hg₁_L1.norm.mono' ((by fun_prop : Continuous fun τ : ℝ ↦
        Complex.exp (-w * (τ : ℂ))).aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp_continuousOn
        (hg₁_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real,
      show (-w * (τ : ℂ)).re = -w.re * τ by simp]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) hτ.le))
  have hg₂_int : ∀ {w : ℂ}, 0 < w.re →
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-w * (τ : ℂ)) * (g₂ τ : ℂ)) (Ioi 0) := by
    intro w hw
    have hg₂_cont : ContinuousOn g₂ (Ioi 0) := by
      have hcA (q : ℝ) : ContinuousOn (expInvRpowAtom q p c) (Ioi 0) :=
        (continuousOn_expInvRpowAtom_Ici hp hc).mono Ioi_subset_Ici_self
      dsimp only [g₂]
      exact (ContinuousOn.const_mul (ContinuousOn.add
        (ContinuousOn.const_mul (ContinuousOn.add (ContinuousOn.const_mul (hcA _) _)
          (ContinuousOn.const_mul (hcA _) _)) _)
        (ContinuousOn.const_mul (ContinuousOn.add (ContinuousOn.const_mul (hcA _) _)
          (ContinuousOn.const_mul (hcA _) _)) _)) _).sub
        (ContinuousOn.const_mul (ContinuousOn.add
          (ContinuousOn.const_mul (ContinuousOn.add (ContinuousOn.const_mul (hcA _) _)
            (ContinuousOn.const_mul (hcA _) _)) _)
          (ContinuousOn.const_mul (ContinuousOn.add (ContinuousOn.const_mul (hcA _) _)
            (ContinuousOn.const_mul (hcA _) _)) _)) _)
    refine hg₂_L1.norm.mono' ((by fun_prop : Continuous fun τ : ℝ ↦
        Complex.exp (-w * (τ : ℂ))).aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp_continuousOn hg₂_cont).aestronglyMeasurable
        measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real,
      show (-w * (τ : ℂ)).re = -w.re * τ by simp]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) hτ.le))
  -- Spatial Laplace commutation for `f₁` near `x ≠ 0`
  have h_comm : ∀ w : ℂ, 0 < w.re →
      H w = complexLaplace (fun τ ↦ (fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x : ℂ)) w := by
    intro w hw
    let r : ℝ := |x| / 2
    have hr : 0 < r := half_pos (abs_pos.mpr hx)
    have hball_c₀ : ∀ y ∈ Metric.ball x r, c₀ ≤ y ^ 2 / 4 := fun y hy ↦ by
      have hdist : |y - x| < |x| / 2 := by simpa [r, Real.dist_eq] using hy
      have hy_lo : |x| / 2 ≤ |y| := by linarith [abs_sub_abs_le_abs_sub x y, abs_sub_comm x y]
      have hy_sq : x ^ 2 / 4 ≤ y ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hy_lo 2
        rw [div_pow, sq_abs] at h1
        norm_num at h1; exact h1
      dsimp [c₀]; linarith
    have hy_ub : ∀ y ∈ Metric.ball x r, |y| ≤ 3 * |x| / 2 := fun y hy ↦ by
      have hdist : |y - x| < |x| / 2 := by simpa [r, Real.dist_eq] using hy
      linarith [abs_sub_abs_le_abs_sub y x]
    let b₁ : ℝ → ℝ := fun τ ↦
      ((3 * |x| / 4) * K) * expInvRpowAtom (-3 * p / 2) p c₀ τ
    let b₂ : ℝ → ℝ := fun τ ↦
      (((3 * |x| / 2) ^ 2 / 4) * K) * expInvRpowAtom (-5 * p / 2) p c₀ τ +
        ((1 / 2) * K) * expInvRpowAtom (-3 * p / 2) p c₀ τ
    obtain ⟨B₁₀, _, hB₁₀⟩ := bdd_expInvRpowAtom (q := -3 * p / 2) (by linarith) hp hc₀
    obtain ⟨B₂₀, _, hB₂₀⟩ := bdd_expInvRpowAtom (q := -5 * p / 2) (by linarith) hp hc₀
    have hb_int (B : ℝ) (hB : ∀ τ, |expInvRpowAtom (-3 * p / 2) p c₀ τ| ≤ B) :
        IntegrableOn (fun τ ↦ Real.exp (-w.re * τ) *
          (expInvRpowAtom (-3 * p / 2) p c₀ τ)) (Ioi 0) :=
      ((exp_neg_integrableOn_Ioi 0 hw).const_mul B).mono'
          ((by fun_prop : Continuous fun τ ↦ Real.exp (-w.re * τ)).aestronglyMeasurable.mul
            (((continuousOn_expInvRpowAtom_Ici hp hc₀).mono
              Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]
            exact mul_le_mul_of_nonneg_left (hB τ) (Real.exp_pos _).le)
    have hb5_int : IntegrableOn (fun τ ↦ Real.exp (-w.re * τ) *
        (expInvRpowAtom (-5 * p / 2) p c₀ τ)) (Ioi 0) :=
      ((exp_neg_integrableOn_Ioi 0 hw).const_mul B₂₀).mono'
          ((by fun_prop : Continuous fun τ ↦ Real.exp (-w.re * τ)).aestronglyMeasurable.mul
            (((continuousOn_expInvRpowAtom_Ici hp hc₀).mono
              Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B₂₀]
            exact mul_le_mul_of_nonneg_left (hB₂₀ τ) (Real.exp_pos _).le)
    have hb₁_i : IntegrableOn (fun τ ↦ Real.exp (-w.re * τ) * b₁ τ) (Ioi 0) :=
      IntegrableOn.congr_fun ((hb_int B₁₀ hB₁₀).const_mul ((3 * |x| / 4) * K))
        (fun _ _ ↦ by dsimp [b₁]; ring) measurableSet_Ioi
    have hb₂_i : IntegrableOn (fun τ ↦ Real.exp (-w.re * τ) * b₂ τ) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((hb5_int.const_mul (((3 * |x| / 2) ^ 2 / 4) * K)).add
          ((hb_int B₁₀ hB₁₀).const_mul ((1 / 2) * K)))
        (fun _ _ ↦ by dsimp [Pi.add_apply, b₂]; ring) measurableSet_Ioi
    have hf_m_ball : ∀ y ∈ Metric.ball x r,
        AEStronglyMeasurable (fun τ ↦ (f₁ y τ : ℂ)) (volume.restrict (Ioi 0)) := fun y _ ↦ by
      have hm : Measurable (fun τ : ℝ ↦ (f₁ y τ : ℂ)) := by
        simp only [f₁, scaledParentPDF_apply, freeParentPDF_apply]
        fun_prop
      exact hm.aestronglyMeasurable
    have hf_int_x : IntegrableOn (fun τ : ℝ ↦
        Complex.exp (-w * (τ : ℂ)) * (f₁ x τ : ℂ)) (Ioi 0) := by
      obtain ⟨B₀₀, _, hB₀₀⟩ := bdd_expInvRpowAtom (q := -p / 2) (by linarith) hp hc
      have hmaj : IntegrableOn (fun τ : ℝ ↦ (K * B₀₀) * Real.exp (-w.re * τ)) (Ioi 0) :=
        (exp_neg_integrableOn_Ioi 0 hw).const_mul (K * B₀₀)
      have hmeas_x : AEStronglyMeasurable (fun τ : ℝ ↦
          Complex.exp (-w * (τ : ℂ)) * (f₁ x τ : ℂ)) (volume.restrict (Ioi 0)) :=
        (by fun_prop : Continuous fun τ : ℝ ↦
          Complex.exp (-w * (τ : ℂ))).aestronglyMeasurable.mul
          (hf_m_ball x (Metric.mem_ball_self hr))
      refine hmaj.mono' hmeas_x ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        show (-w * (τ : ℂ)).re = -w.re * τ by simp,
        show f₁ x τ = K * expInvRpowAtom (-p / 2) p c τ from
          freeParentPDF_scaled_eq hα hβ hτ, abs_mul, abs_of_pos hK, mul_comm (K * B₀₀)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB₀₀ τ) hK.le)
        (Real.exp_pos _).le
    have hderiv1 (τ : ℝ) (y : ℝ) :
        deriv (fun z ↦ f₁ z τ) y = -(y / (2 * τ ^ p)) * f₁ y τ := by
      simpa only [f₁, scaledParentPDF_apply] using deriv_freeParentPDF_space y (τ ^ p)
    have hderiv2 (τ : ℝ) (y : ℝ) :
        deriv (deriv (fun z ↦ f₁ z τ)) y = (y ^ 2 / (4 * (τ ^ p) ^ 2) - 1 / (2 * τ ^ p)) *
          f₁ y τ := by
      simpa only [f₁, scaledParentPDF_apply] using deriv_deriv_freeParentPDF_space y (τ ^ p)
    have hexp_le {y τ : ℝ} (hy : y ∈ Metric.ball x r) (hτ : 0 < τ) :
        expInvRpowAtom (-p / 2) p (y ^ 2 / 4) τ ≤ expInvRpowAtom (-p / 2) p c₀ τ := by
      rw [expInvRpowAtom_of_pos hτ, expInvRpowAtom_of_pos hτ]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hτ.le _)
      nlinarith [hball_c₀ y hy, Real.rpow_pos_of_pos hτ (-p)]
    have hb₁_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ Metric.ball x r,
        ‖deriv (fun z ↦ (f₁ z τ : ℂ)) y‖ ≤ b₁ τ := fun τ (hτ : 0 < τ) y hy ↦ by
      rw [deriv_ofReal_comp, Complex.norm_real, Real.norm_eq_abs, hderiv1 τ y,
        show f₁ y τ = K * expInvRpowAtom (-p / 2) p (y ^ 2 / 4) τ from
          freeParentPDF_scaled_eq hα hβ hτ, abs_mul, abs_neg, abs_div,
        abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hτ p)), abs_mul, abs_of_pos hK,
        abs_of_nonneg expInvRpowAtom_nonneg]
      have hpow : (τ ^ p)⁻¹ * expInvRpowAtom (-p / 2) p c₀ τ =
          expInvRpowAtom (-3 * p / 2) p c₀ τ := by
        rw [expInvRpowAtom_of_pos hτ, expInvRpowAtom_of_pos hτ, ← mul_assoc]
        congr 1
        rw [← Real.rpow_neg hτ.le, ← Real.rpow_add hτ]
        congr 1; ring
      calc (|y| / (2 * τ ^ p)) * (K * expInvRpowAtom (-p / 2) p (y ^ 2 / 4) τ)
          ≤ ((3 * |x| / 2) / (2 * τ ^ p)) * (K * expInvRpowAtom (-p / 2) p c₀ τ) := by
            exact mul_le_mul (div_le_div_of_nonneg_right (hy_ub y hy) (by positivity))
              (mul_le_mul_of_nonneg_left (hexp_le hy hτ) hK.le)
              (mul_nonneg hK.le expInvRpowAtom_nonneg) (by positivity)
        _ = ((3 * |x| / 4) * K) * ((τ ^ p)⁻¹ * expInvRpowAtom (-p / 2) p c₀ τ) := by ring
        _ = b₁ τ := by rw [hpow]
    have hb₂_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ Metric.ball x r,
        ‖deriv (deriv (fun z ↦ (f₁ z τ : ℂ))) y‖ ≤ b₂ τ := fun τ (hτ : 0 < τ) y hy ↦ by
      have h1d : deriv (fun u ↦ (f₁ u τ : ℂ)) =
          fun z ↦ ((deriv (fun u ↦ f₁ u τ) z : ℝ) : ℂ) :=
        funext fun z ↦ deriv_ofReal_comp (fun u ↦ f₁ u τ) z
      rw [h1d, deriv_ofReal_comp, Complex.norm_real, Real.norm_eq_abs, hderiv2 τ y,
        show f₁ y τ = K * expInvRpowAtom (-p / 2) p (y ^ 2 / 4) τ from
          freeParentPDF_scaled_eq hα hβ hτ, abs_mul, abs_mul, abs_of_pos hK,
        abs_of_nonneg expInvRpowAtom_nonneg]
      have hysq : y ^ 2 ≤ (3 * |x| / 2) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) (hy_ub y hy) 2
      have htri : |y ^ 2 / (4 * (τ ^ p) ^ 2) - 1 / (2 * τ ^ p)| ≤
          (3 * |x| / 2) ^ 2 / (4 * (τ ^ p) ^ 2) + 1 / (2 * τ ^ p) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        gcongr
      have hpow5 : (τ ^ p)⁻¹ ^ 2 * expInvRpowAtom (-p / 2) p c₀ τ =
          expInvRpowAtom (-5 * p / 2) p c₀ τ := by
        rw [expInvRpowAtom_of_pos hτ, expInvRpowAtom_of_pos hτ, ← mul_assoc]
        congr 1
        rw [← Real.rpow_neg hτ.le, ← Real.rpow_natCast (τ ^ (-p)) 2, ← Real.rpow_mul hτ.le,
          ← Real.rpow_add hτ]
        congr 1; ring
      have hpow3 : (τ ^ p)⁻¹ * expInvRpowAtom (-p / 2) p c₀ τ =
          expInvRpowAtom (-3 * p / 2) p c₀ τ := by
        rw [expInvRpowAtom_of_pos hτ, expInvRpowAtom_of_pos hτ, ← mul_assoc]
        congr 1
        rw [← Real.rpow_neg hτ.le, ← Real.rpow_add hτ]
        congr 1; ring
      calc |y ^ 2 / (4 * (τ ^ p) ^ 2) - 1 / (2 * τ ^ p)| *
            (K * expInvRpowAtom (-p / 2) p (y ^ 2 / 4) τ)
          ≤ ((3 * |x| / 2) ^ 2 / (4 * (τ ^ p) ^ 2) + 1 / (2 * τ ^ p)) *
              (K * expInvRpowAtom (-p / 2) p c₀ τ) := by
            exact mul_le_mul htri (mul_le_mul_of_nonneg_left (hexp_le hy hτ) hK.le)
              (mul_nonneg hK.le expInvRpowAtom_nonneg) (by positivity)
        _ = ((3 * |x| / 2) ^ 2 / 4 * K) * ((τ ^ p)⁻¹ ^ 2 * expInvRpowAtom (-p / 2) p c₀ τ) +
              (1 / 2 * K) * ((τ ^ p)⁻¹ * expInvRpowAtom (-p / 2) p c₀ τ) := by ring
        _ = b₂ τ := by rw [hpow5, hpow3]
    have hf₁_m : ∀ y ∈ Metric.ball x r,
        AEStronglyMeasurable (fun τ ↦ deriv (fun z ↦ (f₁ z τ : ℂ)) y)
          (volume.restrict (Ioi 0)) := fun y _ ↦ by
      have hm : Measurable (fun τ : ℝ ↦ ((-(y / (2 * τ ^ p)) * f₁ y τ : ℝ) : ℂ)) := by
        simp only [f₁, scaledParentPDF_apply, freeParentPDF_apply]
        fun_prop
      refine hm.aestronglyMeasurable.congr (Eventually.of_forall fun τ ↦ ?_)
      dsimp only
      rw [deriv_ofReal_comp, hderiv1 τ y]
    have hf₂_m : AEStronglyMeasurable (fun τ ↦ deriv (deriv (fun z ↦ (f₁ z τ : ℂ))) x)
        (volume.restrict (Ioi 0)) := by
      have hm : Measurable (fun τ : ℝ ↦
          (((x ^ 2 / (4 * (τ ^ p) ^ 2) - 1 / (2 * τ ^ p)) * f₁ x τ : ℝ) : ℂ)) := by
        simp only [f₁, scaledParentPDF_apply, freeParentPDF_apply]
        fun_prop
      refine hm.aestronglyMeasurable.congr (Eventually.of_forall fun τ ↦ ?_)
      have h1d : deriv (fun u ↦ (f₁ u τ : ℂ)) =
          fun z ↦ ((deriv (fun u ↦ f₁ u τ) z : ℝ) : ℂ) :=
        funext fun z ↦ deriv_ofReal_comp (fun u ↦ f₁ u τ) z
      dsimp only
      rw [h1d, deriv_ofReal_comp, hderiv2 τ x]
    have hf₁_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ Metric.ball x r,
        DifferentiableAt ℝ (fun z ↦ (f₁ z τ : ℂ)) y := fun τ _ y _ ↦ by
      simpa only [f₁, scaledParentPDF_apply] using
        (hasDerivAt_freeParentPDF_space y (τ ^ p)).ofReal_comp.differentiableAt
    have hf₂_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ Metric.ball x r,
        DifferentiableAt ℝ (fun z ↦ deriv (fun u ↦ (f₁ u τ : ℂ)) z) y := fun τ hτ y _ ↦ by
      have h1d : deriv (fun u ↦ (f₁ u τ : ℂ)) =
          fun z ↦ ((deriv (fun u ↦ f₁ u τ) z : ℝ) : ℂ) :=
        funext fun z ↦ deriv_ofReal_comp (fun u ↦ f₁ u τ) z
      have hrhs : deriv (fun u ↦ f₁ u τ) =
          fun z ↦ -(z / (2 * τ ^ p)) * f₁ z τ := funext fun z ↦ hderiv1 τ z
      have hlin : HasDerivAt (fun z : ℝ ↦ -(z / (2 * τ ^ p))) (-(1 / (2 * τ ^ p))) y :=
        (((hasDerivAt_id' y).div_const (2 * τ ^ p)).fun_neg).congr_deriv (by ring)
      have hdf : HasDerivAt (fun z ↦ f₁ z τ) (-(y / (2 * τ ^ p)) * f₁ y τ) y := by
        simpa only [f₁, scaledParentPDF_apply] using hasDerivAt_freeParentPDF_space y (τ ^ p)
      rw [show (fun z ↦ deriv (fun u ↦ (f₁ u τ : ℂ)) z) = deriv (fun u ↦ (f₁ u τ : ℂ)) from rfl,
        h1d, hrhs]
      exact (hlin.mul hdf).ofReal_comp.differentiableAt
    have hfp := complexLaplace_fokkerPlanck1D (Metric.ball_mem_nhds x hr) (differentiableAt_const 0)
      hf_m_ball hf_int_x hf₁_m hf₂_m hf₁_d hf₂_d hb₁_i hb₁_le hb₂_i hb₂_le
    change complexFokkerPlanck1D (fun _ ↦ 0)
        (fun y ↦ complexLaplace (fun τ ↦ (f₁ y τ : ℂ)) w) x =
      complexLaplace (fun τ ↦ (fokkerPlanck1D (fun _ ↦ 0) (fun y ↦ f₁ y τ) x : ℂ)) w
    rw [hfp]
    refine complexLaplace_congr_Ioi fun τ _ ↦ ?_
    exact complexFokkerPlanck1D_ofReal (fun _ ↦ 0) (fun y ↦ f₁ y τ) x
  have h_dec : HasHalfPlaneDecay 0 0 H := by
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨_, hd⟩ := hasDerivAt_laplaceTransform (φ := g₀) (u₀ := w.re / 2)
        (half_lt_self hw)
        (by
          have hw2 : 0 < w.re / 2 := half_pos hw
          have hmaj : IntegrableOn (fun τ : ℝ ↦ B₀ * Real.exp (-(w.re / 2) * τ)) (Ioi 0) :=
            (exp_neg_integrableOn_Ioi 0 hw2).const_mul B₀
          refine hmaj.mono' ((ContinuousOn.aestronglyMeasurable
            ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(w.re / 2) * τ)).continuousOn.mul
              (hg₀_cont.mono Ioi_subset_Ici_self)) measurableSet_Ioi)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B₀]
          exact mul_le_mul_of_nonneg_left (hg₀_bdd τ) (Real.exp_pos _).le)
      have hev : laplaceTransform g₀ =ᶠ[𝓝 w] H := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz
        rw [h_comm z hz, laplaceTransform_def]
        exact complexLaplace_congr_Ioi fun τ hτ ↦ by rw [hg₀_eq τ hτ]
      exact ((hd.congr_of_eventuallyEq hev.symm).differentiableAt).differentiableWithinAt
    · intro σ₁ hσ₁
      let M₂ : ℝ := ∫ τ in Ioi (0 : ℝ), |g₂ τ|
      have hM₂ : 0 ≤ M₂ := integral_nonneg fun _ ↦ abs_nonneg _
      refine ⟨(1 + σ₁⁻¹) ^ 2 * M₂, by positivity, fun z hz ↦ ?_⟩
      have hz_pos : 0 < z.re := lt_of_lt_of_le hσ₁ hz
      have hz_norm : σ₁ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
      have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
      have hibp : complexLaplace (fun τ ↦ (g₂ τ : ℂ)) z =
          z ^ 2 * complexLaplace (fun τ ↦ (g₀ τ : ℂ)) z :=
        complexLaplace_second_deriv_eq_of_zero_init
          (Complex.continuous_ofReal.comp_continuousOn hg₀_cont)
          (Complex.continuous_ofReal.comp_continuousOn hg₁_cont)
          (fun τ hτ ↦ (hg₀_deriv τ hτ).ofReal_comp)
          (fun τ hτ ↦ (hg₁_deriv τ hτ).ofReal_comp)
          (hg₀_int hz_pos) (hg₁_int hz_pos) (hg₂_int hz_pos)
          (by simp [hg₀_0]) (by simp [hg₁_0])
      have hHz : H z = complexLaplace (fun τ ↦ (g₀ τ : ℂ)) z := by
        rw [h_comm z hz_pos]
        exact complexLaplace_congr_Ioi fun τ hτ ↦ by rw [hg₀_eq τ hτ]
      have hbound2 : ‖z ^ 2 * H z‖ ≤ M₂ := by
        rw [hHz, ← hibp, complexLaplace_def]
        calc ‖∫ τ in Ioi (0 : ℝ), Complex.exp (-z * (τ : ℂ)) * (g₂ τ : ℂ)‖
            ≤ ∫ τ in Ioi (0 : ℝ), ‖Complex.exp (-z * (τ : ℂ)) * (g₂ τ : ℂ)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ τ in Ioi (0 : ℝ), |g₂ τ| := by
              refine integral_mono_ae (hg₂_int hz_pos).norm hg₂_L1.norm
                (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_)
              dsimp only
              rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
                show (-z * (τ : ℂ)).re = -z.re * τ by simp]
              exact mul_le_of_le_one_left (abs_nonneg _)
                (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz_pos.le)
                  hτ.le))
      have hnorm_fac : 1 + ‖z‖ ≤ (1 + σ₁⁻¹) * ‖z‖ := by
        have h1 : 1 ≤ σ₁⁻¹ * ‖z‖ := calc
          1 = σ₁⁻¹ * σ₁ := (inv_mul_cancel₀ hσ₁.ne').symm
          _ ≤ σ₁⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left hz_norm (inv_nonneg.mpr hσ₁.le)
        linarith
      have hnorm_sq : (1 + ‖z‖) ^ 2 ≤ (1 + σ₁⁻¹) ^ 2 * ‖z‖ ^ 2 := by
        calc (1 + ‖z‖) ^ 2 ≤ ((1 + σ₁⁻¹) * ‖z‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hnorm_fac 2
          _ = (1 + σ₁⁻¹) ^ 2 * ‖z‖ ^ 2 := by ring
      rw [norm_mul, norm_pow] at hbound2
      calc ‖H z‖ = (‖z‖ ^ 2 * ‖H z‖) / ‖z‖ ^ 2 := by
            field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne)]
        _ ≤ M₂ / ‖z‖ ^ 2 := by gcongr
        _ = ((1 + σ₁⁻¹) ^ 2 * M₂) / ((1 + σ₁⁻¹) ^ 2 * ‖z‖ ^ 2) := by
            field_simp [pow_ne_zero 2 (by positivity : 1 + σ₁⁻¹ ≠ 0)]
        _ ≤ ((1 + σ₁⁻¹) ^ 2 * M₂) / (1 + ‖z‖) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hnorm_sq
  have hg_cont : ContinuousOn (fun τ ↦ fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x) (Ioi 0) :=
    (hg₀_cont.mono Ioi_subset_Ici_self).congr fun τ hτ ↦ hg₀_eq τ hτ
  have hg_int1 : IntegrableOn (fun τ ↦ Real.exp (-1 * τ) *
      fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x) (Ioi 0) := by
    have hre := (hg₀_int (w := (1 : ℂ)) (by simp)).re
    refine hre.congr_fun (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hg₀_eq τ hτ, show (-1 : ℂ) * (τ : ℂ) = ((-1 * τ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    exact RCLike.ofReal_re _
  exact ⟨h_comm, h_dec, hg_cont, hg_int1⟩

/-- Continuity on `[0, ∞)` of `τ ↦ scaledParentPDF α β freeParentPDF x τ` away from `x = 0`,
together with `scaledParentPDF α β freeParentPDF x 0 = 0`. -/
theorem continuousOn_scaledFreeParentPDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℝ}
    (hx : x ≠ 0) :
    ContinuousOn (scaledParentPDF α β freeParentPDF x) (Ici 0) ∧
      scaledParentPDF α β freeParentPDF x 0 = 0 := by
  set p : ℝ := β / α
  set c : ℝ := x ^ 2 / 4
  set K : ℝ := (4 * Real.pi) ^ (-1 / 2 : ℝ)
  have hp : 0 < p := div_pos hβ hα
  have hc : 0 < c := by positivity
  have h0 : scaledParentPDF α β freeParentPDF x 0 = 0 := by
    rw [scaledParentPDF_apply, freeParentPDF_apply, Real.zero_rpow hp.ne', mul_zero,
      Real.zero_rpow (by norm_num), zero_mul]
  have heq : EqOn (scaledParentPDF α β freeParentPDF x)
      (fun τ ↦ K * expInvRpowAtom (-p / 2) p c τ) (Ici 0) := by
    intro τ hτ
    rcases eq_or_lt_of_le (mem_Ici.mp hτ) with rfl | hτ0
    · dsimp only
      rw [h0, expInvRpowAtom_of_nonpos le_rfl, mul_zero]
    · exact freeParentPDF_scaled_eq hα hβ hτ0
  exact ⟨(continuousOn_const.mul (continuousOn_expInvRpowAtom_Ici hp hc)).congr heq, h0⟩

/-- Exponential-weighted half-line integrability of `τ ↦ scaledParentPDF α β freeParentPDF x τ`
at any rate `r > 0` for `x ≠ 0`. -/
theorem integrableOn_exp_neg_mul_scaledFreeParentPDF {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hr : 0 < r) {x : ℝ} (hx : x ≠ 0) :
    IntegrableOn (fun τ ↦ Real.exp (-r * τ) * scaledParentPDF α β freeParentPDF x τ) (Ioi 0) := by
  set p : ℝ := β / α
  set c : ℝ := x ^ 2 / 4
  set K : ℝ := (4 * Real.pi) ^ (-1 / 2 : ℝ)
  have hp : 0 < p := div_pos hβ hα
  have hc : 0 < c := by positivity
  have hK : 0 < K := by positivity
  obtain ⟨B₀, _, hB₀⟩ := bdd_expInvRpowAtom (q := -p / 2) (by linarith) hp hc
  have hmaj : IntegrableOn (fun τ ↦ (K * B₀) * Real.exp (-r * τ)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hr).const_mul (K * B₀)
  have hcont := (continuousOn_scaledFreeParentPDF hα hβ hx).1.mono Ioi_subset_Ici_self
  refine hmaj.mono' ((by fun_prop : Continuous fun τ ↦ Real.exp (-r * τ)).aestronglyMeasurable.mul
    (hcont.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), freeParentPDF_scaled_eq hα hβ hτ,
    abs_mul, abs_of_pos hK, mul_comm (K * B₀)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB₀ τ) hK.le) (Real.exp_pos _).le

/-- Public half-plane decay and commutation theorem for `complexFokkerPlanck1D 0` on
`scaledParentPDF α β freeParentPDF` away from `x = 0`. -/
theorem hasHalfPlaneDecay_complexFokkerPlanck1D_freeParentPDF {α β x : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hx : x ≠ 0) :
    let f₁ := scaledParentPDF α β freeParentPDF
    let H := fun s ↦ complexFokkerPlanck1D 0 (fun y ↦ laplaceTransform (f₁ y) s) x
    (∀ w : ℂ, 0 < w.re → H w = complexLaplace (fun τ ↦
      (fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x : ℂ)) w) ∧
      HasHalfPlaneDecay 0 0 H := by
  have h := freeParentPDF_hasHalfPlaneDecay_witness hα hβ hx
  exact ⟨h.1, h.2.1⟩

/-- Global non-vacuity witness instantiating **Section 4 Eq. (40)** and **Eq. (41) lines 1–2** on
`freeParentPDF` (`F = 0`, `x ≠ 0`) for any `0 < α < 1`, `0 < β`, `0 < a < u.re ^ α` (`0 < u.re`),
with `f₁ x 0 = 0`. -/
theorem section4_eq40_eq41_freeParentPDF_witness {α β a x : ℝ} {u : ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hx : x ≠ 0) (ha : 0 < a) (hu : 0 < u.re)
    (hua : a < u.re ^ α) :
    let f₁ := scaledParentPDF α β freeParentPDF
    let W := subordinatedPDF freeParentPDF (section4PDF α β)
    let H := fun s ↦ complexFokkerPlanck1D 0 (fun y ↦ laplaceTransform (f₁ y) s) x
    f₁ x 0 = 0 ∧
      (u ^ (α : ℂ) * laplaceTransform (f₁ x) (u ^ (α : ℂ)) - (f₁ x 0 : ℂ) =
          laplaceTransform (fun τ ↦ fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x *
            section4Multiplier α β τ) (u ^ (α : ℂ)) ∧
        laplaceTransform (fun τ ↦ fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x *
            section4Multiplier α β τ) (u ^ (α : ℂ)) =
          verticalLineIntegral a
            (fun s ↦ H s * section4MultiplierLaplace α β (u ^ (α : ℂ) - s))) ∧
      (u * laplaceTransform (W x) u - (f₁ x 0 : ℂ) =
          u ^ (α : ℂ) * laplaceTransform (f₁ x) (u ^ (α : ℂ)) - (f₁ x 0 : ℂ) ∧
        u ^ (α : ℂ) * laplaceTransform (f₁ x) (u ^ (α : ℂ)) - (f₁ x 0 : ℂ) =
          verticalLineIntegral a
            (fun s ↦ H s * section4MultiplierLaplace α β (u ^ (α : ℂ) - s))) := by
  intro f₁ W H
  obtain ⟨h_comm, h_dec, hg_cont, hg_int1⟩ := freeParentPDF_hasHalfPlaneDecay_witness hα0 hβ hx
  obtain ⟨hf₁_cont, hf₁_0⟩ := continuousOn_scaledFreeParentPDF hα0 hβ hx
  have hu_sub_int := integrableOn_exp_neg_mul_scaledFreeParentPDF hα0 hβ
    (Real.rpow_pos_of_pos hu α) hx
  have hle_re : u.re ^ α ≤ (u ^ (α : ℂ)).re := real_rpow_le_cpow_re_of_re_pos hα0 hα1 hu
  have hz : a < (u ^ (α : ℂ)).re := hua.trans_le hle_re
  have hf_fpe : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt (freeParentPDF x)
        (fokkerPlanck1D 0 (fun y ↦ freeParentPDF y (τ ^ (β / α))) x) (τ ^ (β / α)) :=
    fun τ hτ ↦ hasDerivAt_freeParentPDF (Real.rpow_pos_of_pos hτ _) x
  have hf₁_cint : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-(u ^ (α : ℂ)) * (τ : ℂ)) * (f₁ x τ : ℂ)) (Ioi 0) := by
    have hcont_c : Continuous fun τ : ℝ ↦ Complex.exp (-(u ^ (α : ℂ)) * (τ : ℂ)) := by fun_prop
    refine hu_sub_int.norm.mono'
      (hcont_c.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp_continuousOn
          (hf₁_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _),
      show (-(u ^ (α : ℂ)) * (τ : ℂ)).re = -((u ^ (α : ℂ)).re) * τ by simp]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle_re) hτ.le)) (abs_nonneg _)
  have heq40 := complexLaplace_section4_eq40 hα0 hβ h_dec ha one_pos hz hf₁_cont hf_fpe
    hf₁_cint hg_cont hg_int1 h_comm
  have heq41 := complexLaplace_section4_eq41_lines1_2 hα0 hα1 hβ h_dec ha one_pos hu hua
    hu_sub_int hf₁_cont hf_fpe hg_cont hg_int1 h_comm
  exact ⟨hf₁_0, heq40, heq41⟩

end Papers.arxiv_1411_3488
