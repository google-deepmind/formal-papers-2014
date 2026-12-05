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

public import Papers.arxiv_1411_3488.ContourLaplace
public import Papers.arxiv_1411_3488.InverseStableSubordination
public import Papers.arxiv_1411_3488.ParentProcess
public import Papers.arxiv_1411_3488.PowerScaledSubordination
public import Papers.arxiv_1411_3488.Subordinator

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_1411_3488.InverseStableMSD

/-!
# Physical-Time Fokker–Planck Repair for `s(t) = t ^ β * Z ^ (-β)` (Section 4)

Sharp physical-time repair of the Section 4 time-fractional Fokker–Planck equation
(Eqs. (41)–(43)) of Shi, Yu, Huang, Mao, and Xiao (`arXiv:1411.3488v1`), circumventing the
vertical-contour obstructions proved in `ContourRefutation.lean`:

1. **Kernel and subordination rescaling**: `section4PDF α β τ t` equals the Jacobian rescaling
   `(α / β) * τ ^ (α / β - 1) * section2PDF α (τ ^ (α / β)) t` (`τ > 0`), yielding the
   physical-time subordination identity `W₄(f) = W₂(scaledParentPDF α β f)`.
2. **Repaired Section 4 FPE (`fpe_section4_repaired`)**: working directly on the real positive
   frequency axis `u > 0`, Eq. (40) together with Eq. (13) yields the rigorous physical-time
   fractional PDE
   $$\partial_t W(x, t) = {}_0 D_t^{1-\alpha} \left( \int_0^\infty
   (L_{\mathrm{FP}} f_1)(x, \tau)\,\frac{\beta}{\alpha}\tau^{\beta/\alpha - 1}\,
   g_{\mathrm{inv}}(\tau, t)\,\mathrm{d}\tau \right)(t)$$
   for all `0 < α < 1`, `0 < β`, and `t > 0`, reducing back to Section 2 (`fpe_section2`) when
   `β = α`.
3. **Positive fractional moments of `posStablePDF`**: `z ↦ z ^ q * posStablePDF α z` is
   integrable on `(0, ∞)` for every `q < α` (`0 < α < 1`).
4. **Global non-vacuity witness**: `fpe_section4_repaired_shiftedFreeParentPDF` instantiates
   `fpe_section4_repaired` on `shiftedFreeParentPDF τ₀` (`F = 0`, all `0 < α < 1`, all `β > 0`,
   all `τ₀ > 0`, all `x : ℝ`, all `t > 0`).

## Formalization Notes

See `Papers/arxiv-1411.3488/README.md` (`## Formalization Notes`) and `ContourRefutation.lean`
for the vertical-contour discrepancies in Section 4 Eq. (41) lines 3–4 and Eq. (43).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set LaplaceTransform
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_1411_3488

/-! ### Part 1: Rescaling Equivalence and Physical-Time FPE Repair -/

/-- Rescaling identity linking the Section 4 density `section4PDF` and the Section 2 inverse
stable density `section2PDF` for all `α, β, τ > 0` and `t : ℝ`. -/
theorem section4PDF_eq_jacobian_mul_section2PDF {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) (t : ℝ) :
    (α / β) * τ ^ (α / β - 1) * section2PDF α (τ ^ (α / β)) t = section4PDF α β τ t := by
  by_cases ht : 0 < t
  · have hτab : 0 < τ ^ (α / β) := Real.rpow_pos_of_pos hτ _
    rw [section2PDF_eq_of_pos hα hτab ht, section4PDF_eq_of_pos hβ hτ ht]
    have hpow_z : (τ ^ (α / β)) ^ (1 / α) = τ ^ (1 / β) := by
      rw [← Real.rpow_mul hτ.le]; congr 1; field_simp [hα.ne', hβ.ne']
    have hpow_den : (τ ^ (α / β)) ^ (1 + 1 / α) = τ ^ (α / β + 1 / β) := by
      rw [← Real.rpow_mul hτ.le]; congr 1; field_simp [hα.ne', hβ.ne']
    have hpow_ratio : τ ^ (α / β - 1) / τ ^ (α / β + 1 / β) = (τ ^ (1 / β + 1))⁻¹ := by
      rw [← Real.rpow_sub hτ, ← Real.rpow_neg hτ.le]; congr 1; ring
    rw [hpow_z, hpow_den]
    calc (α / β) * τ ^ (α / β - 1) *
          ((1 / α) * (t / τ ^ (α / β + 1 / β)) * posStablePDF α (t / τ ^ (1 / β)))
        = ((α / β) * (1 / α)) * (τ ^ (α / β - 1) / τ ^ (α / β + 1 / β)) * t *
            posStablePDF α (t / τ ^ (1 / β)) := by ring
      _ = (1 / β) * (τ ^ (1 / β + 1))⁻¹ * t * posStablePDF α (t / τ ^ (1 / β)) := by
          rw [hpow_ratio]; congr 3; field_simp [hα.ne', hβ.ne']
      _ = (1 / β) * (t / τ ^ (1 / β + 1)) * posStablePDF α (t / τ ^ (1 / β)) := by
          rw [div_eq_mul_inv]; ring
  · have ht_le : t ≤ 0 := not_lt.mp ht
    rw [section2PDF_apply, section4PDF_apply, powerSubordinatorPDF_of_nonpos_right ht_le,
      powerSubordinatorPDF_of_nonpos_right ht_le, mul_zero]

/-- Physical-time subordination rescaling identity:
`subordinatedPDF f (section4PDF α β) x t = subordinatedPDF (scaledParentPDF α β f)
(section2PDF α) x t` for all `α, β > 0` and `x, t : ℝ`. -/
theorem subordinatedPDF_section4_eq_section2_scaled {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    subordinatedPDF f (section4PDF α β) x t =
      subordinatedPDF (scaledParentPDF α β f) (section2PDF α) x t := by
  have hq0 : 0 < α / β := div_pos hα hβ
  have himg : (fun τ : ℝ ↦ τ ^ (α / β)) '' Ioi 0 = Ioi 0 := by
    ext s; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ Real.rpow_pos_of_pos hτ _,
      fun hs ↦ ⟨s ^ (α / β)⁻¹, Real.rpow_pos_of_pos hs _, Real.rpow_inv_rpow hs.le hq0.ne'⟩⟩
  have hinj : InjOn (fun τ : ℝ ↦ τ ^ (α / β)) (Ioi 0) := fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ by
    have h := congrArg (· ^ (α / β)⁻¹) heq
    rwa [Real.rpow_rpow_inv (mem_Ioi.mp hτ₁).le hq0.ne',
      Real.rpow_rpow_inv (mem_Ioi.mp hτ₂).le hq0.ne'] at h
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f := fun τ : ℝ ↦ τ ^ (α / β)) (f' := fun τ : ℝ ↦ (α / β) * τ ^ (α / β - 1))
    (fun τ hτ ↦ (((hasDerivAt_id' τ).rpow_const (p := α / β)
      (Or.inl (mem_Ioi.mp hτ).ne')).congr_deriv (by ring)).hasDerivWithinAt)
    hinj (fun s ↦ scaledParentPDF α β f x s * section2PDF α s t)
  rw [himg] at hsub
  rw [subordinatedPDF_apply, subordinatedPDF_apply, hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  have hinv : (τ ^ (α / β)) ^ (β / α) = τ := by
    simpa [inv_div] using Real.rpow_rpow_inv hτ.le hq0.ne'
  rw [smul_eq_mul, abs_of_pos (mul_pos hq0 (Real.rpow_pos_of_pos hτ _)), scaledParentPDF_apply,
    hinv, ← section4PDF_eq_jacobian_mul_section2PDF hα hβ hτ t]
  ring

private lemma integrableOn_exp_neg_mul_of_ge {g : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hg : IntegrableOn (fun t ↦ Real.exp (-r₁ * t) * g t) (Ioi 0)) (hle : r₁ ≤ r₂) :
    IntegrableOn (fun t ↦ Real.exp (-r₂ * t) * g t) (Ioi 0) := by
  refine hg.norm.mono' ((by fun_prop : Continuous fun t ↦ Real.exp (-(r₂ - r₁) * t)
    ).aestronglyMeasurable.mul hg.aestronglyMeasurable |>.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)) ?_
  · dsimp only [Pi.mul_apply]
    rw [← mul_assoc, ← Real.exp_add, show -(r₂ - r₁) * t + -r₁ * t = -r₂ * t by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)

/-- **Sharp Repair 2 (Physical-time FPE for Section 4)**: for `0 < α < 1`, `0 < β`, and `0 < u₀`,
under real Laplace integrability of `f₁(x, ·)` and `h(τ) = (L_{FP} f₁)(x, τ) * (β / α) *
τ ^ (β / α - 1)` at rate `u₀ ^ α` together with regularity of `W(x, ·)` and
`riemannLiouvilleDeriv (1 - α) 0 q` (with `q(s) = ∫₀^∞ h(τ) g_{inv}(τ, s) dτ`), the Section 4
subordinated PDF `W = subordinatedPDF f (section4PDF α β)` satisfies the exact physical-time
fractional PDE $\partial_t W(x, t) = {}_0 D_t^{1-\alpha} q(t)$ for all `t > 0`. -/
theorem fpe_section4_repaired {α β u₀ : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hu₀ : 0 < u₀)
    (hf₁_cont : ContinuousOn (scaledParentPDF α β f x) (Ici 0))
    (hf_fpe : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt (f x) (fokkerPlanck1D F (fun y ↦ f y (τ ^ (β / α))) x) (τ ^ (β / α)))
    (hf₁_int : IntegrableOn (fun τ ↦ Real.exp (-u₀ ^ α * τ) * scaledParentPDF α β f x τ) (Ioi 0))
    (hh_meas : AEStronglyMeasurable
      (fun τ ↦ fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x *
        section4Multiplier α β τ) (volume.restrict (Ioi 0)))
    (hh_int : IntegrableOn (fun τ ↦ Real.exp (-u₀ ^ α * τ) *
      (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x * section4Multiplier α β τ))
      (Ioi 0))
    (hW_tend : Tendsto (subordinatedPDF f (section4PDF α β) x) (𝓝[>] 0)
      (𝓝 (scaledParentPDF α β f x 0)))
    (hW_diff : DifferentiableOn ℝ (subordinatedPDF f (section4PDF α β) x) (Ioi 0))
    (hW'_cont : ContinuousOn (deriv (subordinatedPDF f (section4PDF α β) x)) (Ioi 0))
    (hW'_int : IntegrableOn (fun t ↦ Real.exp (-u₀ * t) *
      deriv (subordinatedPDF f (section4PDF α β) x) t) (Ioi 0))
    (hD_cont : ContinuousOn (riemannLiouvilleDeriv (1 - α) 0 (fun s ↦ ∫ τ in Ioi 0,
      (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x * section4Multiplier α β τ) *
        section2PDF α τ s)) (Ioi 0))
    (hI_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral α 0 (fun s ↦ ∫ τ in Ioi 0,
      (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x * section4Multiplier α β τ) *
        section2PDF α τ s)) (Ioi 0))
    (hI_tend : Tendsto (riemannLiouvilleIntegral α 0 (fun s ↦ ∫ τ in Ioi 0,
      (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x * section4Multiplier α β τ) *
        section2PDF α τ s)) (𝓝[>] 0) (𝓝 0))
    (hD_int : IntegrableOn (fun t ↦ Real.exp (-u₀ * t) * riemannLiouvilleDeriv (1 - α) 0
      (fun s ↦ ∫ τ in Ioi 0, (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x *
        section4Multiplier α β τ) * section2PDF α τ s) t) (Ioi 0)) :
    let W := subordinatedPDF f (section4PDF α β)
    let f₁ := scaledParentPDF α β f
    let h := fun τ ↦ fokkerPlanck1D F (fun y ↦ f₁ y τ) x * section4Multiplier α β τ
    let q := fun s ↦ ∫ τ in Ioi 0, h τ * section2PDF α τ s
    ∀ t ∈ Ioi (0 : ℝ), deriv (W x) t = riemannLiouvilleDeriv (1 - α) 0 q t := by
  intro W f₁ h q
  have hneg {g : ℝ → ℝ} {r : ℝ}
      (hg : IntegrableOn (fun t ↦ Real.exp (-r * t) * g t) (Ioi 0)) :
      IntegrableOn (fun t ↦ Real.exp (-(r * t)) * g t) (Ioi 0) := by
    simpa only [neg_mul] using hg
  refine eq_of_laplace_eq_of_continuousOn hW'_cont hD_cont (hneg hW'_int) (hneg hD_int)
    fun u hu_ge ↦ ?_
  have hu : 0 < u := hu₀.trans_le hu_ge
  have hua : u₀ ^ α ≤ u ^ α := Real.rpow_le_rpow hu₀.le hu_ge hα0.le
  have hf₁_iu := integrableOn_exp_neg_mul_of_ge hf₁_int hua
  have hh_iu := integrableOn_exp_neg_mul_of_ge hh_int hua
  have hW'_iu := integrableOn_exp_neg_mul_of_ge hW'_int hu_ge
  have hD_iu := integrableOn_exp_neg_mul_of_ge hD_int hu_ge
  have hW_iu := integrableOn_exp_neg_mul_subordinated_section4 hα0 hα1 hβ hu hf₁_iu
  have hq_iu := integrableOn_exp_neg_mul_subordinated_section2 hα0 hα1 hu hh_meas hh_iu
  have hlhs : realLaplaceTransform (deriv (W x)) u =
      u * realLaplaceTransform (W x) u - f₁ x 0 :=
    realLaplaceTransform_deriv_of_tendsto hW_tend
      (fun t ht ↦ (hW_diff.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt) hW_iu hW'_iu
  have hsub : u * realLaplaceTransform (W x) u - f₁ x 0 =
      u ^ α * realLaplaceTransform (f₁ x) (u ^ α) - f₁ x 0 := by
    rw [show W x = subordinatedPDF f (section4PDF α β) x from rfl,
      realLaplaceTransform_subordinatedPDF_section4 hα0 hα1 hβ hu hf₁_iu, ← mul_assoc]
    congr 2; nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu]; ring_nf
  have hf₁_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (f₁ x) (h τ) τ := fun τ hτ ↦ by
    simpa only [h, f₁, section4Multiplier_apply] using hasDerivAt_scaledParentPDF hτ (hf_fpe τ hτ)
  have heq40 : u ^ α * realLaplaceTransform (f₁ x) (u ^ α) - f₁ x 0 =
      realLaplaceTransform h (u ^ α) :=
    (realLaplaceTransform_deriv hf₁_cont hf₁_deriv hf₁_iu hh_iu).symm
  have hbridge : realLaplaceTransform h (u ^ α) = u ^ (1 - α) * realLaplaceTransform q u := by
    rw [show q = fun s ↦ ∫ τ in Ioi 0, h τ * section2PDF α τ s from rfl,
      realLaplaceTransform_integral_mul_section2PDF hα0 hα1 hu hh_meas hh_iu, ← mul_assoc,
      ← Real.rpow_add hu, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero, one_mul]
  have hrhs : realLaplaceTransform (riemannLiouvilleDeriv (1 - α) 0 q) u =
      u ^ (1 - α) * realLaplaceTransform q u :=
    realLaplaceTransform_riemannLiouvilleDeriv hα0 hu hq_iu hI_diff hI_tend hD_iu
  simpa only [realLaplaceTransform_def, neg_mul] using
    hlhs.trans (hsub.trans (heq40.trans (hbridge.trans hrhs.symm)))

/-- At `β = α`, the Section 4 density, multiplier, and repaired fractional RHS reduce back to
those of Section 2 (`section2PDF α`, `section4Multiplier α α τ = 1`, and `L_{FP} W₂`). -/
theorem fpe_section4_repaired_self {α : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ} (hα : 0 < α)
    (h_comm : ∀ s ∈ Ioi (0 : ℝ),
      ∫ τ in Ioi 0, fokkerPlanck1D F (fun y ↦ f y τ) x * section2PDF α τ s =
        fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section2PDF α) y s) x) :
    let f₁ := scaledParentPDF α α f
    let h := fun τ ↦ fokkerPlanck1D F (fun y ↦ f₁ y τ) x * section4Multiplier α α τ
    let q := fun s ↦ ∫ τ in Ioi 0, h τ * section2PDF α τ s
    (∀ y t, subordinatedPDF f (section4PDF α α) y t = subordinatedPDF f (section2PDF α) y t) ∧
      ∀ t ∈ Ioi (0 : ℝ), riemannLiouvilleDeriv (1 - α) 0 q t =
        riemannLiouvilleDeriv (1 - α) 0
          (fun s ↦ fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section2PDF α) y s) x) t := by
  intro f₁ h q
  have hW_eq : ∀ y t, subordinatedPDF f (section4PDF α α) y t =
      subordinatedPDF f (section2PDF α) y t := fun y t ↦ by
    rw [subordinatedPDF_section4_eq_section2_scaled hα hα f y t,
      subordinatedPDF_apply, subordinatedPDF_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
      rw [scaledParentPDF_apply, div_self hα.ne', Real.rpow_one]
  refine ⟨hW_eq, fun t (ht : 0 < t) ↦ ?_⟩
  rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def, sub_sub_cancel]
  refine EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u _ ↦ ?_)
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hq_s : q s = ∫ τ in Ioi 0, fokkerPlanck1D F (fun y ↦ f y τ) x * section2PDF α τ s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    have hmul1 : section4Multiplier α α τ = 1 := by
      rw [section4Multiplier_apply, div_self hα.ne', sub_self, Real.rpow_zero, mul_one]
    have hfp1 : fokkerPlanck1D F (fun y ↦ f₁ y τ) x = fokkerPlanck1D F (fun y ↦ f y τ) x := by
      simp only [f₁, scaledParentPDF_apply, div_self hα.ne', Real.rpow_one]
    rw [show h τ = fokkerPlanck1D F (fun y ↦ f₁ y τ) x * section4Multiplier α α τ from rfl,
      hmul1, hfp1, mul_one]
  exact hq_s.trans (h_comm s hs.1)

/-! ### Part 2: Positive Fractional Moments of `posStablePDF` (`q < α`) -/

/-- For `0 < α < 1` and any `q < α` (including `0 ≤ q < α`), `z ↦ z ^ q * posStablePDF α z` is
integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_posStablePDF_of_lt {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : q < α) : IntegrableOn (fun z ↦ z ^ q * posStablePDF α z) (Ioi 0) := by
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hq' : 0 < -q := neg_pos.mpr hq_neg
    simpa only [neg_neg] using integrableOn_rpow_neg_mul_posStablePDF hα0 hα1 hq'
  · simpa using (integrable_posStablePDF α).integrableOn
  · have hq1 : q < 1 := hq.trans hα1
    let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let gI : ℝ → ℝ := fun v ↦ v ^ (-1 - q) * (1 - Real.exp (-v))
    have hgI_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ gI v := fun v (hv : 0 < v) ↦
      mul_nonneg (Real.rpow_nonneg hv.le _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    have hgI_occ : IntegrableOn gI (Ioc 0 1) := by
      have hdom : IntegrableOn (fun v : ℝ ↦ v ^ (-q)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -q))
      refine hdom.mono' ((by fun_prop : Measurable gI).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v ⟨hv0, _⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (hgI_nn v hv0)]
      have hexp : 1 - Real.exp (-v) ≤ v := by linarith [Real.add_one_le_exp (-v)]
      calc v ^ (-1 - q) * (1 - Real.exp (-v)) ≤ v ^ (-1 - q) * v :=
            mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hv0.le _)
        _ = v ^ (-q) := by
            nth_rw 2 [← Real.rpow_one v]; rw [← Real.rpow_add hv0]; ring_nf
    have hgI_oi : IntegrableOn gI (Ioi 1) := by
      have hdom : IntegrableOn (fun v : ℝ ↦ v ^ (-1 - q)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith : -1 - q < -1) zero_lt_one
      refine hdom.mono' ((by fun_prop : Measurable gI).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 1 < v) ↦ ?_)
      have hv0 : 0 < v := zero_lt_one.trans hv
      rw [Real.norm_of_nonneg (hgI_nn v hv0)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hv0.le _)
        (sub_le_self 1 (Real.exp_pos _).le)
    have hgI_int : IntegrableOn gI (Ioi 0) :=
      (hgI_occ.union hgI_oi).mono_set (by rw [Ioc_union_Ioi_eq_Ioi zero_le_one])
    let Iq : ℝ := ∫ v in Ioi (0 : ℝ), gI v
    have hIq_pos : 0 < Iq := by
      let c : ℝ := 2 ^ (-1 - q) * (1 - Real.exp (-1))
      have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr hexp1)
      have hmono1 : c ≤ ∫ v in Ioo (1 : ℝ) 2, gI v := by
        have hconst : ∫ _ in Ioo (1 : ℝ) 2, c = c := by
          simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le one_le_two]; ring
        rw [← hconst]
        refine setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self) (hgI_int.mono_set fun _ hv ↦ zero_lt_one.trans hv.1)
          measurableSet_Ioo fun v hv ↦ ?_
        have hpow : (2 : ℝ) ^ (-1 - q) ≤ v ^ (-1 - q) :=
          Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hv.1) hv.2.le (by linarith)
        have hle : 1 - Real.exp (-1) ≤ 1 - Real.exp (-v) := by
          linarith [Real.exp_le_exp.mpr (by linarith [hv.1] : -v ≤ -1)]
        exact mul_le_mul hpow hle (sub_pos.mpr hexp1).le (Real.rpow_nonneg
          (zero_lt_one.trans hv.1).le _)
      have hmono2 : ∫ v in Ioo (1 : ℝ) 2, gI v ≤ Iq :=
        setIntegral_mono_set hgI_int (ae_restrict_of_forall_mem measurableSet_Ioi hgI_nn)
          (show Ioo (1 : ℝ) 2 ⊆ Ioi 0 from fun _ hv ↦ zero_lt_one.trans hv.1).eventuallySubset
      exact lt_of_lt_of_le hc (hmono1.trans hmono2)
    let F : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (-1 - q) * (1 - Real.exp (-p.1 * p.2)) * posStablePDF α p.2
    have hF_nn : ∀ u z, 0 < u → 0 < z → 0 ≤ F (u, z) := fun u z hu hz ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))) (posStablePDF_nonneg α z)
    have hinner_u : ∀ z ∈ Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (F (u, z)) ∂μ₀ =
        ENNReal.ofReal (Iq * (z ^ q * posStablePDF α z)) := fun z (hz : 0 < z) ↦ by
      have himg : (fun u : ℝ ↦ z * u) '' Ioi 0 = Ioi 0 := by
        ext v; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mul_pos hz hu, fun hv ↦ ⟨v / z, div_pos hv hz,
          mul_div_cancel₀ v hz.ne'⟩⟩
      have hsub_int : IntegrableOn (fun u : ℝ ↦ z • gI (z * u)) (Ioi 0) := by
        have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul
          (s := Ioi (0 : ℝ)) measurableSet_Ioi
          (f := fun u : ℝ ↦ z * u) (f' := fun _ ↦ z)
          (fun u _ ↦ ((hasDerivAt_id u).const_mul z).congr_deriv (mul_one z) |>.hasDerivWithinAt)
          (fun u₁ _ u₂ _ h ↦ mul_left_cancel₀ hz.ne' h) gI).mp
        rw [himg] at hi
        exact (hi hgI_int).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
          rw [abs_of_pos hz])
      have hsub_val : Iq = ∫ u in Ioi (0 : ℝ), z • gI (z * u) := by
        have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
          (f := fun u : ℝ ↦ z * u) (f' := fun _ ↦ z)
          (fun u _ ↦ ((hasDerivAt_id u).const_mul z).congr_deriv (mul_one z) |>.hasDerivWithinAt)
          (fun u₁ _ u₂ _ h ↦ mul_left_cancel₀ hz.ne' h) gI
        rw [himg] at h
        exact h.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [abs_of_pos hz])
      have heq_f : EqOn (fun u : ℝ ↦ F (u, z))
          (fun u : ℝ ↦ (z ^ q * posStablePDF α z) * (z • gI (z * u))) (Ioi 0) :=
        fun u (hu : 0 < u) ↦ by
          dsimp only [F, gI]
          rw [smul_eq_mul, Real.mul_rpow hz.le hu.le]
          have hexp_eq : -u * z = -(z * u) := by ring
          have hz_exp : q + (1 + (-1 - q)) = 0 := by ring
          calc u ^ (-1 - q) * (1 - Real.exp (-u * z)) * posStablePDF α z
              = 1 * (u ^ (-1 - q) * (1 - Real.exp (-(z * u))) * posStablePDF α z) := by
                rw [hexp_eq, one_mul]
            _ = (z ^ (q + (1 + (-1 - q)))) *
                  (u ^ (-1 - q) * (1 - Real.exp (-(z * u))) * posStablePDF α z) := by
                rw [hz_exp, Real.rpow_zero]
            _ = (z ^ q * posStablePDF α z) *
                  (z * (z ^ (-1 - q) * u ^ (-1 - q) * (1 - Real.exp (-(z * u))))) := by
                rw [Real.rpow_add hz, Real.rpow_add hz, Real.rpow_one]; ring
      have hF_int : IntegrableOn (fun u : ℝ ↦ F (u, z)) (Ioi 0) :=
        IntegrableOn.congr_fun (hsub_int.const_mul (z ^ q * posStablePDF α z))
          (fun u hu ↦ (heq_f hu).symm) measurableSet_Ioi
      have hF_val : ∫ u in Ioi (0 : ℝ), F (u, z) = Iq * (z ^ q * posStablePDF α z) := by
        rw [setIntegral_congr_fun measurableSet_Ioi heq_f, integral_const_mul, ← hsub_val,
          mul_comm]
      rw [← ofReal_integral_eq_lintegral_ofReal hF_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hF_nn u z hu hz),
        hF_val]
    let outer : ℝ → ℝ := fun u ↦ u ^ (-1 - q) * (1 - Real.exp (-u ^ α))
    have houter_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ outer u := fun u (hu : 0 < u) ↦
      mul_nonneg (Real.rpow_nonneg hu.le _)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hu.le _))))
    have houter_occ : IntegrableOn outer (Ioc 0 1) := by
      have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1 - q)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1 - q))
      refine hdom.mono' ((by fun_prop : Measurable outer).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u ⟨hu0, _⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (houter_nn u hu0)]
      have hexp : 1 - Real.exp (-u ^ α) ≤ u ^ α := by linarith [Real.add_one_le_exp (-u ^ α)]
      calc u ^ (-1 - q) * (1 - Real.exp (-u ^ α)) ≤ u ^ (-1 - q) * u ^ α :=
            mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu0.le _)
        _ = u ^ (α - 1 - q) := by rw [← Real.rpow_add hu0]; ring_nf
    have houter_oi : IntegrableOn outer (Ioi 1) := by
      have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-1 - q)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith : -1 - q < -1) zero_lt_one
      refine hdom.mono' ((by fun_prop : Measurable outer).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_)
      have hu0 : 0 < u := zero_lt_one.trans hu
      rw [Real.norm_of_nonneg (houter_nn u hu0)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _)
        (sub_le_self 1 (Real.exp_pos _).le)
    have houter_int : IntegrableOn outer (Ioi 0) :=
      (houter_occ.union houter_oi).mono_set (by rw [Ioc_union_Ioi_eq_Ioi zero_le_one])
    have hinner_z : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ z, ENNReal.ofReal (F (u, z)) ∂μ₀ =
        ENNReal.ofReal (outer u) := fun u (hu : 0 < u) ↦ by
      have hsub_i : IntegrableOn (fun z : ℝ ↦
          posStablePDF α z - posStablePDF α z * Real.exp (-u * z)) (Ioi 0) :=
        (integrable_posStablePDF α).integrableOn.sub
          ((integrableOn_exp_neg_mul_posStablePDF (α := α) hu.le).congr_fun
            (fun z _ ↦ mul_comm _ _) measurableSet_Ioi)
      have heq_z : EqOn (fun z : ℝ ↦ F (u, z))
          (fun z : ℝ ↦ u ^ (-1 - q) * (posStablePDF α z - posStablePDF α z * Real.exp (-u * z)))
          (Ioi 0) := fun z _ ↦ by dsimp only [F]; ring
      have hFz_int : IntegrableOn (fun z : ℝ ↦ F (u, z)) (Ioi 0) :=
        IntegrableOn.congr_fun (hsub_i.const_mul (u ^ (-1 - q)))
          (fun z hz ↦ (heq_z hz).symm) measurableSet_Ioi
      have hFz_val : ∫ z in Ioi (0 : ℝ), F (u, z) = outer u := by
        rw [setIntegral_congr_fun measurableSet_Ioi heq_z, integral_const_mul,
          integral_sub (integrable_posStablePDF α).integrableOn
            ((integrableOn_exp_neg_mul_posStablePDF (α := α) hu.le).congr_fun
              (fun z _ ↦ mul_comm _ _) measurableSet_Ioi),
          integral_posStablePDF_eq_one hα0 hα1,
          integral_posStablePDF_exp_neg_mul hα0 hα1 hu.le]
      rw [← ofReal_integral_eq_lintegral_ofReal hFz_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ hF_nn u z hu hz),
        hFz_val]
    have hFm : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F p)) := by dsimp [F]; fun_prop
    have hswap : ∫⁻ z, ∫⁻ u, ENNReal.ofReal (F (u, z)) ∂μ₀ ∂μ₀ =
        ∫⁻ u, ∫⁻ z, ENNReal.ofReal (F (u, z)) ∂μ₀ ∂μ₀ :=
      (lintegral_lintegral_swap hFm.aemeasurable).symm
    have hfin : ∫⁻ u, ENNReal.ofReal (outer u) ∂μ₀ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal houter_int
        (ae_restrict_of_forall_mem measurableSet_Ioi houter_nn)]
      exact ENNReal.ofReal_lt_top
    have hlhs_eq : ∫⁻ z, ∫⁻ u, ENNReal.ofReal (F (u, z)) ∂μ₀ ∂μ₀ =
        ENNReal.ofReal Iq * ∫⁻ z, ENNReal.ofReal (z ^ q * posStablePDF α z) ∂μ₀ := by
      rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hinner_u),
        ← lintegral_const_mul _ (by fun_prop : Measurable _)]
      exact lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦ by
        dsimp only; rw [ENNReal.ofReal_mul hIq_pos.le])
    have hrhs_eq : ∫⁻ u, ∫⁻ z, ENNReal.ofReal (F (u, z)) ∂μ₀ ∂μ₀ =
        ∫⁻ u, ENNReal.ofReal (outer u) ∂μ₀ :=
      lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hinner_z)
    rw [hswap, hrhs_eq] at hlhs_eq
    have hmul_lt : ENNReal.ofReal Iq *
        ∫⁻ z, ENNReal.ofReal (z ^ q * posStablePDF α z) ∂μ₀ < ⊤ := by
      rw [← hlhs_eq]; exact hfin
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
      mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hIq_pos).ne'] at hmul_lt
    exact lt_irrefl (⊤ : ℝ≥0∞) hmul_lt

/-! ### Part 3: Beta-Weighted Riemann–Liouville Derivative Bounds -/

private lemma rpow_le_max_of_mem_Icc {a b s e : ℝ} (ha : 0 < a) (hs : s ∈ Icc a b) :
    s ^ e ≤ max (a ^ e) (b ^ e) := by
  rcases le_or_gt 0 e with he | he
  · exact (Real.rpow_le_rpow (ha.trans_le hs.1).le hs.2 he).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hs.1 he.le).trans (le_max_left _ _)

private lemma integrableOn_one_sub_rpow_mul_rpow {α μ : ℝ} (hα : 0 < α) (hμ : -1 < μ) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α - 1) * r ^ μ) (Ioo 0 1) := by
  have hm : AEStronglyMeasurable (fun r : ℝ ↦ (1 - r) ^ (α - 1) * r ^ μ)
      (volume.restrict (Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h1c : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (α - 1)) (Ioo 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun r hr ↦ Or.inl (sub_pos.mpr hr.2).ne'
    have h2c : ContinuousOn (fun r : ℝ ↦ r ^ μ) (Ioo 0 1) :=
      ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl hr.1.ne'
    exact h1c.mul h2c
  have h1 : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α - 1) * r ^ μ) (Ioo 0 (1 / 2)) := by
    let C₁ : ℝ := max ((1 / 2 : ℝ) ^ (α - 1)) 1
    have hdom : IntegrableOn (fun r : ℝ ↦ C₁ * r ^ μ) (Ioo 0 (1 / 2)) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
        (intervalIntegral.intervalIntegrable_rpow' hμ)).const_mul C₁
    refine hdom.mono' (hm.mono_set (Ioo_subset_Ioo_right (by norm_num)))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
    have h1r : 1 - r ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hpow := rpow_le_max_of_mem_Icc (by norm_num : (0 : ℝ) < 1 / 2) (e := α - 1) h1r
    rw [Real.one_rpow] at hpow
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hr.2]) _)
      (Real.rpow_nonneg hr.1.le _))]
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr.1.le _)
  have h2 : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α - 1) * r ^ μ) (Ico (1 / 2) 1) := by
    let C₂ : ℝ := max ((1 / 2 : ℝ) ^ μ) 1
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hsub : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (α - 1)) volume (1 / 2) 1 := by
      convert (h0.comp_sub_left 1).symm using 2 <;> norm_num
    have hdom : IntegrableOn (fun r : ℝ ↦ C₂ * (1 - r) ^ (α - 1)) (Ico (1 / 2) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).mp
        hsub).const_mul C₂
    refine hdom.mono'
      (hm.mono_set (show Ico (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 from
        fun _ hr ↦ ⟨by linarith [hr.1], hr.2⟩))
      (ae_restrict_of_forall_mem measurableSet_Ico fun r hr ↦ ?_)
    have hpow := rpow_le_max_of_mem_Icc (by norm_num : (0 : ℝ) < 1 / 2) (e := μ)
      ⟨hr.1, hr.2.le⟩
    rw [Real.one_rpow] at hpow
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
      (Real.rpow_nonneg (by linarith [hr.1]) _))]
    exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)).trans_eq
      (mul_comm _ _)
  have hunion : Ioo (0 : ℝ) (1 / 2) ∪ Ico (1 / 2) 1 = Ioo 0 1 := by
    ext r; simp only [mem_union, mem_Ioo, mem_Ico]
    constructor
    · rintro (h | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · rintro ⟨h0, h1⟩; rcases lt_or_ge r (1 / 2) with hr | hr
      · exact Or.inl ⟨h0, hr⟩
      · exact Or.inr ⟨hr, h1⟩
  exact (h1.union h2).mono_set (by rw [hunion])

private lemma riemannLiouvilleIntegral_scale_Ioo' {α : ℝ} {q : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    riemannLiouvilleIntegral α 0 q t =
      (t ^ α / Real.Gamma α) * ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (α - 1) * q (t * r) := by
  have himg : (fun r : ℝ ↦ t * r) '' Ioo 0 1 = Ioo 0 t := by
    ext s; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨r, ⟨h0, h1⟩, rfl⟩; exact ⟨mul_pos ht h0, by nlinarith⟩
    · rintro ⟨h0, hlt⟩; exact ⟨s / t, ⟨div_pos h0 ht, (div_lt_one ht).mpr hlt⟩,
        mul_div_cancel₀ s ht.ne'⟩
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ ↦ t * r) t (Ioo 0 1) r :=
    fun r _ ↦ ((hasDerivAt_id r).const_mul t).congr_deriv (mul_one t) |>.hasDerivWithinAt
  rw [riemannLiouvilleIntegral_def]
  simp_rw [smul_eq_mul]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    (fun r₁ _ r₂ _ h ↦ mul_left_cancel₀ ht.ne' h)
    (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * q s), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  rw [smul_eq_mul, abs_of_pos ht, show t - t * r = t * (1 - r) by ring,
    Real.mul_rpow ht.le h1r.le,
    show t * ((t ^ (α - 1) * (1 - r) ^ (α - 1)) / Real.Gamma α * q (t * r)) =
      (t * t ^ (α - 1)) / Real.Gamma α * ((1 - r) ^ (α - 1) * q (t * r)) by ring,
    show t * t ^ (α - 1) = t ^ α by
      nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; ring_nf]

private lemma integrableOn_exp_neg_rpow_Ioi {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ p) (Ioi 0) := by
  simpa [Real.rpow_one, mul_comm, neg_mul, one_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow hp one_pos one_pos

private lemma riemannLiouvilleDeriv_of_Ioi_beta_bounds {α β C₀ C₁ C₂ : ℝ} {q q' : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hq_c : ContinuousOn q (Ioi 0)) (hq'_c : ContinuousOn q' (Ioi 0))
    (hq_d : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt q (q' s) s)
    (hq_b : ∀ s ∈ Ioi (0 : ℝ), |q s| ≤ C₀ * s ^ (β - α))
    (hq'_b : ∀ s ∈ Ioi (0 : ℝ), |q' s| ≤ C₁ * s ^ (β - α - 1) + C₂ * s ^ (2 * β - α - 1)) :
    DifferentiableOn ℝ (riemannLiouvilleIntegral α 0 q) (Ioi 0) ∧
      ContinuousOn (riemannLiouvilleDeriv (1 - α) 0 q) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-1 * t) * riemannLiouvilleDeriv (1 - α) 0 q t) (Ioi 0) ∧
      Tendsto (riemannLiouvilleIntegral α 0 q) (𝓝[>] 0) (𝓝 0) := by
  set μ : ℝ := β - α
  have hμ : -1 < μ := by dsimp [μ]; linarith
  have hk_int : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α - 1) * r ^ μ) (Ioo 0 1) :=
    integrableOn_one_sub_rpow_mul_rpow hα0 hμ
  let H : ℝ → ℝ := fun t ↦ ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (α - 1) * q (t * r)
  let H' : ℝ → ℝ := fun t ↦ ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (α - 1) * (r * q' (t * r))
  have hker_c : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (α - 1)) (Ioo 0 1) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun r hr ↦ Or.inl (sub_pos.mpr hr.2).ne'
  have hH_m (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable
      (fun r : ℝ ↦ (1 - r) ^ (α - 1) * q (t * r)) (volume.restrict (Ioo 0 1)) :=
    ContinuousOn.aestronglyMeasurable (hker_c.mul (hq_c.comp (continuousOn_const.mul
      continuousOn_id) fun r hr ↦ mul_pos ht hr.1)) measurableSet_Ioo
  have hH'_m (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable
      (fun r : ℝ ↦ (1 - r) ^ (α - 1) * (r * q' (t * r))) (volume.restrict (Ioo 0 1)) :=
    ContinuousOn.aestronglyMeasurable (hker_c.mul (continuousOn_id.mul (hq'_c.comp
      (continuousOn_const.mul continuousOn_id) fun r hr ↦ mul_pos ht hr.1))) measurableSet_Ioo
  have hH_le (t r : ℝ) (ht : 0 < t) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ‖(1 - r) ^ (α - 1) * q (t * r)‖ ≤ (C₀ * t ^ μ) * ((1 - r) ^ (α - 1) * r ^ μ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _)]
    have hqb := hq_b (t * r) (mul_pos ht hr.1)
    rw [Real.mul_rpow ht.le hr.1.le] at hqb
    exact (mul_le_mul_of_nonneg_left hqb (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)).trans_eq
      (by ring)
  have hH'_le (t r : ℝ) (ht : 0 < t) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ‖(1 - r) ^ (α - 1) * (r * q' (t * r))‖ ≤
        (C₁ * t ^ (μ - 1) + C₂ * t ^ (μ + β - 1)) * ((1 - r) ^ (α - 1) * r ^ μ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _), abs_of_pos hr.1]
    have hqb := hq'_b (t * r) (mul_pos ht hr.1)
    rw [show β - α - 1 = μ - 1 by rfl, show 2 * β - α - 1 = μ + β - 1 by dsimp [μ]; ring,
      Real.mul_rpow ht.le hr.1.le, Real.mul_rpow ht.le hr.1.le] at hqb
    have h1 : r * r ^ (μ - 1) = r ^ μ := by
      nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr.1]; ring_nf
    have h2 : r * r ^ (μ + β - 1) ≤ r ^ μ := by
      have hr1 : r * r ^ (μ + β - 1) = r ^ μ * r ^ β := by
        nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr.1, ← Real.rpow_add hr.1]; congr 1; ring
      rw [hr1]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr.1.le _)
        (Real.rpow_le_one hr.1.le hr.2.le hβ.le)
    have hprod : r * |q' (t * r)| ≤ (C₁ * t ^ (μ - 1) + C₂ * t ^ (μ + β - 1)) * r ^ μ :=
      calc r * |q' (t * r)|
          ≤ r * (C₁ * (t ^ (μ - 1) * r ^ (μ - 1)) + C₂ * (t ^ (μ + β - 1) * r ^ (μ + β - 1))) :=
            mul_le_mul_of_nonneg_left hqb hr.1.le
        _ = C₁ * t ^ (μ - 1) * (r * r ^ (μ - 1)) +
              C₂ * t ^ (μ + β - 1) * (r * r ^ (μ + β - 1)) := by ring
        _ ≤ C₁ * t ^ (μ - 1) * r ^ μ + C₂ * t ^ (μ + β - 1) * r ^ μ := by
            gcongr; rw [h1]
        _ = (C₁ * t ^ (μ - 1) + C₂ * t ^ (μ + β - 1)) * r ^ μ := by ring
    exact (mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)).trans_eq
      (by ring)
  have hball_mem {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Metric.ball t₀ (t₀ / 2)) :
      t ∈ Icc (t₀ / 2) (3 * t₀ / 2) := by
    have hd := abs_lt.mp (by simpa [Real.dist_eq] using ht)
    exact ⟨by linarith, by linarith⟩
  have hH_cont : ContinuousOn H (Ioi 0) := fun t₀ (ht₀ : 0 < t₀) ↦ by
    let B₀ : ℝ := C₀ * max ((t₀ / 2) ^ μ) ((3 * t₀ / 2) ^ μ)
    refine (continuousAt_of_dominated (bound := fun r ↦ B₀ * ((1 - r) ^ (α - 1) * r ^ μ))
      (x₀ := t₀) (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        hH_m t (by linarith [(hball_mem ht₀ ht).1]))
      (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          have hm := hball_mem ht₀ ht
          refine (hH_le t r (by linarith [hm.1]) hr).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc (half_pos ht₀) hm) hC₀)
            (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
              (Real.rpow_nonneg hr.1.le _))))
      (hk_int.const_mul B₀) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        (((hq_c _ (mul_pos ht₀ hr.1)).continuousAt (Ioi_mem_nhds (mul_pos ht₀ hr.1))).comp
          (f := fun s : ℝ ↦ s * r)
          (continuousAt_id.mul continuousAt_const)).const_mul _)).continuousWithinAt
  have hH_deriv : ∀ t₀ ∈ Ioi (0 : ℝ), HasDerivAt H (H' t₀) t₀ := fun t₀ (ht₀ : 0 < t₀) ↦ by
    let B₁ : ℝ := C₁ * max ((t₀ / 2) ^ (μ - 1)) ((3 * t₀ / 2) ^ (μ - 1)) +
      C₂ * max ((t₀ / 2) ^ (μ + β - 1)) ((3 * t₀ / 2) ^ (μ + β - 1))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t₀ (half_pos ht₀))
      (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        hH_m t (by linarith [(hball_mem ht₀ ht).1]))
      ((hk_int.const_mul (C₀ * t₀ ^ μ)).mono' (hH_m t₀ ht₀)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hH_le t₀ r ht₀ hr))
      (hH'_m t₀ ht₀)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr t ht ↦ by
        have hm := hball_mem ht₀ ht
        refine (hH'_le t r (by linarith [hm.1]) hr).trans (mul_le_mul_of_nonneg_right
          (add_le_add
            (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc (half_pos ht₀) hm) hC₁)
            (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc (half_pos ht₀) hm) hC₂))
          (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _) (Real.rpow_nonneg hr.1.le _))))
      (hk_int.const_mul B₁) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr t ht ↦ by
        have htp : 0 < t := by linarith [(hball_mem ht₀ ht).1]
        exact (((hq_d _ (mul_pos htp hr.1)).comp t ((hasDerivAt_id t).mul_const r)).congr_deriv
          (by ring)).const_mul _)).2
  have hH'_cont : ContinuousOn H' (Ioi 0) := fun t₀ (ht₀ : 0 < t₀) ↦ by
    let B₁ : ℝ := C₁ * max ((t₀ / 2) ^ (μ - 1)) ((3 * t₀ / 2) ^ (μ - 1)) +
      C₂ * max ((t₀ / 2) ^ (μ + β - 1)) ((3 * t₀ / 2) ^ (μ + β - 1))
    refine (continuousAt_of_dominated (bound := fun r ↦ B₁ * ((1 - r) ^ (α - 1) * r ^ μ))
      (x₀ := t₀) (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        hH'_m t (by linarith [(hball_mem ht₀ ht).1]))
      (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          have hm := hball_mem ht₀ ht
          refine (hH'_le t r (by linarith [hm.1]) hr).trans (mul_le_mul_of_nonneg_right
            (add_le_add
              (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc (half_pos ht₀) hm) hC₁)
              (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc (half_pos ht₀) hm) hC₂))
            (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
              (Real.rpow_nonneg hr.1.le _))))
      (hk_int.const_mul B₁) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        ((((hq'_c _ (mul_pos ht₀ hr.1)).continuousAt (Ioi_mem_nhds (mul_pos ht₀ hr.1))).comp
          (f := fun s : ℝ ↦ s * r) (continuousAt_id.mul continuousAt_const)).const_mul
          r).const_mul _)).continuousWithinAt
  let D : ℝ → ℝ := fun t ↦
    (α * t ^ (α - 1) / Real.Gamma α) * H t + (t ^ α / Real.Gamma α) * H' t
  have hI_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (riemannLiouvilleIntegral α 0 q) (D t) t := by
    intro t (ht : 0 < t)
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ α / Real.Gamma α) (α * t ^ (α - 1) / Real.Gamma α) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).div_const _
    refine (hpow.mul (hH_deriv t ht)).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds ht)
      fun s hs ↦ riemannLiouvilleIntegral_scale_Ioo' hs)
  have hD_eq : EqOn (riemannLiouvilleDeriv (1 - α) 0 q) D (Ioi 0) := fun t ht ↦ by
    rw [riemannLiouvilleDeriv_def, sub_sub_cancel]; exact (hI_d t ht).deriv
  have hD_cont : ContinuousOn (riemannLiouvilleDeriv (1 - α) 0 q) (Ioi 0) :=
    ((((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
      Or.inl (mem_Ioi.mp ht).ne')).div_const _).mul hH_cont).add
      (((ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (mem_Ioi.mp ht).ne').div_const _).mul hH'_cont)).congr hD_eq
  let I₀ : ℝ := ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (α - 1) * r ^ μ
  have hI₀ : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
    mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _) (Real.rpow_nonneg hr.1.le _)
  have hHt_bd : ∀ t ∈ Ioi (0 : ℝ), |H t| ≤ (C₀ * I₀) * t ^ μ := fun t ht ↦ by
    have hle_t : |H t| ≤ (C₀ * t ^ μ) * I₀ :=
      (norm_integral_le_integral_norm _).trans (by
        simpa only [I₀, integral_const_mul] using integral_mono_ae
          ((hk_int.const_mul (C₀ * t ^ μ)).mono' (hH_m t ht)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hH_le t r ht hr)).norm
          (hk_int.const_mul (C₀ * t ^ μ))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hH_le t r ht hr))
    exact hle_t.trans_eq (by ring)
  have hH't_bd : ∀ t ∈ Ioi (0 : ℝ), |H' t| ≤ (C₁ * t ^ (μ - 1) + C₂ * t ^ (μ + β - 1)) * I₀ :=
    fun t ht ↦ (norm_integral_le_integral_norm _).trans (by
      simpa only [I₀, integral_const_mul] using integral_mono_ae
        ((hk_int.const_mul _).mono' (hH'_m t ht)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hH'_le t r ht hr)).norm
        (hk_int.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hH'_le t r ht hr))
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hD_int : IntegrableOn (fun t ↦ Real.exp (-1 * t) * riemannLiouvilleDeriv (1 - α) 0 q t)
      (Ioi 0) := by
    have hdom := ((integrableOn_exp_neg_rpow_Ioi (by linarith : -1 < β - 1)).const_mul
      ((α * C₀ + C₁) * I₀ / Real.Gamma α)).add
      ((integrableOn_exp_neg_rpow_Ioi (by linarith : -1 < 2 * β - 1)).const_mul
        (C₂ * I₀ / Real.Gamma α))
    refine hdom.mono' ((by fun_prop : Continuous fun t ↦ Real.exp (-1 * t)).aestronglyMeasurable.mul
      (hD_cont.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hpow1 : t ^ (α - 1) * t ^ μ = t ^ (β - 1) := by
      rw [← Real.rpow_add ht]; congr 1; dsimp [μ]; ring
    have hpow2 : t ^ α * t ^ (μ - 1) = t ^ (β - 1) := by
      rw [← Real.rpow_add ht]; congr 1; dsimp [μ]; ring
    have hpow3 : t ^ α * t ^ (μ + β - 1) = t ^ (2 * β - 1) := by
      rw [← Real.rpow_add ht]; congr 1; dsimp [μ]; ring
    have hDt : |D t| ≤ ((α * C₀ + C₁) * I₀ / Real.Gamma α) * t ^ (β - 1) +
        (C₂ * I₀ / Real.Gamma α) * t ^ (2 * β - 1) := by
      refine (abs_add_le _ _).trans ?_
      have hterm1 : |(α * t ^ (α - 1) / Real.Gamma α) * H t| ≤
          (α * C₀ * I₀ / Real.Gamma α) * t ^ (β - 1) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hα0, abs_of_pos (Real.rpow_pos_of_pos ht _),
          abs_of_pos hG]
        refine (mul_le_mul_of_nonneg_left (hHt_bd t ht) (by positivity)).trans_eq ?_
        calc (α * t ^ (α - 1) / Real.Gamma α) * (C₀ * I₀ * t ^ μ)
            = (α * C₀ * I₀ / Real.Gamma α) * (t ^ (α - 1) * t ^ μ) := by ring
          _ = (α * C₀ * I₀ / Real.Gamma α) * t ^ (β - 1) := by rw [hpow1]
      have hterm2 : |(t ^ α / Real.Gamma α) * H' t| ≤
          (C₁ * I₀ / Real.Gamma α) * t ^ (β - 1) + (C₂ * I₀ / Real.Gamma α) * t ^ (2 * β - 1) := by
        rw [abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos hG]
        refine (mul_le_mul_of_nonneg_left (hH't_bd t ht) (by positivity)).trans_eq ?_
        calc (t ^ α / Real.Gamma α) * ((C₁ * t ^ (μ - 1) + C₂ * t ^ (μ + β - 1)) * I₀)
            = (C₁ * I₀ / Real.Gamma α) * (t ^ α * t ^ (μ - 1)) +
                (C₂ * I₀ / Real.Gamma α) * (t ^ α * t ^ (μ + β - 1)) := by ring
          _ = (C₁ * I₀ / Real.Gamma α) * t ^ (β - 1) +
                (C₂ * I₀ / Real.Gamma α) * t ^ (2 * β - 1) := by rw [hpow2, hpow3]
      exact (add_le_add hterm1 hterm2).trans_eq (by ring)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hD_eq ht,
      show Real.exp (-1 * t) = Real.exp (-t) by ring_nf]
    exact (mul_le_mul_of_nonneg_left hDt (Real.exp_pos _).le).trans_eq
      (by dsimp [Pi.add_apply]; ring)
  have hI_tend : Tendsto (riemannLiouvilleIntegral α 0 q) (𝓝[>] 0) (𝓝 0) := by
    let M : ℝ := C₀ * I₀ / Real.Gamma α
    have hlim : Tendsto (fun t : ℝ ↦ M * t ^ β) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hβ.ne'] using ((continuousAt_id.rpow_const
        (Or.inr hβ.le)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim ?_ ?_ <;>
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hIt : |riemannLiouvilleIntegral α 0 q t| ≤ M * t ^ β := by
        rw [riemannLiouvilleIntegral_scale_Ioo' ht, abs_mul,
          abs_of_pos (div_pos (Real.rpow_pos_of_pos ht _) hG)]
        refine (mul_le_mul_of_nonneg_left (hHt_bd t ht) (by positivity)).trans_eq ?_
        have hpow : t ^ α * t ^ μ = t ^ β := by
          rw [← Real.rpow_add ht]; congr 1; dsimp [μ]; ring
        calc (t ^ α / Real.Gamma α) * (C₀ * I₀ * t ^ μ)
            = M * (t ^ α * t ^ μ) := by dsimp [M]; ring
          _ = M * t ^ β := by rw [hpow]
      first | exact neg_le_of_abs_le hIt | exact (le_abs_self _).trans hIt
  exact ⟨fun t ht ↦ (hI_d t ht).differentiableAt.differentiableWithinAt, hD_cont, hD_int, hI_tend⟩

/-! ### Part 4: Global Non-Vacuity Witness on `shiftedFreeParentPDF` -/

private lemma abs_integral_mul_rpow_posStablePDF_le {α r B : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : r < α) {φ : ℝ → ℝ} (hφ_m : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hφ_b : ∀ z ∈ Ioi (0 : ℝ), |φ z| ≤ B) :
    |∫ z in Ioi (0 : ℝ), φ z * (z ^ r * posStablePDF α z)| ≤
      B * ∫ z in Ioi (0 : ℝ), z ^ r * posStablePDF α z := by
  have hz_int : IntegrableOn (fun z : ℝ ↦ z ^ r * posStablePDF α z) (Ioi 0) :=
    integrableOn_rpow_mul_posStablePDF_of_lt hα0 hα1 hr
  have hi : IntegrableOn (fun z : ℝ ↦ B * (z ^ r * posStablePDF α z)) (Ioi 0) :=
    hz_int.const_mul B
  have hle : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖φ z * (z ^ r * posStablePDF α z)‖ ≤ B * (z ^ r * posStablePDF α z) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
      have hnn : 0 ≤ z ^ r * posStablePDF α z :=
        mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (hφ_b z hz) hnn
  have hmono := integral_mono_ae
    (hi.mono' (hφ_m.mul hz_int.aestronglyMeasurable) hle).norm hi hle
  rw [integral_const_mul] at hmono
  exact (norm_integral_le_integral_norm _).trans hmono

private lemma shiftedFreeParentPDF_section4_bundle {α β τ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hτ₀ : 0 < τ₀) (x : ℝ) :
    let W := subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β)
    let f₁ := scaledParentPDF α β (shiftedFreeParentPDF τ₀)
    let q := fun s ↦ ∫ τ in Ioi 0,
      (fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x * section4Multiplier α β τ) * section2PDF α τ s
    DifferentiableOn ℝ (W x) (Ioi 0) ∧
      DifferentiableOn ℝ (riemannLiouvilleIntegral α 0 q) (Ioi 0) ∧
      (∀ t ∈ Ioi (0 : ℝ), deriv (W x) t = riemannLiouvilleDeriv (1 - α) 0 q t) := by
  intro W f₁ q
  set p : ℝ := β / α
  set μ : ℝ := β - α
  have hp : 0 < p := div_pos hβ hα0
  let B₀ : ℝ := (4 * Real.pi * τ₀) ^ (-1 / 2 : ℝ)
  let B₂ : ℝ := (x ^ 2 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀)) * B₀
  let B₃ : ℝ := (x ^ 2 / (2 * τ₀ ^ 3) + 1 / (2 * τ₀ ^ 2) +
    (x ^ 2 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀)) ^ 2) * B₀
  have hB₀ : 0 ≤ B₀ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  have hB₃ : 0 ≤ B₃ := by positivity
  let f := shiftedFreeParentPDF τ₀
  have hf_le : ∀ τ ∈ Ici (0 : ℝ), |f x τ| ≤ B₀ := fun τ hτ ↦ by
    rw [abs_of_nonneg (shiftedFreeParentPDF_nonneg (by linarith [mem_Ici.mp hτ]) x)]
    exact shiftedFreeParentPDF_le hτ₀ hτ x
  have hf_cont_x : ContinuousOn (f x) (Ici 0) :=
    (contDiffOn_shiftedFreeParentPDF_time hτ₀ x (k := 1)).continuousOn
  have hf₁_cont : ContinuousOn (f₁ x) (Ici 0) := by
    have hpow : ContinuousOn (fun τ : ℝ ↦ τ ^ p) (Ici 0) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le
    exact (hf_cont_x.comp hpow fun τ hτ ↦ Real.rpow_nonneg (mem_Ici.mp hτ) _).congr
      fun τ _ ↦ scaledParentPDF_apply α β f x τ
  let g : ℝ → ℝ := fun τ ↦ fokkerPlanck1D 0 (fun y ↦ f y τ) x
  have hf2_eq (τ : ℝ) : deriv (deriv (fun y ↦ f y τ)) x =
      (x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) * f x τ := by
    have h1 : deriv (fun y ↦ f y τ) = fun y ↦ -(y / (2 * (τ + τ₀))) * f y τ := funext fun y ↦ by
      simp_rw [f, shiftedFreeParentPDF_apply]
      exact (hasDerivAt_freeParentPDF_space y (τ + τ₀)).deriv
    have hlin : HasDerivAt (fun y : ℝ ↦ -(y / (2 * (τ + τ₀)))) (-(1 / (2 * (τ + τ₀)))) x := by
      simpa using ((hasDerivAt_id x).div_const (2 * (τ + τ₀))).fun_neg
    have hfx : HasDerivAt (fun y ↦ f y τ) (-(x / (2 * (τ + τ₀))) * f x τ) x := by
      simp_rw [f, shiftedFreeParentPDF_apply]; exact hasDerivAt_freeParentPDF_space x (τ + τ₀)
    rw [h1, (hlin.fun_mul hfx).deriv]
    by_cases h0 : τ + τ₀ = 0
    · simp [h0]
    · field_simp [h0]; ring
  have hg_eq (τ : ℝ) : g τ = (x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) * f x τ := by
    dsimp [g]; rw [fokkerPlanck1D_zero_force, hf2_eq τ]
  let g' : ℝ → ℝ := fun τ ↦ ((-x ^ 2 / (2 * (τ + τ₀) ^ 3) + 1 / (2 * (τ + τ₀) ^ 2)) +
    (x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) ^ 2) * f x τ
  have hinv_c (k : ℕ) (c : ℝ) : ContinuousOn (fun τ : ℝ ↦ c * (τ + τ₀) ^ k) (Ici 0) :=
    continuousOn_const.mul ((continuousOn_id.add continuousOn_const).pow k)
  have hinv_ne (k : ℕ) (c : ℝ) (hc : 0 < c) :
      ∀ τ ∈ Ici (0 : ℝ), c * (τ + τ₀) ^ k ≠ 0 := fun τ hτ ↦ by
    have hτp : 0 < τ + τ₀ := by linarith [mem_Ici.mp hτ]
    positivity
  have hg_cont : ContinuousOn g (Ici 0) :=
    (ContinuousOn.congr (f := fun τ ↦ (x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) * f x τ)
      (((continuousOn_const.div (hinv_c 2 4) (hinv_ne 2 4 (by norm_num))).sub
        (continuousOn_const.div (by simpa using hinv_c 1 2)
          (by simpa using hinv_ne 1 2 (by norm_num)))).mul hf_cont_x) fun τ _ ↦ hg_eq τ)
  have hg'_cont : ContinuousOn g' (Ici 0) :=
    (((continuousOn_const.div (hinv_c 3 2) (hinv_ne 3 2 (by norm_num))).add
      (continuousOn_const.div (hinv_c 2 2) (hinv_ne 2 2 (by norm_num)))).add
      (((continuousOn_const.div (hinv_c 2 4) (hinv_ne 2 4 (by norm_num))).sub
        (continuousOn_const.div (by simpa using hinv_c 1 2)
          (by simpa using hinv_ne 1 2 (by norm_num)))).pow 2)).mul hf_cont_x
  have hg_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
    have hτp : 0 < τ + τ₀ := by linarith [mem_Ici.mp hτ]
    have hlin : HasDerivAt (fun s : ℝ ↦ s + τ₀) 1 τ := (hasDerivAt_id τ).add_const τ₀
    have hu : HasDerivAt (fun s : ℝ ↦ x ^ 2 / (4 * (s + τ₀) ^ 2) - 1 / (2 * (s + τ₀)))
        (-x ^ 2 / (2 * (τ + τ₀) ^ 3) + 1 / (2 * (τ + τ₀) ^ 2)) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x ^ 2 / (4 * (s + τ₀) ^ 2))
          (-x ^ 2 / (2 * (τ + τ₀) ^ 3)) τ := by
        refine ((hasDerivAt_const τ (x ^ 2)).div ((hlin.fun_pow 2).const_mul 4)
          (by positivity)).congr_deriv ?_
        field_simp [hτp.ne']; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 / (2 * (s + τ₀))) (-(1 / (2 * (τ + τ₀) ^ 2))) τ := by
        refine ((hasDerivAt_const τ (1 : ℝ)).div (hlin.const_mul 2) (by positivity)).congr_deriv ?_
        field_simp [hτp.ne']; ring
      exact (h1.sub h2).congr_deriv (by ring)
    have hv : HasDerivAt (f x) (g τ) τ := hasDerivAt_shiftedFreeParentPDF hτ₀ hτ x
    rw [hg_eq τ] at hv
    rw [show g = fun s ↦ (x ^ 2 / (4 * (s + τ₀) ^ 2) - 1 / (2 * (s + τ₀))) * f x s from
      funext hg_eq]
    exact (hu.mul hv).congr_deriv (by dsimp [g']; ring)
  have hg_b : ∀ τ ∈ Ici (0 : ℝ), |g τ| ≤ B₂ := fun τ hτ ↦ by
    have hτp : 0 < τ + τ₀ := by linarith [mem_Ici.mp hτ]
    have hle : τ₀ ≤ τ + τ₀ := by linarith [mem_Ici.mp hτ]
    rw [hg_eq τ, abs_mul]
    have hq_le : |x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))| ≤
        x ^ 2 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_nonneg (sq_nonneg x), abs_of_pos (by positivity)]
        exact div_le_div₀ (sq_nonneg x) le_rfl (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₀.le hle 2) (by norm_num))
      · rw [abs_div, abs_one, abs_of_pos (by positivity)]
        exact div_le_div₀ zero_le_one le_rfl (by positivity) (by linarith)
    exact mul_le_mul hq_le (hf_le τ hτ) (abs_nonneg _) (by positivity)
  have hg'_b : ∀ τ ∈ Ici (0 : ℝ), |g' τ| ≤ B₃ := fun τ hτ ↦ by
    have hτp : 0 < τ + τ₀ := by linarith [mem_Ici.mp hτ]
    have hle : τ₀ ≤ τ + τ₀ := by linarith [mem_Ici.mp hτ]
    dsimp [g']; rw [abs_mul]
    have h1 : |-x ^ 2 / (2 * (τ + τ₀) ^ 3) + 1 / (2 * (τ + τ₀) ^ 2) +
        (x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) ^ 2| ≤
        x ^ 2 / (2 * τ₀ ^ 3) + 1 / (2 * τ₀ ^ 2) + (x ^ 2 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀)) ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg x), abs_of_pos (by positivity)]
        exact div_le_div₀ (sq_nonneg x) le_rfl (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₀.le hle 3) (by norm_num))
      · rw [abs_div, abs_one, abs_of_pos (by positivity)]
        exact div_le_div₀ zero_le_one le_rfl (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₀.le hle 2) (by norm_num))
      · rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
          (by rw [abs_div, abs_of_nonneg (sq_nonneg x), abs_of_pos (by positivity)]
              exact div_le_div₀ (sq_nonneg x) le_rfl (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₀.le hle 2) (by norm_num)))
          (by rw [abs_div, abs_one, abs_of_pos (by positivity)]
              exact div_le_div₀ zero_le_one le_rfl (by positivity) (by linarith)))) 2
    exact mul_le_mul h1 (hf_le τ hτ) (abs_nonneg _) (by positivity)
  have hW_eq {t : ℝ} (ht : 0 < t) :
      W x t = ∫ z in Ioi (0 : ℝ), f x (t ^ β * z ^ (-β)) * posStablePDF α z := by
    rw [show W x t = subordinatedPDF f (section4PDF α β) x t from rfl, subordinatedPDF_apply,
      section4PDF_def]
    exact integral_mul_powerSubordinatorPDF_eq hβ ht (f x)
  have hW_tend : Tendsto (W x) (𝓝[>] 0) (𝓝 (f₁ x 0)) := by
    have h0 : f₁ x 0 = f x 0 := by
      dsimp only [f₁]; rw [scaledParentPDF_apply, Real.zero_rpow hp.ne']
    rw [h0]
    have hlim : Tendsto (fun t : ℝ ↦ ∫ z in Ioi (0 : ℝ), f x (t ^ β * z ^ (-β)) * posStablePDF α z)
        (𝓝[>] 0) (𝓝 (∫ z in Ioi (0 : ℝ), f x 0 * posStablePDF α z)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ B₀ * posStablePDF α z)
        (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
          ContinuousOn.aestronglyMeasurable ((hf_cont_x.comp (ContinuousOn.mul continuousOn_const
            (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
            fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
              (Real.rpow_nonneg hz.le _)).mul (continuous_posStablePDF α).continuousOn)
            measurableSet_Ioi)
        (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
          ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z)]
            exact mul_le_mul_of_nonneg_right
              (hf_le _ (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _)))
              (posStablePDF_nonneg α z))
        ((integrable_posStablePDF α).integrableOn.const_mul B₀)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          have harg : Tendsto (fun t : ℝ ↦ t ^ β * z ^ (-β)) (𝓝[>] 0) (𝓝[Ici 0] 0) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
              (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
                mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _))
            simpa [Real.zero_rpow hβ.ne'] using (((continuousAt_id.rpow_const
              (Or.inr hβ.le)).tendsto.mono_left
              (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const (z ^ (-β)))
          exact ((hf_cont_x 0 le_rfl).tendsto.comp harg).mul_const (posStablePDF α z))
    have hrhs : ∫ z in Ioi (0 : ℝ), f x 0 * posStablePDF α z = f x 0 := by
      rw [integral_const_mul, integral_posStablePDF_eq_one hα0 hα1, mul_one]
    rw [hrhs] at hlim
    exact hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hW_eq ht).symm)
  have h_zβ : IntegrableOn (fun z : ℝ ↦ z ^ (-β) * posStablePDF α z) (Ioi 0) :=
    integrableOn_rpow_neg_mul_posStablePDF hα0 hα1 hβ
  let W₀ : ℝ → ℝ := fun t ↦ ∫ z in Ioi (0 : ℝ), f x (t ^ β * z ^ (-β)) * posStablePDF α z
  let W' : ℝ → ℝ := fun t ↦ ∫ z in Ioi (0 : ℝ),
    β * t ^ (β - 1) * z ^ (-β) * g (t ^ β * z ^ (-β)) * posStablePDF α z
  have hW_m (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable
      (fun z : ℝ ↦ f x (t ^ β * z ^ (-β)) * posStablePDF α z) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable ((hf_cont_x.comp (ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
      fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
        (Real.rpow_nonneg hz.le _)).mul (continuous_posStablePDF α).continuousOn)
      measurableSet_Ioi
  have hW'_m (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable (fun z : ℝ ↦
      β * t ^ (β - 1) * z ^ (-β) * g (t ^ β * z ^ (-β)) * posStablePDF α z)
      (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun z : ℝ ↦ (β * t ^ (β - 1) * z ^ (-β)) *
        g (t ^ β * z ^ (-β)) * posStablePDF α z) (Ioi 0) :=
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
        Or.inl (mem_Ioi.mp hz).ne')).mul (hg_cont.comp (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
        fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
          (Real.rpow_nonneg hz.le _))).mul (continuous_posStablePDF α).continuousOn
    exact (hc.aestronglyMeasurable measurableSet_Ioi).congr (.of_forall fun z ↦ by ring)
  have hW'_le (t z : ℝ) (ht : 0 < t) (hz : 0 < z) :
      ‖β * t ^ (β - 1) * z ^ (-β) * g (t ^ β * z ^ (-β)) * posStablePDF α z‖ ≤
        (β * t ^ (β - 1) * B₂) * (z ^ (-β) * posStablePDF α z) := by
    rw [Real.norm_eq_abs, show β * t ^ (β - 1) * z ^ (-β) * g (t ^ β * z ^ (-β)) *
        posStablePDF α z = (β * t ^ (β - 1) * g (t ^ β * z ^ (-β))) *
        (z ^ (-β) * posStablePDF α z) by ring, abs_mul, abs_mul, abs_mul, abs_of_pos hβ,
      abs_of_pos (Real.rpow_pos_of_pos ht _),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hg_b _ (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _)))
      (by positivity)) (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))
  have hball_mem {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Metric.ball t₀ (t₀ / 2)) :
      t ∈ Icc (t₀ / 2) (3 * t₀ / 2) := by
    have hd := abs_lt.mp (by simpa [Real.dist_eq] using ht)
    exact ⟨by linarith, by linarith⟩
  have hW₀_deriv : ∀ t₀ ∈ Ioi (0 : ℝ), HasDerivAt W₀ (W' t₀) t₀ := fun t₀ (ht₀ : 0 < t₀) ↦ by
    let Bw : ℝ := β * max ((t₀ / 2) ^ (β - 1)) ((3 * t₀ / 2) ^ (β - 1)) * B₂
    have hW₀_int : IntegrableOn (fun z ↦ f x (t₀ ^ β * z ^ (-β)) * posStablePDF α z) (Ioi 0) :=
      ((integrable_posStablePDF α).integrableOn.const_mul B₀).mono' (hW_m t₀ ht₀)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z)]
          exact mul_le_mul_of_nonneg_right
            (hf_le _ (mul_nonneg (Real.rpow_nonneg ht₀.le _) (Real.rpow_nonneg hz.le _)))
            (posStablePDF_nonneg α z))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t₀ (half_pos ht₀))
      (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        hW_m t (by linarith [(hball_mem ht₀ ht).1]))
      hW₀_int (hW'_m t₀ ht₀)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) t ht ↦ by
        have hm := hball_mem ht₀ ht
        exact (hW'_le t z (by linarith [hm.1]) hz).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_le_max_of_mem_Icc (half_pos ht₀) hm) hβ.le) hB₂)
          (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))))
      (h_zβ.const_mul Bw) (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) t ht ↦ by
        have htp : 0 < t := by linarith [(hball_mem ht₀ ht).1]
        have harg : HasDerivAt (fun s : ℝ ↦ s ^ β * z ^ (-β)) (β * t ^ (β - 1) * z ^ (-β)) t :=
          (Real.hasDerivAt_rpow_const (Or.inl htp.ne')).mul_const _
        have hfp : HasDerivAt (f x) (g (t ^ β * z ^ (-β))) (t ^ β * z ^ (-β)) :=
          hasDerivAt_shiftedFreeParentPDF hτ₀
            (mul_nonneg (Real.rpow_nonneg htp.le _) (Real.rpow_nonneg hz.le _)) x
        exact ((hfp.comp t harg).mul_const (posStablePDF α z)).congr_deriv (by ring))).2
  have hW_t_eq : EqOn (W x) W₀ (Ioi 0) := fun t ht ↦ hW_eq ht
  have hW_diff : DifferentiableOn ℝ (W x) (Ioi 0) := fun t ht ↦
    ((hW₀_deriv t ht).congr_of_eventuallyEq (hW_t_eq.eventuallyEq_of_mem
      (Ioi_mem_nhds ht))).differentiableAt.differentiableWithinAt
  have hW'_eq : EqOn (deriv (W x)) W' (Ioi 0) := fun t ht ↦
    ((hW₀_deriv t ht).congr_of_eventuallyEq (hW_t_eq.eventuallyEq_of_mem (Ioi_mem_nhds ht))).deriv
  have hW'_cont : ContinuousOn (deriv (W x)) (Ioi 0) := by
    refine ContinuousOn.congr (fun t₀ (ht₀ : 0 < t₀) ↦ ?_) hW'_eq
    let Bw : ℝ := β * max ((t₀ / 2) ^ (β - 1)) ((3 * t₀ / 2) ^ (β - 1)) * B₂
    refine (continuousAt_of_dominated (bound := fun z ↦ Bw * (z ^ (-β) * posStablePDF α z))
      (x₀ := t₀) (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun s hs ↦
        hW'_m s (by linarith [(hball_mem ht₀ hs).1]))
      (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun s hs ↦
        ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          have hm := hball_mem ht₀ hs
          exact (hW'_le s z (by linarith [hm.1]) hz).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (rpow_le_max_of_mem_Icc (half_pos ht₀) hm) hβ.le) hB₂)
            (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))))
      (h_zβ.const_mul Bw) (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
        have hpow : Tendsto (fun s : ℝ ↦ β * s ^ (β - 1) * z ^ (-β)) (𝓝 t₀)
            (𝓝 (β * t₀ ^ (β - 1) * z ^ (-β))) :=
          ((continuousAt_id.rpow_const (Or.inl ht₀.ne')).const_mul β).mul_const _
        have harg : Tendsto (fun s : ℝ ↦ s ^ β * z ^ (-β)) (𝓝 t₀)
            (𝓝[Ici 0] (t₀ ^ β * z ^ (-β))) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuousAt_id.rpow_const (Or.inl ht₀.ne')).mul_const _)
            (eventually_of_mem (Ioi_mem_nhds ht₀) fun s (hs : 0 < s) ↦
              mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _))
        exact (hpow.mul ((hg_cont _ (mul_nonneg (Real.rpow_nonneg ht₀.le _)
          (Real.rpow_nonneg hz.le _))).tendsto.comp harg)).mul_const
          (posStablePDF α z))).continuousWithinAt
  have hW'_int : IntegrableOn (fun t ↦ Real.exp (-1 * t) * deriv (W x) t) (Ioi 0) := by
    let M₀ : ℝ := ∫ z in Ioi (0 : ℝ), z ^ (-β) * posStablePDF α z
    have hdom := (integrableOn_exp_neg_rpow_Ioi (by linarith : -1 < β - 1)).const_mul
      (β * B₂ * M₀)
    refine hdom.mono' ((by fun_prop : Continuous fun t ↦ Real.exp (-1 * t)).aestronglyMeasurable.mul
      (hW'_cont.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hW't : |W' t| ≤ (β * B₂ * M₀) * t ^ (β - 1) := by
      have hm : AEStronglyMeasurable (fun z : ℝ ↦ β * t ^ (β - 1) * g (t ^ β * z ^ (-β)))
          (volume.restrict (Ioi 0)) := by
        refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
        exact continuousOn_const.mul (hg_cont.comp (ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
          fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _))
      have hcon : W' t = ∫ z in Ioi (0 : ℝ),
          (β * t ^ (β - 1) * g (t ^ β * z ^ (-β))) * (z ^ (-β) * posStablePDF α z) :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
      rw [hcon]
      refine (abs_integral_mul_rpow_posStablePDF_le (B := β * t ^ (β - 1) * B₂)
        hα0 hα1 (by linarith : -β < α) hm fun z (hz : 0 < z) ↦ ?_).trans_eq
        (by dsimp [M₀]; ring)
      rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      exact mul_le_mul_of_nonneg_left
        (hg_b _ (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _))) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hW'_eq ht,
      show Real.exp (-t) = Real.exp (-1 * t) by ring_nf]
    exact (mul_le_mul_of_nonneg_left hW't (Real.exp_pos _).le).trans_eq (by ring)
  let h : ℝ → ℝ := fun τ ↦ fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x * section4Multiplier α β τ
  have hh_eq : ∀ τ ∈ Ioi (0 : ℝ), h τ = p * τ ^ (p - 1) * g (τ ^ p) := fun τ _ ↦ by
    dsimp only [h, g, f₁, p]
    rw [fokkerPlanck1D_scaledParentPDF, section4Multiplier_apply]; ring
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun τ : ℝ ↦ p * τ ^ (p - 1) * g (τ ^ p)) (Ioi 0) :=
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun τ hτ ↦
        Or.inl (mem_Ioi.mp hτ).ne')).mul (hg_cont.comp (ContinuousOn.rpow_const continuousOn_id
        fun τ hτ ↦ Or.inl (mem_Ioi.mp hτ).ne') fun τ (hτ : 0 < τ) ↦ Real.rpow_nonneg hτ.le _)
    exact (hc.aestronglyMeasurable measurableSet_Ioi).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ (hh_eq τ hτ).symm)
  have hh_int : IntegrableOn (fun τ ↦ Real.exp (-1 ^ α * τ) * h τ) (Ioi 0) := by
    have hdom := (integrableOn_exp_neg_rpow_Ioi (by linarith : -1 < p - 1)).const_mul (p * B₂)
    refine hdom.mono' ((by fun_prop : Continuous fun τ ↦
        Real.exp (-1 ^ α * τ)).aestronglyMeasurable.mul hh_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.one_rpow,
      show Real.exp (-τ) = Real.exp (-1 * τ) by ring_nf, hh_eq τ hτ, abs_mul, abs_mul,
      abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
    have hgb := mul_le_mul_of_nonneg_left (hg_b _ (Real.rpow_nonneg hτ.le p)) (by positivity :
      0 ≤ p * τ ^ (p - 1))
    exact (mul_le_mul_of_nonneg_left hgb (Real.exp_pos _).le).trans_eq (by ring)
  have hf₁_int : IntegrableOn (fun τ ↦ Real.exp (-1 ^ α * τ) * f₁ x τ) (Ioi 0) := by
    have hdom := (exp_neg_integrableOn_Ioi 0 one_pos).const_mul B₀
    refine hdom.mono' ((by fun_prop : Continuous fun τ ↦
        Real.exp (-1 ^ α * τ)).aestronglyMeasurable.mul
      ((hf₁_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    dsimp only [f₁]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.one_rpow,
      show Real.exp (-1 * τ) = Real.exp (-τ) by ring_nf, scaledParentPDF_apply]
    exact (mul_le_mul_of_nonneg_left (hf_le _ (Real.rpow_nonneg hτ.le _))
      (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have h_rpow1 (s z : ℝ) (hs : 0 < s) (hz : 0 < z) :
      (s ^ α * z ^ (-α)) ^ p = s ^ β * z ^ (-β) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _),
      ← Real.rpow_mul hs.le, ← Real.rpow_mul hz.le, show α * p = β by dsimp [p]; field_simp,
      show (-α) * p = -β by dsimp [p]; field_simp]
  have h_rpow2 (s z : ℝ) (hs : 0 < s) (hz : 0 < z) :
      (s ^ α * z ^ (-α)) ^ (p - 1) = s ^ μ * z ^ (-μ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _),
      ← Real.rpow_mul hs.le, ← Real.rpow_mul hz.le,
      show α * (p - 1) = μ by dsimp [p, μ]; field_simp,
      show (-α) * (p - 1) = -μ by dsimp [p, μ]; field_simp]
  let q₀ : ℝ → ℝ := fun s ↦ ∫ z in Ioi (0 : ℝ),
    (p * s ^ μ * z ^ (-μ) * g (s ^ β * z ^ (-β))) * posStablePDF α z
  let q' : ℝ → ℝ := fun s ↦ ∫ z in Ioi (0 : ℝ),
    (p * μ * s ^ (μ - 1) * z ^ (-μ) * g (s ^ β * z ^ (-β)) +
      p * β * s ^ (μ + β - 1) * z ^ (-μ - β) * g' (s ^ β * z ^ (-β))) * posStablePDF α z
  have hq_eq : EqOn q q₀ (Ioi 0) := fun s (hs : 0 < s) ↦ by
    dsimp only [q, q₀]
    simp_rw [section2PDF_apply]
    rw [integral_mul_powerSubordinatorPDF_eq hα0 hs h]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [hh_eq _ (mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hz _)),
      h_rpow1 s z hs hz, h_rpow2 s z hs hz]
    ring
  have h_zμ : IntegrableOn (fun z : ℝ ↦ z ^ (-μ) * posStablePDF α z) (Ioi 0) :=
    integrableOn_rpow_mul_posStablePDF_of_lt hα0 hα1 (by dsimp [μ]; linarith)
  have h_zμβ : IntegrableOn (fun z : ℝ ↦ z ^ (-μ - β) * posStablePDF α z) (Ioi 0) :=
    integrableOn_rpow_mul_posStablePDF_of_lt hα0 hα1 (by dsimp [μ]; linarith)
  have hq₀_m (s : ℝ) (hs : 0 < s) : AEStronglyMeasurable (fun z : ℝ ↦
      (p * s ^ μ * z ^ (-μ) * g (s ^ β * z ^ (-β))) * posStablePDF α z)
      (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun z : ℝ ↦ (p * s ^ μ * z ^ (-μ)) *
        g (s ^ β * z ^ (-β)) * posStablePDF α z) (Ioi 0) :=
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
        Or.inl (mem_Ioi.mp hz).ne')).mul (hg_cont.comp (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
        fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg hs.le _)
          (Real.rpow_nonneg hz.le _))).mul (continuous_posStablePDF α).continuousOn
    exact (hc.aestronglyMeasurable measurableSet_Ioi).congr (.of_forall fun z ↦ by ring)
  have hq'_m (s : ℝ) (hs : 0 < s) : AEStronglyMeasurable (fun z : ℝ ↦
      (p * μ * s ^ (μ - 1) * z ^ (-μ) * g (s ^ β * z ^ (-β)) +
        p * β * s ^ (μ + β - 1) * z ^ (-μ - β) * g' (s ^ β * z ^ (-β))) * posStablePDF α z)
      (volume.restrict (Ioi 0)) := by
    have h1 : ContinuousOn (fun z : ℝ ↦ (p * μ * s ^ (μ - 1) * z ^ (-μ)) *
        g (s ^ β * z ^ (-β))) (Ioi 0) :=
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
        Or.inl (mem_Ioi.mp hz).ne')).mul (hg_cont.comp (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
        fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _))
    have h2 : ContinuousOn (fun z : ℝ ↦ (p * β * s ^ (μ + β - 1) * z ^ (-μ - β)) *
        g' (s ^ β * z ^ (-β))) (Ioi 0) :=
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
        Or.inl (mem_Ioi.mp hz).ne')).mul (hg'_cont.comp (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
        fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _))
    exact (((h1.add h2).mul (continuous_posStablePDF α).continuousOn).aestronglyMeasurable
      measurableSet_Ioi).congr
      (.of_forall fun _ ↦ rfl)
  have hq'_le (s z : ℝ) (hs : 0 < s) (hz : 0 < z) :
      ‖(p * μ * s ^ (μ - 1) * z ^ (-μ) * g (s ^ β * z ^ (-β)) +
          p * β * s ^ (μ + β - 1) * z ^ (-μ - β) * g' (s ^ β * z ^ (-β))) * posStablePDF α z‖ ≤
        (p * |μ| * s ^ (μ - 1) * B₂) * (z ^ (-μ) * posStablePDF α z) +
          (p * β * s ^ (μ + β - 1) * B₃) * (z ^ (-μ - β) * posStablePDF α z) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z)]
    have hadd := abs_add_le (p * μ * s ^ (μ - 1) * z ^ (-μ) * g (s ^ β * z ^ (-β)))
      (p * β * s ^ (μ + β - 1) * z ^ (-μ - β) * g' (s ^ β * z ^ (-β)))
    have ht1 : |p * μ * s ^ (μ - 1) * z ^ (-μ) * g (s ^ β * z ^ (-β))| * posStablePDF α z ≤
        (p * |μ| * s ^ (μ - 1) * B₂) * (z ^ (-μ) * posStablePDF α z) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp,
        abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_pos (Real.rpow_pos_of_pos hz _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hg_b _ (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _)))
        (by positivity)) (posStablePDF_nonneg α z)).trans_eq (by ring)
    have ht2 : |p * β * s ^ (μ + β - 1) * z ^ (-μ - β) * g' (s ^ β * z ^ (-β))| *
        posStablePDF α z ≤ (p * β * s ^ (μ + β - 1) * B₃) * (z ^ (-μ - β) * posStablePDF α z) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hβ,
        abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_pos (Real.rpow_pos_of_pos hz _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hg'_b _ (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _)))
        (by positivity)) (posStablePDF_nonneg α z)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hadd (posStablePDF_nonneg α z)).trans
      ((add_mul _ _ _).trans_le (add_le_add ht1 ht2))
  have hq₀_deriv : ∀ s₀ ∈ Ioi (0 : ℝ), HasDerivAt q₀ (q' s₀) s₀ := fun s₀ (hs₀ : 0 < s₀) ↦ by
    let A₁ : ℝ := p * |μ| * max ((s₀ / 2) ^ (μ - 1)) ((3 * s₀ / 2) ^ (μ - 1)) * B₂
    let A₂ : ℝ := p * β * max ((s₀ / 2) ^ (μ + β - 1)) ((3 * s₀ / 2) ^ (μ + β - 1)) * B₃
    have hq₀_int : IntegrableOn (fun z : ℝ ↦
        (p * s₀ ^ μ * z ^ (-μ) * g (s₀ ^ β * z ^ (-β))) * posStablePDF α z) (Ioi 0) :=
      ((h_zμ.const_mul (p * s₀ ^ μ * B₂)).mono' (hq₀_m s₀ hs₀)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp,
            abs_of_pos (Real.rpow_pos_of_pos hs₀ _), abs_of_pos (Real.rpow_pos_of_pos hz _),
            abs_of_nonneg (posStablePDF_nonneg α z)]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hg_b _ (mul_nonneg (Real.rpow_nonneg hs₀.le _) (Real.rpow_nonneg hz.le _)))
            (by positivity)) (posStablePDF_nonneg α z)).trans_eq (by ring)))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s₀ (half_pos hs₀))
      (eventually_of_mem (Metric.ball_mem_nhds s₀ (half_pos hs₀)) fun s hs ↦
        hq₀_m s (by linarith [(hball_mem hs₀ hs).1]))
      hq₀_int (hq'_m s₀ hs₀)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) s hs ↦ by
        have hm := hball_mem hs₀ hs
        refine (hq'_le s z (by linarith [hm.1]) hz).trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_le_max_of_mem_Icc (half_pos hs₀) hm) (by positivity)) hB₂)
            (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_le_max_of_mem_Icc (half_pos hs₀) hm) (by positivity)) hB₃)
            (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)))
      ((h_zμ.const_mul A₁).add (h_zμβ.const_mul A₂))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) s hs ↦ by
        have hsp : 0 < s := by linarith [(hball_mem hs₀ hs).1]
        have hd1 : HasDerivAt (fun u : ℝ ↦ p * u ^ μ * z ^ (-μ))
            (p * μ * s ^ (μ - 1) * z ^ (-μ)) s := by
          have hrp := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hsp.ne')).const_mul p
          exact (hrp.mul_const (z ^ (-μ))).congr_deriv (by ring)
        have hd_arg : HasDerivAt (fun u : ℝ ↦ u ^ β * z ^ (-β))
            (β * s ^ (β - 1) * z ^ (-β)) s :=
          (Real.hasDerivAt_rpow_const (p := β) (Or.inl hsp.ne')).mul_const _
        have hd2 := (hg_deriv _ (mul_nonneg (Real.rpow_nonneg hsp.le _)
          (Real.rpow_nonneg hz.le _))).comp s hd_arg
        refine ((hd1.mul hd2).mul_const (posStablePDF α z)).congr_deriv ?_
        have hs_p : s ^ μ * s ^ (β - 1) = s ^ (μ + β - 1) := by
          rw [← Real.rpow_add hsp]; congr 1; ring
        have hz_p : z ^ (-μ) * z ^ (-β) = z ^ (-μ - β) := by
          rw [← Real.rpow_add hz]; congr 1
        congr 1; dsimp only [Function.comp_apply]
        rw [show (p * μ * s ^ (μ - 1) * z ^ (-μ)) * g (s ^ β * z ^ (-β)) +
            (p * s ^ μ * z ^ (-μ)) * (g' (s ^ β * z ^ (-β)) * (β * s ^ (β - 1) * z ^ (-β))) =
            p * μ * s ^ (μ - 1) * z ^ (-μ) * g (s ^ β * z ^ (-β)) +
            p * β * (s ^ μ * s ^ (β - 1)) * (z ^ (-μ) * z ^ (-β)) *
            g' (s ^ β * z ^ (-β)) by ring, hs_p, hz_p])).2
  have hq_cont : ContinuousOn q (Ioi 0) := fun s₀ (hs₀ : 0 < s₀) ↦
    ((hq₀_deriv s₀ hs₀).continuousAt.congr_of_eventuallyEq
      (hq_eq.eventuallyEq_of_mem (Ioi_mem_nhds hs₀))).continuousWithinAt
  have hq'_cont : ContinuousOn q' (Ioi 0) := fun s₀ (hs₀ : 0 < s₀) ↦ by
    let A₁ : ℝ := p * |μ| * max ((s₀ / 2) ^ (μ - 1)) ((3 * s₀ / 2) ^ (μ - 1)) * B₂
    let A₂ : ℝ := p * β * max ((s₀ / 2) ^ (μ + β - 1)) ((3 * s₀ / 2) ^ (μ + β - 1)) * B₃
    refine (continuousAt_of_dominated
      (bound := fun z ↦ A₁ * (z ^ (-μ) * posStablePDF α z) + A₂ * (z ^ (-μ - β) * posStablePDF α z))
      (x₀ := s₀) (eventually_of_mem (Metric.ball_mem_nhds s₀ (half_pos hs₀)) fun s hs ↦
        hq'_m s (by linarith [(hball_mem hs₀ hs).1]))
      (eventually_of_mem (Metric.ball_mem_nhds s₀ (half_pos hs₀)) fun s hs ↦
        ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          have hm := hball_mem hs₀ hs
          refine (hq'_le s z (by linarith [hm.1]) hz).trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (rpow_le_max_of_mem_Icc (half_pos hs₀) hm) (by positivity)) hB₂)
              (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (rpow_le_max_of_mem_Icc (half_pos hs₀) hm) (by positivity)) hB₃)
              (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)))
      ((h_zμ.const_mul A₁).add (h_zμβ.const_mul A₂))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
        have harg : Tendsto (fun s : ℝ ↦ s ^ β * z ^ (-β)) (𝓝 s₀)
            (𝓝[Ici 0] (s₀ ^ β * z ^ (-β))) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuousAt_id.rpow_const (Or.inl hs₀.ne')).mul_const _)
            (eventually_of_mem (Ioi_mem_nhds hs₀) fun s (hs : 0 < s) ↦
              mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _))
        have h1 : Tendsto (fun s : ℝ ↦ p * μ * s ^ (μ - 1) * z ^ (-μ) * g (s ^ β * z ^ (-β)))
            (𝓝 s₀) (𝓝 (p * μ * s₀ ^ (μ - 1) * z ^ (-μ) * g (s₀ ^ β * z ^ (-β)))) :=
          ((((continuousAt_id.rpow_const (Or.inl hs₀.ne')).const_mul (p * μ)).mul_const
            (z ^ (-μ))).mul ((hg_cont _ (mul_nonneg (Real.rpow_nonneg hs₀.le _)
              (Real.rpow_nonneg hz.le _))).tendsto.comp harg))
        have h2 : Tendsto (fun s : ℝ ↦ p * β * s ^ (μ + β - 1) * z ^ (-μ - β) *
              g' (s ^ β * z ^ (-β)))
            (𝓝 s₀) (𝓝 (p * β * s₀ ^ (μ + β - 1) * z ^ (-μ - β) * g' (s₀ ^ β * z ^ (-β)))) :=
          ((((continuousAt_id.rpow_const (Or.inl hs₀.ne')).const_mul (p * β)).mul_const
            (z ^ (-μ - β))).mul ((hg'_cont _ (mul_nonneg (Real.rpow_nonneg hs₀.le _)
              (Real.rpow_nonneg hz.le _))).tendsto.comp harg))
        exact (h1.add h2).mul_const (posStablePDF α z))).continuousWithinAt
  have hq_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt q (q' s) s := fun s hs ↦
    (hq₀_deriv s hs).congr_of_eventuallyEq (hq_eq.eventuallyEq_of_mem (Ioi_mem_nhds hs))
  let M₁ : ℝ := ∫ z in Ioi (0 : ℝ), z ^ (-μ) * posStablePDF α z
  let M₂ : ℝ := ∫ z in Ioi (0 : ℝ), z ^ (-μ - β) * posStablePDF α z
  have hM₁ : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioi fun z hz ↦
    mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)
  have hM₂ : 0 ≤ M₂ := setIntegral_nonneg measurableSet_Ioi fun z hz ↦
    mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)
  have hq_bd : ∀ s ∈ Ioi (0 : ℝ), |q s| ≤ (p * B₂ * M₁) * s ^ (β - α) := fun s hs ↦ by
    have hm : AEStronglyMeasurable (fun z : ℝ ↦ p * s ^ μ * g (s ^ β * z ^ (-β)))
        (volume.restrict (Ioi 0)) :=
      (ContinuousOn.aestronglyMeasurable (continuousOn_const.mul (hg_cont.comp
        (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
          Or.inl (mem_Ioi.mp hz).ne')) fun z (hz : 0 < z) ↦
          mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _))) measurableSet_Ioi)
    rw [hq_eq hs]
    have hcon : q₀ s = ∫ z in Ioi (0 : ℝ),
        (p * s ^ μ * g (s ^ β * z ^ (-β))) * (z ^ (-μ) * posStablePDF α z) :=
      setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
    rw [hcon]
    refine (abs_integral_mul_rpow_posStablePDF_le (B := p * s ^ μ * B₂) hα0 hα1
      (by dsimp [μ]; linarith) hm fun z (hz : 0 < z) ↦ ?_).trans_eq (by dsimp [M₁, μ]; ring)
    rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hs _)]
    exact mul_le_mul_of_nonneg_left
      (hg_b _ (mul_nonneg (Real.rpow_nonneg hs.le β) (Real.rpow_nonneg hz.le (-β))))
      (mul_nonneg hp.le (Real.rpow_nonneg hs.le _))
  have hq'_bd : ∀ s ∈ Ioi (0 : ℝ), |q' s| ≤
      (p * |μ| * B₂ * M₁) * s ^ (β - α - 1) + (p * β * B₃ * M₂) * s ^ (2 * β - α - 1) :=
    fun s hs ↦ by
      have hm1 : AEStronglyMeasurable
          (fun z : ℝ ↦ p * μ * s ^ (μ - 1) * g (s ^ β * z ^ (-β)))
          (volume.restrict (Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable (continuousOn_const.mul (hg_cont.comp
          (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
            Or.inl (mem_Ioi.mp hz).ne')) fun z (hz : 0 < z) ↦
            mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _))) measurableSet_Ioi
      have hm2 : AEStronglyMeasurable
          (fun z : ℝ ↦ p * β * s ^ (μ + β - 1) * g' (s ^ β * z ^ (-β)))
          (volume.restrict (Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable (continuousOn_const.mul (hg'_cont.comp
          (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
            Or.inl (mem_Ioi.mp hz).ne')) fun z (hz : 0 < z) ↦
            mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _))) measurableSet_Ioi
      have hi1 : IntegrableOn (fun z : ℝ ↦
          (p * μ * s ^ (μ - 1) * g (s ^ β * z ^ (-β))) * (z ^ (-μ) * posStablePDF α z))
          (Ioi 0) :=
        (h_zμ.const_mul (p * |μ| * s ^ (μ - 1) * B₂)).mono'
          (hm1.mul h_zμ.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
            have hnn : 0 ≤ z ^ (-μ) * posStablePDF α z :=
              mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_mul, abs_mul, abs_mul,
              abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hs _)]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hg_b _ (mul_nonneg (Real.rpow_nonneg hs.le β) (Real.rpow_nonneg hz.le (-β))))
              (mul_nonneg (mul_nonneg hp.le (abs_nonneg _)) (Real.rpow_nonneg hs.le _)))
              hnn).trans_eq (by ring))
      have hi2 : IntegrableOn (fun z : ℝ ↦
          (p * β * s ^ (μ + β - 1) * g' (s ^ β * z ^ (-β))) * (z ^ (-μ - β) * posStablePDF α z))
          (Ioi 0) :=
        (h_zμβ.const_mul (p * β * s ^ (μ + β - 1) * B₃)).mono'
          (hm2.mul h_zμβ.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
            have hnn : 0 ≤ z ^ (-μ - β) * posStablePDF α z :=
              mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_mul, abs_mul, abs_mul,
              abs_of_pos hp, abs_of_pos hβ, abs_of_pos (Real.rpow_pos_of_pos hs _)]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hg'_b _ (mul_nonneg (Real.rpow_nonneg hs.le β) (Real.rpow_nonneg hz.le (-β))))
              (mul_nonneg (mul_nonneg hp.le hβ.le) (Real.rpow_nonneg hs.le _)))
              hnn).trans_eq (by ring))
      have hsplit : q' s =
          (∫ z in Ioi (0 : ℝ), (p * μ * s ^ (μ - 1) * g (s ^ β * z ^ (-β))) *
            (z ^ (-μ) * posStablePDF α z)) +
          (∫ z in Ioi (0 : ℝ), (p * β * s ^ (μ + β - 1) * g' (s ^ β * z ^ (-β))) *
            (z ^ (-μ - β) * posStablePDF α z)) := by
        rw [← integral_add hi1 hi2]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
      have hb1 : |∫ z in Ioi (0 : ℝ), (p * μ * s ^ (μ - 1) * g (s ^ β * z ^ (-β))) *
            (z ^ (-μ) * posStablePDF α z)| ≤
          (p * |μ| * B₂ * M₁) * s ^ (β - α - 1) := by
        refine (abs_integral_mul_rpow_posStablePDF_le (B := p * |μ| * s ^ (μ - 1) * B₂)
          hα0 hα1 (by dsimp [μ]; linarith) hm1 fun z (hz : 0 < z) ↦ ?_).trans_eq
          (by dsimp [M₁, μ]; ring)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hs _)]
        exact mul_le_mul_of_nonneg_left
          (hg_b _ (mul_nonneg (Real.rpow_nonneg hs.le β) (Real.rpow_nonneg hz.le (-β))))
          (mul_nonneg (mul_nonneg hp.le (abs_nonneg _)) (Real.rpow_nonneg hs.le _))
      have hb2 : |∫ z in Ioi (0 : ℝ), (p * β * s ^ (μ + β - 1) * g' (s ^ β * z ^ (-β))) *
            (z ^ (-μ - β) * posStablePDF α z)| ≤
          (p * β * B₃ * M₂) * s ^ (2 * β - α - 1) := by
        refine (abs_integral_mul_rpow_posStablePDF_le (B := p * β * s ^ (μ + β - 1) * B₃)
          hα0 hα1 (by dsimp [μ]; linarith) hm2 fun z (hz : 0 < z) ↦ ?_).trans_eq
          (by rw [show μ + β - 1 = 2 * β - α - 1 by dsimp [μ]; ring]; dsimp [M₂]; ring)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hβ,
          abs_of_pos (Real.rpow_pos_of_pos hs _)]
        exact mul_le_mul_of_nonneg_left
          (hg'_b _ (mul_nonneg (Real.rpow_nonneg hs.le β) (Real.rpow_nonneg hz.le (-β))))
          (mul_nonneg (mul_nonneg hp.le hβ.le) (Real.rpow_nonneg hs.le _))
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  obtain ⟨hI_diff, hD_cont, hD_int, hI_tend⟩ := riemannLiouvilleDeriv_of_Ioi_beta_bounds hα0 hα1
    hβ (by positivity) (by positivity) (by positivity) hq_cont hq'_cont hq_deriv hq_bd hq'_bd
  refine ⟨hW_diff, hI_diff, fpe_section4_repaired hα0 hα1 hβ one_pos hf₁_cont
    (fun τ hτ ↦ hasDerivAt_shiftedFreeParentPDF hτ₀ (Real.rpow_nonneg hτ.le p) x)
    hf₁_int hh_meas hh_int hW_tend hW_diff hW'_cont hW'_int hD_cont hI_diff hI_tend hD_int⟩

/-- Temporal differentiability on `(0, ∞)` of `subordinatedPDF (shiftedFreeParentPDF τ₀)
(section4PDF α β) x`. -/
theorem differentiableOn_subordinated_shiftedFreeParentPDF_section4 {α β τ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ₀ : 0 < τ₀) (x : ℝ) :
    DifferentiableOn ℝ (subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β) x) (Ioi 0) :=
  (shiftedFreeParentPDF_section4_bundle hα0 hα1 hβ hτ₀ x).1

/-- Temporal differentiability on `(0, ∞)` of the Riemann–Liouville integral appearing in the
repaired Section 4 FPE for `shiftedFreeParentPDF τ₀`. -/
theorem differentiableOn_riemannLiouvilleIntegral_shiftedFreeParentPDF_section4 {α β τ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ₀ : 0 < τ₀) (x : ℝ) :
    DifferentiableOn ℝ (riemannLiouvilleIntegral α 0 (fun s ↦ ∫ τ in Ioi 0,
      (fokkerPlanck1D 0 (fun y ↦ scaledParentPDF α β (shiftedFreeParentPDF τ₀) y τ) x *
        section4Multiplier α β τ) * section2PDF α τ s)) (Ioi 0) :=
  (shiftedFreeParentPDF_section4_bundle hα0 hα1 hβ hτ₀ x).2.1

/-- Global non-vacuity witness for `fpe_section4_repaired` on `shiftedFreeParentPDF τ₀`
(`F = 0`), valid for every `0 < α < 1`, `0 < β`, `0 < τ₀`, `x : ℝ`, and `t > 0`. -/
theorem fpe_section4_repaired_shiftedFreeParentPDF {α β τ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hτ₀ : 0 < τ₀) (x : ℝ) :
    let W := subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α β)
    let f₁ := scaledParentPDF α β (shiftedFreeParentPDF τ₀)
    let q := fun s ↦ ∫ τ in Ioi 0,
      (fokkerPlanck1D 0 (fun y ↦ f₁ y τ) x * section4Multiplier α β τ) * section2PDF α τ s
    ∀ t ∈ Ioi (0 : ℝ), deriv (W x) t = riemannLiouvilleDeriv (1 - α) 0 q t :=
  (shiftedFreeParentPDF_section4_bundle hα0 hα1 hβ hτ₀ x).2.2

/-- Specialization of `fpe_section4_repaired_shiftedFreeParentPDF` at `β = α`: the repaired
Section 4 equation agrees identically with Section 2 (`fpe_section2_shiftedFreeParentPDF`). -/
theorem fpe_section4_repaired_self_shiftedFreeParentPDF {α τ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ₀ : 0 < τ₀) (x : ℝ) :
    let W₄ := subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α α)
    let W₂ := subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α)
    ∀ t ∈ Ioi (0 : ℝ), W₄ x t = W₂ x t ∧
      deriv (W₄ x) t =
        riemannLiouvilleDeriv (1 - α) 0 (fun s ↦ fokkerPlanck1D 0 (fun y ↦ W₂ y s) x) t := by
  intro W₄ W₂ t ht
  have hW_eq : ∀ y s, W₄ y s = W₂ y s := fun y s ↦ by
    change subordinatedPDF (shiftedFreeParentPDF τ₀) (section4PDF α α) y s =
      subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α) y s
    rw [subordinatedPDF_section4_eq_section2_scaled hα0 hα0 _ y s,
      subordinatedPDF_apply, subordinatedPDF_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
      rw [scaledParentPDF_apply, div_self hα0.ne', Real.rpow_one]
  refine ⟨hW_eq x t, ?_⟩
  rw [show deriv (W₄ x) t = deriv (W₂ x) t from by congr 1; exact funext (hW_eq x)]
  exact fpe_section2_shiftedFreeParentPDF hα0 hα1 hτ₀ x t ht

end Papers.arxiv_1411_3488
