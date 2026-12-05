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

public import Papers.arxiv_1411_3488.ParentProcess
public import Papers.arxiv_1411_3488.Subordinator

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Inverse Alpha-Stable Subordination and Time-Fractional Fokker–Planck Equation (Section 2)

Formalization of Section 2 (Eqs. (6)–(17)) of Shi, Yu, Huang, Mao, and Xiao (`arXiv:1411.3488v1`):
- The inverse $\alpha$-stable subordinator $s(t) = t^\alpha Z^{-\alpha}$ ($0 < \alpha < 1$), its
  tail probability (Eq. (8)), probability density $g(\tau, t)$ (Eq. (9)), Laplace transform
  $\widetilde{g}(\tau, u) = u^{\alpha - 1} e^{-u^\alpha \tau}$ (Eq. (12)), and the initial limit
  $W(x, t) \to f(x, 0)$ as $t \to 0^+$.
- Laplace-space subordination (Eq. (13)), parent FPE Laplace transform (Eq. (14)), and the
  four-step Laplace-space chain (Eq. (15)).
- The time-fractional Fokker–Planck equation
  $\partial_t W = {}_0 D_t^{1-\alpha} L_{\mathrm{FP}} W$ (Eqs. (16)–(17)) via Lerch's uniqueness
  theorem. (Non-vacuity witness and MSD Eq. (18) live in `InverseStableMSD.lean`.)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set LaplaceTransform TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_1411_3488

/-! ### Part 1: Section 2 Subordinator, PDF, Laplace Transform, and Limit (Eqs. (8)–(12)) -/

/-- Inverse $\alpha$-stable subordinator $s(t) = t^\alpha Z^{-\alpha}$ of Section 2. -/
def section2SubordinatorRV (α t ω : ℝ) : ℝ := powerSubordinatorRV α α t ω

/-- Pointwise equivalence between `section2SubordinatorRV` and `powerSubordinatorRV`. -/
theorem section2SubordinatorRV_eq (α t ω : ℝ) :
    section2SubordinatorRV α t ω = powerSubordinatorRV α α t ω := by
  rw [section2SubordinatorRV]

/-- Pointwise evaluation of `section2SubordinatorRV`. -/
@[simp]
theorem section2SubordinatorRV_apply (α t ω : ℝ) :
    section2SubordinatorRV α t ω = t ^ α * ω ^ (-α) := by
  rw [section2SubordinatorRV, powerSubordinatorRV_apply]

/-- Definitional unfolding of `section2SubordinatorRV`. -/
theorem section2SubordinatorRV_def :
    section2SubordinatorRV = fun α t ω ↦ powerSubordinatorRV α α t ω :=
  funext fun α ↦ funext fun t ↦ funext (section2SubordinatorRV_eq α t)

/-- Probability density $g(\tau, t)$ of the Section 2 subordinator $s(t) = t^\alpha Z^{-\alpha}$
(Eq. (9)). -/
def section2PDF (α τ t : ℝ) : ℝ := powerSubordinatorPDF α α α τ t

/-- Pointwise evaluation of `section2PDF`. -/
@[simp]
theorem section2PDF_apply (α τ t : ℝ) :
    section2PDF α τ t = powerSubordinatorPDF α α α τ t := by
  rw [section2PDF]

/-- Definitional unfolding of `section2PDF`. -/
theorem section2PDF_def :
    section2PDF = fun α τ t ↦ powerSubordinatorPDF α α α τ t :=
  funext fun α ↦ funext fun τ ↦ funext (section2PDF_apply α τ)

/-- Nonnegativity of `section2PDF` for `0 ≤ α`. -/
theorem section2PDF_nonneg {α τ t : ℝ} (hα : 0 ≤ α) : 0 ≤ section2PDF α τ t := by
  rw [section2PDF_apply]; exact powerSubordinatorPDF_nonneg hα

/-- Tail probability formula for $s(t) = t^\alpha Z^{-\alpha}$ (Eq. (8)). -/
theorem posStableMeasure_section2SubordinatorRV_le {α t τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hτ : 0 < τ) :
    (posStableMeasure α).real {ω | 0 < ω ∧ section2SubordinatorRV α t ω ≤ τ} =
      ∫ z in Ioi (t / τ ^ (1 / α)), posStablePDF α z := by
  simpa only [section2SubordinatorRV_eq, div_self hα0.ne', Real.rpow_one] using
    posStableMeasure_powerSubordinatorRV_le (a := α) hα0 hα1 hα0 ht hτ

/-- Explicit formula for `section2PDF α τ t` on `τ > 0`, `t > 0` (Eq. (9)). -/
theorem section2PDF_eq_of_pos {α τ t : ℝ} (hα : 0 < α) (hτ : 0 < τ) (ht : 0 < t) :
    section2PDF α τ t =
      (1 / α) * (t / τ ^ (1 + 1 / α)) * posStablePDF α (t / τ ^ (1 / α)) := by
  rw [section2PDF_apply, powerSubordinatorPDF_of_pos hτ ht, div_self hα.ne', Real.rpow_one,
    one_div]

/-- Cumulative distribution integral of `section2PDF α · t` on `(0, τ]` (Eqs. (8)–(9)). -/
theorem integral_section2PDF_Ioc_eq_cdf {α t τ : ℝ} (hα : 0 < α) (ht : 0 < t) (hτ : 0 < τ) :
    ∫ τ' in Ioc 0 τ, section2PDF α τ' t = ∫ z in Ioi (t / τ ^ (1 / α)), posStablePDF α z := by
  simpa only [section2PDF_apply, div_self hα.ne', Real.rpow_one] using
    integral_powerSubordinatorPDF_Ioc_eq_cdf (α := α) (a := α) hα ht hτ

/-- Measurability of `τ ↦ section2PDF α τ t`. -/
@[fun_prop]
theorem measurable_section2PDF_left (α t : ℝ) : Measurable (fun τ ↦ section2PDF α τ t) := by
  simpa only [section2PDF_apply] using measurable_powerSubordinatorPDF_left α α α t

/-- Integrability of `τ ↦ section2PDF α τ t` on `(0, ∞)` for `0 < α`, `0 < t`. -/
theorem integrableOn_section2PDF {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun τ ↦ section2PDF α τ t) (Ioi 0) := by
  simpa only [section2PDF_apply] using integrableOn_powerSubordinatorPDF (α := α) (a := α) hα ht

/-- Normalization of `section2PDF α · t` as a probability density on `(0, ∞)`. -/
theorem integral_section2PDF_eq_one {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ τ in Ioi 0, section2PDF α τ t = 1 := by
  simpa only [section2PDF_apply] using
    integral_powerSubordinatorPDF_eq_one (α := α) (a := α) hα0 hα1 hα0 ht

/-- Complex Laplace integrability of `section2PDF α τ` on `(0, ∞)` for `0 < w.re`. -/
theorem integrableOn_cexp_neg_mul_section2PDF {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) {w : ℂ}
    (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (section2PDF α τ t : ℂ))
      (Ioi (0 : ℝ)) := by
  simpa only [section2PDF_apply] using
    integrableOn_cexp_neg_mul_powerSubordinatorPDF_diag (α := α) hα hτ hw

/-- Real Laplace integrability of `section2PDF α τ` on `(0, ∞)` for `0 < u`. -/
theorem integrableOn_exp_neg_mul_section2PDF {α τ u : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    (hu : 0 < u) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) * section2PDF α τ t) (Ioi 0) := by
  simpa only [section2PDF_apply] using
    integrableOn_exp_neg_mul_powerSubordinatorPDF_diag (α := α) hα hτ hu

/-- Complex half-plane Laplace transform of `section2PDF α τ` for `0 < w.re`. -/
theorem laplaceTransform_section2PDF {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ)
    {w : ℂ} (hw : 0 < w.re) :
    laplaceTransform (section2PDF α τ) w =
      w ^ ((α - 1 : ℝ) : ℂ) * Complex.exp (-w ^ (α : ℂ) * (τ : ℂ)) := by
  rw [section2PDF_def]
  simpa only [div_self hα0.ne', sub_self, Real.rpow_zero, Real.rpow_one,
    Complex.ofReal_one, mul_one, one_mul] using
    laplaceTransform_powerSubordinatorPDF_diag hα0 hα1 hα0 hτ hw

/-- Real Laplace transform of `section2PDF α τ` (Eq. (12)):
$\widetilde{g}(\tau, u) = u^{\alpha - 1} \exp(-u^\alpha \tau)$. -/
theorem realLaplaceTransform_section2PDF {α τ u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ)
    (hu : 0 < u) :
    realLaplaceTransform (section2PDF α τ) u = u ^ (α - 1) * Real.exp (-u ^ α * τ) := by
  rw [section2PDF_def]
  simpa only [div_self hα0.ne', sub_self, Real.rpow_zero, Real.rpow_one,
    one_mul] using realLaplaceTransform_powerSubordinatorPDF_diag hα0 hα1 hα0 hτ hu

/-- Right-hand limit $W(x, t) \to f(x, 0)$ as $t \to 0^+$ when $f(x, \cdot)$ is continuous
and bounded on $[0, \infty)$. -/
theorem tendsto_subordinatedPDF_section2_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → ℝ → ℝ} {x : ℝ} (hf_cont : ContinuousOn (f x) (Ici 0))
    (hf_bdd : ∃ C, ∀ τ ∈ Ici (0 : ℝ), |f x τ| ≤ C) :
    Tendsto (subordinatedPDF f (section2PDF α) x) (𝓝[>] 0) (𝓝 (f x 0)) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hlim : Tendsto (fun t : ℝ ↦ ∫ z in Ioi (0 : ℝ), f x (t ^ α * z ^ (-α)) * posStablePDF α z)
      (𝓝[>] 0) (𝓝 (∫ z in Ioi (0 : ℝ), f x 0 * posStablePDF α z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ C * posStablePDF α z)
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
      ((integrable_posStablePDF α).integrableOn.const_mul C) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (hf_cont.comp (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
        fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
          (Real.rpow_nonneg hz.le _)).mul (continuous_posStablePDF α).continuousOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z)]
      exact mul_le_mul_of_nonneg_right
        (hC _ (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _)))
        (posStablePDF_nonneg α z)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have harg : Tendsto (fun t : ℝ ↦ t ^ α * z ^ (-α)) (𝓝[>] 0) (𝓝[Ici 0] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
            mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _))
        simpa [Real.zero_rpow hα0.ne'] using
          (((continuousAt_id.rpow_const (Or.inr hα0.le)).tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const (z ^ (-α)))
      exact ((hf_cont 0 le_rfl).tendsto.comp harg).mul_const (posStablePDF α z)
  have hrhs : ∫ z in Ioi (0 : ℝ), f x 0 * posStablePDF α z = f x 0 := by
    rw [integral_const_mul, integral_posStablePDF_eq_one hα0 hα1, mul_one]
  rw [hrhs] at hlim
  refine hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  rw [subordinatedPDF_apply, section2PDF_def]
  exact (integral_mul_powerSubordinatorPDF_eq hα0 ht (f x)).symm

/-! ### Part 2: Laplace-Space Fubini and Subordinated FPE Chain (Eqs. (13)–(15)) -/

/-- Joint measurability of `p ↦ section2PDF α p.1 p.2` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_section2PDF (α : ℝ) : Measurable (fun p : ℝ × ℝ ↦ section2PDF α p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ section2PDF α p.1 p.2) = (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
      (fun p : ℝ × ℝ ↦ (α⁻¹ * (p.2 ^ (α / α) / p.1 ^ (1 + 1 / α))) *
        posStablePDF α (p.2 ^ (α / α) / p.1 ^ (1 / α))) := by
    ext ⟨τ, t⟩
    by_cases h : 0 < τ ∧ 0 < t
    · simp [mem_prod, mem_Ioi, h, section2PDF_apply]
    · simp only [mem_prod, mem_Ioi, h, not_false_eq_true, indicator_of_notMem]
      rcases not_and_or.mp h with hτ | ht <;> simp [not_lt.mp ‹_›]
  rw [heq]
  exact (by fun_prop : Measurable _).indicator (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma integrable_prod_exp_neg_mul_section2PDF {α u : ℝ} {h : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hu : 0 < u) (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_int : IntegrableOn (fun τ ↦ Real.exp (-u ^ α * τ) * h τ) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-u * p.2) * (h p.1 * section2PDF α p.1 p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hK_m : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.exp (-u * p.2) * (h p.1 * section2PDF α p.1 p.2))
      (μ₀.prod μ₀) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-u * p.2)).aestronglyMeasurable).mul
      (hh_meas.comp_fst.mul (measurable_section2PDF α).aestronglyMeasurable)
  refine (integrable_prod_iff hK_m).mpr ⟨ae_restrict_of_forall_mem measurableSet_Ioi
      fun τ (hτ : 0 < τ) ↦ ?_, ?_⟩
  · exact ((integrableOn_exp_neg_mul_section2PDF hα0 hτ hu).const_mul (h τ)).congr
      (.of_forall fun t ↦ by ring)
  · have hbound : Integrable (fun τ ↦ u ^ (α - 1) * (Real.exp (-u ^ α * τ) * |h τ|)) μ₀ := by
      refine (hh_int.norm.const_mul (u ^ (α - 1))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine hbound.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hnorm : (fun t ↦ ‖Real.exp (-u * t) * (h τ * section2PDF α τ t)‖) =
        fun t ↦ |h τ| * (Real.exp (-u * t) * section2PDF α τ t) := by
      ext t
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (section2PDF_nonneg hα0.le)]
      ring
    rw [hnorm, integral_const_mul, ← realLaplaceTransform_def,
      realLaplaceTransform_section2PDF hα0 hα1 hτ hu]
    ring

/-- Exponential-weighted half-line integrability of $t \mapsto \int_0^\infty h(\tau) g(\tau, t)\,
\mathrm{d}\tau$ at rate $u > 0$ when $\tau \mapsto e^{-u^\alpha \tau} h(\tau)$ is integrable. -/
theorem integrableOn_exp_neg_mul_subordinated_section2 {α u : ℝ} {h : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hu : 0 < u) (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_int : IntegrableOn (fun τ ↦ Real.exp (-u ^ α * τ) * h τ) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) * ∫ τ in Ioi 0, h τ * section2PDF α τ t)
      (Ioi 0) := by
  refine (integrable_prod_exp_neg_mul_section2PDF hα0 hα1 hu hh_meas hh_int
    ).integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [← integral_const_mul]

/-- General Fubini Laplace-transform identity for `section2PDF` (Eq. (13)). -/
theorem realLaplaceTransform_integral_mul_section2PDF {α u : ℝ} {h : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hu : 0 < u) (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hh_int : IntegrableOn (fun τ ↦ Real.exp (-u ^ α * τ) * h τ) (Ioi 0)) :
    realLaplaceTransform (fun t ↦ ∫ τ in Ioi 0, h τ * section2PDF α τ t) u =
      u ^ (α - 1) * realLaplaceTransform h (u ^ α) := by
  have hprod := integrable_prod_exp_neg_mul_section2PDF hα0 hα1 hu hh_meas hh_int
  rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_const_mul]
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * ∫ τ in Ioi 0, h τ * section2PDF α τ t
      = ∫ t in Ioi (0 : ℝ), ∫ τ in Ioi 0,
          Real.exp (-u * t) * (h τ * section2PDF α τ t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (integral_const_mul _ _).symm
    _ = ∫ τ in Ioi (0 : ℝ), ∫ t in Ioi 0,
          Real.exp (-u * t) * (h τ * section2PDF α τ t) :=
        (integral_integral_swap hprod).symm
    _ = ∫ τ in Ioi (0 : ℝ), h τ * (u ^ (α - 1) * Real.exp (-u ^ α * τ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
        calc ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * (h τ * section2PDF α τ t)
            = h τ * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * section2PDF α τ t := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
          _ = h τ * (u ^ (α - 1) * Real.exp (-u ^ α * τ)) := by
              rw [← realLaplaceTransform_def, realLaplaceTransform_section2PDF hα0 hα1 hτ hu]
    _ = ∫ τ in Ioi (0 : ℝ), u ^ (α - 1) * (Real.exp (-u ^ α * τ) * h τ) :=
        setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring

/-- Laplace-transform integrability of `subordinatedPDF f (section2PDF α) x` at `u > 0`. -/
theorem integrableOn_exp_neg_mul_subordinatedPDF_section2 {α u : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u)
    (hf_meas : AEStronglyMeasurable (f x) (volume.restrict (Ioi 0)))
    (hf_int : IntegrableOn (fun τ ↦ Real.exp (-u ^ α * τ) * f x τ) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) * subordinatedPDF f (section2PDF α) x t)
      (Ioi 0) := by
  simpa only [subordinatedPDF_def] using
    integrableOn_exp_neg_mul_subordinated_section2 hα0 hα1 hu hf_meas hf_int

/-- Laplace transform of the Section 2 subordinated PDF (Eq. (13)):
$\widetilde{W}(x, u) = u^{\alpha - 1} \widetilde{f}(x, u^\alpha)$. -/
theorem realLaplaceTransform_subordinatedPDF_section2 {α u : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u)
    (hf_meas : AEStronglyMeasurable (f x) (volume.restrict (Ioi 0)))
    (hf_int : IntegrableOn (fun τ ↦ Real.exp (-u ^ α * τ) * f x τ) (Ioi 0)) :
    realLaplaceTransform (subordinatedPDF f (section2PDF α) x) u =
      u ^ (α - 1) * realLaplaceTransform (f x) (u ^ α) := by
  simpa only [subordinatedPDF_def] using
    realLaplaceTransform_integral_mul_section2PDF hα0 hα1 hu hf_meas hf_int

private lemma integrableOn_exp_neg_mul_fokkerPlanck1D {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {v x : ℝ}
    {b₁ b₂ : ℝ → ℝ} (hf_i : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * f x τ) (Ioi 0))
    (hf₁_m : AEStronglyMeasurable (fun τ ↦ deriv (fun z ↦ f z τ) x) (volume.restrict (Ioi 0)))
    (hf₂_m : AEStronglyMeasurable (fun τ ↦ deriv (deriv (fun z ↦ f z τ)) x)
      (volume.restrict (Ioi 0)))
    (hf₁_d : ∀ τ ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun z ↦ f z τ) x)
    (hb₁_i : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * b₁ τ) (Ioi 0))
    (hb₁_le : ∀ τ ∈ Ioi (0 : ℝ), |deriv (fun z ↦ f z τ) x| ≤ b₁ τ)
    (hb₂_i : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * b₂ τ) (Ioi 0))
    (hb₂_le : ∀ τ ∈ Ioi (0 : ℝ), |deriv (deriv (fun z ↦ f z τ)) x| ≤ b₂ τ)
    (hF : DifferentiableAt ℝ F x) :
    IntegrableOn (fun τ ↦ Real.exp (-v * τ) * fokkerPlanck1D F (fun y ↦ f y τ) x) (Ioi 0) := by
  have h1 : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * deriv (fun z ↦ f z τ) x) (Ioi 0) := by
    refine hb₁_i.norm.mono' ((by fun_prop : Continuous fun τ ↦
      Real.exp (-v * τ)).aestronglyMeasurable.mul hf₁_m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((hb₁_le τ hτ).trans (le_abs_self _)) (Real.exp_pos _).le
  have h2 : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * deriv (deriv (fun z ↦ f z τ)) x)
      (Ioi 0) := by
    refine hb₂_i.norm.mono' ((by fun_prop : Continuous fun τ ↦
      Real.exp (-v * τ)).aestronglyMeasurable.mul hf₂_m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((hb₂_le τ hτ).trans (le_abs_self _)) (Real.exp_pos _).le
  refine (((hf_i.const_mul (-deriv F x)).add (h1.const_mul (-F x))).add h2).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [fokkerPlanck1D_apply, (hF.hasDerivAt.fun_mul (hf₁_d τ hτ).hasDerivAt).deriv]
  ring

private lemma integrableOn_exp_neg_mul_of_ball {f : ℝ → ℝ → ℝ} {v x r : ℝ} {b₁ : ℝ → ℝ}
    (hr : 0 < r)
    (hf_m : ∀ y ∈ Metric.ball x r, AEStronglyMeasurable (f y) (volume.restrict (Ioi 0)))
    (hf_i : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * f x τ) (Ioi 0))
    (hf₁_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ (fun z ↦ f z τ) y)
    (hb₁_i : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * b₁ τ) (Ioi 0))
    (hb₁_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ Metric.ball x r, |deriv (fun z ↦ f z τ) y| ≤ b₁ τ) :
    ∀ y ∈ Metric.ball x r, IntegrableOn (fun τ ↦ Real.exp (-v * τ) * f y τ) (Ioi 0) := by
  intro y hy
  have hx_B : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  refine (hf_i.norm.add (hb₁_i.const_mul r)).mono' ((by fun_prop : Continuous fun τ ↦
    Real.exp (-v * τ)).aestronglyMeasurable.mul (hf_m y hy)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hmvt := ((convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ hf₁_d τ hτ z hz) (fun z hz ↦ hb₁_le τ hτ z hz) hx_B hy).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le
        ((abs_nonneg _).trans (hb₁_le τ hτ x hx_B)))
  have hle : |f y τ| ≤ |f x τ| + b₁ τ * r := by
    have htr : |f y τ| ≤ |f x τ| + |f y τ - f x τ| :=
      norm_le_norm_add_norm_sub' (f y τ) (f x τ)
    rw [Real.norm_eq_abs] at hmvt
    linarith
  rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq (by ring)

/-- Laplace-space parent Fokker–Planck equation (Eq. (14)):
$v \widetilde{f}(x, v) - f(x, 0) = L_{\mathrm{FP}} \widetilde{f}(x, v)$. -/
theorem realLaplaceTransform_parent_fpe {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {v x : ℝ} {s₀ : Set ℝ}
    {b₁ b₂ : ℝ → ℝ} (hs₀ : s₀ ∈ 𝓝 x) (hF : DifferentiableAt ℝ F x)
    (hf_cont : ContinuousOn (f x) (Ici 0))
    (hf_fpe : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (f x) (fokkerPlanck1D F (fun y ↦ f y τ) x) τ)
    (hf_m : ∀ y ∈ s₀, AEStronglyMeasurable (f y) (volume.restrict (Ioi 0)))
    (hf_i : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * f x τ) (Ioi 0))
    (hf₁_m : ∀ y ∈ s₀, AEStronglyMeasurable (fun τ ↦ deriv (fun z ↦ f z τ) y)
      (volume.restrict (Ioi 0)))
    (hf₂_m : AEStronglyMeasurable (fun τ ↦ deriv (deriv (fun z ↦ f z τ)) x)
      (volume.restrict (Ioi 0)))
    (hf₁_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ f z τ) y)
    (hf₂_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ f w τ) z) y)
    (hb₁_i : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * b₁ τ) (Ioi 0))
    (hb₁_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, |deriv (fun z ↦ f z τ) y| ≤ b₁ τ)
    (hb₂_i : IntegrableOn (fun τ ↦ Real.exp (-v * τ) * b₂ τ) (Ioi 0))
    (hb₂_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, |deriv (deriv (fun z ↦ f z τ)) y| ≤ b₂ τ) :
    v * realLaplaceTransform (f x) v - f x 0 =
      fokkerPlanck1D F (fun y ↦ realLaplaceTransform (f y) v) x := by
  have hx0 : x ∈ s₀ := mem_of_mem_nhds hs₀
  have hfp_int := integrableOn_exp_neg_mul_fokkerPlanck1D hf_i (hf₁_m x hx0) hf₂_m
    (fun τ hτ ↦ hf₁_d τ hτ x hx0) hb₁_i (fun τ hτ ↦ hb₁_le τ hτ x hx0) hb₂_i
    (fun τ hτ ↦ hb₂_le τ hτ x hx0) hF
  rw [← realLaplaceTransform_deriv hf_cont hf_fpe hf_i hfp_int,
    ← realLaplaceTransform_fokkerPlanck1D hs₀ hF hf_m hf_i hf₁_m hf₂_m hf₁_d hf₂_d hb₁_i hb₁_le
      hb₂_i hb₂_le]

/-- Four-link Laplace-space chain for Section 2 (Eq. (15)):
$u \widetilde{W}(x, u) - f(x, 0) = u^\alpha \widetilde{f}(x, u^\alpha) - f(x, 0)
= L_{\mathrm{FP}} \widetilde{f}(x, u^\alpha) = u^{1-\alpha} L_{\mathrm{FP}} \widetilde{W}(x, u)
= u^{1-\alpha} \widetilde{L_{\mathrm{FP}} W}(x, u)$. -/
theorem realLaplaceTransform_section2_fpe_chain {α u : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    {s₀ : Set ℝ} {b₁ b₂ c₁ c₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u)
    (hs₀ : s₀ ∈ 𝓝 x) (hF : DifferentiableAt ℝ F x)
    (hf_cont : ContinuousOn (f x) (Ici 0))
    (hf_fpe : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (f x) (fokkerPlanck1D F (fun y ↦ f y τ) x) τ)
    (hf_m : ∀ y ∈ s₀, AEStronglyMeasurable (f y) (volume.restrict (Ioi 0)))
    (hf_i : IntegrableOn (fun τ ↦ Real.exp (-u ^ α * τ) * f x τ) (Ioi 0))
    (hf₁_m : ∀ y ∈ s₀, AEStronglyMeasurable (fun τ ↦ deriv (fun z ↦ f z τ) y)
      (volume.restrict (Ioi 0)))
    (hf₂_m : AEStronglyMeasurable (fun τ ↦ deriv (deriv (fun z ↦ f z τ)) x)
      (volume.restrict (Ioi 0)))
    (hf₁_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ f z τ) y)
    (hf₂_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ f w τ) z) y)
    (hb₁_i : IntegrableOn (fun τ ↦ Real.exp (-u ^ α * τ) * b₁ τ) (Ioi 0))
    (hb₁_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, |deriv (fun z ↦ f z τ) y| ≤ b₁ τ)
    (hb₂_i : IntegrableOn (fun τ ↦ Real.exp (-u ^ α * τ) * b₂ τ) (Ioi 0))
    (hb₂_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, |deriv (deriv (fun z ↦ f z τ)) y| ≤ b₂ τ)
    (hW_m : ∀ y ∈ s₀, AEStronglyMeasurable (subordinatedPDF f (section2PDF α) y)
      (volume.restrict (Ioi 0)))
    (hW₁_m : ∀ y ∈ s₀, AEStronglyMeasurable
      (fun t ↦ deriv (fun z ↦ subordinatedPDF f (section2PDF α) z t) y)
      (volume.restrict (Ioi 0)))
    (hW₂_m : AEStronglyMeasurable
      (fun t ↦ deriv (deriv (fun z ↦ subordinatedPDF f (section2PDF α) z t)) x)
      (volume.restrict (Ioi 0)))
    (hW₁_d : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ s₀,
      DifferentiableAt ℝ (fun z ↦ subordinatedPDF f (section2PDF α) z t) y)
    (hW₂_d : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ
      (fun z ↦ deriv (fun w ↦ subordinatedPDF f (section2PDF α) w t) z) y)
    (hc₁_i : IntegrableOn (fun t ↦ Real.exp (-u * t) * c₁ t) (Ioi 0))
    (hc₁_le : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ s₀,
      |deriv (fun z ↦ subordinatedPDF f (section2PDF α) z t) y| ≤ c₁ t)
    (hc₂_i : IntegrableOn (fun t ↦ Real.exp (-u * t) * c₂ t) (Ioi 0))
    (hc₂_le : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ s₀,
      |deriv (deriv (fun z ↦ subordinatedPDF f (section2PDF α) z t)) y| ≤ c₂ t) :
    let W := subordinatedPDF f (section2PDF α)
    u * realLaplaceTransform (W x) u - f x 0 =
        u ^ α * realLaplaceTransform (f x) (u ^ α) - f x 0 ∧
      u ^ α * realLaplaceTransform (f x) (u ^ α) - f x 0 =
        fokkerPlanck1D F (fun y ↦ realLaplaceTransform (f y) (u ^ α)) x ∧
      fokkerPlanck1D F (fun y ↦ realLaplaceTransform (f y) (u ^ α)) x =
        u ^ (1 - α) * fokkerPlanck1D F (fun y ↦ realLaplaceTransform (W y) u) x ∧
      u ^ (1 - α) * fokkerPlanck1D F (fun y ↦ realLaplaceTransform (W y) u) x =
        u ^ (1 - α) * realLaplaceTransform (fun t ↦ fokkerPlanck1D F (fun y ↦ W y t) x) u := by
  intro W
  have hx0 : x ∈ s₀ := mem_of_mem_nhds hs₀
  have h1 : u * realLaplaceTransform (W x) u - f x 0 =
      u ^ α * realLaplaceTransform (f x) (u ^ α) - f x 0 := by
    rw [realLaplaceTransform_subordinatedPDF_section2 hα0 hα1 hu (hf_m x hx0) hf_i, ← mul_assoc]
    congr 2; nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu]; ring_nf
  have h2 : u ^ α * realLaplaceTransform (f x) (u ^ α) - f x 0 =
      fokkerPlanck1D F (fun y ↦ realLaplaceTransform (f y) (u ^ α)) x :=
    realLaplaceTransform_parent_fpe hs₀ hF hf_cont hf_fpe hf_m hf_i hf₁_m hf₂_m hf₁_d hf₂_d hb₁_i
      hb₁_le hb₂_i hb₂_le
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs₀
  have hf_ball_int := integrableOn_exp_neg_mul_of_ball hr (fun y hy ↦ hf_m y (hball hy)) hf_i
    (fun τ hτ y hy ↦ hf₁_d τ hτ y (hball hy)) hb₁_i (fun τ hτ y hy ↦ hb₁_le τ hτ y (hball hy))
  have h3 : fokkerPlanck1D F (fun y ↦ realLaplaceTransform (f y) (u ^ α)) x =
      u ^ (1 - α) * fokkerPlanck1D F (fun y ↦ realLaplaceTransform (W y) u) x := by
    have hev : (fun y ↦ realLaplaceTransform (f y) (u ^ α)) =ᶠ[𝓝 x]
        fun y ↦ u ^ (1 - α) * realLaplaceTransform (W y) u := by
      refine eventually_of_mem (Metric.ball_mem_nhds x hr) fun y hy ↦ ?_
      dsimp only
      rw [show W y = subordinatedPDF f (section2PDF α) y from rfl,
        realLaplaceTransform_subordinatedPDF_section2 hα0 hα1 hu (hf_m y (hball hy))
          (hf_ball_int y hy), ← mul_assoc, ← Real.rpow_add hu,
        show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero, one_mul]
    rw [fokkerPlanck1D_apply, fokkerPlanck1D_apply]
    have hmul_ev : (fun y ↦ F y * realLaplaceTransform (f y) (u ^ α)) =ᶠ[𝓝 x]
        fun y ↦ F y * (u ^ (1 - α) * realLaplaceTransform (W y) u) :=
      hev.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]
    rw [hmul_ev.deriv_eq, hev.deriv.deriv_eq, ← fokkerPlanck1D_apply, ← fokkerPlanck1D_apply,
      fokkerPlanck1D_const_mul]
  have hW_i := integrableOn_exp_neg_mul_subordinatedPDF_section2 hα0 hα1 hu (hf_m x hx0) hf_i
  have h4 : u ^ (1 - α) * fokkerPlanck1D F (fun y ↦ realLaplaceTransform (W y) u) x =
      u ^ (1 - α) * realLaplaceTransform (fun t ↦ fokkerPlanck1D F (fun y ↦ W y t) x) u := by
    rw [realLaplaceTransform_fokkerPlanck1D hs₀ hF hW_m hW_i hW₁_m hW₂_m hW₁_d hW₂_d hc₁_i hc₁_le
      hc₂_i hc₂_le]
  exact ⟨h1, h2, h3, h4⟩

/-! ### Part 3: Time-Fractional FPE (Eqs. (16)–(17)) and Non-Vacuity Witness -/

/-- Section 2 time-fractional Fokker–Planck equation (Eqs. (16)–(17)):
$\partial_t W(x, t) = {}_0 D_t^{1-\alpha} L_{\mathrm{FP}} W(x, t)$ for all $t > 0$. -/
theorem fpe_section2 {α u₀ : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ} {s₀ : Set ℝ}
    {b₁ b₂ c₁ c₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu₀ : 0 < u₀)
    (hs₀ : s₀ ∈ 𝓝 x) (hF : DifferentiableAt ℝ F x)
    (hf_cont : ContinuousOn (f x) (Ici 0))
    (hf_fpe : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (f x) (fokkerPlanck1D F (fun y ↦ f y τ) x) τ)
    (hf_m : ∀ y ∈ s₀, AEStronglyMeasurable (f y) (volume.restrict (Ioi 0)))
    (hf_i : IntegrableOn (fun τ ↦ Real.exp (-u₀ ^ α * τ) * f x τ) (Ioi 0))
    (hf₁_m : ∀ y ∈ s₀, AEStronglyMeasurable (fun τ ↦ deriv (fun z ↦ f z τ) y)
      (volume.restrict (Ioi 0)))
    (hf₂_m : AEStronglyMeasurable (fun τ ↦ deriv (deriv (fun z ↦ f z τ)) x)
      (volume.restrict (Ioi 0)))
    (hf₁_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ f z τ) y)
    (hf₂_d : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ f w τ) z) y)
    (hb₁_i : IntegrableOn (fun τ ↦ Real.exp (-u₀ ^ α * τ) * b₁ τ) (Ioi 0))
    (hb₁_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, |deriv (fun z ↦ f z τ) y| ≤ b₁ τ)
    (hb₂_i : IntegrableOn (fun τ ↦ Real.exp (-u₀ ^ α * τ) * b₂ τ) (Ioi 0))
    (hb₂_le : ∀ τ ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, |deriv (deriv (fun z ↦ f z τ)) y| ≤ b₂ τ)
    (hW_tend : Tendsto (subordinatedPDF f (section2PDF α) x) (𝓝[>] 0) (𝓝 (f x 0)))
    (hW_diff : DifferentiableOn ℝ (subordinatedPDF f (section2PDF α) x) (Ioi 0))
    (hW'_cont : ContinuousOn (deriv (subordinatedPDF f (section2PDF α) x)) (Ioi 0))
    (hW'_int : IntegrableOn (fun t ↦ Real.exp (-u₀ * t) *
      deriv (subordinatedPDF f (section2PDF α) x) t) (Ioi 0))
    (hW_m : ∀ y ∈ s₀, AEStronglyMeasurable (subordinatedPDF f (section2PDF α) y)
      (volume.restrict (Ioi 0)))
    (hW₁_m : ∀ y ∈ s₀, AEStronglyMeasurable
      (fun t ↦ deriv (fun z ↦ subordinatedPDF f (section2PDF α) z t) y)
      (volume.restrict (Ioi 0)))
    (hW₂_m : AEStronglyMeasurable
      (fun t ↦ deriv (deriv (fun z ↦ subordinatedPDF f (section2PDF α) z t)) x)
      (volume.restrict (Ioi 0)))
    (hW₁_d : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ s₀,
      DifferentiableAt ℝ (fun z ↦ subordinatedPDF f (section2PDF α) z t) y)
    (hW₂_d : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ s₀, DifferentiableAt ℝ
      (fun z ↦ deriv (fun w ↦ subordinatedPDF f (section2PDF α) w t) z) y)
    (hc₁_i : IntegrableOn (fun t ↦ Real.exp (-u₀ * t) * c₁ t) (Ioi 0))
    (hc₁_le : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ s₀,
      |deriv (fun z ↦ subordinatedPDF f (section2PDF α) z t) y| ≤ c₁ t)
    (hc₂_i : IntegrableOn (fun t ↦ Real.exp (-u₀ * t) * c₂ t) (Ioi 0))
    (hc₂_le : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ s₀,
      |deriv (deriv (fun z ↦ subordinatedPDF f (section2PDF α) z t)) y| ≤ c₂ t)
    (hD_cont : ContinuousOn (riemannLiouvilleDeriv (1 - α) 0
      (fun s ↦ fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section2PDF α) y s) x)) (Ioi 0))
    (hI_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral α 0
      (fun s ↦ fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section2PDF α) y s) x)) (Ioi 0))
    (hI_tend : Tendsto (riemannLiouvilleIntegral α 0
      (fun s ↦ fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section2PDF α) y s) x))
      (𝓝[>] 0) (𝓝 0))
    (hD_int : IntegrableOn (fun t ↦ Real.exp (-u₀ * t) * riemannLiouvilleDeriv (1 - α) 0
      (fun s ↦ fokkerPlanck1D F (fun y ↦ subordinatedPDF f (section2PDF α) y s) x) t) (Ioi 0)) :
    let W := subordinatedPDF f (section2PDF α)
    ∀ t ∈ Ioi (0 : ℝ),
      deriv (W x) t =
        riemannLiouvilleDeriv (1 - α) 0 (fun s ↦ fokkerPlanck1D F (fun y ↦ W y s) x) t := by
  intro W
  let q : ℝ → ℝ := fun s ↦ fokkerPlanck1D F (fun y ↦ W y s) x
  have hx0 : x ∈ s₀ := mem_of_mem_nhds hs₀
  have hneg {g : ℝ → ℝ} {r : ℝ}
      (hg : IntegrableOn (fun t ↦ Real.exp (-r * t) * g t) (Ioi 0)) :
      IntegrableOn (fun t ↦ Real.exp (-(r * t)) * g t) (Ioi 0) := by
    simpa only [neg_mul] using hg
  have hunneg {g : ℝ → ℝ} {r : ℝ}
      (hg : IntegrableOn (fun t ↦ Real.exp (-(r * t)) * g t) (Ioi 0)) :
      IntegrableOn (fun t ↦ Real.exp (-r * t) * g t) (Ioi 0) := by
    simpa only [neg_mul] using hg
  refine eq_of_laplace_eq_of_continuousOn hW'_cont hD_cont (hneg hW'_int) (hneg hD_int)
    (fun u hu_ge ↦ ?_)
  have hu : 0 < u := hu₀.trans_le hu_ge
  have hua : u₀ ^ α ≤ u ^ α := Real.rpow_le_rpow hu₀.le hu_ge hα0.le
  have hf_iu := hunneg (integrableOn_exp_neg_mul_of_le (hneg hf_i) hua)
  have hb₁_iu := hunneg (integrableOn_exp_neg_mul_of_le (hneg hb₁_i) hua)
  have hb₂_iu := hunneg (integrableOn_exp_neg_mul_of_le (hneg hb₂_i) hua)
  have hc₁_iu := hunneg (integrableOn_exp_neg_mul_of_le (hneg hc₁_i) hu_ge)
  have hc₂_iu := hunneg (integrableOn_exp_neg_mul_of_le (hneg hc₂_i) hu_ge)
  have hW'_iu := hunneg (integrableOn_exp_neg_mul_of_le (hneg hW'_int) hu_ge)
  have hD_iu := hunneg (integrableOn_exp_neg_mul_of_le (hneg hD_int) hu_ge)
  have hW_iu := integrableOn_exp_neg_mul_subordinatedPDF_section2 hα0 hα1 hu (hf_m x hx0) hf_iu
  have hq_iu : IntegrableOn (fun t ↦ Real.exp (-u * t) * q t) (Ioi 0) :=
    integrableOn_exp_neg_mul_fokkerPlanck1D hW_iu (hW₁_m x hx0) hW₂_m
      (fun t ht ↦ hW₁_d t ht x hx0) hc₁_iu (fun t ht ↦ hc₁_le t ht x hx0) hc₂_iu
      (fun t ht ↦ hc₂_le t ht x hx0) hF
  have hlhs : realLaplaceTransform (deriv (W x)) u = u * realLaplaceTransform (W x) u - f x 0 :=
    realLaplaceTransform_deriv_of_tendsto hW_tend
      (fun t ht ↦ (hW_diff.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt) hW_iu hW'_iu
  have hrhs : realLaplaceTransform (riemannLiouvilleDeriv (1 - α) 0 q) u =
      u ^ (1 - α) * realLaplaceTransform q u :=
    realLaplaceTransform_riemannLiouvilleDeriv hα0 hu hq_iu hI_diff hI_tend hD_iu
  obtain ⟨hc1, hc2, hc3, hc4⟩ := realLaplaceTransform_section2_fpe_chain hα0 hα1 hu hs₀ hF hf_cont
    hf_fpe hf_m hf_iu hf₁_m hf₂_m hf₁_d hf₂_d hb₁_iu hb₁_le hb₂_iu hb₂_le hW_m hW₁_m hW₂_m hW₁_d
    hW₂_d hc₁_iu hc₁_le hc₂_iu hc₂_le
  simpa only [realLaplaceTransform_def, neg_mul] using (hlhs.trans (hc1.trans (hc2.trans
    (hc3.trans (hc4.trans hrhs.symm)))))


end Papers.arxiv_1411_3488
