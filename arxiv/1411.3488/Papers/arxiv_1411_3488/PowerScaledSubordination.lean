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

import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Power-Scaled Subordination (`s(t) = t ^ β * Z ^ (-β)`), Correlated CTRW, and MSD

Formalization of Section 4 (Part 1: Eqs. (31)--(39), (44)--(46)) of Shi, Yu, Huang, Mao, and
Xiao (`arXiv:1411.3488v1`).

## Contents

1. Power-scaled subordinator $s(t) = t^\beta Z^{-\beta}$ (`0 < α < 1`, `0 < β < 2`), CDF,
   explicit PDF, normalization, and real/complex Laplace transforms (Eqs. (31)--(33)).
2. Correlated-waiting-time CTRW time-scale functional $\phi(\tau)$, derivative $\phi'(\tau)$,
   sharp continuous (`0 < β ≤ α / (α + 1)`) and locally integrable (`0 < β < α`) realizations,
   and impossibility theorems for `β > α / (α + 1)` (continuous) and `β ≥ α` (locally
   integrable) (Eqs. (34)--(35)).
3. Time-rescaled parent PDF $f_1(x, \tau) = f(x, \tau^{\beta/\alpha})$, real and right-half-plane
   Laplace subordination identities, and temporal chain rule (Eqs. (36)--(39)).
4. Free-field mean square displacement in Laplace and physical time spaces and diffusive regime
   classification (Eqs. (44)--(46)).

## Formalization Notes

See `Papers/arxiv-1411.3488/README.md` (`## Formalization Notes`) for the Section 4
correlated-CTRW memory-function discrepancy (`Eqs. (34)--(35)`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set LaplaceTransform
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_1411_3488

/-! ### Part 1: Section 4 Subordinator and Density (Eqs. (31)–(33)) -/

/-- Power-scaled subordinator `s(t) = t ^ β * Z ^ (-β)` on positive `ω = Z`. -/
def section4SubordinatorRV (β t ω : ℝ) : ℝ := powerSubordinatorRV β β t ω

/-- Pointwise equivalence with `powerSubordinatorRV β β`. -/
theorem section4SubordinatorRV_eq (β t ω : ℝ) :
    section4SubordinatorRV β t ω = powerSubordinatorRV β β t ω := by
  rw [section4SubordinatorRV]

/-- Function-level unfolding of `section4SubordinatorRV`. -/
theorem section4SubordinatorRV_def :
    section4SubordinatorRV = fun β t ω ↦ powerSubordinatorRV β β t ω :=
  funext fun β ↦ funext fun t ↦ funext (section4SubordinatorRV_eq β t)

/-- Pointwise evaluation of `section4SubordinatorRV`. -/
@[simp]
theorem section4SubordinatorRV_apply (β t ω : ℝ) :
    section4SubordinatorRV β t ω = t ^ β * ω ^ (-β) := by
  rw [section4SubordinatorRV, powerSubordinatorRV_apply]

/-- Density `g(τ, t)` of the power-scaled subordinator `s(t) = t ^ β * Z ^ (-β)`. -/
def section4PDF (α β τ t : ℝ) : ℝ := powerSubordinatorPDF α β β τ t

/-- Pointwise evaluation of `section4PDF`. -/
@[simp]
theorem section4PDF_apply (α β τ t : ℝ) :
    section4PDF α β τ t = powerSubordinatorPDF α β β τ t := by
  rw [section4PDF]

/-- Function-level unfolding of `section4PDF`. -/
theorem section4PDF_def :
    section4PDF = fun α β τ t ↦ powerSubordinatorPDF α β β τ t :=
  funext fun α ↦ funext fun β ↦ funext fun τ ↦ funext (section4PDF_apply α β τ)

/-- Nonnegativity of `section4PDF` when `0 ≤ β`. -/
theorem section4PDF_nonneg {α β τ t : ℝ} (hβ : 0 ≤ β) : 0 ≤ section4PDF α β τ t := by
  rw [section4PDF_apply]; exact powerSubordinatorPDF_nonneg hβ

/-- Continuity of `τ ↦ section4PDF α β τ t` on `(0, ∞)`. -/
theorem continuousOn_section4PDF_left (α β t : ℝ) :
    ContinuousOn (fun τ ↦ section4PDF α β τ t) (Ioi 0) := by
  simpa only [section4PDF_apply] using continuousOn_powerSubordinatorPDF_left α β β t

/-- Measurability of `τ ↦ section4PDF α β τ t`. -/
@[fun_prop]
theorem measurable_section4PDF_left (α β t : ℝ) :
    Measurable (fun τ ↦ section4PDF α β τ t) := by
  simpa only [section4PDF_apply] using measurable_powerSubordinatorPDF_left α β β t

/-- Tail probability distribution of `s(t) = t ^ β * Z ^ (-β)`. -/
theorem posStableMeasure_section4SubordinatorRV_le {α β t τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (ht : 0 < t) (hτ : 0 < τ) :
    (posStableMeasure α).real {ω | 0 < ω ∧ section4SubordinatorRV β t ω ≤ τ} =
      ∫ z in Ioi (t / τ ^ (1 / β)), posStablePDF α z := by
  have h := posStableMeasure_powerSubordinatorRV_le (a := β) hα0 hα1 hβ ht hτ
  simp_rw [← section4SubordinatorRV_eq] at h
  rwa [div_self hβ.ne', Real.rpow_one] at h

/-- Integral of `section4PDF α β · t` over `(0, τ]` equals the stable tail probability. -/
theorem integral_section4PDF_Ioc_eq_cdf {α β t τ : ℝ} (hβ : 0 < β) (ht : 0 < t) (hτ : 0 < τ) :
    ∫ τ' in Ioc 0 τ, section4PDF α β τ' t =
      ∫ z in Ioi (t / τ ^ (1 / β)), posStablePDF α z := by
  have h := integral_powerSubordinatorPDF_Ioc_eq_cdf (α := α) (a := β) hβ ht hτ
  simp_rw [← section4PDF_apply] at h
  rwa [div_self hβ.ne', Real.rpow_one] at h

/-- Explicit closed form of `section4PDF α β τ t` for `β, τ, t > 0`. -/
theorem section4PDF_eq_of_pos {α β τ t : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (ht : 0 < t) :
    section4PDF α β τ t =
      (1 / β) * (t / τ ^ (1 / β + 1)) * posStablePDF α (t / τ ^ (1 / β)) := by
  rw [section4PDF_apply, powerSubordinatorPDF_of_pos hτ ht, div_self hβ.ne', Real.rpow_one,
    one_div, add_comm 1 β⁻¹]

/-- Integrability of `τ ↦ section4PDF α β τ t` on `(0, ∞)`. -/
theorem integrableOn_section4PDF {α β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    IntegrableOn (fun τ ↦ section4PDF α β τ t) (Ioi 0) := by
  simpa only [section4PDF_apply] using integrableOn_powerSubordinatorPDF (α := α) (a := β) hβ ht

/-- Normalization of `section4PDF α β · t` as a probability density on `(0, ∞)`. -/
theorem integral_section4PDF_eq_one {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ht : 0 < t) : ∫ τ in Ioi 0, section4PDF α β τ t = 1 := by
  simpa only [section4PDF_apply] using integral_powerSubordinatorPDF_eq_one hα0 hα1 (a := β) hβ ht

/-- Complex Laplace integrability of `t ↦ section4PDF α β τ t` on `(0, ∞)` for `0 < w.re`. -/
theorem integrableOn_cexp_neg_mul_section4PDF {α β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) {w : ℂ}
    (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (section4PDF α β τ t : ℂ))
      (Ioi (0 : ℝ)) := by
  simpa only [section4PDF_apply] using integrableOn_cexp_neg_mul_powerSubordinatorPDF_diag hβ hτ hw

/-- Real Laplace integrability of `t ↦ section4PDF α β τ t` on `(0, ∞)` for `0 < u`. -/
theorem integrableOn_exp_neg_mul_section4PDF {α β τ u : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    (hu : 0 < u) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) * section4PDF α β τ t) (Ioi 0) := by
  simpa only [section4PDF_apply] using integrableOn_exp_neg_mul_powerSubordinatorPDF_diag hβ hτ hu

/-- Complex right-half-plane Laplace transform of `t ↦ section4PDF α β τ t`. -/
theorem laplaceTransform_section4PDF {α β τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ : 0 < τ) {w : ℂ} (hw : 0 < w.re) :
    laplaceTransform (section4PDF α β τ) w =
      ((α / β : ℝ) : ℂ) * ((τ ^ (α / β - 1) : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) *
        Complex.exp (-w ^ (α : ℂ) * ((τ ^ (α / β) : ℝ) : ℂ)) := by
  simpa only [section4PDF_def] using laplaceTransform_powerSubordinatorPDF_diag hα0 hα1 hβ hτ hw

/-- Real Laplace transform of `t ↦ section4PDF α β τ t`. -/
theorem realLaplaceTransform_section4PDF {α β τ u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ : 0 < τ) (hu : 0 < u) :
    realLaplaceTransform (section4PDF α β τ) u =
      (α / β) * τ ^ (α / β - 1) * u ^ (α - 1) * Real.exp (-u ^ α * τ ^ (α / β)) := by
  simpa only [section4PDF_def] using
    realLaplaceTransform_powerSubordinatorPDF_diag hα0 hα1 hβ hτ hu

/-! ### Part 2: Correlated-Waiting-Time CTRW Connection and Realizations -/

/-- Correlated-waiting-time CTRW cumulative memory time scale
`φ(τ) = ∫ τ' in Ioo 0 τ, (∫ τ'' in Ioo τ' τ, M (τ'' - τ')) ^ α`. -/
def correlatedCTRWTimeScale (α : ℝ) (M : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ τ' in Ioo 0 τ, (∫ τ'' in Ioo τ' τ, M (τ'' - τ')) ^ α

/-- Pointwise evaluation of `correlatedCTRWTimeScale`. -/
@[simp]
theorem correlatedCTRWTimeScale_apply (α : ℝ) (M : ℝ → ℝ) (τ : ℝ) :
    correlatedCTRWTimeScale α M τ =
      ∫ τ' in Ioo 0 τ, (∫ τ'' in Ioo τ' τ, M (τ'' - τ')) ^ α := by
  rw [correlatedCTRWTimeScale]

/-- Function-level unfolding of `correlatedCTRWTimeScale`. -/
theorem correlatedCTRWTimeScale_def :
    correlatedCTRWTimeScale = fun α M τ ↦
      ∫ τ' in Ioo 0 τ, (∫ τ'' in Ioo τ' τ, M (τ'' - τ')) ^ α :=
  funext fun α ↦ funext fun M ↦ funext (correlatedCTRWTimeScale_apply α M)

/-- Change of variables rewriting `correlatedCTRWTimeScale` as the prefix integral
`∫ s in Ioo 0 τ, (∫ r in Ioo 0 s, M r) ^ α`. -/
theorem correlatedCTRWTimeScale_eq_integral_prefix (α : ℝ) (M : ℝ → ℝ) (τ : ℝ) :
    correlatedCTRWTimeScale α M τ = ∫ s in Ioo 0 τ, (∫ r in Ioo 0 s, M r) ^ α := by
  rw [correlatedCTRWTimeScale_apply]
  rcases le_or_gt τ 0 with hτ | hτ
  · simp [Ioo_eq_empty_of_le hτ]
  · have hinner : ∀ τ' ∈ Ioo 0 τ,
        (∫ τ'' in Ioo τ' τ, M (τ'' - τ')) ^ α = (∫ r in Ioo 0 (τ - τ'), M r) ^ α := by
      intro τ' hτ'
      have hsub := intervalIntegral.integral_comp_sub_right M τ' (a := τ') (b := τ)
      rw [sub_self, intervalIntegral.integral_of_le hτ'.2.le,
        intervalIntegral.integral_of_le (sub_nonneg.mpr hτ'.2.le),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hsub
      rw [hsub]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hτ.le,
      intervalIntegral.integral_comp_sub_left (fun s ↦ (∫ r in Ioo 0 s, M r) ^ α) τ
        (a := 0) (b := τ),
      sub_self, sub_zero, intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo]

private lemma continuousOn_prefix_integral {M : ℝ → ℝ}
    (hM_int : ∀ b > 0, IntegrableOn M (Ioo 0 b)) {b : ℝ} (hb : 0 < b) :
    ContinuousOn (fun s ↦ ∫ r in Ioo 0 s, M r) (Icc 0 b) := by
  have hint : IntervalIntegrable M volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr (hM_int b hb)
  have hcont : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, M r) (uIcc 0 b) :=
    intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hb.le] at hcont
  refine hcont.congr fun s hs ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]

private lemma prefix_integral_nonneg {M : ℝ → ℝ} (hM_nn : ∀ r > 0, 0 ≤ M r) (s : ℝ) :
    0 ≤ ∫ r in Ioo 0 s, M r :=
  setIntegral_nonneg measurableSet_Ioo fun r hr ↦ hM_nn r hr.1

/-- Derivative of `correlatedCTRWTimeScale α M` for `τ > 0` under locally integrable
memory function `M`. -/
theorem hasDerivAt_correlatedCTRWTimeScale {α : ℝ} (hα : 0 < α) {M : ℝ → ℝ}
    (hM_int : ∀ b > 0, IntegrableOn M (Ioo 0 b)) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (correlatedCTRWTimeScale α M) ((∫ r in Ioo 0 τ, M r) ^ α) τ := by
  let I : ℝ → ℝ := fun s ↦ (∫ r in Ioo 0 s, M r) ^ α
  have hI_cont : ContinuousOn I (Icc 0 (τ + 1)) :=
    (continuousOn_prefix_integral hM_int (by linarith)).rpow_const fun _ _ ↦ Or.inr hα.le
  have hI_int : IntervalIntegrable I volume 0 (τ + 1) :=
    hI_cont.intervalIntegrable_of_Icc (by linarith)
  have hI_at : ContinuousAt I τ :=
    (hI_cont.continuousWithinAt ⟨hτ.le, by linarith⟩).continuousAt (Icc_mem_nhds hτ (by linarith))
  have hI_meas : StronglyMeasurableAtFilter I (𝓝 τ) volume :=
    (hI_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ ⟨hτ, by linarith⟩
  have hsub : uIcc 0 τ ⊆ uIcc 0 (τ + 1) := by
    rw [uIcc_of_le hτ.le, uIcc_of_le (by linarith : (0 : ℝ) ≤ τ + 1)]
    exact Icc_subset_Icc_right (by linarith)
  refine (intervalIntegral.integral_hasDerivAt_right (hI_int.mono_set hsub) hI_meas
    hI_at).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hτ] with s (hs : 0 < s)
  rw [correlatedCTRWTimeScale_eq_integral_prefix, intervalIntegral.integral_of_le hs.le,
    integral_Ioc_eq_integral_Ioo]

/-- Laplace formula for a correlated-CTRW scale function matching `section4PDF` when
`φ(τ) = τ ^ (α / β)`. -/
theorem correlatedCTRW_laplace_eq_section4PDF {α β τ u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hτ : 0 < τ) (hu : 0 < u) {φ : ℝ → ℝ} (hφ : ∀ s > 0, φ s = s ^ (α / β)) :
    HasDerivAt φ ((α / β) * τ ^ (α / β - 1)) τ ∧
      u ^ (α - 1) * ((α / β) * τ ^ (α / β - 1)) * Real.exp (-u ^ α * φ τ) =
        realLaplaceTransform (section4PDF α β τ) u := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ (α / β)) ((α / β) * τ ^ (α / β - 1)) τ := by
    simpa using (hasDerivAt_id' τ).rpow_const (p := α / β) (Or.inl hτ.ne')
  refine ⟨hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hτ) hφ), ?_⟩
  rw [hφ τ hτ, realLaplaceTransform_section4PDF hα0 hα1 hβ hτ hu]; ring

private lemma correlatedCTRWTimeScale_rpow_kernel {α β : ℝ} {M : ℝ → ℝ} (hα0 : 0 < α)
    (hβ0 : 0 < β) (hβα : β < α)
    (hM_eq : ∀ r > 0, M r = (α / β) ^ α⁻¹ * (β⁻¹ - α⁻¹) * r ^ (β⁻¹ - α⁻¹ - 1)) :
    ∀ τ ≥ 0, correlatedCTRWTimeScale α M τ = τ ^ (α / β) := by
  set p : ℝ := β⁻¹ - α⁻¹
  set c : ℝ := (α / β) ^ α⁻¹
  have hp0 : 0 < p := sub_pos.mpr (inv_strictAnti₀ hβ0 hβα)
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos hα0 hβ0) _
  have hpα : p * α = α / β - 1 := by dsimp [p]; field_simp [hα0.ne', hβ0.ne']
  have hcα : c ^ α = α / β := by
    dsimp [c]; rw [← Real.rpow_mul (div_pos hα0 hβ0).le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have hab0 : α / β ≠ 0 := (div_pos hα0 hβ0).ne'
  have hgt : -1 < α / β - 1 := by linarith [div_pos hα0 hβ0]
  intro τ hτ
  rw [correlatedCTRWTimeScale_eq_integral_prefix]
  rcases eq_or_lt_of_le hτ with rfl | hτ0
  · simp [Real.zero_rpow hab0]
  · have hinner (s : ℝ) (hs : 0 < s) : ∫ r in Ioo 0 s, M r = c * s ^ p := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
      calc ∫ r in (0 : ℝ)..s, M r
          = ∫ r in (0 : ℝ)..s, c * p * r ^ (p - 1) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards with r hr
            rw [uIoc_of_le hs.le] at hr
            exact hM_eq r hr.1
        _ = c * p * ∫ r in (0 : ℝ)..s, r ^ (p - 1) := intervalIntegral.integral_const_mul _ _
        _ = c * p * ((s ^ (p - 1 + 1) - (0 : ℝ) ^ (p - 1 + 1)) / (p - 1 + 1)) := by
            rw [integral_rpow (Or.inl (by linarith))]
        _ = c * s ^ p := by
            rw [sub_add_cancel, Real.zero_rpow hp0.ne', sub_zero]
            field_simp [hp0.ne']
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ0.le]
    calc ∫ s in (0 : ℝ)..τ, (∫ r in Ioo 0 s, M r) ^ α
        = ∫ s in (0 : ℝ)..τ, (α / β) * s ^ (α / β - 1) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hs
          rw [uIoc_of_le hτ0.le] at hs
          rw [hinner s hs.1, Real.mul_rpow hc0.le (Real.rpow_nonneg hs.1.le _), hcα,
            ← Real.rpow_mul hs.1.le, hpα]
      _ = (α / β) * ∫ s in (0 : ℝ)..τ, s ^ (α / β - 1) :=
          intervalIntegral.integral_const_mul _ _
      _ = (α / β) * ((τ ^ (α / β - 1 + 1) - (0 : ℝ) ^ (α / β - 1 + 1)) / (α / β - 1 + 1)) := by
          rw [integral_rpow (Or.inl hgt)]
      _ = τ ^ (α / β) := by
          rw [sub_add_cancel, Real.zero_rpow hab0, sub_zero]
          field_simp [hab0]

/-- Sharp continuous realization: for `0 < α < 1` and `0 < β ≤ α / (α + 1)`, there exists a
nonnegative memory function `M` continuous on all of `ℝ` realizing `τ ^ (α / β)`. -/
theorem correlatedCTRW_realization_continuous {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ_le : β ≤ α / (α + 1)) :
    ∃ M : ℝ → ℝ, Continuous M ∧ (∀ r : ℝ, 0 ≤ M r) ∧
      (∀ τ ≥ 0, correlatedCTRWTimeScale α M τ = τ ^ (α / β)) := by
  set p : ℝ := β⁻¹ - α⁻¹
  set c : ℝ := (α / β) ^ α⁻¹
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos hα0 hβ0) _
  have hp1 : 1 ≤ p := by
    have hinv : (α + 1) / α ≤ β⁻¹ := by
      simpa only [one_div, inv_div] using inv_anti₀ hβ0 hβ_le
    dsimp [p]
    linarith [show (α + 1) / α - α⁻¹ = 1 by field_simp [hα0.ne']; ring]
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hβα : β < α := (inv_lt_inv₀ hα0 hβ0).mp (by dsimp [p] at hp0; linarith)
  let M : ℝ → ℝ :=
    if β = α / (α + 1) then fun _ ↦ c
    else fun r ↦ c * p * (max r 0) ^ (p - 1)
  have hM_cont : Continuous M := by
    by_cases hbe : β = α / (α + 1)
    · simp only [M, hbe, ↓reduceIte]; exact continuous_const
    · simp only [M, hbe, ↓reduceIte]
      have hp_gt : 1 < p := lt_of_le_of_ne hp1 fun hpeq ↦ hbe <| by
        have hba : β⁻¹ = (α + 1) / α := by
          have : p = 1 := hpeq.symm
          dsimp [p] at this
          calc β⁻¹ = 1 + α⁻¹ := by linarith
            _ = (α + 1) / α := by field_simp [hα0.ne']
        rw [← inv_inv β, hba, inv_div]
      exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦
        Or.inr (sub_pos.mpr hp_gt).le)
  have hM_nn : ∀ r : ℝ, 0 ≤ M r := fun r ↦ by
    by_cases hbe : β = α / (α + 1)
    · simp only [M, hbe, ↓reduceIte]; exact hc0.le
    · simp only [M, hbe, ↓reduceIte]
      exact mul_nonneg (mul_nonneg hc0.le hp0.le) (Real.rpow_nonneg (le_max_right _ _) _)
  have hM_eq : ∀ r > 0, M r = c * p * r ^ (p - 1) := fun r hr ↦ by
    by_cases hbe : β = α / (α + 1)
    · have hp_eq : p = 1 := by dsimp [p]; rw [hbe, inv_div]; field_simp [hα0.ne']; ring
      simp [M, hbe, hp_eq]
    · simp [M, hbe, max_eq_left hr.le]
  exact ⟨M, hM_cont, hM_nn, correlatedCTRWTimeScale_rpow_kernel hα0 hβ0 hβα hM_eq⟩

/-- Sharp locally integrable realization: for `0 < α < 1` and `0 < β < α`, there exists a
nonnegative memory function `M` continuous on `(0, ∞)` and integrable on `(0, b)` for every
`b > 0`, realizing `τ ^ (α / β)`. -/
theorem correlatedCTRW_realization_locallyIntegrable {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβα : β < α) :
    ∃ M : ℝ → ℝ, ContinuousOn M (Ioi 0) ∧ (∀ r > 0, 0 ≤ M r) ∧
      (∀ b > 0, IntegrableOn M (Ioo 0 b)) ∧
      (∀ τ ≥ 0, correlatedCTRWTimeScale α M τ = τ ^ (α / β)) := by
  set p : ℝ := β⁻¹ - α⁻¹
  set c : ℝ := (α / β) ^ α⁻¹
  have hp0 : 0 < p := sub_pos.mpr (inv_strictAnti₀ hβ0 hβα)
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos hα0 hβ0) _
  let M : ℝ → ℝ := fun r ↦ c * p * r ^ (p - 1)
  have hM_cont : ContinuousOn M (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')
  have hM_nn : ∀ r > 0, 0 ≤ M r := fun r hr ↦
    mul_nonneg (mul_nonneg hc0.le hp0.le) (Real.rpow_nonneg hr.le _)
  have hM_int : ∀ b > 0, IntegrableOn M (Ioo 0 b) := fun b hb ↦
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul (c * p)
  exact ⟨M, hM_cont, hM_nn, hM_int,
    correlatedCTRWTimeScale_rpow_kernel hα0 hβ0 hβα fun _ _ ↦ rfl⟩

/-- Non-vacuity witness showing the standing CTRW memory hypotheses hold for `M = fun _ ↦ 1`. -/
theorem correlatedCTRW_nonvacuity_witness {α : ℝ} (hα : 0 < α) :
    Continuous (fun _ : ℝ ↦ (1 : ℝ)) ∧ (∀ _ : ℝ, 0 ≤ (1 : ℝ)) ∧
      (∀ τ ≥ 0, correlatedCTRWTimeScale α (fun _ ↦ 1) τ = τ ^ (α + 1) / (α + 1)) := by
  refine ⟨continuous_const, fun _ ↦ zero_le_one, fun τ hτ ↦ ?_⟩
  rw [correlatedCTRWTimeScale_eq_integral_prefix]
  rcases eq_or_lt_of_le hτ with rfl | hτ0
  · simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ0.le]
    have hcon : ∫ s in (0 : ℝ)..τ, (∫ r in Ioo 0 s, (1 : ℝ)) ^ α =
        ∫ s in (0 : ℝ)..τ, s ^ α := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le hτ0.le] at hs
      simp [hs.1.le]
    rw [hcon, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]

/-- Formal refutation for continuous memory functions: whenever `0 < α < 1` and
`β > α / (α + 1)`, no nonnegative continuous memory function on `[0, ∞)` can realize
`τ ^ (α / β)`. -/
theorem not_correlatedCTRWTimeScale_eq_rpow_of_continuous {α β : ℝ}
    (hα0 : 0 < α) (_hα1 : α < 1) (hβ_gt : α / (α + 1) < β) :
    ¬ ∃ M : ℝ → ℝ, ContinuousOn M (Ici 0) ∧ (∀ r ≥ 0, 0 ≤ M r) ∧
      (∀ τ > 0, correlatedCTRWTimeScale α M τ = τ ^ (α / β)) := by
  rintro ⟨M, hM_cont, hM_nn, hM_eq⟩
  have hβ0 : 0 < β := (div_pos hα0 (by linarith)).trans hβ_gt
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (hM_cont.mono Icc_subset_Ici_self)
  have hK_nn : 0 ≤ K := (hM_nn 0 le_rfl).trans (hK ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hε : 0 < α + 1 - α / β := by
    have : α / β < α + 1 := (div_lt_iff₀ hβ0).mpr (by
      nlinarith [(div_lt_iff₀ (by linarith : 0 < α + 1)).mp hβ_gt])
    linarith
  let δ : ℝ := (α + 1) / (2 * (K ^ α + 1))
  have hδ0 : 0 < δ := by positivity
  let τ : ℝ := min (1 / 2) (δ ^ (1 / (α + 1 - α / β)))
  have hτ0 : 0 < τ := lt_min (by norm_num) (Real.rpow_pos_of_pos hδ0 _)
  have hτ1 : τ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hbound : correlatedCTRWTimeScale α M τ ≤ K ^ α * τ ^ (α + 1) / (α + 1) := by
    rw [correlatedCTRWTimeScale_eq_integral_prefix, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hτ0.le]
    have hM_int_1 : IntegrableOn M (Ioo 0 1) :=
      (hM_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hI_cont : ContinuousOn (fun s ↦ (∫ r in Ioo 0 s, M r) ^ α) (Icc 0 τ) :=
      (continuousOn_prefix_integral (fun b _ ↦
        (hM_cont.mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self) hτ0).rpow_const fun _ _ ↦ Or.inr hα0.le
    have hle := intervalIntegral.integral_mono_on hτ0.le
      (hI_cont.intervalIntegrable_of_Icc hτ0.le)
      ((intervalIntegral.intervalIntegrable_rpow' (r := α) (by linarith)).const_mul (K ^ α))
      fun s hs ↦ by
        have hs1 : s ≤ 1 := hs.2.trans hτ1
        have hsub_le : ∫ r in Ioo 0 s, M r ≤ K * s := by
          have hm := setIntegral_mono_on (hM_int_1.mono_set (Ioo_subset_Ioo_right hs1))
            (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            measurableSet_Ioo fun r hr ↦ hK ⟨r, ⟨le_of_lt hr.1, (le_of_lt hr.2).trans hs1⟩, rfl⟩
          simpa [hs.1, mul_comm s K] using hm
        exact (Real.rpow_le_rpow (prefix_integral_nonneg (fun r hr ↦ hM_nn r (le_of_lt hr)) s)
          hsub_le hα0.le).trans_eq (Real.mul_rpow hK_nn hs.1)
    have hval : ∫ s in (0 : ℝ)..τ, K ^ α * s ^ α = K ^ α * τ ^ (α + 1) / (α + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero]; ring
    exact hle.trans_eq hval
  rw [hM_eq τ hτ0] at hbound
  have hτ_eps : τ ^ (α + 1 - α / β) ≤ δ :=
    (Real.rpow_le_rpow hτ0.le (min_le_right _ _) hε.le).trans_eq
      (by rw [← Real.rpow_mul hδ0.le, one_div_mul_cancel hε.ne', Real.rpow_one])
  rw [show τ ^ (α + 1) = τ ^ (α / β) * τ ^ (α + 1 - α / β) by
    rw [← Real.rpow_add hτ0]; ring_nf] at hbound
  have hle1 : K ^ α * τ ^ (α + 1 - α / β) / (α + 1) < 1 := by
    calc K ^ α * τ ^ (α + 1 - α / β) / (α + 1) ≤ K ^ α * δ / (α + 1) := by gcongr
      _ = K ^ α / (2 * (K ^ α + 1)) := by dsimp [δ]; field_simp [(by linarith : α + 1 ≠ 0)]
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith [Real.rpow_nonneg hK_nn α]
  have hmul_le : τ ^ (α / β) ≤ τ ^ (α / β) * (K ^ α * τ ^ (α + 1 - α / β) / (α + 1)) :=
    hbound.trans_eq (by ring)
  have hmul_lt := mul_lt_mul_of_pos_left hle1 (Real.rpow_pos_of_pos hτ0 (α / β))
  linarith

/-- Formal refutation for locally integrable memory functions: whenever `0 < α < 1` and `β ≥ α`
(covering all normal and superdiffusive regimes `β ≥ 1`), no nonnegative locally integrable
memory function on `(0, ∞)` can realize `τ ^ (α / β)`. -/
theorem not_correlatedCTRWTimeScale_eq_rpow_of_locallyIntegrable {α β : ℝ}
    (hα0 : 0 < α) (_hα1 : α < 1) (hβ_ge : α ≤ β) :
    ¬ ∃ M : ℝ → ℝ, (∀ b > 0, IntegrableOn M (Ioo 0 b)) ∧ (∀ r > 0, 0 ≤ M r) ∧
      (∀ τ > 0, correlatedCTRWTimeScale α M τ = τ ^ (α / β)) := by
  rintro ⟨M, hM_int, hM_nn, hM_eq⟩
  have hβ0 : 0 < β := hα0.trans_le hβ_ge
  let F : ℝ → ℝ := fun s ↦ (∫ r in Ioo 0 s, M r) ^ α
  have hF_mono : MonotoneOn F (Ioi 0) := fun s₁ _ s₂ hs₂ hle ↦
    Real.rpow_le_rpow (prefix_integral_nonneg hM_nn s₁)
      (setIntegral_mono_set (hM_int s₂ hs₂)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hM_nn r hr.1)
        (Ioo_subset_Ioo_right hle).eventuallySubset) hα0.le
  rcases eq_or_lt_of_le hβ_ge with rfl | hαβ
  · have hcont : ContinuousOn F (Icc 0 1) :=
      (continuousOn_prefix_integral hM_int one_pos).rpow_const fun _ _ ↦ Or.inr hα0.le
    have htend : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have h0 : F 0 = 0 := by simp [F, Real.zero_rpow hα0.ne']
      have hnh : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT one_pos]
        exact nhdsWithin_mono 0 Ioo_subset_Icc_self
      simpa [h0] using (hcont 0 ⟨le_rfl, zero_le_one⟩).mono_left hnh
    obtain ⟨δ, ⟨hδ0, hδ1⟩, hFδ⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
      (htend (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
    have hF_int : IntervalIntegrable F volume 0 δ :=
      (hcont.mono (Icc_subset_Icc_right hδ1.le)).intervalIntegrable_of_Icc hδ0.le
    have hle := intervalIntegral.integral_mono_on hδ0.le hF_int intervalIntegrable_const
      fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · have : 0 ≤ F δ := Real.rpow_nonneg (prefix_integral_nonneg hM_nn δ) α
          simpa [F, Real.zero_rpow hα0.ne'] using this
        · exact hF_mono hs0 hδ0 hs.2
    rw [intervalIntegral.integral_of_le hδ0.le, integral_Ioc_eq_integral_Ioo,
      ← correlatedCTRWTimeScale_eq_integral_prefix, hM_eq δ hδ0, div_self hα0.ne',
      Real.rpow_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    have hFδ' : F δ < 1 / 2 := hFδ
    nlinarith
  · have hF_int : IntervalIntegrable F volume 0 2 :=
      ((continuousOn_prefix_integral hM_int two_pos).rpow_const
        fun _ _ ↦ Or.inr hα0.le).intervalIntegrable_of_Icc zero_le_two
    have h01 : uIcc (0 : ℝ) 1 ⊆ uIcc 0 2 := by
      rw [uIcc_of_le zero_le_one, uIcc_of_le zero_le_two]; exact Icc_subset_Icc_right one_le_two
    have h12 : uIcc (1 : ℝ) 2 ⊆ uIcc 0 2 := by
      rw [uIcc_of_le one_le_two, uIcc_of_le zero_le_two]; exact Icc_subset_Icc_left zero_le_one
    have h1 : correlatedCTRWTimeScale α M 1 ≤ F 1 := by
      rw [correlatedCTRWTimeScale_eq_integral_prefix, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      simpa using intervalIntegral.integral_mono_on zero_le_one (hF_int.mono_set h01)
        intervalIntegrable_const fun s hs ↦ by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simpa [F, Real.zero_rpow hα0.ne'] using
              Real.rpow_nonneg (prefix_integral_nonneg hM_nn 1) α
          · exact hF_mono hs0 one_pos hs.2
    have h2 : F 1 ≤ correlatedCTRWTimeScale α M 2 - correlatedCTRWTimeScale α M 1 := by
      rw [correlatedCTRWTimeScale_eq_integral_prefix, correlatedCTRWTimeScale_eq_integral_prefix,
        ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_two,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals (hF_int.mono_set h01)
          (hF_int.mono_set h12), add_sub_cancel_left]
      have hle := intervalIntegral.integral_mono_on one_le_two intervalIntegrable_const
        (hF_int.mono_set h12) fun s hs ↦ hF_mono one_pos (zero_lt_one.trans_le hs.1) hs.1
      norm_num at hle; exact hle
    have hge : 2 * correlatedCTRWTimeScale α M 1 ≤ correlatedCTRWTimeScale α M 2 := by linarith
    rw [hM_eq 1 one_pos, hM_eq 2 two_pos, Real.one_rpow, mul_one] at hge
    have hlt : (2 : ℝ) ^ (α / β) < 2 := by
      calc (2 : ℝ) ^ (α / β) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_one hβ0).mpr hαβ)
        _ = 2 := Real.rpow_one 2
    linarith

/-- Concrete specialization of the CTRW refutation at `α = 1 / 2`, `β = 1`. -/
theorem not_correlatedCTRW_alpha_half_beta_one :
    (¬ ∃ M : ℝ → ℝ, ContinuousOn M (Ici 0) ∧ (∀ r ≥ 0, 0 ≤ M r) ∧
        (∀ τ > 0, correlatedCTRWTimeScale (1 / 2) M τ = τ ^ ((1 / 2 : ℝ) / 1))) ∧
      (¬ ∃ M : ℝ → ℝ, (∀ b > 0, IntegrableOn M (Ioo 0 b)) ∧ (∀ r > 0, 0 ≤ M r) ∧
        (∀ τ > 0, correlatedCTRWTimeScale (1 / 2) M τ = τ ^ ((1 / 2 : ℝ) / 1))) :=
  ⟨not_correlatedCTRWTimeScale_eq_rpow_of_continuous (by norm_num) (by norm_num) (by norm_num),
    not_correlatedCTRWTimeScale_eq_rpow_of_locallyIntegrable (by norm_num) (by norm_num)
      (by norm_num)⟩

/-! ### Part 3: Time-Rescaled Parent PDF and Laplace Transformation (Eqs. (36)–(39)) -/

/-- Time-rescaled parent PDF `f₁(x, τ) = f(x, τ ^ (β / α))`. -/
def scaledParentPDF (α β : ℝ) (f : ℝ → ℝ → ℝ) (x τ : ℝ) : ℝ := f x (τ ^ (β / α))

/-- Pointwise evaluation of `scaledParentPDF`. -/
@[simp]
theorem scaledParentPDF_apply (α β : ℝ) (f : ℝ → ℝ → ℝ) (x τ : ℝ) :
    scaledParentPDF α β f x τ = f x (τ ^ (β / α)) := by
  rw [scaledParentPDF]

/-- Function-level unfolding of `scaledParentPDF`. -/
theorem scaledParentPDF_def :
    scaledParentPDF = fun α β f x τ ↦ f x (τ ^ (β / α)) :=
  funext fun α ↦ funext fun β ↦ funext fun f ↦ funext fun x ↦
    funext (scaledParentPDF_apply α β f x)

/-- Spatial Fokker–Planck operator applied to `scaledParentPDF`. -/
theorem fokkerPlanck1D_scaledParentPDF (α β : ℝ) (F : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x τ : ℝ) :
    fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x =
      fokkerPlanck1D F (fun y ↦ f y (τ ^ (β / α))) x := by
  simp [scaledParentPDF_apply]

private lemma cpow_re_eq_norm_rpow_mul_cos {α : ℝ} {w : ℂ} (hw : w ≠ 0) :
    (w ^ (α : ℂ)).re = ‖w‖ ^ α * Real.cos (α * w.arg) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, Complex.log_re, Complex.log_im]
  rw [← Real.rpow_def_of_pos (norm_pos_iff.mpr hw), zero_add, mul_comm α w.arg]

/-- A principal power `w ^ α` (`0 < α < 1`) preserves the open right half-plane `0 < w.re`. -/
theorem cpow_re_pos_of_re_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : ℂ} (hw : 0 < w.re) :
    0 < (w ^ (α : ℂ)).re := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hα_arg : |α * w.arg| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hα0]; nlinarith [Real.pi_pos]
  rw [cpow_re_eq_norm_rpow_mul_cos hw0]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) α)
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp hα_arg))

private lemma rpow_cos_le_cos_mul {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ0 : 0 ≤ θ)
    (hθpi : θ < Real.pi / 2) : (Real.cos θ) ^ α ≤ Real.cos (α * θ) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp
  · let h : ℝ → ℝ := fun t ↦ Real.log (Real.cos (α * t)) - α * Real.log (Real.cos t)
    have hcos_pos : ∀ t ∈ Icc 0 θ, 0 < Real.cos t := fun t ht ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    have hcosα_pos : ∀ t ∈ Icc 0 θ, 0 < Real.cos (α * t) := fun t ht ↦
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2]⟩
    have hderiv : ∀ t ∈ Icc 0 θ, HasDerivAt h
        (α * (Real.sin t / Real.cos t - Real.sin (α * t) / Real.cos (α * t))) t := by
      intro t ht
      have d1 : HasDerivAt (fun s ↦ Real.log (Real.cos (α * s)))
          (-(α * Real.sin (α * t)) / Real.cos (α * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
          simpa using (hasDerivAt_id' t).const_mul α
        exact ((hlin.cos).log (hcosα_pos t ht).ne').congr_deriv (by ring)
      have d2 : HasDerivAt (fun s ↦ α * Real.log (Real.cos s))
          (α * (-Real.sin t / Real.cos t)) t :=
        ((Real.hasDerivAt_cos t).log (hcos_pos t ht).ne').const_mul α
      exact (d1.sub d2).congr_deriv (by ring)
    have hmono : MonotoneOn h (Icc 0 θ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hti : t ∈ Icc 0 θ := Ioo_subset_Icc_self ht
      rw [(hderiv t hti).deriv, show Real.sin t / Real.cos t - Real.sin (α * t) / Real.cos (α * t) =
          Real.sin (t - α * t) / (Real.cos t * Real.cos (α * t)) by
        rw [Real.sin_sub]; field_simp [(hcos_pos t hti).ne', (hcosα_pos t hti).ne']]
      have hsin : 0 ≤ Real.sin (t - α * t) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [ht.1]) (by nlinarith [ht.2, Real.pi_pos])
      exact mul_nonneg hα0.le (div_nonneg hsin (mul_nonneg (hcos_pos t hti).le
        (hcosα_pos t hti).le))
    have h0le : h 0 ≤ h θ := hmono ⟨le_rfl, hθ_pos.le⟩ ⟨hθ_pos.le, le_rfl⟩ hθ_pos.le
    have hlog : Real.log (Real.cos θ) * α ≤ Real.log (Real.cos (α * θ)) := by
      have h0 : h 0 = 0 := by simp [h]
      dsimp [h] at h0le; linarith
    calc (Real.cos θ) ^ α = Real.exp (Real.log (Real.cos θ) * α) :=
          Real.rpow_def_of_pos (hcos_pos θ ⟨hθ_pos.le, le_rfl⟩) α
      _ ≤ Real.exp (Real.log (Real.cos (α * θ))) := Real.exp_le_exp.mpr hlog
      _ = Real.cos (α * θ) := Real.exp_log (hcosα_pos θ ⟨hθ_pos.le, le_rfl⟩)

/-- For `0 < α < 1` and `0 < w.re`, `(w.re) ^ α ≤ (w ^ (α : ℂ)).re`. -/
theorem real_rpow_le_cpow_re_of_re_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : ℂ}
    (hw : 0 < w.re) : w.re ^ α ≤ (w ^ (α : ℂ)).re := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hcos_eq : w.re = ‖w‖ * Real.cos w.arg := by
    rw [Complex.cos_arg hw0, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
  have hcos_pos : 0 < Real.cos w.arg := Real.cos_pos_of_mem_Ioo (abs_lt.mp harg)
  rw [hcos_eq, Real.mul_rpow (norm_nonneg w) hcos_pos.le, cpow_re_eq_norm_rpow_mul_cos hw0]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg w) α)
  calc (Real.cos w.arg) ^ α = (Real.cos |w.arg|) ^ α := by rw [Real.cos_abs]
    _ ≤ Real.cos (α * |w.arg|) := rpow_cos_le_cos_mul hα0 hα1 (abs_nonneg _) harg
    _ = Real.cos (α * w.arg) := by rw [← Real.cos_abs (α * w.arg), abs_mul, abs_of_pos hα0]

private lemma aestronglyMeasurable_of_scaledParentPDF {α β r : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hα0 : 0 < α) (hβ : 0 < β)
    (h_int : IntegrableOn (fun s ↦ Real.exp (-r * s) * scaledParentPDF α β f x s) (Ioi 0)) :
    AEStronglyMeasurable (f x) (volume.restrict (Ioi 0)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let q : ℝ := β / α
  have hq0 : 0 < q := div_pos hβ hα0
  have h_sc : AEStronglyMeasurable (fun s ↦ f x (s ^ q)) μ₀ := by
    have hmul := (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (r * s)).aestronglyMeasurable.mul
      h_int.aestronglyMeasurable
    refine hmul.congr (Eventually.of_forall fun s ↦ ?_)
    rw [Pi.mul_apply, scaledParentPDF_apply, ← mul_assoc, ← Real.exp_add,
      show r * s + -r * s = 0 by ring, Real.exp_zero, one_mul]
  let m : ℝ → ℝ := h_sc.mk _
  have hm_eq : (fun s ↦ f x (s ^ q)) =ᵐ[μ₀] m := h_sc.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hm_eq)
  let N₀ : Set ℝ := N ∩ Ioi 0
  have hN₀_vol : volume N₀ = 0 := by simpa [μ₀, Measure.restrict_apply hN_meas] using hN_null
  let φ : ℝ → ℝ := fun s ↦ s ^ q
  have himg_null : volume (φ '' N₀) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (DifferentiableOn.rpow_const differentiableOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs.2).ne')
      hN₀_vol
  refine (h_sc.stronglyMeasurable_mk.measurable.comp
    (measurable_id.pow_const q⁻¹)).aestronglyMeasurable.congr ?_
  have hae : ∀ᵐ τ ∂μ₀, τ ∉ φ '' N₀ := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ _).trans_eq himg_null)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with τ (hτ : 0 < τ) hτ_not
  have hφ_inv : φ (τ ^ q⁻¹) = τ := Real.rpow_inv_rpow hτ.le hq0.ne'
  have hs_not_N : τ ^ q⁻¹ ∉ N :=
    fun hsN ↦ hτ_not ⟨τ ^ q⁻¹, ⟨hsN, Real.rpow_pos_of_pos hτ _⟩, hφ_inv⟩
  have h_eq : f x (φ (τ ^ q⁻¹)) = m (τ ^ q⁻¹) := by
    by_contra hne; exact hs_not_N (hN_sub hne)
  simpa [hφ_inv] using h_eq.symm

private lemma measurable_section4PDF_prod (α β : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ section4PDF α β p.2 p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ section4PDF α β p.2 p.1) =
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ ↦
        (β⁻¹ * (p.1 ^ (β / β) / p.2 ^ (1 + 1 / β))) *
          posStablePDF α (p.1 ^ (β / β) / p.2 ^ (1 / β))) := by
    ext p
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    · rw [indicator_of_mem hp, section4PDF_apply, powerSubordinatorPDF_of_pos hp.2 hp.1]
    · rw [indicator_of_notMem hp, section4PDF_apply]
      rcases not_and_or.mp hp with hp1 | hp2
      · rw [powerSubordinatorPDF_of_nonpos_right (not_lt.mp hp1)]
      · rw [powerSubordinatorPDF_of_nonpos_left (not_lt.mp hp2)]
  rw [heq]
  exact (((measurable_const.mul ((measurable_fst.pow_const _).div
    (measurable_snd.pow_const _))).mul ((measurable_posStablePDF α).comp
      ((measurable_fst.pow_const _).div (measurable_snd.pow_const _))))).indicator
    (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma image_rpow_Ioi {q : ℝ} (hq : 0 < q) : (fun τ : ℝ ↦ τ ^ q) '' Ioi 0 = Ioi 0 := by
  ext s; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ Real.rpow_pos_of_pos hτ q,
    fun hs ↦ ⟨s ^ q⁻¹, Real.rpow_pos_of_pos hs _, Real.rpow_inv_rpow hs.le hq.ne'⟩⟩

private lemma injOn_rpow_Ioi {q : ℝ} (hq : 0 < q) : InjOn (fun τ : ℝ ↦ τ ^ q) (Ioi 0) :=
  fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ by
    simpa [Real.rpow_rpow_inv (mem_Ioi.mp hτ₁).le hq.ne',
      Real.rpow_rpow_inv (mem_Ioi.mp hτ₂).le hq.ne'] using congrArg (· ^ q⁻¹) heq

private lemma integrableOn_rpow_subst_iff {α β : ℝ} (hα0 : 0 < α) (hβ : 0 < β) (g : ℝ → ℝ) :
    IntegrableOn g (Ioi 0) ↔
      IntegrableOn (fun τ : ℝ ↦ ((α / β) * τ ^ (α / β - 1)) * g (τ ^ (α / β))) (Ioi 0) := by
  have hq0 : 0 < α / β := div_pos hα0 hβ
  have himg := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (f := fun τ : ℝ ↦ τ ^ (α / β)) (f' := fun τ : ℝ ↦ (α / β) * τ ^ (α / β - 1))
    (fun τ hτ ↦ (((hasDerivAt_id' τ).rpow_const (p := α / β)
      (Or.inl (mem_Ioi.mp hτ).ne')).congr_deriv (by ring)).hasDerivWithinAt)
    (injOn_rpow_Ioi hq0) g
  rw [image_rpow_Ioi hq0] at himg
  refine himg.trans (integrableOn_congr_fun (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi)
  rw [smul_eq_mul, abs_of_pos (mul_pos hq0 (Real.rpow_pos_of_pos hτ _))]

private lemma integral_rpow_subst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α β : ℝ} (hα0 : 0 < α) (hβ : 0 < β) (g : ℝ → F) :
    ∫ s in Ioi (0 : ℝ), g s =
      ∫ τ in Ioi (0 : ℝ), ((α / β) * τ ^ (α / β - 1)) • g (τ ^ (α / β)) := by
  have hq0 : 0 < α / β := div_pos hα0 hβ
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f := fun τ : ℝ ↦ τ ^ (α / β)) (f' := fun τ : ℝ ↦ (α / β) * τ ^ (α / β - 1))
    (fun τ hτ ↦ (((hasDerivAt_id' τ).rpow_const (p := α / β)
      (Or.inl (mem_Ioi.mp hτ).ne')).congr_deriv (by ring)).hasDerivWithinAt)
    (injOn_rpow_Ioi hq0) g
  rw [image_rpow_Ioi hq0] at hsub
  refine hsub.trans (setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_)
  rw [abs_of_pos (mul_pos hq0 (Real.rpow_pos_of_pos hτ _))]

private lemma integrable_subordinated_section4_prod {α β : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ} {w : ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hw : 0 < w.re)
    (h_int : IntegrableOn (fun s ↦ Real.exp (-w.re ^ α * s) * scaledParentPDF α β f x s)
      (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-w * (p.1 : ℂ)) * ((f x p.2 * section4PDF α β p.2 p.1 : ℝ) : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hf_m : AEStronglyMeasurable (f x) μ₀ :=
    aestronglyMeasurable_of_scaledParentPDF hα0 hβ h_int
  have hF_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      Complex.exp (-w * (p.1 : ℂ)) * ((f x p.2 * section4PDF α β p.2 p.1 : ℝ) : ℂ))
      (μ₀.prod μ₀) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (-w * (p.1 : ℂ))) := by fun_prop
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (f x p.2 : ℂ)) (μ₀.prod μ₀) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_m).comp_snd
    have h3 : Measurable (fun p : ℝ × ℝ ↦ (section4PDF α β p.2 p.1 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_section4PDF_prod α β)
    refine (h1.aestronglyMeasurable.mul (h2.mul h3.aestronglyMeasurable)).congr
      (Eventually.of_forall fun p ↦ ?_)
    simp [Complex.ofReal_mul]
  refine (integrable_prod_iff' hF_m).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    refine ((integrableOn_cexp_neg_mul_section4PDF (α := α) hβ hτ hw).const_mul
      (f x τ : ℂ)).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [Complex.ofReal_mul]; ring
  · have h_s : IntegrableOn
        (fun s ↦ w.re ^ (α - 1) * (Real.exp (-w.re ^ α * s) * |scaledParentPDF α β f x s|))
        (Ioi 0) :=
      (h_int.norm.const_mul (w.re ^ (α - 1))).congr (Eventually.of_forall fun s ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
    refine ((integrableOn_rpow_subst_iff hα0 hβ _).mp h_s).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_)
    have hinner : ∫ t in Ioi (0 : ℝ),
        ‖Complex.exp (-w * (t : ℂ)) * ((f x τ * section4PDF α β τ t : ℝ) : ℂ)‖ =
        |f x τ| * realLaplaceTransform (section4PDF α β τ) w.re := by
      rw [realLaplaceTransform_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (section4PDF_nonneg hβ.le), show (-w * (t : ℂ)).re = -w.re * t by simp]
      ring
    have hrhs : (τ ^ (α / β)) ^ (β / α) = τ := by
      simpa [inv_div] using Real.rpow_rpow_inv hτ.le (div_pos hα0 hβ).ne'
    dsimp only
    rw [hinner, realLaplaceTransform_section4PDF hα0 hα1 hβ hτ hw, scaledParentPDF_apply, hrhs]
    ring

/-- Complex right-half-plane Laplace integrability of the Section 4 subordinated PDF `W(x, t)`. -/
theorem integrableOn_cexp_neg_mul_subordinated_section4 {α β : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    {w : ℂ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hw : 0 < w.re)
    (h_int : IntegrableOn (fun s ↦ Real.exp (-w.re ^ α * s) * scaledParentPDF α β f x s)
      (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-w * (t : ℂ)) * (subordinatedPDF f (section4PDF α β) x t : ℂ))
      (Ioi 0) := by
  refine (integrable_subordinated_section4_prod hα0 hα1 hβ hw h_int).integral_prod_left.congr ?_
  filter_upwards with t
  rw [subordinatedPDF_apply, ← integral_complex_ofReal, ← integral_const_mul]

/-- Complex Laplace integral of the Section 4 subordinated PDF `W(x, t)` as a superposition
of `laplaceTransform (section4PDF α β τ) w`. -/
theorem laplaceTransform_subordinatedPDF_section4_eq_integral {α β : ℝ} {f : ℝ → ℝ → ℝ}
    {x : ℝ} {w : ℂ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hw : 0 < w.re)
    (h_int : IntegrableOn (fun s ↦ Real.exp (-w.re ^ α * s) * scaledParentPDF α β f x s)
      (Ioi 0)) :
    laplaceTransform (subordinatedPDF f (section4PDF α β) x) w =
      ∫ τ in Ioi (0 : ℝ), (f x τ : ℂ) * laplaceTransform (section4PDF α β τ) w := by
  rw [laplaceTransform_def]
  have h1 : ∫ t in Ioi (0 : ℝ),
      Complex.exp (-w * (t : ℂ)) * (subordinatedPDF f (section4PDF α β) x t : ℂ) =
      ∫ t in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ),
        Complex.exp (-w * (t : ℂ)) * ((f x τ * section4PDF α β τ t : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [subordinatedPDF_apply, ← integral_complex_ofReal, ← integral_const_mul]
  rw [h1, integral_integral_swap (integrable_subordinated_section4_prod hα0 hα1 hβ hw h_int)]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [laplaceTransform_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [Complex.ofReal_mul]; ring

/-- Complex right-half-plane Laplace transform of the Section 4 subordinated PDF `W(x, t)`. -/
theorem laplaceTransform_subordinatedPDF_section4 {α β : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ} {w : ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hw : 0 < w.re)
    (h_int : IntegrableOn (fun s ↦ Real.exp (-w.re ^ α * s) * scaledParentPDF α β f x s)
      (Ioi 0)) :
    laplaceTransform (subordinatedPDF f (section4PDF α β) x) w =
      w ^ ((α - 1 : ℝ) : ℂ) * laplaceTransform (scaledParentPDF α β f x) (w ^ (α : ℂ)) := by
  rw [laplaceTransform_subordinatedPDF_section4_eq_integral hα0 hα1 hβ hw h_int,
    laplaceTransform_def, ← integral_const_mul,
    integral_rpow_subst hα0 hβ (fun s ↦ w ^ ((α - 1 : ℝ) : ℂ) *
      (Complex.exp (-w ^ (α : ℂ) * (s : ℂ)) * (scaledParentPDF α β f x s : ℂ)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  have hrhs : (τ ^ (α / β)) ^ (β / α) = τ := by
    simpa [inv_div] using Real.rpow_rpow_inv hτ.le (div_pos hα0 hβ).ne'
  rw [laplaceTransform_section4PDF hα0 hα1 hβ hτ hw, Complex.real_smul,
    scaledParentPDF_apply, hrhs]
  push_cast; ring

/-- Real Laplace integrability of the Section 4 subordinated PDF `W(x, t)` for `u > 0`. -/
theorem integrableOn_exp_neg_mul_subordinated_section4 {α β u : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hu : 0 < u)
    (h_int : IntegrableOn (fun s ↦ Real.exp (-u ^ α * s) * scaledParentPDF α β f x s) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) * subordinatedPDF f (section4PDF α β) x t)
      (Ioi 0) := by
  have hc := (integrableOn_cexp_neg_mul_subordinated_section4 hα0 hα1 hβ (w := (u : ℂ))
    (by simpa using hu) (by simpa using h_int)).re
  refine hc.congr (Eventually.of_forall fun t ↦ ?_)
  simp [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

/-- Real Laplace integral of the Section 4 subordinated PDF `W(x, t)` as a superposition
of `realLaplaceTransform (section4PDF α β τ) u`. -/
theorem realLaplaceTransform_subordinatedPDF_section4_eq_integral {α β u : ℝ} {f : ℝ → ℝ → ℝ}
    {x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hu : 0 < u)
    (h_int : IntegrableOn (fun s ↦ Real.exp (-u ^ α * s) * scaledParentPDF α β f x s) (Ioi 0)) :
    realLaplaceTransform (subordinatedPDF f (section4PDF α β) x) u =
      ∫ τ in Ioi 0, f x τ * realLaplaceTransform (section4PDF α β τ) u := by
  apply Complex.ofReal_inj.mp
  rw [← laplaceTransform_ofReal,
    laplaceTransform_subordinatedPDF_section4_eq_integral hα0 hα1 hβ (w := (u : ℂ))
      (by simpa using hu) (by simpa using h_int),
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [laplaceTransform_ofReal, Complex.ofReal_mul]

/-- Real Laplace transform of the Section 4 subordinated PDF `W(x, t)`. -/
theorem realLaplaceTransform_subordinatedPDF_section4 {α β u : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hu : 0 < u)
    (h_int : IntegrableOn (fun s ↦ Real.exp (-u ^ α * s) * scaledParentPDF α β f x s) (Ioi 0)) :
    realLaplaceTransform (subordinatedPDF f (section4PDF α β) x) u =
      u ^ (α - 1) * realLaplaceTransform (scaledParentPDF α β f x) (u ^ α) := by
  apply Complex.ofReal_inj.mp
  rw [← laplaceTransform_ofReal,
    laplaceTransform_subordinatedPDF_section4 hα0 hα1 hβ (w := (u : ℂ))
      (by simpa using hu) (by simpa using h_int),
    Complex.ofReal_mul, ← Complex.ofReal_cpow hu.le, ← Complex.ofReal_cpow hu.le,
    ← laplaceTransform_ofReal]

/-- Chain rule for the time-rescaled parent PDF `f₁(x, τ) = f(x, τ ^ (β / α))`. -/
theorem hasDerivAt_scaledParentPDF_comp {α β τ d : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hτ : 0 < τ) (hf : HasDerivAt (f x) d (τ ^ (β / α))) :
    HasDerivAt (scaledParentPDF α β f x) (d * ((β / α) * τ ^ (β / α - 1))) τ := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ (β / α)) ((β / α) * τ ^ (β / α - 1)) τ := by
    simpa using (hasDerivAt_id' τ).rpow_const (p := β / α) (Or.inl hτ.ne')
  simpa only [scaledParentPDF_def, Function.comp_def] using hf.comp τ hd

/-- Fokker–Planck chain rule for `scaledParentPDF`. -/
theorem hasDerivAt_scaledParentPDF {α β τ : ℝ} {F : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hτ : 0 < τ)
    (hf : HasDerivAt (f x) (fokkerPlanck1D F (fun y ↦ f y (τ ^ (β / α))) x) (τ ^ (β / α))) :
    HasDerivAt (scaledParentPDF α β f x)
      (fokkerPlanck1D F (fun y ↦ scaledParentPDF α β f y τ) x * ((β / α) * τ ^ (β / α - 1)))
      τ := by
  simpa only [fokkerPlanck1D_scaledParentPDF] using hasDerivAt_scaledParentPDF_comp hτ hf

/-! ### Part 4: Free-Field Mean Square Displacement and Diffusive Regimes (Eqs. (44)–(46)) -/

/-- Integrability of the first moment `τ ↦ τ * section4PDF α β τ t` on `(0, ∞)`. -/
theorem integrableOn_id_mul_section4PDF {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ht : 0 < t) : IntegrableOn (fun τ ↦ τ * section4PDF α β τ t) (Ioi 0) := by
  simpa only [section4PDF_apply] using integrableOn_id_mul_powerSubordinatorPDF hα0 hα1 hβ ht

/-- Integrability of `x ↦ x ^ 2 * subordinatedPDF freeParentPDF (section4PDF α β) x t`. -/
theorem integrable_sq_mul_subordinated_freeParentPDF_section4 {α β t : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ x ^ 2 * subordinatedPDF freeParentPDF (section4PDF α β) x t) :=
  integrable_sq_mul_subordinated_freeParentPDF (fun _ _ ↦ section4PDF_nonneg hβ.le)
    (integrableOn_id_mul_section4PDF hα0 hα1 hβ ht)

/-- Integral representation of the free-field MSD under `section4PDF`. -/
theorem msd_subordinated_freeParentPDF_section4 {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (ht : 0 < t) :
    msd (subordinatedPDF freeParentPDF (section4PDF α β)) t =
      2 * ∫ τ in Ioi 0, τ * section4PDF α β τ t :=
  msd_subordinated_freeParentPDF (fun _ _ ↦ section4PDF_nonneg hβ.le)
    (integrableOn_id_mul_section4PDF hα0 hα1 hβ ht)

/-- Closed-form free-field MSD of the Section 4 subordinated process for `t > 0`. -/
theorem msd_section4_eq {α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ht : 0 < t) :
    msd (subordinatedPDF freeParentPDF (section4PDF α β)) t =
      (2 * Real.Gamma (β / α) / (α * Real.Gamma β)) * t ^ β := by
  rw [msd_subordinated_freeParentPDF_section4 hα0 hα1 hβ ht]
  have hmom := integral_id_mul_powerSubordinatorPDF (a := β) hα0 hα1 hβ ht
  simp_rw [← section4PDF_apply] at hmom
  rw [hmom]
  ring

/-- Laplace integrability of `t ↦ msd (subordinatedPDF freeParentPDF (section4PDF α β)) t`. -/
theorem integrableOn_exp_neg_mul_msd_section4 {α β u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hu : 0 < u) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) *
      msd (subordinatedPDF freeParentPDF (section4PDF α β)) t) (Ioi 0) := by
  have hint := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β) (by linarith)
    one_pos hu).const_mul (2 * Real.Gamma (β / α) / (α * Real.Gamma β))
  refine hint.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
  dsimp only
  rw [msd_section4_eq hα0 hα1 hβ ht, Real.rpow_one]
  ring

private lemma integrable_msd_section4_laplace_prod {α β u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hu : 0 < u) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-u * p.1) * (p.2 * section4PDF α β p.2 p.1))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hF_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      Real.exp (-u * p.1) * (p.2 * section4PDF α β p.2 p.1)) (μ₀.prod μ₀) :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-u * p.1)).mul
      (measurable_snd.mul (measurable_section4PDF_prod α β))).aestronglyMeasurable
  refine (integrable_prod_iff' hF_m).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    exact ((integrableOn_exp_neg_mul_section4PDF (α := α) hβ hτ hu).const_mul τ).congr
      (Eventually.of_forall fun t ↦ by ring)
  · have h_s : IntegrableOn (fun s ↦ u ^ (α - 1) * (s ^ (β / α) * Real.exp (-u ^ α * s)))
        (Ioi 0) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β / α)
        (by linarith [div_pos hβ hα0]) one_pos (Real.rpow_pos_of_pos hu α)).const_mul
        (u ^ (α - 1))).congr (Eventually.of_forall fun s ↦ by dsimp only; rw [Real.rpow_one])
    refine ((integrableOn_rpow_subst_iff hα0 hβ _).mp h_s).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_)
    have hinner : ∫ t in Ioi (0 : ℝ), ‖Real.exp (-u * t) * (τ * section4PDF α β τ t)‖ =
        τ * realLaplaceTransform (section4PDF α β τ) u := by
      rw [realLaplaceTransform_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hτ.le
        (section4PDF_nonneg hβ.le)))]
      ring
    have hrhs : (τ ^ (α / β)) ^ (β / α) = τ := by
      simpa [inv_div] using Real.rpow_rpow_inv hτ.le (div_pos hα0 hβ).ne'
    dsimp only
    rw [hinner, realLaplaceTransform_section4PDF hα0 hα1 hβ hτ hu, hrhs]
    ring

/-- Fubini intermediate representation of the real Laplace transform of the Section 4 MSD. -/
theorem realLaplaceTransform_msd_section4_eq_fubini {α β u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hu : 0 < u) :
    realLaplaceTransform (msd (subordinatedPDF freeParentPDF (section4PDF α β))) u =
      2 * ∫ τ in Ioi 0, τ * realLaplaceTransform (section4PDF α β τ) u := by
  rw [realLaplaceTransform_def]
  have h1 : ∫ t in Ioi (0 : ℝ),
      Real.exp (-u * t) * msd (subordinatedPDF freeParentPDF (section4PDF α β)) t =
      2 * ∫ t in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ),
        Real.exp (-u * t) * (τ * section4PDF α β τ t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [msd_subordinated_freeParentPDF_section4 hα0 hα1 hβ ht,
      mul_left_comm (Real.exp (-u * t)) 2 _, ← integral_const_mul (Real.exp (-u * t))]
  rw [h1, integral_integral_swap (integrable_msd_section4_laplace_prod hα0 hα1 hβ hu)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [realLaplaceTransform_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Variable-substituted integral form of the Laplace transform of the Section 4 MSD. -/
theorem realLaplaceTransform_msd_section4_eq_sub {α β u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hu : 0 < u) :
    realLaplaceTransform (msd (subordinatedPDF freeParentPDF (section4PDF α β))) u =
      2 * u ^ (α - 1) * ∫ s in Ioi 0, s ^ (β / α) * Real.exp (-u ^ α * s) := by
  rw [realLaplaceTransform_msd_section4_eq_fubini hα0 hα1 hβ hu, mul_assoc]
  congr 1
  rw [← integral_const_mul, integral_rpow_subst hα0 hβ
    (fun s ↦ u ^ (α - 1) * (s ^ (β / α) * Real.exp (-u ^ α * s)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  have hrhs : (τ ^ (α / β)) ^ (β / α) = τ := by
    simpa [inv_div] using Real.rpow_rpow_inv hτ.le (div_pos hα0 hβ).ne'
  rw [realLaplaceTransform_section4PDF hα0 hα1 hβ hτ hu, smul_eq_mul, hrhs]
  ring

/-- Exact real Laplace transform of the Section 4 free-field MSD. -/
theorem realLaplaceTransform_msd_section4 {α β u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hu : 0 < u) :
    realLaplaceTransform (msd (subordinatedPDF freeParentPDF (section4PDF α β))) u =
      2 * Real.Gamma ((β + α) / α) / u ^ (β + 1) := by
  rw [realLaplaceTransform_msd_section4_eq_sub hα0 hα1 hβ hu]
  have hint : ∫ s in Ioi (0 : ℝ), s ^ (β / α) * Real.exp (-u ^ α * s) =
      Real.Gamma (β / α + 1) / (u ^ α) ^ (β / α + 1) := by
    have hr := realLaplaceTransform_rpow (α := β / α) (p := u ^ α)
      (by linarith [div_pos hβ hα0]) (Real.rpow_pos_of_pos hu α)
    rw [realLaplaceTransform_def] at hr
    exact (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _).trans hr
  have hpow : (u ^ α) ^ (β / α + 1) = u ^ (β + α) := by
    rw [← Real.rpow_mul hu.le]; congr 1; field_simp [hα0.ne']
  have hdiv : u ^ (α - 1) / u ^ (β + α) = (u ^ (β + 1))⁻¹ := by
    rw [← Real.rpow_sub hu, ← Real.rpow_neg hu.le]; congr 1; ring
  have hgam : (β + α) / α = β / α + 1 := by field_simp [hα0.ne']
  rw [hint, hpow, hgam]
  calc 2 * u ^ (α - 1) * (Real.Gamma (β / α + 1) / u ^ (β + α))
      = 2 * Real.Gamma (β / α + 1) * (u ^ (α - 1) / u ^ (β + α)) := by ring
    _ = 2 * Real.Gamma (β / α + 1) / u ^ (β + 1) := by rw [hdiv, ← div_eq_mul_inv]

/-- Explicit Laplace consistency verifying that the physical-time MSD power law transforms into
the exact Gamma-ratio Laplace transform. -/
theorem realLaplaceTransform_msd_section4_eq_laplace_rpow {α β u : ℝ} (hα0 : 0 < α)
    (hβ : 0 < β) (hu : 0 < u) :
    realLaplaceTransform (fun t ↦ (2 * Real.Gamma (β / α) / (α * Real.Gamma β)) * t ^ β) u =
      2 * Real.Gamma ((β + α) / α) / u ^ (β + 1) := by
  rw [realLaplaceTransform_const_mul, realLaplaceTransform_rpow (by linarith) hu,
    Real.Gamma_add_one hβ.ne', show (β + α) / α = β / α + 1 by field_simp [hα0.ne'],
    Real.Gamma_add_one (div_pos hβ hα0).ne']
  field_simp [hα0.ne', hβ.ne', (Real.Gamma_pos_of_pos hβ).ne']

/-- Subdiffusive regime for `0 < β < 1`. -/
theorem section4_diffusiveRegime_subdiffusive {β : ℝ} (_h0 : 0 < β) (h1 : β < 1) :
    diffusiveRegimeOfExponent β = .subdiffusive := by
  simp [h1]

/-- Normal-diffusion regime for `β = 1`. -/
theorem section4_diffusiveRegime_normalDiffusive {β : ℝ} (h1 : β = 1) :
    diffusiveRegimeOfExponent β = .normalDiffusive := by
  simp [h1]

/-- Superdiffusive regime for `1 < β < 2`. -/
theorem section4_diffusiveRegime_superdiffusive {β : ℝ} (h1 : 1 < β) (_h2 : β < 2) :
    diffusiveRegimeOfExponent β = .superdiffusive := by
  simp [h1]

/-- Diffusive regime trichotomy for the Section 4 power-scaled subordinator (`0 < β < 2`). -/
theorem section4_diffusiveRegime {β : ℝ} :
    (0 < β → β < 1 → diffusiveRegimeOfExponent β = .subdiffusive) ∧
      (β = 1 → diffusiveRegimeOfExponent β = .normalDiffusive) ∧
      (1 < β → β < 2 → diffusiveRegimeOfExponent β = .superdiffusive) :=
  ⟨fun h0 h1 ↦ section4_diffusiveRegime_subdiffusive h0 h1,
    fun h1 ↦ section4_diffusiveRegime_normalDiffusive h1,
    fun h1 h2 ↦ section4_diffusiveRegime_superdiffusive h1 h2⟩

end Papers.arxiv_1411_3488
