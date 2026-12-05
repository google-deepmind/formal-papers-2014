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

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Stable.Exponent
public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Smooth

import PaperLib.Probability.LevyProcess.StableDifferenceMoment
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Positive Alpha-Stable Subordinator Family and Laplace Identities

Canonical positive $\alpha$-stable law (`0 < α < 1`) with Laplace transform $\exp(-u^\alpha)$,
density $\psi_\alpha$, negative fractional moments, exponential negative-power integrability,
the two-parameter subordinator $s_{a,b}(t) = t^a Z^{-b}$ with density $g_{a,b}(\tau, t)$, and
Laplace identities (Eqs. (8)--(12), (19)--(22), (31)--(33)) from `arXiv:1411.3488v1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set LaplaceTransform TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_1411_3488

/-! ### Part 1: Canonical Positive Alpha-Stable RV and Density -/

/-- Canonical `S₀` scale `(cos (π * α / 2)) ^ (1 / α)` giving Laplace exponent `-u ^ α`. -/
def posStableScale (α : ℝ) : ℝ≥0 := Real.toNNReal ((Real.cos (Real.pi * α / 2)) ^ (1 / α))

/-- Pointwise unfolding of `posStableScale`. -/
theorem posStableScale_apply (α : ℝ) :
    posStableScale α = Real.toNNReal ((Real.cos (Real.pi * α / 2)) ^ (1 / α)) := by
  rw [posStableScale]

/-- Definitional unfolding of `posStableScale`. -/
theorem posStableScale_def :
    posStableScale = fun α ↦ Real.toNNReal ((Real.cos (Real.pi * α / 2)) ^ (1 / α)) :=
  funext posStableScale_apply

/-- Canonical `S₀` location corresponding to `S₁` location `0` for `0 < α < 1`. -/
def posStableLocation (α : ℝ) : ℝ := (posStableScale α : ℝ) * Real.tan (Real.pi * α / 2)

/-- Pointwise unfolding of `posStableLocation`. -/
theorem posStableLocation_apply (α : ℝ) :
    posStableLocation α = (posStableScale α : ℝ) * Real.tan (Real.pi * α / 2) := by
  rw [posStableLocation]

/-- Definitional unfolding of `posStableLocation`. -/
theorem posStableLocation_def :
    posStableLocation = fun α ↦ (posStableScale α : ℝ) * Real.tan (Real.pi * α / 2) :=
  funext posStableLocation_apply

/-- Canonical positive `α`-stable probability law with Laplace transform `exp (-u ^ α)`. -/
def posStableMeasure (α : ℝ) : Measure ℝ :=
  stableMeasure α 1 (posStableScale α) (posStableLocation α)

/-- Pointwise unfolding of `posStableMeasure`. -/
theorem posStableMeasure_apply (α : ℝ) :
    posStableMeasure α = stableMeasure α 1 (posStableScale α) (posStableLocation α) := by
  rw [posStableMeasure]

/-- Definitional unfolding of `posStableMeasure`. -/
theorem posStableMeasure_def :
    posStableMeasure = fun α ↦ stableMeasure α 1 (posStableScale α) (posStableLocation α) :=
  funext posStableMeasure_apply

/-- Density `ψ_α` of the canonical positive `α`-stable law `posStableMeasure α`. -/
def posStablePDF (α x : ℝ) : ℝ :=
  stablePDFReal α 1 (posStableScale α) (posStableLocation α) x

/-- Pointwise unfolding of `posStablePDF`. -/
theorem posStablePDF_apply (α x : ℝ) :
    posStablePDF α x = stablePDFReal α 1 (posStableScale α) (posStableLocation α) x := by
  rw [posStablePDF]

/-- Definitional unfolding of `posStablePDF`. -/
theorem posStablePDF_def :
    posStablePDF = fun α x ↦ stablePDFReal α 1 (posStableScale α) (posStableLocation α) x :=
  funext fun α ↦ funext (posStablePDF_apply α)

private lemma cos_pi_mul_div_two_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.cos (Real.pi * α / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- For `0 < α < 1`, `posStableScale α` is strictly positive. -/
theorem posStableScale_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < posStableScale α := by
  rw [posStableScale_apply, Real.toNNReal_pos]
  exact Real.rpow_pos_of_pos (cos_pi_mul_div_two_pos hα0 hα1) _

/-- Real coercion of `posStableScale α` for `0 < α < 1`. -/
theorem coe_posStableScale {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (posStableScale α : ℝ) = (Real.cos (Real.pi * α / 2)) ^ (1 / α) := by
  rw [posStableScale_apply]
  exact Real.coe_toNNReal _ (Real.rpow_nonneg (cos_pi_mul_div_two_pos hα0 hα1).le _)

/-- The `α`-th power of `posStableScale α` equals `cos (π * α / 2)` for `0 < α < 1`. -/
theorem coe_posStableScale_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (posStableScale α : ℝ) ^ α = Real.cos (Real.pi * α / 2) := by
  rw [coe_posStableScale hα0 hα1, ← Real.rpow_mul (cos_pi_mul_div_two_pos hα0 hα1).le,
    one_div_mul_cancel hα0.ne', Real.rpow_one]

/-- The `S₁` location parameter of `posStableMeasure α` vanishes away from `α = 1`. -/
theorem stableS1Location_posStable {α : ℝ} (hα1 : α < 1) :
    stableS1Location α 1 (posStableScale α) (posStableLocation α) = 0 := by
  rw [stableS1Location_of_ne_one hα1.ne 1, posStableLocation_apply]; ring

/-- For `0 < α < 1`, `posStableMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_posStableMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (posStableMeasure α) := by
  rw [posStableMeasure_apply]
  exact isProbabilityMeasure_stableMeasure ⟨hα0, hα1.le.trans one_le_two⟩ (by norm_num) _ _

/-- For `0 < α < 1`, `posStableMeasure α` has density `posStablePDF α`. -/
theorem posStableMeasure_eq_withDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    posStableMeasure α = volume.withDensity fun x ↦ ENNReal.ofReal (posStablePDF α x) := by
  rw [posStableMeasure_apply, stableMeasure_eq_withDensity_ofReal α 1
    (posStableScale_pos hα0 hα1) (posStableLocation α)]
  simp_rw [posStablePDF_apply]

/-- The topological support of `posStableMeasure α` is `[0, ∞)` for `0 < α < 1`. -/
theorem posStableMeasure_support {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (posStableMeasure α).support = Ici 0 := by
  rw [posStableMeasure_apply, support_stableMeasure_one_of_lt_one ⟨hα0, hα1⟩
    (posStableScale_pos hα0 hα1), stableS1Location_posStable hα1]

/-- For `0 < α < 1`, `posStableMeasure α` assigns measure zero to `{0}`. -/
@[simp]
theorem posStableMeasure_singleton_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    posStableMeasure α {0} = 0 := by
  rw [posStableMeasure_apply]; exact stableMeasure_singleton (posStableScale_pos hα0 hα1) 0

/-- For `0 < α < 1`, `posStableMeasure α` assigns measure zero to `(-∞, 0]`. -/
@[simp]
theorem posStableMeasure_Iic_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    posStableMeasure α (Iic 0) = 0 := by
  have hIio : posStableMeasure α (Iio 0) = 0 := measure_mono_null (fun x hx ↦ by
    simpa [posStableMeasure_support hα0 hα1, not_le] using hx) Measure.measure_compl_support
  exact measure_mono_null (fun x hx ↦ (lt_or_eq_of_le (mem_Iic.mp hx)).elim Or.inl Or.inr)
    (measure_union_null hIio (posStableMeasure_singleton_zero hα0 hα1))

/-- Almost every sample under `posStableMeasure α` is strictly positive for `0 < α < 1`. -/
theorem ae_pos_posStableMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ x ∂posStableMeasure α, 0 < x := by
  rw [ae_iff]; simpa [Iic_def, not_lt] using posStableMeasure_Iic_zero hα0 hα1

/-- Nonnegativity of `posStablePDF`. -/
theorem posStablePDF_nonneg (α x : ℝ) : 0 ≤ posStablePDF α x := by
  rw [posStablePDF_apply]; exact stablePDFReal_nonneg _ _ _ _ _

/-- For `0 < α < 1`, `posStablePDF α x` is strictly positive iff `0 < x`. -/
@[simp]
theorem posStablePDF_pos_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    0 < posStablePDF α x ↔ 0 < x := by
  rw [posStablePDF_apply, stablePDFReal_one_pos_iff_of_lt_one ⟨hα0, hα1⟩
    (posStableScale_pos hα0 hα1), stableS1Location_posStable hα1]

/-- For `0 < α < 1`, `posStablePDF α x` vanishes for `x ≤ 0`. -/
@[simp]
theorem posStablePDF_eq_zero_of_nonpos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : x ≤ 0) :
    posStablePDF α x = 0 :=
  le_antisymm (not_lt.mp ((posStablePDF_pos_iff hα0 hα1 x).not.mpr (not_lt.mpr hx)))
    (posStablePDF_nonneg α x)

/-- Continuity of `posStablePDF α`. -/
@[fun_prop]
theorem continuous_posStablePDF (α : ℝ) : Continuous (posStablePDF α) := by
  rw [posStablePDF_def]; exact continuous_stablePDFReal _ _ _ _

/-- Measurability of `posStablePDF α`. -/
@[fun_prop]
theorem measurable_posStablePDF (α : ℝ) : Measurable (posStablePDF α) :=
  (continuous_posStablePDF α).measurable

/-- Smoothness of `posStablePDF α`. -/
@[fun_prop]
theorem contDiff_posStablePDF (α : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (posStablePDF α) := by
  rw [posStablePDF_def]; exact contDiff_stablePDFReal _ _ _ _

/-- Global Lebesgue integrability of `posStablePDF α`. -/
theorem integrable_posStablePDF (α : ℝ) : Integrable (posStablePDF α) := by
  rw [posStablePDF_def]; exact integrable_stablePDFReal _ _ _ _

private lemma integral_posStableMeasure_eq_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂posStableMeasure α = ∫ x in Ioi 0, posStablePDF α x • f x := by
  rw [posStableMeasure_eq_withDensity hα0 hα1, integral_withDensity_eq_integral_toReal_smul
    (measurable_posStablePDF α).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [posStablePDF_eq_zero_of_nonpos hα0 hα1 (not_lt.mp hx), zero_smul]]
  simp_rw [ENNReal.toReal_ofReal (posStablePDF_nonneg α _)]

/-- For `0 < α < 1`, `posStablePDF α` integrates to `1` over `(0, ∞)`. -/
theorem integral_posStablePDF_eq_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ x in Ioi 0, posStablePDF α x = 1 := by
  have : IsProbabilityMeasure (posStableMeasure α) :=
    isProbabilityMeasure_posStableMeasure hα0 hα1
  simpa [Measure.real] using (integral_posStableMeasure_eq_Ioi hα0 hα1 (fun _ ↦ (1 : ℝ))).symm

/-- For `0 ≤ u`, `t ↦ Real.exp (-u * t) * posStablePDF α t` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_posStablePDF {α u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) * posStablePDF α t) (Ioi 0) :=
  (integrable_posStablePDF α).integrableOn.mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (posStablePDF_nonneg α t))]
      exact mul_le_of_le_one_left (posStablePDF_nonneg α t)
        (Real.exp_le_one_iff.mpr (by nlinarith)))

/-- Real Laplace transform `∫ t in Ioi 0, posStablePDF α t * exp (-u * t) = exp (-u ^ α)`. -/
theorem integral_posStablePDF_exp_neg_mul {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 ≤ u) :
    ∫ t in Ioi 0, posStablePDF α t * Real.exp (-u * t) = Real.exp (-u ^ α) := by
  have hα2 : α ∈ Ioo 0 2 := ⟨hα0, hα1.trans one_lt_two⟩
  have hmgf : mgf id (posStableMeasure α) (-u) = Real.exp (-u ^ α) := by
    rw [posStableMeasure_apply, mgf_id_stableMeasure_eq_exp_integral hα2 (by norm_num) _ _
        (by nlinarith [NNReal.coe_nonneg (posStableScale α)]),
      integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one hα2 hα1.ne (by norm_num)
        (by nlinarith [NNReal.coe_nonneg (posStableScale α)]),
      posStableLocation_apply,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (neg_nonpos.mpr hu)),
      show -((posStableScale α : ℝ) * -u) = (posStableScale α : ℝ) * u by ring,
      Real.mul_rpow (NNReal.coe_nonneg _) hu, coe_posStableScale_rpow hα0 hα1]
    congr 1; field_simp [(cos_pi_mul_div_two_pos hα0 hα1).ne']; ring
  simpa [mgf, neg_mul, integral_posStableMeasure_eq_Ioi hα0 hα1] using hmgf

/-- Unilateral real Laplace transform `realLaplaceTransform (posStablePDF α) u = exp (-u ^ α)`. -/
theorem realLaplaceTransform_posStablePDF {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 ≤ u) :
    realLaplaceTransform (posStablePDF α) u = Real.exp (-u ^ α) := by
  rw [realLaplaceTransform_def, ← integral_posStablePDF_exp_neg_mul hα0 hα1 hu]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- Complex half-plane Laplace integral of `posStablePDF α` on `{w : ℂ | 0 ≤ w.re}`. -/
theorem integral_posStablePDF_cexp_neg_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : ℂ}
    (hw : 0 ≤ w.re) :
    ∫ t in Ioi (0 : ℝ), (posStablePDF α t : ℂ) * Complex.exp (-w * (t : ℂ)) =
      Complex.exp (-(w ^ (α : ℂ))) := by
  have : IsProbabilityMeasure (posStableMeasure α) :=
    isProbabilityMeasure_posStableMeasure hα0 hα1
  have hc := integral_cexp_neg_mul_eq (P := posStableMeasure α) hα0 measurable_id
    ((ae_pos_posStableMeasure hα0 hα1).mono fun _ h ↦ h.le) (fun t ht ↦ by
      rw [mul_one, ← integral_posStablePDF_exp_neg_mul hα0 hα1 ht.le,
        integral_posStableMeasure_eq_Ioi hα0 hα1]
      simp [smul_eq_mul]) hw
  simp only [Complex.ofReal_one, mul_one] at hc
  rw [← hc, integral_posStableMeasure_eq_Ioi hα0 hα1]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ Complex.real_smul

/-- Complex Laplace transform `laplaceTransform (posStablePDF α) w = exp (-(w ^ α))` on
`{w : ℂ | 0 ≤ w.re}`. -/
theorem laplaceTransform_posStablePDF {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : ℂ}
    (hw : 0 ≤ w.re) :
    laplaceTransform (posStablePDF α) w = Complex.exp (-(w ^ (α : ℂ))) := by
  rw [laplaceTransform_def, ← integral_posStablePDF_cexp_neg_mul hα0 hα1 hw]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

private lemma lintegral_rpow_neg_mul_posStablePDF {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : 0 < q) :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ (-q) * posStablePDF α z) =
      ENNReal.ofReal (Real.Gamma (q / α) / (α * Real.Gamma q)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u z ↦ u ^ (q - 1) * Real.exp (-(z * u)) * posStablePDF α z
  have hF_nn u z (hu : 0 ≤ u) : 0 ≤ F u z :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hu _) (Real.exp_nonneg _)) (posStablePDF_nonneg α z)
  have hinner_u z (hz : 0 < z) : ∫⁻ u, ENNReal.ofReal (F u z) ∂μ₀ =
      ENNReal.ofReal (Real.Gamma q * (z ^ (-q) * posStablePDF α z)) := by
    have hi : IntegrableOn (fun u ↦ F u z) (Ioi 0) :=
      (IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < q - 1)
        one_pos hz) (fun u _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hF_nn u z hu.le),
      integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hq hz, one_div,
      Real.inv_rpow hz.le, Real.rpow_neg hz.le, mul_assoc, mul_left_comm]
  have hinner_z u (hu : 0 < u) :
      ∫⁻ z, ENNReal.ofReal (F u z) ∂μ₀ = ENNReal.ofReal (u ^ (q - 1) * Real.exp (-u ^ α)) := by
    have hi : IntegrableOn (fun z ↦ F u z) (Ioi 0) := IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_posStablePDF (α := α) hu.le).const_mul (u ^ (q - 1)))
      (fun z _ ↦ by dsimp [F]; rw [show -(z * u) = -u * z by ring, mul_assoc]) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦ hF_nn u z hu.le),
      show ∫ z in Ioi (0 : ℝ), F u z =
        u ^ (q - 1) * ∫ z in Ioi (0 : ℝ), posStablePDF α z * Real.exp (-u * z) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
          dsimp [F]; rw [show -(z * u) = -u * z by ring]; ring,
      integral_posStablePDF_exp_neg_mul hα0 hα1 hu.le]
  have houter : ∫⁻ u, ENNReal.ofReal (u ^ (q - 1) * Real.exp (-u ^ α)) ∂μ₀ =
      ENNReal.ofReal (Real.Gamma (q / α) / α) := by
    have hi : IntegrableOn (fun u ↦ u ^ (q - 1) * Real.exp (-u ^ α)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < q - 1) hα0 one_pos
    have hc := integral_Ioi_rpow_mul_cexp_neg_mul_rpow hα0 hq (w := (1 : ℂ)) (by simp)
    have hre : ((∫ u in Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-u ^ α) : ℝ) : ℂ) =
        ((Real.Gamma (q / α) / α : ℝ) : ℂ) := by
      have heq : ∫ u in Ioi (0 : ℝ), ((u ^ (q - 1) * Real.exp (-u ^ α) : ℝ) : ℂ) =
          ∫ u in Ioi (0 : ℝ), ((u ^ (q - 1) : ℝ) : ℂ) * Complex.exp (-1 * ((u ^ α : ℝ) : ℂ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [Complex.ofReal_exp]
      rw [← integral_complex_ofReal, heq, hc]; simp
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioi
      fun u hu ↦ mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)),
      Complex.ofReal_inj.mp hre]
  have hFm : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F p.2 p.1)) := by
    dsimp [F]; fun_prop
  refine (ENNReal.mul_right_inj (a := ENNReal.ofReal (Real.Gamma q))
    (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos hq)).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hq).le,
    show Real.Gamma q * (Real.Gamma (q / α) / (α * Real.Gamma q)) =
      Real.Gamma (q / α) / α by field_simp [(Real.Gamma_pos_of_pos hq).ne', hα0.ne'],
    ← houter, ← lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hinner_z),
    ← lintegral_lintegral_swap hFm.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ by
    dsimp only; rw [hinner_u z hz, ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hq).le])

/-- For `0 < α < 1` and `q > 0`, `z ↦ z ^ (-q) * posStablePDF α z` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_neg_mul_posStablePDF {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : 0 < q) : IntegrableOn (fun z ↦ z ^ (-q) * posStablePDF α z) (Ioi 0) :=
  ⟨(by fun_prop : Measurable _).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
      mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)),
      lintegral_rpow_neg_mul_posStablePDF hα0 hα1 hq]
    exact ENNReal.ofReal_lt_top⟩

/-- Exact negative fractional moment:
`∫ z in Ioi 0, z ^ (-q) * posStablePDF α z = Real.Gamma (q / α) / (α * Real.Gamma q)`. -/
theorem integral_rpow_neg_mul_posStablePDF {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) :
    ∫ z in Ioi 0, z ^ (-q) * posStablePDF α z = Real.Gamma (q / α) / (α * Real.Gamma q) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
    mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))
    (by fun_prop : Measurable _).aestronglyMeasurable,
    lintegral_rpow_neg_mul_posStablePDF hα0 hα1 hq]
  exact ENNReal.toReal_ofReal (div_nonneg (Real.Gamma_pos_of_pos (div_pos hq hα0)).le
    (mul_nonneg hα0.le (Real.Gamma_pos_of_pos hq).le))

private lemma gamma_ge_rpow_mul_exp_neg {y R : ℝ} (hy : 1 ≤ y) (hR : 1 ≤ R) :
    R ^ (y - 1) * Real.exp (-R) ≤ Real.Gamma y := by
  have hR0 : 0 < R := by linarith
  rw [Real.Gamma_eq_integral (by linarith)]
  have hint : IntegrableOn (fun x ↦ Real.exp (-x) * x ^ (y - 1)) (Ioi 0) := by
    simpa [mul_comm, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < y - 1) one_pos one_pos
  have h1 := setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hx.le _))
    (Ioi_subset_Ioi hR0.le).eventuallySubset
  have h2 := setIntegral_mono_on ((integrableOn_exp_neg_Ioi R).mul_const _)
    (hint.mono_set (Ioi_subset_Ioi hR0.le)) measurableSet_Ioi fun x hx ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR0.le hx.le (by linarith)) (Real.exp_nonneg _)
  rw [integral_mul_const, integral_exp_neg_Ioi R, mul_comm] at h2
  exact h2.trans h1

/-- For `0 < α < 1` and any `A : ℝ`, `z ↦ Real.exp (A * z ^ (-α)) * posStablePDF α z` is
integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_rpow_neg_posStablePDF {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : ℝ) : IntegrableOn (fun z ↦ Real.exp (A * z ^ (-α)) * posStablePDF α z) (Ioi 0) := by
  by_cases hA : A ≤ 0
  · refine (integrable_posStablePDF α).integrableOn.mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (posStablePDF_nonneg α z))]
        exact mul_le_of_le_one_left (posStablePDF_nonneg α z) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg hA (Real.rpow_nonneg hz.le _))))
  · push Not at hA
    let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else A ^ n / (n * α * Real.Gamma (n * α))
    have hc_nn (n : ℕ) : 0 ≤ c n := by
      by_cases hn : n = 0
      · simp [c, hn]
      · simp only [c, hn, ↓reduceIte]; positivity
    have hc_sum : Summable c := by
      let R : ℝ := max 1 ((2 * A) ^ α⁻¹)
      have hRA : 2 * A ≤ R ^ α :=
        (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one] :
          2 * A = ((2 * A) ^ α⁻¹) ^ α).trans_le
            (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hα0.le)
      obtain ⟨N, hN⟩ := exists_nat_gt α⁻¹
      refine Summable.of_norm_bounded_eventually_nat
        (summable_geometric_two.mul_left (R * Real.exp R))
        (eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
      have hn0 : n ≠ 0 := by omega
      have hna : 1 ≤ (n : ℝ) * α := (inv_mul_cancel₀ hα0.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right (hN.le.trans (Nat.cast_le.mpr ((le_max_left N 1).trans hn)))
          hα0.le)
      have hR1 : 1 ≤ R := le_max_left _ _
      have hna_pos : 0 < (n : ℝ) * α := by positivity
      have hgam : (2 * A) ^ n ≤ R * Real.exp R * ((n : ℝ) * α * Real.Gamma ((n : ℝ) * α)) := by
        calc (2 * A) ^ n ≤ R ^ ((n : ℝ) * α) := by
              rw [mul_comm (n : ℝ) α, Real.rpow_mul (by linarith), Real.rpow_natCast]
              exact pow_le_pow_left₀ (by positivity) hRA n
          _ = R * (R ^ ((n : ℝ) * α - 1) * Real.exp (-R)) * Real.exp R := by
              rw [mul_assoc, mul_assoc (R ^ _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
                mul_one, ← Real.rpow_one_add' (by linarith) (by linarith), add_sub_cancel]
          _ ≤ R * Real.Gamma ((n : ℝ) * α) * Real.exp R := by
              gcongr; exact gamma_ge_rpow_mul_exp_neg hna hR1
          _ ≤ R * Real.exp R * ((n : ℝ) * α * Real.Gamma ((n : ℝ) * α)) := by
              rw [mul_right_comm R _ (Real.exp R)]; gcongr
              exact le_mul_of_one_le_left (Real.Gamma_pos_of_pos hna_pos).le hna
      rw [Real.norm_of_nonneg (hc_nn n)]
      simp only [c, hn0, ↓reduceIte]
      rw [div_le_iff₀ (mul_pos hna_pos (Real.Gamma_pos_of_pos hna_pos))]
      calc A ^ n = (1 / 2 : ℝ) ^ n * (2 * A) ^ n := by
            rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (1 / 2 : ℝ) ^ n * (R * Real.exp R * ((n : ℝ) * α * Real.Gamma ((n : ℝ) * α))) := by
            gcongr
        _ = R * Real.exp R * (1 / 2 : ℝ) ^ n * ((n : ℝ) * α * Real.Gamma ((n : ℝ) * α)) := by ring
    let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let term : ℕ → ℝ → ℝ≥0∞ := fun n z ↦
      ENNReal.ofReal ((A ^ n / (n.factorial : ℝ)) * (z ^ (-((n : ℝ) * α)) * posStablePDF α z))
    have hterm_int (n : ℕ) : ∫⁻ z, term n z ∂μ₀ = ENNReal.ofReal (c n) := by
      cases n with
      | zero =>
        simp only [term, c, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          one_mul, Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero]
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_posStablePDF α).integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦ posStablePDF_nonneg α z),
          integral_posStablePDF_eq_one hα0 hα1]
      | succ m =>
        have hq : 0 < ((m + 1 : ℕ) : ℝ) * α := by positivity
        have hlim := ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_rpow_neg_mul_posStablePDF hα0 hα1 hq).const_mul
            (A ^ (m + 1) / (m + 1).factorial))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)))
        rw [integral_const_mul, integral_rpow_neg_mul_posStablePDF hα0 hα1 hq] at hlim
        rw [← hlim]; congr 1
        simp only [c, Nat.succ_ne_zero, ↓reduceIte]
        rw [mul_div_cancel_right₀ _ hα0.ne', Nat.cast_succ, Real.Gamma_nat_eq_factorial,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        field_simp
    have hsum_eq : (fun z ↦ ENNReal.ofReal (Real.exp (A * z ^ (-α)) * posStablePDF α z)) =ᵐ[μ₀]
        fun z ↦ ∑' n : ℕ, term n z := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
      have hteq (n : ℕ) : (A * z ^ (-α)) ^ n / (n.factorial : ℝ) * posStablePDF α z =
          (A ^ n / (n.factorial : ℝ)) * (z ^ (-((n : ℝ) * α)) * posStablePDF α z) := by
        rw [mul_pow, ← Real.rpow_natCast (z ^ (-α)), ← Real.rpow_mul hz.le, neg_mul,
          mul_comm α _, ← neg_mul]; ring
      rw [show Real.exp (A * z ^ (-α)) * posStablePDF α z =
          ∑' n : ℕ, (A ^ n / (n.factorial : ℝ)) * (z ^ (-((n : ℝ) * α)) * posStablePDF α z) by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_right]
          exact tsum_congr hteq,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (by positivity) (mul_nonneg
          (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z)))
          (((Real.summable_pow_div_factorial (A * z ^ (-α))).mul_right
            (posStablePDF α z)).congr hteq)]
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦
        mul_nonneg (Real.exp_nonneg _) (posStablePDF_nonneg α z)), lintegral_congr_ae hsum_eq,
      lintegral_tsum fun n ↦ (by fun_prop : Measurable _).aemeasurable]
    simp_rw [hterm_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg hc_nn hc_sum]; exact ENNReal.ofReal_lt_top

/-! ### Part 2: Two-Parameter Subordinator Family -/

/-- Two-parameter subordinator `s_{a,b}(t) = t ^ a * Z ^ (-b)` on `ω = Z > 0`. -/
def powerSubordinatorRV (a b t ω : ℝ) : ℝ := t ^ a * ω ^ (-b)

/-- Pointwise evaluation of `powerSubordinatorRV`. -/
@[simp]
theorem powerSubordinatorRV_apply (a b t ω : ℝ) :
    powerSubordinatorRV a b t ω = t ^ a * ω ^ (-b) := by rw [powerSubordinatorRV]

/-- Definitional unfolding of `powerSubordinatorRV`. -/
theorem powerSubordinatorRV_def : powerSubordinatorRV = fun a b t ω ↦ t ^ a * ω ^ (-b) :=
  funext fun a ↦ funext fun b ↦ funext fun t ↦ funext (powerSubordinatorRV_apply a b t)

/-- Density `g_{a,b}(τ, t)` of `s_{a,b}(t) = t ^ a * Z ^ (-b)` for `τ > 0` and `t > 0`. -/
def powerSubordinatorPDF (α a b τ t : ℝ) : ℝ :=
  if 0 < τ ∧ 0 < t then
    (b⁻¹ * (t ^ (a / b) / τ ^ (1 + 1 / b))) * posStablePDF α (t ^ (a / b) / τ ^ (1 / b))
  else 0

/-- Evaluation of `powerSubordinatorPDF` when both `τ > 0` and `t > 0`. -/
@[simp]
theorem powerSubordinatorPDF_of_pos {α a b τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    powerSubordinatorPDF α a b τ t =
      (b⁻¹ * (t ^ (a / b) / τ ^ (1 + 1 / b))) * posStablePDF α (t ^ (a / b) / τ ^ (1 / b)) := by
  rw [powerSubordinatorPDF, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hτ, ht⟩ h]

/-- Vanishing of `powerSubordinatorPDF` when `τ ≤ 0`. -/
@[simp]
theorem powerSubordinatorPDF_of_nonpos_left {α a b τ t : ℝ} (hτ : τ ≤ 0) :
    powerSubordinatorPDF α a b τ t = 0 := by
  rw [powerSubordinatorPDF, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hτ)]

/-- Vanishing of `powerSubordinatorPDF` when `t ≤ 0`. -/
@[simp]
theorem powerSubordinatorPDF_of_nonpos_right {α a b τ t : ℝ} (ht : t ≤ 0) :
    powerSubordinatorPDF α a b τ t = 0 := by
  rw [powerSubordinatorPDF, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr ht)]

/-- Definitional unfolding of `powerSubordinatorPDF`. -/
theorem powerSubordinatorPDF_def :
    powerSubordinatorPDF = fun α a b τ t ↦
      if 0 < τ ∧ 0 < t then
        (b⁻¹ * (t ^ (a / b) / τ ^ (1 + 1 / b))) * posStablePDF α (t ^ (a / b) / τ ^ (1 / b))
      else 0 := by ext α a b τ t; rw [powerSubordinatorPDF]

/-- Nonnegativity of `powerSubordinatorPDF` when `0 ≤ b`. -/
theorem powerSubordinatorPDF_nonneg {α a b τ t : ℝ} (hb : 0 ≤ b) :
    0 ≤ powerSubordinatorPDF α a b τ t := by
  by_cases h : 0 < τ ∧ 0 < t
  · rw [powerSubordinatorPDF_of_pos h.1 h.2]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hb)
      (div_nonneg (Real.rpow_nonneg h.2.le _) (Real.rpow_nonneg h.1.le _)))
      (posStablePDF_nonneg α _)
  · rcases not_and_or.mp h with hτ | ht <;> simp [not_lt.mp ‹_›]

/-- Continuity of `τ ↦ powerSubordinatorPDF α a b τ t` on `(0, ∞)`. -/
theorem continuousOn_powerSubordinatorPDF_left (α a b t : ℝ) :
    ContinuousOn (fun τ ↦ powerSubordinatorPDF α a b τ t) (Ioi 0) := by
  by_cases ht : 0 < t
  · refine ContinuousOn.congr ?_ (fun τ (hτ : 0 < τ) ↦ powerSubordinatorPDF_of_pos hτ ht)
    have hrp (r : ℝ) : ContinuousOn (fun τ : ℝ ↦ τ ^ r) (Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun τ hτ ↦ Or.inl (mem_Ioi.mp hτ).ne'
    have hdiv : ContinuousOn (fun τ : ℝ ↦ t ^ (a / b) / τ ^ (1 / b)) (Ioi 0) :=
      continuousOn_const.div (hrp _) fun τ hτ ↦ (Real.rpow_pos_of_pos hτ _).ne'
    exact (continuousOn_const.mul (continuousOn_const.div (hrp _) fun τ hτ ↦
      (Real.rpow_pos_of_pos hτ _).ne')).mul ((continuous_posStablePDF α).comp_continuousOn hdiv)
  · exact continuousOn_const.congr fun τ _ ↦ powerSubordinatorPDF_of_nonpos_right (not_lt.mp ht)

/-- Measurability of `τ ↦ powerSubordinatorPDF α a b τ t`. -/
@[fun_prop]
theorem measurable_powerSubordinatorPDF_left (α a b t : ℝ) :
    Measurable (fun τ ↦ powerSubordinatorPDF α a b τ t) := by
  by_cases ht : 0 < t
  · have h : (fun τ ↦ powerSubordinatorPDF α a b τ t) = (Ioi 0).indicator
        (fun τ ↦ (b⁻¹ * (t ^ (a / b) / τ ^ (1 + 1 / b))) *
          posStablePDF α (t ^ (a / b) / τ ^ (1 / b))) := by
      ext τ; by_cases hτ : 0 < τ
      · simp [hτ, ht]
      · simp [hτ, not_lt.mp hτ]
    rw [h]; exact (by fun_prop : Measurable _).indicator measurableSet_Ioi
  · rw [show (fun τ ↦ powerSubordinatorPDF α a b τ t) = 0 from
      funext fun τ ↦ powerSubordinatorPDF_of_nonpos_right (not_lt.mp ht)]
    exact measurable_zero

/-- Time-rescaling identity linking `s_{a,b}(t)` to `s_{b,b}(t ^ (a / b))` (paper Eq. (22)). -/
theorem powerSubordinatorPDF_eq_diag {α a b τ t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    powerSubordinatorPDF α a b τ t = powerSubordinatorPDF α b b τ (t ^ (a / b)) := by
  by_cases hτ : 0 < τ
  · rw [powerSubordinatorPDF_of_pos hτ ht,
      powerSubordinatorPDF_of_pos hτ (Real.rpow_pos_of_pos ht _), div_self hb.ne', Real.rpow_one]
  · simp [not_lt.mp hτ]

/-- Tail probability formula for `s_{a,b}(t) = t ^ a * Z ^ (-b)` (paper Eqs. (8), (19), (31)). -/
theorem posStableMeasure_powerSubordinatorRV_le {α a b t τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) (ht : 0 < t) (hτ : 0 < τ) :
    (posStableMeasure α).real {ω | 0 < ω ∧ powerSubordinatorRV a b t ω ≤ τ} =
      ∫ z in Ioi (t ^ (a / b) / τ ^ (1 / b)), posStablePDF α z := by
  have hc_pos : 0 < t ^ (a / b) / τ ^ (1 / b) :=
    div_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hτ _)
  have hcb : (t ^ (a / b) / τ ^ (1 / b)) ^ b = t ^ a / τ := by
    rw [Real.div_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hτ.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hτ.le, div_mul_cancel₀ _ hb.ne',
      one_div_mul_cancel hb.ne', Real.rpow_one]
  have hiff {ω : ℝ} (hω : 0 < ω) : t ^ a * ω ^ (-b) ≤ τ ↔ t ^ (a / b) / τ ^ (1 / b) ≤ ω := by
    rw [Real.rpow_neg hω.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hω _),
      ← Real.rpow_le_rpow_iff hc_pos.le hω.le hb, hcb, div_le_iff₀ hτ, mul_comm (ω ^ b) τ]
  have hset : {ω | 0 < ω ∧ powerSubordinatorRV a b t ω ≤ τ} =
      Ici (t ^ (a / b) / τ ^ (1 / b)) := by
    ext ω; simp only [mem_ofPred_eq, powerSubordinatorRV_apply, mem_Ici]
    exact ⟨fun ⟨hω, hle⟩ ↦ (hiff hω).mp hle,
      fun hle ↦ ⟨hc_pos.trans_le hle, (hiff (hc_pos.trans_le hle)).mpr hle⟩⟩
  rw [hset, posStableMeasure_eq_withDensity hα0 hα1,
    measureReal_withDensity_ofReal (.of_forall fun _ ↦ posStablePDF_nonneg α _)
      measurableSet_Ici (measurable_posStablePDF α).aemeasurable, integral_Ici_eq_integral_Ioi]

private lemma hasDerivAt_subordMap {a b t τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) :
    HasDerivAt (fun x ↦ t ^ (a / b) / x ^ (1 / b))
      (-(b⁻¹ * (t ^ (a / b) / τ ^ (1 + 1 / b)))) τ := by
  refine ((hasDerivAt_const τ (t ^ (a / b))).div
    (Real.hasDerivAt_rpow_const (Or.inl hτ.ne')) (Real.rpow_pos_of_pos hτ _).ne').congr_deriv ?_
  rw [Real.rpow_add hτ, Real.rpow_one, Real.rpow_sub hτ, Real.rpow_one]
  field_simp [hb.ne', hτ.ne', (Real.rpow_pos_of_pos hτ (1 / b)).ne']; ring

private lemma antitoneOn_subordMap {a b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    AntitoneOn (fun τ ↦ t ^ (a / b) / τ ^ (1 / b)) (Ioi 0) :=
  fun _ (hτ₁ : 0 < _) _ _ hle ↦ div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _)
    (Real.rpow_pos_of_pos hτ₁ _) (Real.rpow_le_rpow hτ₁.le hle (by positivity))

private lemma subordMap_inv {a b t τ : ℝ} (hb : 0 < b) (ht : 0 < t) (hτ : 0 < τ) :
    t ^ a * (t ^ (a / b) / τ ^ (1 / b)) ^ (-b) = τ := by
  have hpos : 0 < t ^ (a / b) / τ ^ (1 / b) :=
    div_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hτ _)
  rw [Real.rpow_neg hpos.le, Real.div_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hτ.le _),
    ← Real.rpow_mul ht.le, ← Real.rpow_mul hτ.le, div_mul_cancel₀ _ hb.ne',
    one_div_mul_cancel hb.ne', Real.rpow_one, inv_div,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht a).ne']

private lemma subordMap_right_inv {a b t z : ℝ} (hb : 0 < b) (ht : 0 < t) (hz : 0 < z) :
    t ^ (a / b) / ((t ^ (a / b) / z) ^ b) ^ (1 / b) = z := by
  rw [← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos ht _) hz).le,
    mul_one_div_cancel hb.ne', Real.rpow_one, div_div_cancel₀ (Real.rpow_pos_of_pos ht _).ne']

private lemma image_subordMap_Ioo {a b t τ : ℝ} (hb : 0 < b) (ht : 0 < t) (hτ : 0 < τ) :
    (fun τ' ↦ t ^ (a / b) / τ' ^ (1 / b)) '' Ioo 0 τ = Ioi (t ^ (a / b) / τ ^ (1 / b)) := by
  ext z; simp only [mem_image, mem_Ioo, mem_Ioi]; constructor
  · rintro ⟨τ', ⟨h0, hlt⟩, rfl⟩
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos ht _)
      (Real.rpow_pos_of_pos h0 _) (Real.rpow_lt_rpow h0.le hlt (by positivity))
  · intro hz
    have hz0 : 0 < z := (div_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hτ _)).trans hz
    refine ⟨(t ^ (a / b) / z) ^ b, ⟨Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos ht _)
      hz0) _, ?_⟩, subordMap_right_inv hb ht hz0⟩
    simpa [← Real.rpow_mul hτ.le, one_div, inv_mul_cancel₀ hb.ne'] using Real.rpow_lt_rpow
      (div_pos (Real.rpow_pos_of_pos ht _) hz0).le
      ((div_lt_comm₀ (Real.rpow_pos_of_pos hτ _) hz0).mp hz) hb

private lemma image_subordMap_Ioi {a b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    (fun τ ↦ t ^ (a / b) / τ ^ (1 / b)) '' Ioi 0 = Ioi 0 := by
  ext z; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ div_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hτ _),
    fun hz ↦ ⟨(t ^ (a / b) / z) ^ b, Real.rpow_pos_of_pos
      (div_pos (Real.rpow_pos_of_pos ht _) hz) _, subordMap_right_inv hb ht hz⟩⟩

/-- Integral of `powerSubordinatorPDF α a b · t` over `(0, τ]` equals the tail integral of
`posStablePDF α` (paper Eqs. (9), (20), (32)). -/
theorem integral_powerSubordinatorPDF_Ioc_eq_cdf {α a b t τ : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hτ : 0 < τ) :
    ∫ τ' in Ioc 0 τ, powerSubordinatorPDF α a b τ' t =
      ∫ z in Ioi (t ^ (a / b) / τ ^ (1 / b)), posStablePDF α z := by
  rw [integral_Ioc_eq_integral_Ioo, ← image_subordMap_Ioo hb ht hτ,
    integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo
      (fun τ' hτ' ↦ (hasDerivAt_subordMap hb hτ'.1).hasDerivWithinAt)
      ((antitoneOn_subordMap hb ht).mono Ioo_subset_Ioi_self) (posStablePDF α)]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ' hτ' ↦ ?_
  simp only [neg_neg, smul_eq_mul, powerSubordinatorPDF_of_pos hτ'.1 ht]

/-- Banach-space integrability equivalence under `τ = t ^ a * z ^ (-b)`. -/
theorem integrableOn_smul_powerSubordinatorPDF_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α a b t : ℝ} (hb : 0 < b) (ht : 0 < t) (φ : ℝ → F) :
    IntegrableOn (fun τ ↦ powerSubordinatorPDF α a b τ t • φ τ) (Ioi 0) ↔
      IntegrableOn (fun z ↦ posStablePDF α z • φ (t ^ a * z ^ (-b))) (Ioi 0) := by
  have himg := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioi
    (f := fun τ ↦ t ^ (a / b) / τ ^ (1 / b))
    (f' := fun τ ↦ -(b⁻¹ * (t ^ (a / b) / τ ^ (1 + 1 / b))))
    (fun τ hτ ↦ (hasDerivAt_subordMap hb hτ).hasDerivWithinAt)
    (antitoneOn_subordMap hb ht) (fun z ↦ posStablePDF α z • φ (t ^ a * z ^ (-b)))
  rw [image_subordMap_Ioi hb ht] at himg; rw [himg]
  exact integrableOn_congr_fun (fun τ (hτ : 0 < τ) ↦ by
    simp only [neg_neg, subordMap_inv hb ht hτ, powerSubordinatorPDF_of_pos hτ ht, smul_smul])
    measurableSet_Ioi

/-- Real integrability equivalence under `τ = t ^ a * z ^ (-b)`. -/
theorem integrableOn_mul_powerSubordinatorPDF_iff {α a b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (φ : ℝ → ℝ) :
    IntegrableOn (fun τ ↦ φ τ * powerSubordinatorPDF α a b τ t) (Ioi 0) ↔
      IntegrableOn (fun z ↦ φ (t ^ a * z ^ (-b)) * posStablePDF α z) (Ioi 0) := by
  simpa [mul_comm, smul_eq_mul] using integrableOn_smul_powerSubordinatorPDF_iff (α := α) hb ht φ

/-- Banach-space change-of-variables identity:
`∫ τ in Ioi 0, powerSubordinatorPDF α a b τ t • φ τ` equals
`∫ z in Ioi 0, posStablePDF α z • φ (t ^ a * z ^ (-b))`. -/
theorem integral_smul_powerSubordinatorPDF_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α a b t : ℝ} (hb : 0 < b) (ht : 0 < t) (φ : ℝ → F) :
    ∫ τ in Ioi 0, powerSubordinatorPDF α a b τ t • φ τ =
      ∫ z in Ioi 0, posStablePDF α z • φ (t ^ a * z ^ (-b)) := by
  have h := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
    (f := fun τ ↦ t ^ (a / b) / τ ^ (1 / b))
    (f' := fun τ ↦ -(b⁻¹ * (t ^ (a / b) / τ ^ (1 + 1 / b))))
    (fun τ hτ ↦ (hasDerivAt_subordMap hb hτ).hasDerivWithinAt)
    (antitoneOn_subordMap hb ht) (fun z ↦ posStablePDF α z • φ (t ^ a * z ^ (-b)))
  rw [image_subordMap_Ioi hb ht] at h; rw [h]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
    simp only [neg_neg, subordMap_inv hb ht hτ, powerSubordinatorPDF_of_pos hτ ht, smul_smul]

/-- Real change-of-variables identity:
`∫ τ in Ioi 0, φ τ * powerSubordinatorPDF α a b τ t` equals
`∫ z in Ioi 0, φ (t ^ a * z ^ (-b)) * posStablePDF α z`. -/
theorem integral_mul_powerSubordinatorPDF_eq {α a b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (φ : ℝ → ℝ) :
    ∫ τ in Ioi 0, φ τ * powerSubordinatorPDF α a b τ t =
      ∫ z in Ioi 0, φ (t ^ a * z ^ (-b)) * posStablePDF α z := by
  simpa [mul_comm, smul_eq_mul] using integral_smul_powerSubordinatorPDF_eq (α := α) hb ht φ

/-- Integrability of `τ ↦ powerSubordinatorPDF α a b τ t` on `(0, ∞)`. -/
theorem integrableOn_powerSubordinatorPDF {α a b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (fun τ ↦ powerSubordinatorPDF α a b τ t) (Ioi 0) := by
  simpa using (integrableOn_mul_powerSubordinatorPDF_iff (α := α) (a := a) hb ht
    (fun _ ↦ 1)).mpr (by simpa using (integrable_posStablePDF α).integrableOn (s := Ioi 0))

/-- Normalization of `powerSubordinatorPDF α a b · t` as a probability density on `(0, ∞)`. -/
theorem integral_powerSubordinatorPDF_eq_one {α a b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) (ht : 0 < t) :
    ∫ τ in Ioi 0, powerSubordinatorPDF α a b τ t = 1 := by
  simpa [integral_posStablePDF_eq_one hα0 hα1] using
    integral_mul_powerSubordinatorPDF_eq (α := α) (a := a) hb ht (fun _ ↦ 1)

/-- Integrability of the first moment `τ ↦ τ * powerSubordinatorPDF α a b τ t` on `(0, ∞)`. -/
theorem integrableOn_id_mul_powerSubordinatorPDF {α a b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (fun τ ↦ τ * powerSubordinatorPDF α a b τ t) (Ioi 0) := by
  rw [integrableOn_mul_powerSubordinatorPDF_iff hb ht (fun τ ↦ τ)]
  exact IntegrableOn.congr_fun ((integrableOn_rpow_neg_mul_posStablePDF hα0 hα1 hb).const_mul
    (t ^ a)) (fun z _ ↦ by ring) measurableSet_Ioi

/-- First moment of `s_{a,b}(t)`:
`∫ τ in Ioi 0, τ * powerSubordinatorPDF α a b τ t = t ^ a * (Γ(b / α) / (α * Γ(b)))`. -/
theorem integral_id_mul_powerSubordinatorPDF {α a b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) (ht : 0 < t) :
    ∫ τ in Ioi 0, τ * powerSubordinatorPDF α a b τ t =
      t ^ a * (Real.Gamma (b / α) / (α * Real.Gamma b)) := by
  rw [integral_mul_powerSubordinatorPDF_eq hb ht (fun τ ↦ τ),
    show ∫ z in Ioi (0 : ℝ), t ^ a * z ^ (-b) * posStablePDF α z =
      t ^ a * ∫ z in Ioi (0 : ℝ), z ^ (-b) * posStablePDF α z by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring,
    integral_rpow_neg_mul_posStablePDF hα0 hα1 hb]

/-! ### Part 3: Laplace Transform Scaling, Differentiation, and Diagonal Formula -/

private lemma image_mul_Ioi {c : ℝ} (hc : 0 < c) : (fun t : ℝ ↦ c * t) '' Ioi 0 = Ioi 0 := by
  ext s; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos hc ht,
    fun hs ↦ ⟨s / c, div_pos hs hc, mul_div_cancel₀ s hc.ne'⟩⟩

/-- Scaling property of the complex Laplace transform for `0 < a`. -/
theorem laplaceTransform_comp_mul {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ) (w : ℂ) :
    laplaceTransform (fun t ↦ φ (a * t)) w = (a⁻¹ : ℂ) * laplaceTransform φ (w / (a : ℂ)) := by
  rw [laplaceTransform_def, laplaceTransform_def]
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f := fun t : ℝ ↦ a * t) (f' := fun _ ↦ a)
    (fun t _ ↦ ((hasDerivAt_id t).const_mul a).congr_deriv (mul_one a) |>.hasDerivWithinAt)
    (fun t₁ _ t₂ _ h ↦ mul_left_cancel₀ ha.ne' h)
    (fun s ↦ Complex.exp (-(w / (a : ℂ)) * (s : ℂ)) * (φ s : ℂ))
  rw [image_mul_Ioi ha] at hsub; rw [hsub, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.real_smul, abs_of_pos ha, show -(w / (a : ℂ)) * ((a * t : ℝ) : ℂ) = -w * (t : ℂ) by
    push_cast; field_simp [haC]]
  field_simp [haC]

/-- Scaling property of the real Laplace transform (paper Eq. (10)):
`realLaplaceTransform (fun t ↦ φ (a * t)) u = a⁻¹ * realLaplaceTransform φ (u / a)`
for `0 < a`. -/
theorem realLaplaceTransform_comp_mul {a : ℝ} (ha : 0 < a) (φ : ℝ → ℝ) (u : ℝ) :
    realLaplaceTransform (fun t ↦ φ (a * t)) u = a⁻¹ * realLaplaceTransform φ (u / a) := by
  apply Complex.ofReal_inj.mp
  rw [← laplaceTransform_ofReal, laplaceTransform_comp_mul ha, Complex.ofReal_mul,
    Complex.ofReal_inv, ← Complex.ofReal_div, laplaceTransform_ofReal]

private lemma mul_exp_neg_le_inv {r t : ℝ} (hr : 0 < r) : t * Real.exp (-r * t) ≤ r⁻¹ := by
  have h1 : r * t ≤ Real.exp (r * t) := le_trans (by linarith) (Real.add_one_le_exp (r * t))
  calc t * Real.exp (-r * t) = r⁻¹ * (r * t) * (Real.exp (r * t))⁻¹ := by
        rw [neg_mul, Real.exp_neg]; field_simp [hr.ne']
    _ ≤ r⁻¹ * Real.exp (r * t) * (Real.exp (r * t))⁻¹ := by gcongr
    _ = r⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

/-- Differentiation under the complex Laplace transform on `{w : ℂ | u₀ < w.re}`. -/
theorem hasDerivAt_laplaceTransform {φ : ℝ → ℝ} {u₀ : ℝ} {w : ℂ} (hw : u₀ < w.re)
    (hφ : IntegrableOn (fun t : ℝ ↦ Real.exp (-u₀ * t) * φ t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * ((t * φ t : ℝ) : ℂ)) (Ioi 0) ∧
      HasDerivAt (laplaceTransform φ) (-laplaceTransform (fun t ↦ t * φ t) w) w := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let r : ℝ := (w.re - u₀) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hw)
  have hφ_m : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.exp (-u₀ * t) * φ t : ℝ) : ℂ)) μ₀ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable
  have hsplit (z : ℂ) (t : ℝ) : Complex.exp (-z * (t : ℂ)) * (φ t : ℂ) =
      Complex.exp (-(z - (u₀ : ℂ)) * (t : ℂ)) * ((Real.exp (-u₀ * t) * φ t : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmeas (z : ℂ) : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (φ t : ℂ)) μ₀ := by
    simp_rw [hsplit z]; exact (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(z - (u₀ : ℂ)) * (t : ℂ))).aestronglyMeasurable.mul hφ_m
  have hint_w : Integrable (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (φ t : ℂ)) μ₀ := by
    refine hφ.norm.mono' (hmeas w)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _), show (-w * (t : ℂ)).re = -w.re * t by simp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
  have hmeas' : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (-((t * φ t : ℝ) : ℂ))) μ₀ := by
    simp_rw [show ∀ t : ℝ, Complex.exp (-w * (t : ℂ)) * (-((t * φ t : ℝ) : ℂ)) =
      (-(t : ℂ) * Complex.exp (-(w - (u₀ : ℂ)) * (t : ℂ))) *
        ((Real.exp (-u₀ * t) * φ t : ℝ) : ℂ) from fun t ↦ by
      rw [Complex.ofReal_mul, show Complex.exp (-w * (t : ℂ)) * (-((t : ℂ) * (φ t : ℂ))) =
        -(t : ℂ) * (Complex.exp (-w * (t : ℂ)) * (φ t : ℂ)) by ring, hsplit w t]; ring]
    exact (by fun_prop : Continuous fun t : ℝ ↦
      -(t : ℂ) * Complex.exp (-(w - (u₀ : ℂ)) * (t : ℂ))).aestronglyMeasurable.mul hφ_m
  have hbound : ∀ᵐ (t : ℝ) ∂μ₀, ∀ z ∈ Metric.ball w r,
      ‖Complex.exp (-z * (t : ℂ)) * (-((t * φ t : ℝ) : ℂ))‖ ≤
        r⁻¹ * |Real.exp (-u₀ * t) * φ t| := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) z hz ↦ ?_
    have hz_gt : r ≤ z.re - u₀ := by
      have hre := (abs_lt.mp ((Complex.abs_re_le_norm (z - w)).trans_lt
        (by simpa [Complex.dist_eq] using hz))).1
      rw [Complex.sub_re] at hre; linarith [show w.re - u₀ = 2 * r by dsimp [r]; ring]
    rw [norm_mul, norm_neg, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos ht, abs_mul, abs_of_pos (Real.exp_pos (-u₀ * t)),
      show (-z * (t : ℂ)).re = -z.re * t by simp,
      show Real.exp (-z.re * t) = Real.exp (-(z.re - u₀) * t) * Real.exp (-u₀ * t) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-(z.re - u₀) * t) * Real.exp (-u₀ * t) * (t * |φ t|) =
        (t * Real.exp (-(z.re - u₀) * t)) * (Real.exp (-u₀ * t) * |φ t|) by ring]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) ht.le).trans
        (mul_exp_neg_le_inv hr)) (by positivity)
  have hderiv : ∀ᵐ (t : ℝ) ∂μ₀, ∀ z ∈ Metric.ball w r,
      HasDerivAt (fun s : ℂ ↦ Complex.exp (-s * (t : ℂ)) * (φ t : ℂ))
        (Complex.exp (-z * (t : ℂ)) * (-((t * φ t : ℝ) : ℂ))) z :=
    .of_forall fun t z _ ↦ (((hasDerivAt_neg z).mul_const (t : ℂ)).cexp.mul_const
      (φ t : ℂ)).congr_deriv (by rw [neg_mul, Complex.ofReal_mul]; ring)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hr)
    (.of_forall hmeas) hint_w hmeas' hbound (hφ.norm.const_mul r⁻¹) hderiv
  refine ⟨hres.1.neg.congr (.of_forall fun t ↦ by dsimp; ring), ?_⟩
  have heq_f : (fun z ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (φ t : ℂ)) =
      laplaceTransform φ := by ext z; rw [laplaceTransform_def]
  have heq_d : ∫ t in Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (-((t * φ t : ℝ) : ℂ)) =
      -laplaceTransform (fun t ↦ t * φ t) w := by
    rw [laplaceTransform_def, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  simpa only [μ₀, heq_f, heq_d] using hres.2

/-- Differentiation under the real Laplace transform (paper Eq. (11)). -/
theorem hasDerivAt_realLaplaceTransform {φ : ℝ → ℝ} {u₀ u : ℝ} (hu : u₀ < u)
    (hφ : IntegrableOn (fun t ↦ Real.exp (-u₀ * t) * φ t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) * (t * φ t)) (Ioi 0) ∧
      HasDerivAt (realLaplaceTransform φ) (-realLaplaceTransform (fun t ↦ t * φ t) u) u := by
  obtain ⟨hint, hd⟩ := hasDerivAt_laplaceTransform (w := (u : ℂ)) (by simpa using hu) hφ
  refine ⟨IntegrableOn.congr_fun hint.re (fun t _ ↦ ?_) measurableSet_Ioi,
    by simpa only [laplaceTransform_ofReal, Complex.ofReal_re, Complex.neg_re] using
      hd.real_of_complex⟩
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  exact RCLike.ofReal_re _

/-- Real Laplace transform of `t ↦ t * φ t` as the negative derivative (paper Eq. (11)). -/
theorem realLaplaceTransform_id_mul {φ : ℝ → ℝ} {u₀ u : ℝ} (hu : u₀ < u)
    (hφ : IntegrableOn (fun t ↦ Real.exp (-u₀ * t) * φ t) (Ioi 0)) :
    realLaplaceTransform (fun t ↦ t * φ t) u = -deriv (realLaplaceTransform φ) u := by
  rw [(hasDerivAt_realLaplaceTransform hu hφ).2.deriv, neg_neg]

/-- Complex half-plane Laplace transform of `t ↦ t * posStablePDF α t` for `0 < w.re`. -/
theorem laplaceTransform_posStablePDF_id_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : ℂ}
    (hw : 0 < w.re) :
    laplaceTransform (fun t ↦ t * posStablePDF α t) w =
      (α : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) * Complex.exp (-(w ^ (α : ℂ))) := by
  have hint : IntegrableOn (fun t ↦ Real.exp (-0 * t) * posStablePDF α t) (Ioi 0) := by
    simpa using (integrable_posStablePDF α).integrableOn
  have hd2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-(z ^ (α : ℂ))))
      (-((α : ℂ) * w ^ ((α - 1 : ℝ) : ℂ)) * Complex.exp (-(w ^ (α : ℂ)))) w := by
    refine (((hasDerivAt_id w).cpow_const (c := (α : ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).neg.cexp).congr_deriv ?_
    simp only [id_eq, mul_one, Pi.neg_apply, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have heq : laplaceTransform (posStablePDF α) =ᶠ[𝓝 w]
      (fun z : ℂ ↦ Complex.exp (-(z ^ (α : ℂ)))) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz
    exact laplaceTransform_posStablePDF hα0 hα1 (le_of_lt hz)
  simpa only [neg_neg, neg_mul] using congrArg Neg.neg
    ((hasDerivAt_laplaceTransform hw hint).2.unique (hd2.congr_of_eventuallyEq heq))

/-- Real Laplace transform of `t ↦ t * posStablePDF α t` for `0 < α < 1` and `0 < v`. -/
theorem realLaplaceTransform_posStablePDF_id_mul {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hv : 0 < v) :
    realLaplaceTransform (fun t ↦ t * posStablePDF α t) v =
      α * v ^ (α - 1) * Real.exp (-v ^ α) := by
  apply Complex.ofReal_inj.mp
  rw [← laplaceTransform_ofReal, laplaceTransform_posStablePDF_id_mul hα0 hα1 (by simpa using hv),
    ← Complex.ofReal_cpow hv.le, ← Complex.ofReal_cpow hv.le, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]
  push_cast; ring

private lemma powerSubordinatorPDF_diag_eq {α b τ t : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (ht : 0 < t) :
    powerSubordinatorPDF α b b τ t =
      (b * τ)⁻¹ * ((τ ^ (-(1 / b)) * t) * posStablePDF α (τ ^ (-(1 / b)) * t)) := by
  rw [powerSubordinatorPDF_of_pos hτ ht, div_self hb.ne', Real.rpow_one,
    show t / τ ^ (1 / b) = τ ^ (-(1 / b)) * t by
      rw [div_eq_mul_inv, ← Real.rpow_neg hτ.le, mul_comm],
    show τ ^ (1 + 1 / b) = τ * τ ^ (1 / b) by rw [Real.rpow_add hτ, Real.rpow_one],
    show τ ^ (-(1 / b)) = (τ ^ (1 / b))⁻¹ by rw [Real.rpow_neg hτ.le]]
  field_simp [hb.ne', hτ.ne', (Real.rpow_pos_of_pos hτ (1 / b)).ne']

/-- Complex Laplace integrability of `powerSubordinatorPDF α b b τ` on `(0, ∞)` for `0 < w.re`. -/
theorem integrableOn_cexp_neg_mul_powerSubordinatorPDF_diag {α b τ : ℝ} (hb : 0 < b)
    (hτ : 0 < τ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (powerSubordinatorPDF α b b τ t : ℂ))
      (Ioi (0 : ℝ)) := by
  have hint0 : IntegrableOn (fun s ↦ Real.exp (-0 * s) * posStablePDF α s) (Ioi 0) := by
    simpa using (integrable_posStablePDF α).integrableOn
  set c : ℝ := τ ^ (-(1 / b))
  have hc : 0 < c := Real.rpow_pos_of_pos hτ _
  have hwc : 0 < (w / (c : ℂ)).re := by rw [Complex.div_ofReal_re]; exact div_pos hw hc
  have hbase := (hasDerivAt_laplaceTransform (φ := posStablePDF α) hwc hint0).1
  rw [← image_mul_Ioi hc, integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := fun t : ℝ ↦ c * t) measurableSet_Ioi
    (fun t _ ↦ ((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c) |>.hasDerivWithinAt)
    (fun t₁ _ t₂ _ h ↦ mul_left_cancel₀ hc.ne' h)] at hbase
  refine IntegrableOn.congr_fun (hbase.const_mul (((b * τ)⁻¹ * c⁻¹ : ℝ) : ℂ))
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [powerSubordinatorPDF_diag_eq hb hτ ht, show τ ^ (-(1 / b)) = c from rfl, Complex.real_smul,
    abs_of_pos hc, show -(w / (c : ℂ)) * ((c * t : ℝ) : ℂ) = -w * (t : ℂ) by
      push_cast; field_simp [hcC]]
  push_cast; field_simp [hcC]

/-- Real Laplace integrability of `powerSubordinatorPDF α b b τ` on `(0, ∞)` for `0 < u`. -/
theorem integrableOn_exp_neg_mul_powerSubordinatorPDF_diag {α b τ u : ℝ} (hb : 0 < b)
    (hτ : 0 < τ) (hu : 0 < u) :
    IntegrableOn (fun t ↦ Real.exp (-u * t) * powerSubordinatorPDF α b b τ t) (Ioi 0) := by
  refine ((integrableOn_cexp_neg_mul_powerSubordinatorPDF_diag (α := α) hb hτ
    (w := (u : ℂ)) (by simpa using hu)).re).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

/-- Complex half-plane Laplace transform of `t ↦ powerSubordinatorPDF α b b τ t`. -/
theorem laplaceTransform_powerSubordinatorPDF_diag {α b τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) (hτ : 0 < τ) {w : ℂ} (hw : 0 < w.re) :
    laplaceTransform (powerSubordinatorPDF α b b τ) w =
      ((α / b : ℝ) : ℂ) * ((τ ^ (α / b - 1) : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) *
        Complex.exp (-w ^ (α : ℂ) * ((τ ^ (α / b) : ℝ) : ℂ)) := by
  set c : ℝ := τ ^ (-(1 / b))
  have hc : 0 < c := Real.rpow_pos_of_pos hτ _
  have heq : laplaceTransform (powerSubordinatorPDF α b b τ) w =
      ((b * τ)⁻¹ : ℂ) * laplaceTransform (fun t ↦ c * t * posStablePDF α (c * t)) w := by
    rw [laplaceTransform_def, laplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [powerSubordinatorPDF_diag_eq hb hτ ht, show τ ^ (-(1 / b)) = c from rfl]
    push_cast; ring
  have hwc : 0 < (w / (c : ℂ)).re := by rw [Complex.div_ofReal_re]; exact div_pos hw hc
  rw [heq, laplaceTransform_comp_mul hc (fun s ↦ s * posStablePDF α s) w,
    laplaceTransform_posStablePDF_id_mul hα0 hα1 hwc]
  have hpow_div (r : ℝ) : (w / (c : ℂ)) ^ (r : ℂ) = w ^ (r : ℂ) * ((c ^ (-r) : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, mul_comm w, ← Complex.ofReal_inv,
      TauCeti.ofReal_mul_cpow (inv_nonneg.mpr hc.le),
      ← Complex.ofReal_cpow (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
      mul_comm]
  have hca2 : c ^ (-α) = τ ^ (α / b) := by
    dsimp [c]; rw [← Real.rpow_mul hτ.le]; congr 1; ring
  have hτ_exp : (b * τ)⁻¹ * (c⁻¹ * c ^ (-(α - 1))) * α = (α / b) * τ ^ (α / b - 1) := by
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc, show (-1 : ℝ) + -(α - 1) = -α by ring, hca2,
      Real.rpow_sub hτ, Real.rpow_one]
    field_simp [hb.ne', hτ.ne']
  rw [hpow_div (α - 1), hpow_div α, hca2]
  calc ((b * τ)⁻¹ : ℂ) * ((c : ℂ)⁻¹ *
        ((α : ℂ) * (w ^ ((α - 1 : ℝ) : ℂ) * ((c ^ (-(α - 1)) : ℝ) : ℂ)) *
          Complex.exp (-(w ^ (α : ℂ) * ((τ ^ (α / b) : ℝ) : ℂ)))))
      = (((b * τ)⁻¹ * (c⁻¹ * c ^ (-(α - 1))) * α : ℝ) : ℂ) * w ^ ((α - 1 : ℝ) : ℂ) *
          Complex.exp (-w ^ (α : ℂ) * ((τ ^ (α / b) : ℝ) : ℂ)) := by
        rw [neg_mul (w ^ (α : ℂ))]; push_cast; ring
    _ = _ := by rw [hτ_exp]; push_cast; ring

/-- Real Laplace transform of `t ↦ powerSubordinatorPDF α b b τ t` (paper Eq. (12) for `b = α`,
Eq. (33) for `b = β`). -/
theorem realLaplaceTransform_powerSubordinatorPDF_diag {α b τ u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) (hτ : 0 < τ) (hu : 0 < u) :
    realLaplaceTransform (powerSubordinatorPDF α b b τ) u =
      (α / b) * τ ^ (α / b - 1) * u ^ (α - 1) * Real.exp (-u ^ α * τ ^ (α / b)) := by
  apply Complex.ofReal_inj.mp
  rw [← laplaceTransform_ofReal,
    laplaceTransform_powerSubordinatorPDF_diag hα0 hα1 hb hτ (by simpa using hu),
    ← Complex.ofReal_cpow hu.le, ← Complex.ofReal_cpow hu.le, ← Complex.ofReal_neg]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp]

end Papers.arxiv_1411_3488
