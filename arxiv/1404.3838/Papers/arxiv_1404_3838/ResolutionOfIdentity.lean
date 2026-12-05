module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dehghani, B. Mojaveri, "Generalized
   $su(2)$ coherent states for the Landau levels and their nonclassical properties",
   arXiv:1404.3838 (v1), https://arxiv.org/abs/1404.3838, DOI:
   https://doi.org/10.1140/epjd/e2013-40550-2. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_3838.Defs

import Papers.arxiv_1404_3838.CoherentStates
import Papers.arxiv_1404_3838.MeijerGMoments
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Resolution of the Identity for Generalized `su(2)` Coherent States (`arXiv:1404.3838v1`)

This module completes Section 4 of `Text.TEX`:
* Planar resolution of the identity on `LandauSubspace n` with respect to the Meijer `G` measure
  `Kᵣ(|z|)` (`Text.TEX:329-349`, Eq. 16).
* Explicit verification that the literal printed Eq. (18) weight (with `+|z|²` instead of `-|z|²`
  and omitting `1 / n!`) violates nonnegativity (`literalEq18Weight 1 2 2 ≤ 0`).
-/

namespace Papers.arxiv_1404_3838

open Filter MeasureTheory Set
open scoped Topology Interval InnerProductSpace ComplexConjugate FourierTransform

noncomputable section

public section

private lemma measurable_weightMeijerG_fn {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Measurable (Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r)) := by
  have hsep := weightMeijerGSeparated n r
  set σ : ℝ := Real.meijerGAbscissa (2 * r - 1) 1 (weightAParam n) (weightBParams n r)
  let f : ℝ → ℂ := fun y ↦ weightMeijerKernel n r ((σ : ℂ) + 2 * Real.pi * (y : ℂ) * Complex.I)
  have hf_cont : Continuous (𝓕⁻ f) := by
    have hvalid := Real.meijerGValidAbscissa_iff.mp (Real.meijerGValidAbscissa_meijerGAbscissa hsep)
    have hσ1 : 0 < σ := by simpa [weightBParams_def] using hvalid.2.2.1 ⟨0, by omega⟩ (by omega)
    have hσ2 : σ < (n : ℝ) + 2 := by
      have h0 := hvalid.2.2.2 0 Nat.zero_lt_one
      have ha0 : weightAParam n 0 = -((n : ℝ) + 1) := by simp [weightAParam_def]
      rw [ha0] at h0; linarith
    obtain ⟨C, _, hbound⟩ := norm_weightMeijerKernel_vertical_le hn hr hσ1 hσ2
    have hmeas : AEStronglyMeasurable f volume := by
      refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y ↦ ?_)
      have hre : ((σ : ℂ) + 2 * Real.pi * (y : ℂ) * Complex.I).re = σ := by
        rw [show (2 : ℂ) * Real.pi * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) by push_cast; ring]
        simp
      have hK := differentiableAt_weightMeijerKernel hn hr (hre.symm ▸ hσ1) (hre.symm ▸ hσ2)
      have hL : DifferentiableAt ℂ
          (fun z : ℂ ↦ (σ : ℂ) + 2 * Real.pi * z * Complex.I) (y : ℂ) :=
        (((differentiableAt_const _).mul differentiableAt_id).mul
          (differentiableAt_const _)).const_add _
      exact ((hK.comp (y : ℂ) hL).hasDerivAt.comp_ofReal).continuousAt
    have hf_int : Integrable f volume := by
      refine ((integrable_inv_one_add_sq.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)).const_mul
        C).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
      simpa [f, mul_assoc] using hbound (2 * Real.pi * y)
    rw [show 𝓕⁻ f = fun u : ℝ ↦ 𝓕 f (-u) from funext fun u ↦ Real.fourierInv_eq_fourier_neg f u]
    exact (Real.contDiff_fourier (N := 0) fun k hk ↦ by
      obtain rfl : k = 0 := by simpa using hk
      simpa using hf_int.norm).continuous.comp continuous_neg
  have hcont_pos : ContinuousOn
      (Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r)) (Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have h_eq : ∀ y ∈ Ioi (0 : ℝ),
        (((y : ℂ) ^ (-(σ : ℂ))) * 𝓕⁻ f (-Real.log y)).re =
          Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) y := by
      intro y hy
      have hy_pos : 0 < y := mem_Ioi.mp hy
      have h1 := congrArg Complex.re (Real.ofReal_meijerG_eq_mellinInv hy_pos hsep)
      simp only [Complex.ofReal_re] at h1
      rw [h1, mellinInv_eq_fourierInv σ _ hy_pos, smul_eq_mul]
      simp [f, weightMeijerKernel_def, mul_assoc]
    have hcont_at : ContinuousAt
        (fun y : ℝ ↦ (((y : ℂ) ^ (-(σ : ℂ))) * 𝓕⁻ f (-Real.log y)).re) x :=
      Complex.continuous_re.continuousAt.comp
        ((Complex.continuousAt_ofReal_cpow_const x (-(σ : ℂ)) (Or.inr hx_pos.ne')).mul
          (hf_cont.continuousAt.comp (Real.continuousAt_log hx_pos.ne').neg))
    exact (hcont_at.congr
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) h_eq)).continuousWithinAt
  have h_eq_ext : Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) =
      Function.extend Subtype.val ((Ioi (0 : ℝ)).domRestrict
        (Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r))) 0 := by
    ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]; rfl
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hx hy),
        Real.meijerG_of_nonpos _ _ _ _ (not_lt.mp hx), Pi.zero_apply]
  rw [h_eq_ext]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hcont_pos).measurable measurable_const

private lemma norm_real_meijerG_le_rpow {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {σ : ℝ} (hσ1 : 0 < σ) (hσ2 : σ < (n : ℝ) + 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      |Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x| ≤ C * x ^ (-σ) := by
  obtain ⟨B, hB, hbound⟩ := norm_weightMeijerKernel_vertical_le hn hr hσ1 hσ2
  let I_int : ℝ := max (∫ t : ℝ, (1 + t ^ 2)⁻¹) 1
  have hI_pos : 0 < I_int := by positivity
  refine ⟨(2 * Real.pi)⁻¹ * B * I_int, by positivity, fun x hx ↦ ?_⟩
  have hinv := mellinInv_weightMeijerKernel_eq_of_mem_Ioo hn hr hx hσ1 hσ2
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hinv, mellinInv, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
  have hint_le : ‖∫ t : ℝ, (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) •
      weightMeijerKernel n r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ∫ t : ℝ, (x ^ (-σ) * B) * (1 + t ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le
      (integrable_inv_one_add_sq.const_mul (x ^ (-σ) * B)) (Eventually.of_forall fun t ↦ ?_)
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      show (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ by simp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound t) (Real.rpow_nonneg hx.le (-σ))
  rw [MeasureTheory.integral_const_mul] at hint_le
  have hle_max : (∫ t : ℝ, (1 + t ^ 2)⁻¹) ≤ I_int := le_max_left _ _
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ * ((x ^ (-σ) * B) * I_int) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left hle_max
          (by positivity))) (by positivity)
    _ = (2 * Real.pi)⁻¹ * B * I_int * x ^ (-σ) := by ring

private lemma weightRatio_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    weightMeijerG n r x / normConstM n r x =
      (2 / (Real.pi * (n.factorial : ℝ) *
        (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)) ^ 2)) *
        Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x := by
  have hM_pos : 0 < normConstM n r x := normConstM_pos hn hr hx
  have hwa : (![-((n : ℝ) + 1)] : Fin 1 → ℝ) = weightAParam n := (weightAParam_def n).symm
  have hwb : (fun j : Fin (2 * r - 1) ↦
      if j.1 = 0 then 0 else ((n + (j.1 - 1) / 2 - 1 : ℕ) : ℝ)) = weightBParams n r :=
    funext fun j ↦ (weightBParams_def n r j).symm
  rw [weightMeijerG_def, hwa, hwb, ← normConstM_eq_generalizedHypergeometric hn hr x]
  field_simp [hM_pos.ne']

private lemma integrable_weightMeijerG_polar {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (j k : Fin (n + 1)) :
    Integrable (fun z : ℂ ↦
      ((weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) *
        (z ^ j.1 * (conj z) ^ k.1)) volume := by
  let G_prod : ℝ := ∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)
  have hG_pos : 0 < G_prod := Finset.prod_pos fun l hl ↦
    Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hl).1; omega))
  obtain ⟨C₁, hC₁, hb_low⟩ := norm_real_meijerG_le_rpow hn hr
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨C₂, hC₂, hb_high⟩ := norm_real_meijerG_le_rpow hn hr
    (by positivity : (0 : ℝ) < (n : ℝ) + 3 / 2) (by linarith)
  let c_pref : ℝ := 2 / (Real.pi * (n.factorial : ℝ) * G_prod ^ 2)
  have hc_pref : 0 < c_pref := by positivity
  have hratio_eq : ∀ z : ℂ, weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) =
      c_pref * Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (‖z‖ ^ 2) :=
    fun z ↦ weightRatio_eq hn hr (sq_nonneg _)
  have hmeas : Measurable (fun z : ℂ ↦
      ((weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) *
        (z ^ j.1 * (conj z) ^ k.1)) := by
    simp_rw [hratio_eq]
    exact (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
      ((measurable_weightMeijerG_fn hn hr).comp (continuous_norm.measurable.pow_const 2)))).mul
      ((measurable_id.pow_const j.1).mul (Complex.continuous_conj.measurable.pow_const k.1))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnorm_eq : ∀ z : ℂ,
      ‖((weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) *
          (z ^ j.1 * (conj z) ^ k.1)‖ₑ =
        ENNReal.ofReal (c_pref *
          |Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (‖z‖ ^ 2)| *
          ‖z‖ ^ (j.1 + k.1)) := fun z ↦ by
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, hratio_eq,
      abs_mul, abs_of_pos hc_pref, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add,
      mul_assoc]
  rw [HasFiniteIntegral]
  simp_rw [hnorm_eq]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  erw [Complex.polarCoord_target, MeasureTheory.setLIntegral_prod]
  · have hm_g : Measurable (fun ρ : ℝ ↦
        |Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2)|) :=
      ((measurable_weightMeijerG_fn hn hr).comp (measurable_id.pow_const 2)).norm
    have hm_rad : Measurable (fun ρ : ℝ ↦ ρ * (c_pref *
        |Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2)| *
          ρ ^ (j.1 + k.1))) :=
      measurable_id.mul ((measurable_const.mul hm_g).mul (measurable_id.pow_const (j.1 + k.1)))
    have hrad_meas : AEStronglyMeasurable (fun ρ : ℝ ↦ ρ * (c_pref *
        |Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2)| *
          ρ ^ (j.1 + k.1))) volume :=
      hm_rad.aestronglyMeasurable
    have hrad_int : IntegrableOn (fun ρ : ℝ ↦ ρ * (c_pref *
        |Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2)| *
          ρ ^ (j.1 + k.1))) (Ioi 0) volume := by
      rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
      refine IntegrableOn.union ?_ ?_
      · refine (((by fun_prop : Continuous fun ρ : ℝ ↦ c_pref * C₁ * ρ ^ (j.1 +
          k.1)).integrableOn_Icc).mono_set
            Ioc_subset_Icc_self).mono' hrad_meas.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
        have hρ0 : 0 < ρ := hρ.1
        have hb := hb_low (ρ ^ 2) (sq_pos_of_pos hρ0)
        rw [show (ρ ^ 2) ^ (-(1 / 2 : ℝ)) = ρ⁻¹ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
          (norm_num [Real.rpow_neg_one])] at hb
        rw [Real.norm_of_nonneg (by positivity)]
        calc ρ * (c_pref * |Real.meijerG (2 * r -
          1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2)| *
              ρ ^ (j.1 + k.1))
            ≤ ρ * (c_pref * (C₁ * ρ⁻¹) * ρ ^ (j.1 + k.1)) := by gcongr
          _ = c_pref * C₁ * ρ ^ (j.1 + k.1) := by
            rw [show ρ * (c_pref * (C₁ * ρ⁻¹) * ρ ^ (j.1 + k.1)) =
              c_pref * C₁ * (ρ * ρ⁻¹) * ρ ^ (j.1 + k.1) by ring, mul_inv_cancel₀ hρ0.ne', mul_one]
      · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
          (c_pref * C₂)).mono' hrad_meas.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
        have hρ1 : 1 < ρ := hρ
        have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
        have hb := hb_high (ρ ^ 2) (sq_pos_of_pos hρ0)
        rw [show (ρ ^ 2) ^ (-((n : ℝ) + 3 / 2)) = ρ ^ (-2 * (n : ℝ) - 3) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; congr 1; push_cast; ring] at hb
        have hpow_le : ρ ^ (j.1 + k.1) ≤ ρ ^ (2 * n) := by
          refine pow_le_pow_right₀ hρ1.le ?_
          have := Nat.lt_succ_iff.mp j.2; have := Nat.lt_succ_iff.mp k.2; omega
        have hcomb : ρ * ρ ^ (-2 * (n : ℝ) - 3) * ρ ^ (2 * n) ≤ ρ ^ (-2 : ℝ) := by
          calc ρ * ρ ^ (-2 * (n : ℝ) - 3) * ρ ^ (2 * n)
              = ρ ^ (1 : ℝ) * ρ ^ (-2 * (n : ℝ) - 3) * ρ ^ ((2 * n : ℕ) : ℝ) := by
                rw [Real.rpow_one, Real.rpow_natCast]
            _ = ρ ^ ((1 : ℝ) + (-2 * (n : ℝ) - 3) + ((2 * n : ℕ) : ℝ)) := by
                rw [Real.rpow_add hρ0, Real.rpow_add hρ0]
            _ ≤ ρ ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ1.le (by push_cast; linarith)
        rw [Real.norm_of_nonneg (by positivity)]
        calc ρ * (c_pref * |Real.meijerG (2 * r -
          1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2)| *
              ρ ^ (j.1 + k.1))
            ≤ ρ * (c_pref * (C₂ * ρ ^ (-2 * (n : ℝ) - 3)) * ρ ^ (2 * n)) := by gcongr
          _ = c_pref * C₂ * (ρ * ρ ^ (-2 * (n : ℝ) - 3) * ρ ^ (2 * n)) := by ring
          _ ≤ c_pref * C₂ * ρ ^ (-2 : ℝ) := by gcongr
    have h_inner_eq : ∀ ρ ∈ Ioi (0 : ℝ),
        (∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ρ •
          ENNReal.ofReal (c_pref *
            |Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r)
              (‖(Complex.polarCoord.symm (ρ, φ) : ℂ)‖ ^ 2)| *
            ‖(Complex.polarCoord.symm (ρ, φ) : ℂ)‖ ^ (j.1 + k.1))) =
        ENNReal.ofReal (2 * Real.pi) *
          ‖ρ * (c_pref * |Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2)| *
            ρ ^ (j.1 + k.1))‖ₑ := fun ρ hρ ↦ by
      have hρ0 : 0 ≤ ρ := (mem_Ioi.mp hρ).le
      simp_rw [smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_nonneg hρ0]
      rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
        mul_comm, ← ENNReal.ofReal_mul hρ0, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [setLIntegral_congr_fun measurableSet_Ioi h_inner_eq, lintegral_const_mul']
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrad_int.2
    · exact ENNReal.ofReal_ne_top
  · have hm_symm : Measurable (fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ)) := by
      simp_rw [Complex.polarCoord_symm_apply]
      fun_prop
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (((measurable_weightMeijerG_fn hn hr).comp
        ((hm_symm.norm).pow_const 2)).norm)).mul
        ((hm_symm.norm).pow_const (j.1 + k.1))))).aemeasurable

private lemma integral_exp_int_mul_Ioo_pi (m : ℤ) :
    (∫ φ in Ioo (-Real.pi) Real.pi, Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul]
    push_cast; ring
  · rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hm_ne : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ φ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) /
          ((m : ℂ) * Complex.I)) (Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) φ := fun φ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) φ := by
        simpa using ((hasDerivAt_id φ).ofReal_comp.const_mul (m : ℂ)).mul_const Complex.I
      simpa [mul_div_cancel_right₀ _ hm_ne] using
        ((Complex.hasDerivAt_exp _).comp φ h1).div_const ((m : ℂ) * Complex.I)
    have hcont : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    have h_eq_pi : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have h1 : (m : ℂ) * (Real.pi : ℂ) * Complex.I =
          (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : (m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I =
          ((-((m : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_int_mul_pi, Real.sin_int_mul_pi]
      simp
    rw [h_eq_pi, sub_self]

/-- Radial integral identity with planar `2π` normalization (`1 ≤ n`, `1 ≤ r`). -/
theorem integral_weightMeijerG_inner_eq_two_mul {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (u v : LandauSubspace n) :
    ∫ z : ℂ, weightMeijerG n r (‖z‖ ^ 2) *
      (⟪u, genSu2CoherentState n r z⟫_ℂ * ⟪genSu2CoherentState n r z, v⟫_ℂ) =
      (2 : ℂ) * ⟪u, v⟫_ℂ := by
  have hexpand : ∀ z : ℂ,
      weightMeijerG n r (‖z‖ ^ 2) *
        (⟪u, genSu2CoherentState n r z⟫_ℂ * ⟪genSu2CoherentState n r z, v⟫_ℂ) =
      ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        (conj (u j) * v k * ((genCoherentCoeff n r j.1 * genCoherentCoeff n r k.1 : ℝ) : ℂ)) *
          (((weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) *
            (z ^ j.1 * (conj z) ^ k.1)) := by
    intro z
    have hM_pos : 0 < normConstM n r (‖z‖ ^ 2) := normConstM_pos hn hr (sq_nonneg _)
    have hpre_sq :
        (normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) *
            (normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) =
          (normConstM n r (‖z‖ ^ 2))⁻¹ := by
      rw [← Real.rpow_add hM_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, genSu2CoherentState_apply, map_mul, Complex.conj_ofReal, map_pow]
    have h1 : ((normConstM n r (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((normConstM n r (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        ((normConstM n r (‖z‖ ^ 2))⁻¹ : ℝ) := by
      rw [← Complex.ofReal_mul, hpre_sq]
    have h2 : ((weightMeijerG n r (‖z‖ ^ 2) : ℝ) : ℂ) *
        ((genCoherentCoeff n r j.1 : ℂ) * z ^ j.1 * conj (u j) *
          (v k * ((genCoherentCoeff n r k.1 : ℂ) * conj z ^ k.1))) *
        (((normConstM n r (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((normConstM n r (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        (conj (u j) * v k * ((genCoherentCoeff n r j.1 * genCoherentCoeff n r k.1 : ℝ) : ℂ)) *
          ((((normConstM n r (‖z‖ ^ 2))⁻¹ * weightMeijerG n r (‖z‖ ^ 2) : ℝ) : ℂ) *
            (z ^ j.1 * conj z ^ k.1)) := by
      rw [h1]; push_cast; ring
    rw [show ((weightMeijerG n r (‖z‖ ^ 2) : ℝ) : ℂ) *
        (((normConstM n r (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((genCoherentCoeff n r j.1 : ℂ) * z ^ j.1) * conj (u j) *
          (v k * (((normConstM n r (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((genCoherentCoeff n r k.1 : ℂ) * conj z ^ k.1)))) =
        ((weightMeijerG n r (‖z‖ ^ 2) : ℝ) : ℂ) *
          ((genCoherentCoeff n r j.1 : ℂ) * z ^ j.1 * conj (u j) *
            (v k * ((genCoherentCoeff n r k.1 : ℂ) * conj z ^ k.1))) *
          (((normConstM n r (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((normConstM n r (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) by ring, h2, ← div_eq_inv_mul]
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
    MeasureTheory.integrable_finsetSum _ fun k _ ↦
      (integrable_weightMeijerG_polar hn hr j k).const_mul _]
  have hdiag : ∀ j : Fin (n + 1),
      (∫ z : ℂ, ∑ k : Fin (n + 1),
        (conj (u j) * v k * ((genCoherentCoeff n r j.1 * genCoherentCoeff n r k.1 : ℝ) : ℂ)) *
          (((weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) *
            (z ^ j.1 * (conj z) ^ k.1))) =
      (2 : ℂ) * (conj (u j) * v j) := by
    intro j
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
      (integrable_weightMeijerG_polar hn hr j k).const_mul _, Finset.sum_eq_single j]
    · simp_rw [MeasureTheory.integral_const_mul]
      have hpol : (∫ z : ℂ,
          ((weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) *
            (z ^ j.1 * (conj z) ^ j.1)) =
          ((2 * (pochhammerRatio n r j.1)⁻¹ ^ 2 *
            (((n - j.1).factorial * j.1.factorial : ℕ) : ℝ) / (n.factorial : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.integral_comp_polarCoord_symm]
        have h_eq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
            p.1 • (((weightMeijerG n r (‖Complex.polarCoord.symm p‖ ^ 2) /
                normConstM n r (‖Complex.polarCoord.symm p‖ ^ 2) : ℝ) : ℂ) *
              ((Complex.polarCoord.symm p) ^ j.1 * (conj (Complex.polarCoord.symm p)) ^ j.1)) =
            (((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
              p.1 ^ (2 * j.1) : ℝ) : ℂ)) * (1 : ℂ) := fun p hp ↦ by
          have hp1 : 0 < p.1 := mem_Ioi.mp hp.1
          rw [Complex.norm_polarCoord_symm, abs_of_nonneg hp1.le, Complex.real_smul, ← mul_pow,
            mul_comm (Complex.polarCoord.symm p : ℂ), Complex.conj_mul',
            Complex.norm_polarCoord_symm, abs_of_nonneg hp1.le, ← Complex.ofReal_pow,
            ← Complex.ofReal_pow, ← pow_mul, mul_one, ← mul_assoc,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have h_int_pol : IntegrableOn (fun p : ℝ × ℝ ↦
            (((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
              p.1 ^ (2 * j.1) : ℝ) : ℂ)) * (1 : ℂ))
            (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
          have hnorm_z := Complex.lintegral_comp_polarCoord_symm
            (fun z : ℂ ↦ ‖((weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) *
              (z ^ j.1 * (conj z) ^ j.1)‖ₑ)
          have hfin : (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
              ‖(((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
                p.1 ^ (2 * j.1) : ℝ) : ℂ)) * (1 : ℂ)‖ₑ) < ⊤ := by
            have h_lint_eq : (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
                ‖(((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
                  p.1 ^ (2 * j.1) : ℝ) : ℂ)) * (1 : ℂ)‖ₑ) =
                ∫⁻ p : ℝ × ℝ in Complex.polarCoord.target, ENNReal.ofReal p.1 •
                  ‖((weightMeijerG n r (‖Complex.polarCoord.symm p‖ ^ 2) /
                    normConstM n r (‖Complex.polarCoord.symm p‖ ^ 2) : ℝ) : ℂ) *
                    ((Complex.polarCoord.symm p) ^ j.1 *
                      (conj (Complex.polarCoord.symm p)) ^ j.1)‖ₑ := by
              rw [Complex.polarCoord_target]
              refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
                fun p hp ↦ ?_
              have hp1 : 0 < p.1 := hp.1
              rw [← h_eq p hp, ← ofReal_norm, norm_smul, Real.norm_of_nonneg hp1.le,
                ENNReal.ofReal_mul hp1.le, ofReal_norm, smul_eq_mul]
            erw [h_lint_eq, hnorm_z]
            exact (integrable_weightMeijerG_polar hn hr j j).2
          have hm_rad : Measurable (fun p : ℝ × ℝ ↦
              (((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
                p.1 ^ (2 * j.1) : ℝ) : ℂ)) * (1 : ℂ)) := by
            have hm_w : Measurable (fun p : ℝ × ℝ ↦
                weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) := by
              have hratio_fn : (fun ρ : ℝ ↦
                  weightMeijerG n r (ρ ^ 2) / normConstM n r (ρ ^ 2)) =
                  fun ρ : ℝ ↦ (2 / (Real.pi * (n.factorial : ℝ) *
                    (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)) ^ 2)) *
                    Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2) :=
                funext fun ρ ↦ weightRatio_eq hn hr (sq_nonneg ρ)
              rw [show (fun p : ℝ × ℝ ↦
                  weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) =
                  fun p : ℝ × ℝ ↦ (2 / (Real.pi * (n.factorial : ℝ) *
                    (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)) ^ 2)) *
                    Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (p.1 ^ 2) from
                funext fun p ↦ congrFun hratio_fn p.1]
              exact measurable_const.mul ((measurable_weightMeijerG_fn hn hr).comp
                (measurable_fst.pow_const 2))
            exact (Complex.continuous_ofReal.measurable.comp
              ((measurable_fst.mul hm_w).mul (measurable_fst.pow_const (2 * j.1)))).mul
              measurable_const
          exact ⟨hm_rad.aestronglyMeasurable, hfin⟩
        erw [Complex.polarCoord_target,
          setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h_eq,
          Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ h_int_pol]
        dsimp only
        have h_inner_const : ∀ x : ℝ,
            (∫ y in Ioo (-Real.pi) Real.pi,
              (((x * (weightMeijerG n r (x ^ 2) / normConstM n r (x ^ 2)) *
                x ^ (2 * j.1) : ℝ) : ℂ)) * (1 : ℂ)) =
            (((2 * Real.pi : ℝ) *
              (x * (weightMeijerG n r (x ^ 2) / normConstM n r (x ^ 2)) * x ^ (2 * j.1)) : ℝ) :
                ℂ) := by
          intro x
          rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul]
          push_cast; ring
        rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ h_inner_const x,
          integral_complex_ofReal, MeasureTheory.integral_const_mul]
        have hmom := radial_moment_integral_eq hn hr (Nat.lt_succ_iff.mp j.2)
        have hmom_rearr :
            (2 * Real.pi : ℝ) * (∫ ρ in Ioi (0 : ℝ),
              ρ * (weightMeijerG n r (ρ ^ 2) / normConstM n r (ρ ^ 2)) * ρ ^ (2 * j.1)) =
            2 * ∫ ρ in Ioi (0 : ℝ),
              ρ ^ (2 * j.1 +
                1) * (Real.pi * weightMeijerG n r (ρ ^ 2) / normConstM n r (ρ ^ 2)) := by
          rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by rw [pow_add, pow_one]; ring
        rw [hmom_rearr, hmom]
        push_cast; ring
      rw [hpol]
      have hcoeff_sq : (genCoherentCoeff n r j.1) ^ 2 *
          ((pochhammerRatio n r j.1)⁻¹ ^ 2 *
            (((n - j.1).factorial * j.1.factorial : ℕ) : ℝ) / (n.factorial : ℝ)) = 1 := by
        rw [genCoherentCoeff_def, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [(pochhammerRatio_pos hn hr j.1).ne',
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
          Nat.cast_ne_zero.mpr
            (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))]
      push_cast
      have h2_eq :
          conj (u j) * v j * ((genCoherentCoeff n r j.1 : ℂ) * (genCoherentCoeff n r j.1 : ℂ)) *
            (2 * ((pochhammerRatio n r j.1 : ℂ))⁻¹ ^ 2 *
              (((n - j.1).factorial : ℂ) * (j.1.factorial : ℂ)) / (n.factorial : ℂ)) =
          (2 : ℂ) * (conj (u j) * v j) *
            (((genCoherentCoeff n r j.1) ^ 2 * ((pochhammerRatio n r j.1)⁻¹ ^ 2 *
              (((n - j.1).factorial * j.1.factorial : ℕ) : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2_eq, hcoeff_sq, Complex.ofReal_one, mul_one]
    · intro k _ hkj
      rw [MeasureTheory.integral_const_mul]
      have hpol_zero : (∫ z : ℂ,
          ((weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) *
            (z ^ j.1 * (conj z) ^ k.1)) = 0 := by
        rw [← Complex.integral_comp_polarCoord_symm]
        have h_eq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
            p.1 • (((weightMeijerG n r (‖Complex.polarCoord.symm p‖ ^ 2) /
                normConstM n r (‖Complex.polarCoord.symm p‖ ^ 2) : ℝ) : ℂ) *
              ((Complex.polarCoord.symm p) ^ j.1 * (conj (Complex.polarCoord.symm p)) ^ k.1)) =
            (((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
              p.1 ^ (j.1 + k.1) : ℝ) : ℂ)) *
              Complex.exp ((((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
          intro p hp
          have hp1 : 0 < p.1 := mem_Ioi.mp hp.1
          have hsymm : (Complex.polarCoord.symm p : ℂ) =
              (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
            rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]; push_cast; ring
          have hconj_symm : conj ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) =
              (p.1 : ℂ) * Complex.exp (-((p.2 : ℂ) * Complex.I)) := by
            rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
              Complex.conj_ofReal, Complex.conj_I]; ring_nf
          rw [Complex.norm_polarCoord_symm, abs_of_nonneg hp1.le, Complex.real_smul,
            hsymm, hconj_symm, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          have hexp_mul : Complex.exp ((j.1 : ℂ) * ((p.2 : ℂ) * Complex.I)) *
              Complex.exp ((k.1 : ℂ) * -((p.2 : ℂ) * Complex.I)) =
              Complex.exp ((((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc (p.1 : ℂ) * (((weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2) : ℝ) : ℂ) *
                  ((p.1 : ℂ) ^ j.1 * Complex.exp ((j.1 : ℂ) * ((p.2 : ℂ) * Complex.I)) *
                    ((p.1 : ℂ) ^ k.1 * Complex.exp ((k.1 : ℂ) * -((p.2 : ℂ) * Complex.I)))))
              = ((p.1 : ℂ) * ((weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2) : ℝ) : ℂ) *
                  ((p.1 : ℂ) ^ j.1 * (p.1 : ℂ) ^ k.1)) *
                  (Complex.exp ((j.1 : ℂ) * ((p.2 : ℂ) * Complex.I)) *
                    Complex.exp ((k.1 : ℂ) * -((p.2 : ℂ) * Complex.I))) := by ring
            _ = _ := by
                rw [hexp_mul, ← pow_add, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
                  ← Complex.ofReal_mul]
        have h_int_pol : IntegrableOn (fun p : ℝ × ℝ ↦
            (((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
              p.1 ^ (j.1 + k.1) : ℝ) : ℂ)) *
              Complex.exp ((((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I))
            (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
          have hnorm_z := Complex.lintegral_comp_polarCoord_symm
            (fun z : ℂ ↦ ‖((weightMeijerG n r (‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) *
              (z ^ j.1 * (conj z) ^ k.1)‖ₑ)
          have hfin : (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
              ‖(((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
                p.1 ^ (j.1 + k.1) : ℝ) : ℂ)) *
                Complex.exp ((((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I)‖ₑ) <
              ⊤ := by
            have h_lint_eq : (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
                ‖(((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
                  p.1 ^ (j.1 + k.1) : ℝ) : ℂ)) *
                  Complex.exp ((((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I)‖ₑ) =
                ∫⁻ p : ℝ × ℝ in Complex.polarCoord.target, ENNReal.ofReal p.1 •
                  ‖((weightMeijerG n r (‖Complex.polarCoord.symm p‖ ^ 2) /
                    normConstM n r (‖Complex.polarCoord.symm p‖ ^ 2) : ℝ) : ℂ) *
                    ((Complex.polarCoord.symm p) ^ j.1 *
                      (conj (Complex.polarCoord.symm p)) ^ k.1)‖ₑ := by
              rw [Complex.polarCoord_target]
              refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
                fun p hp ↦ ?_
              have hp1 : 0 < p.1 := hp.1
              rw [← h_eq p hp, ← ofReal_norm, norm_smul, Real.norm_of_nonneg hp1.le,
                ENNReal.ofReal_mul hp1.le, ofReal_norm, smul_eq_mul]
            erw [h_lint_eq, hnorm_z]
            exact (integrable_weightMeijerG_polar hn hr j k).2
          have hm_rad : Measurable (fun p : ℝ × ℝ ↦
              (((p.1 * (weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) *
                p.1 ^ (j.1 + k.1) : ℝ) : ℂ)) *
                Complex.exp ((((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I)) := by
            have hm_w : Measurable (fun p : ℝ × ℝ ↦
                weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) := by
              have hratio_fn : (fun ρ : ℝ ↦
                  weightMeijerG n r (ρ ^ 2) / normConstM n r (ρ ^ 2)) =
                  fun ρ : ℝ ↦ (2 / (Real.pi * (n.factorial : ℝ) *
                    (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)) ^ 2)) *
                    Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2) :=
                funext fun ρ ↦ weightRatio_eq hn hr (sq_nonneg ρ)
              rw [show (fun p : ℝ × ℝ ↦
                  weightMeijerG n r (p.1 ^ 2) / normConstM n r (p.1 ^ 2)) =
                  fun p : ℝ × ℝ ↦ (2 / (Real.pi * (n.factorial : ℝ) *
                    (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)) ^ 2)) *
                    Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (p.1 ^ 2) from
                funext fun p ↦ congrFun hratio_fn p.1]
              exact measurable_const.mul ((measurable_weightMeijerG_fn hn hr).comp
                (measurable_fst.pow_const 2))
            refine (Complex.continuous_ofReal.measurable.comp
              ((measurable_fst.mul hm_w).mul (measurable_fst.pow_const (j.1 + k.1)))).mul ?_
            exact Complex.continuous_exp.measurable.comp
              ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                measurable_snd)).mul measurable_const)
          exact ⟨hm_rad.aestronglyMeasurable, hfin⟩
        erw [Complex.polarCoord_target,
          setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h_eq,
          Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ h_int_pol]
        dsimp only
        have hm_ne : ((j.1 : ℤ) - (k.1 : ℤ)) ≠ 0 := by
          intro h0
          have hjk : j.1 = k.1 := by omega
          exact hkj (Fin.ext hjk.symm)
        simp_rw [MeasureTheory.integral_const_mul, integral_exp_int_mul_Ioo_pi,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne, mul_zero, integral_zero]
      rw [hpol_zero, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hdiag]
  rw [← Finset.mul_sum, PiLp.inner_apply]
  refine congrArg ((2 : ℂ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [RCLike.inner_apply, mul_comm]

/-- Resolution of the identity on `LandauSubspace n` with respect to the Meijer `G` measure
`Kᵣ(|z|)` (`1 ≤ n`, `1 ≤ r`, `Text.TEX:329-340`, Eq. 16). -/
theorem resolution_of_identity_genSu2CoherentState {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (u v : LandauSubspace n) :
    ((1 / 2 : ℂ)) • ∫ z : ℂ, weightMeijerG n r (‖z‖ ^ 2) *
      (⟪u, genSu2CoherentState n r z⟫_ℂ * ⟪genSu2CoherentState n r z, v⟫_ℂ) = ⟪u, v⟫_ℂ := by
  rw [integral_weightMeijerG_inner_eq_two_mul hn hr u v, smul_eq_mul]; ring

private lemma abs_deriv_smul_beta_pullback_three (u : ℂ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    |((1 - v) ^ 2)⁻¹| •
      (((v / (1 - v) : ℝ) : ℂ) ^ (u - 1) * (((1 + v / (1 - v)) ^ (-3 : ℝ) : ℝ) : ℂ)) =
        (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ ((3 : ℂ) - u - 1) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have h1v_eq : (1 - (v : ℂ)) = ((1 - v : ℝ) : ℂ) := by push_cast; rfl
  have h1v_ne : (1 - (v : ℂ)) ≠ 0 := h1v_eq ▸ Complex.ofReal_ne_zero.mpr h1v.ne'
  have hpow_re : (1 + v / (1 - v)) ^ (-3 : ℝ) = (1 - v) ^ (3 : ℝ) := by
    rw [show 1 + v / (1 - v) = (1 - v)⁻¹ by field_simp; ring,
      Real.inv_rpow h1v.le, ← Real.rpow_neg h1v.le, neg_neg]
  have hdiv_c : (((v / (1 - v) : ℝ) : ℂ) ^ (u - 1)) =
      (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ (-(u - 1)) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hv.1.le (inv_nonneg.mpr h1v.le), Complex.ofReal_inv,
      ← h1v_eq, Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun harg ↦ absurd
        (by rw [h1v_eq, Complex.arg_ofReal_of_nonneg h1v.le] at harg; exact harg)
        Real.pi_ne_zero.symm, ← Complex.cpow_neg]
  rw [Complex.real_smul, abs_of_nonneg (by positivity), hpow_re, Complex.ofReal_cpow h1v.le,
    ← h1v_eq, Complex.ofReal_inv, Complex.ofReal_pow, h1v_eq, ← h1v_eq,
    show ((1 - (v : ℂ)) ^ 2)⁻¹ = (1 - (v : ℂ)) ^ (-2 : ℂ) by
      rw [← Complex.cpow_ofNat, ← Complex.cpow_neg],
    hdiv_c, mul_left_comm ((1 - (v : ℂ)) ^ (-2 : ℂ)), mul_assoc,
    ← Complex.cpow_add _ _ h1v_ne, ← Complex.cpow_add _ _ h1v_ne]
  congr 2; push_cast; ring

private lemma measurable_ofReal_cpow (w : ℂ) : Measurable (fun x : ℝ ↦ (x : ℂ) ^ w) := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
    measurable_const (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul measurable_const))

private lemma integral_rpow_div_add_cubed {a : ℝ} (ha : 0 < a) {u : ℂ} (hu1 : 0 < u.re)
    (hu3 : u.re < 3) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * (2 * (a : ℂ) ^ 2 / ((a : ℂ) + x) ^ 3))
      (Ioi 0) volume ∧
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * (2 * (a : ℂ) ^ 2 / ((a : ℂ) + x) ^ 3)) =
      (a : ℂ) ^ (u - 1) * (Complex.Gamma u * Complex.Gamma (3 - u)) := by
  have hu3' : 0 < (3 - u).re := by simp [Complex.sub_re]; linarith
  have h1d_int : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (u - 1) * (((1 + y) ^ (-3 : ℝ) : ℝ) : ℂ))
      (Ioi 0) volume := by
    refine (TauCeti.integrableOn_rpow_mul_one_add_rpow hu1 (show 0 < 3 - u.re by linarith)).mono'
      ?_ ?_
    · exact ((measurable_ofReal_cpow (u - 1)).mul (Complex.continuous_ofReal.measurable.comp
        ((continuous_const.add continuous_id).measurable.pow_const (-3 : ℝ)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        show -(u.re + (3 - u.re)) = (-3 : ℝ) by ring]
  have h1d_val : (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (u - 1) * (((1 + y) ^ (-3 : ℝ) : ℝ) : ℂ)) =
      Complex.Gamma u * Complex.Gamma (3 - u) / (2 : ℂ) := by
    have hchart : (fun v : ℝ ↦ v / (1 - v)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
      rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
    have hbeta : ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ ((3 : ℂ) - u - 1) =
        Complex.betaIntegral u ((3 : ℂ) - u) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun v hv ↦ (TauCeti.hasDerivAt_div_one_sub hv.2.ne).hasDerivWithinAt)
        (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
      setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ abs_deriv_smul_beta_pullback_three u hv),
      hbeta]
    have hmul := Complex.Gamma_mul_Gamma_eq_betaIntegral hu1 hu3'
    rw [add_sub_cancel, show Complex.Gamma (3 : ℂ) = 2 by
      rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num]
      at hmul
    rw [hmul, mul_comm (2 : ℂ), mul_div_cancel_right₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hscaling : ∀ x : ℝ, 0 < x →
      (x : ℂ) ^ (u - 1) * (2 * (a : ℂ) ^ 2 / ((a : ℂ) + x) ^ 3) =
        (a : ℂ)⁻¹ * (2 * (a : ℂ) ^ (u - 1)) *
          ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) * (((1 + a⁻¹ * x) ^ (-3 : ℝ) : ℝ) : ℂ) := by
    intro x hx
    have h1x : 0 < 1 + a⁻¹ * x := by positivity
    have hxa : 0 < a⁻¹ * x := mul_pos (inv_pos.mpr ha) hx
    have hax_eq : (a : ℂ) + (x : ℂ) = (a : ℂ) * ((1 + a⁻¹ * x : ℝ) : ℂ) := by
      push_cast; field_simp [ha.ne']
    have hxc : (x : ℂ) = (a : ℂ) * ((a⁻¹ * x : ℝ) : ℂ) := by push_cast; field_simp [ha.ne']
    have hrpow3 : (((1 + a⁻¹ * x) ^ (-3 : ℝ) : ℝ) : ℂ) = (((1 + a⁻¹ * x : ℝ) : ℂ) ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1x.le, Real.rpow_natCast,
        Complex.ofReal_inv, Complex.ofReal_pow]
    rw [hax_eq, hrpow3]
    conv_lhs => rw [hxc, Complex.mul_cpow_ofReal_nonneg ha.le hxa.le]
    rw [div_eq_mul_inv, mul_pow, mul_inv]
    have hpow_a : (a : ℂ) ^ 2 * ((a : ℂ) ^ 3)⁻¹ = (a : ℂ)⁻¹ := by field_simp [ha_c]
    calc (a : ℂ) ^ (u - 1) * ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) *
          (2 * (a : ℂ) ^ 2 * (((a : ℂ) ^ 3)⁻¹ * (((1 + a⁻¹ * x : ℝ) : ℂ) ^ 3)⁻¹))
        = ((a : ℂ) ^ 2 * ((a : ℂ) ^ 3)⁻¹) * (2 * (a : ℂ) ^ (u - 1)) *
            ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) * (((1 + a⁻¹ * x : ℝ) : ℂ) ^ 3)⁻¹ := by ring
      _ = _ := by rw [hpow_a]
  have h_comp_int : IntegrableOn (fun x : ℝ ↦ (a : ℂ)⁻¹ * (2 * (a : ℂ) ^ (u - 1)) *
        ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) * (((1 + a⁻¹ * x) ^ (-3 : ℝ) : ℝ) : ℂ)) (Ioi 0) volume := by
    have h1 := ((integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ (y : ℂ) ^ (u - 1) * (((1 + y) ^ (-3 : ℝ) : ℝ) : ℂ)) 0
      (inv_pos.mpr ha)).mpr (by simpa [mul_zero] using h1d_int)).const_mul
      ((a : ℂ)⁻¹ * (2 * (a : ℂ) ^ (u - 1)))
    exact h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ by dsimp only; ring)
  refine ⟨h_comp_int.congr_fun (fun x hx ↦ (hscaling x hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hscaling x hx]
  simp_rw [mul_assoc ((a : ℂ)⁻¹ * (2 * (a : ℂ) ^ (u - 1)))]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ (y : ℂ) ^ (u - 1) * (((1 + y) ^ (-3 : ℝ) : ℝ) : ℂ)) 0 (inv_pos.mpr ha),
    mul_zero, inv_inv, Complex.real_smul, h1d_val]
  calc (a : ℂ)⁻¹ * (2 * (a : ℂ) ^ (u - 1)) * ((a : ℂ) * (Complex.Gamma u * Complex.Gamma (3 -
    u) / 2))
      = ((a : ℂ) * (a : ℂ)⁻¹) * (2 / 2 : ℂ) *
          ((a : ℂ) ^ (u - 1) * (Complex.Gamma u * Complex.Gamma (3 - u))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha_c, div_self (by norm_num), one_mul, one_mul]

/-- Literal printed Eq. (18) has a sign error (`+|z|²` instead of `-|z|²` in `₁F_{2r-2}`) and
omits `1 / n!`, making `literalEq18Weight 1 2 2 ≤ 0` and refuting positivity. -/
theorem erratum_eq18_sign_and_factorial :
    literalEq18Weight 1 2 2 ≤ 0 := by
  have h1F2 : Hypergeometric.generalized ![-(1 : ℝ)] (lowerParamsM 1 2) 2 = -1 := by
    have hterm := Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (a := ![-(1 : ℝ)])
      (i₀ := 0) (lowerParamsM 1 2) (2 : ℝ) (by simp)
    rw [← hterm, Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ,
      Finset.sum_range_one, Hypergeometric.generalizedCoeff_zero,
      Hypergeometric.generalizedCoeff_def]
    simp only [Nat.factorial_one, Nat.cast_one, Fin.prod_univ_one, Matrix.cons_val_zero,
      ascPochhammer_one, Polynomial.eval_X, pow_one, one_mul]
    have hprod_l : (∏ j : Fin (2 * (2 - 1)), lowerParamsM 1 2 j) = 1 := by
      rw [Fin.prod_univ_two]; simp [lowerParamsM_def]
    rw [hprod_l]; norm_num
  have hG_nonneg : 0 ≤ Real.meijerG 3 1 (weightAParam 1) (weightBParams 1 2) 2 := by
    let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    let Φ : ℝ → ℝ × ℝ → ℝ := fun x p ↦
      Real.exp (-(p.1 + p.2)) * (2 * (p.1 * p.2) ^ 2 / (p.1 * p.2 + x) ^ 3)
    let h : ℝ → ℝ := fun x ↦ ∫ p in S, Φ x p
    have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
    have hΦ_nonneg : ∀ x : ℝ, 0 < x → ∀ p ∈ S, 0 ≤ Φ x p := fun _ _ p hp ↦ by
      have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2; dsimp [Φ]; positivity
    have h_gam_int : ∀ {s : ℝ} (_hs : 0 < s),
        IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (s - 1)) (Ioi 0) volume := fun hs ↦
      Real.GammaIntegral_convergent hs
    have h_dom : IntegrableOn (fun p : ℝ × ℝ ↦ 2 * Real.exp (-(p.1 + p.2))) S volume := by
      have h1d : Integrable (fun t : ℝ ↦ Real.exp (-t)) (volume.restrict (Ioi 0)) :=
        (h_gam_int zero_lt_one).congr (ae_restrict_of_forall_mem measurableSet_Ioi
          fun t _ ↦ by simp)
      dsimp only [S]
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ((h1d.mul_prod h1d).const_mul 2).congr (Eventually.of_forall fun p ↦ by
        dsimp only; rw [neg_add, Real.exp_add])
    have hcont : ContinuousAt h 2 := by
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun p : ℝ × ℝ ↦ 2 * Real.exp (-(p.1 + p.2))) ?_ ?_ h_dom ?_
      · refine Filter.eventually_of_mem (Ioo_mem_nhds one_lt_two (by norm_num : (2 : ℝ) < 3))
          fun x hx ↦ ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_) hS_meas
        have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
        have hx0 : 0 < x := zero_lt_one.trans hx.1
        have hP : 0 < p.1 * p.2 + x := by positivity
        dsimp [Φ]; fun_prop (disch := positivity)
      · refine Filter.eventually_of_mem (Ioo_mem_nhds one_lt_two (by norm_num : (2 : ℝ) < 3))
          fun x hx ↦ ?_
        filter_upwards [ae_restrict_mem hS_meas] with p hp
        have hx1 : (1 : ℝ) ≤ x := hx.1.le
        have hx0 : 0 < x := zero_lt_one.trans hx.1
        have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
        rw [Real.norm_of_nonneg (hΦ_nonneg x hx0 p hp)]; dsimp [Φ]
        have hP : 0 < p.1 * p.2 := mul_pos hp1 hp2
        have h1 : 1 ≤ p.1 * p.2 + x := by linarith
        have h2 : (p.1 * p.2) ^ 2 ≤ (p.1 * p.2 + x) ^ 3 := by
          have hsq : p.1 * p.2 ≤ p.1 * p.2 + x := by linarith
          have hsq2 : (p.1 * p.2) ^ 2 ≤ (p.1 * p.2 + x) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (p.1 * p.2 + x)]
        have h3 : 2 * (p.1 * p.2) ^ 2 / (p.1 * p.2 + x) ^ 3 ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        calc Real.exp (-(p.1 + p.2)) * (2 * (p.1 * p.2) ^ 2 / (p.1 * p.2 + x) ^ 3)
            ≤ Real.exp (-(p.1 + p.2)) * 2 := mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
          _ = 2 * Real.exp (-(p.1 + p.2)) := mul_comm _ _
      · filter_upwards [ae_restrict_mem hS_meas] with p hp
        have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
        have hP : 0 < p.1 * p.2 + 2 := by positivity
        dsimp [Φ]; fun_prop (disch := positivity)
    have hsep := weightMeijerGSeparated 1 2
    set σ : ℝ := Real.meijerGAbscissa 3 1 (weightAParam 1) (weightBParams 1 2)
    have hvalid := Real.meijerGValidAbscissa_iff.mp (Real.meijerGValidAbscissa_meijerGAbscissa hsep)
    have hσ1 : 0 < σ := by simpa [weightBParams_def] using hvalid.2.2.1 ⟨0, by decide⟩ (by decide)
    have hσ3 : σ < 3 := by
      have h0 := hvalid.2.2.2 0 Nat.zero_lt_one
      have ha0 : weightAParam 1 0 = -2 := by simp [weightAParam_def]; norm_num
      rw [ha0] at h0; linarith
    have hmellin_strip : ∀ u : ℂ, 0 < u.re → u.re < 3 →
        MellinConvergent (fun x ↦ (h x : ℂ)) u ∧
          mellin (fun x ↦ (h x : ℂ)) u = weightMeijerKernel 1 2 u := by
      intro u hu1 hu3
      let Ψ : ℝ × (ℝ × ℝ) → ℂ := fun q ↦ (q.1 : ℂ) ^ (u - 1) * ((Φ q.1 q.2 : ℝ) : ℂ)
      have hΨ_meas : Measurable Ψ :=
        ((measurable_ofReal_cpow (u - 1)).comp measurable_fst).mul
          (Complex.continuous_ofReal.measurable.comp (by dsimp [Φ]; fun_prop))
      have hΨ_int : IntegrableOn Ψ (Ioi (0 : ℝ) ×ˢ S) volume := by
        refine ⟨hΨ_meas.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, Measure.volume_eq_prod,
          MeasureTheory.setLIntegral_prod_symm _ hΨ_meas.eNorm.aemeasurable]
        have h_inner_fin : ∀ p ∈ S,
            (∫⁻ x in Ioi (0 : ℝ), ‖Ψ (x, p)‖ₑ) =
              ENNReal.ofReal (Real.exp (-(p.1 + p.2)) * (p.1 ^ (u.re - 1) * p.2 ^ (u.re - 1) *
                (Real.Gamma u.re * Real.Gamma (3 - u.re)))) := by
          intro p hp
          have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
          have hP : 0 < p.1 * p.2 := mul_pos hp1 hp2
          have hreal := integral_rpow_div_add_cubed hP (u := (u.re : ℂ)) (by simpa using hu1)
            (by simpa using hu3)
          have h1d_re : IntegrableOn (fun x : ℝ ↦ Real.exp (-(p.1 + p.2)) *
              (x ^ (u.re - 1) * (2 * (p.1 * p.2) ^ 2 / (p.1 * p.2 + x) ^ 3))) (Ioi 0) volume := by
            refine (hreal.1.norm.const_mul (Real.exp (-(p.1 + p.2)))).congr
              (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
            have hx0 : 0 < x := hx
            have hnorm_sum : ‖((p.1 * p.2 : ℝ) : ℂ) + (x : ℂ)‖ = p.1 * p.2 + x := by
              rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            dsimp only
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re,
              Complex.one_re, Complex.ofReal_re, Complex.norm_div, Complex.norm_mul,
              Complex.norm_ofNat, Complex.norm_pow, Complex.norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hP.le, hnorm_sum]
          have h_lint_eq : (∫⁻ x in Ioi (0 : ℝ), ‖Ψ (x, p)‖ₑ) =
              ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(p.1 + p.2)) *
                (x ^ (u.re - 1) * (2 * (p.1 * p.2) ^ 2 / (p.1 * p.2 + x) ^ 3))) :=
            setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
              have hx0 : 0 < x := hx
              rw [← ofReal_norm]
              congr 1; dsimp [Ψ, Φ]
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re,
                Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              ring
          rw [h_lint_eq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h1d_re
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
              have hx0 : 0 < x := hx; positivity)]
          congr 1
          rw [MeasureTheory.integral_const_mul]
          have h_re_c : ((∫ x in Ioi (0 : ℝ), x ^ (u.re - 1) *
              (2 * (p.1 * p.2) ^ 2 / (p.1 * p.2 + x) ^ 3) : ℝ) : ℂ) =
              ∫ x in Ioi (0 : ℝ), ((x : ℝ) : ℂ) ^ ((u.re : ℂ) - 1) *
                (2 * ((p.1 * p.2 : ℝ) : ℂ) ^ 2 / (((p.1 * p.2 : ℝ) : ℂ) + x) ^ 3) := by
            rw [← integral_complex_ofReal]
            refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
            have hx0 : 0 < x := hx
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx0.le]
            push_cast; ring
          have hre := congrArg Complex.re (h_re_c.trans hreal.2)
          rw [Complex.ofReal_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            ← Complex.ofReal_cpow hP.le, Complex.Gamma_ofReal,
            show (3 : ℂ) - (u.re : ℂ) = ((3 - u.re : ℝ) : ℂ) by push_cast; ring,
            Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
            Real.mul_rpow hp1.le hp2.le] at hre
          rw [hre]
        rw [setLIntegral_congr_fun hS_meas h_inner_fin]
        have hS_int : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 + p.2)) *
            (p.1 ^ (u.re - 1) * p.2 ^ (u.re - 1) * (Real.Gamma u.re * Real.Gamma (3 - u.re))))
            S volume := by
          have h1d := h_gam_int hu1
          dsimp only [S]
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact ((h1d.mul_prod h1d).mul_const (Real.Gamma u.re * Real.Gamma (3 - u.re))).congr
            (Eventually.of_forall fun p ↦ by dsimp only; rw [neg_add, Real.exp_add]; ring)
        have hS_nn : 0 ≤ᵐ[volume.restrict S] fun p : ℝ × ℝ ↦ Real.exp (-(p.1 + p.2)) *
            (p.1 ^ (u.re - 1) * p.2 ^ (u.re - 1) * (Real.Gamma u.re * Real.Gamma (3 - u.re))) := by
          filter_upwards [ae_restrict_mem hS_meas] with p hp
          have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
          have hg1 : 0 < Real.Gamma u.re := Real.Gamma_pos_of_pos hu1
          have hg2 : 0 < Real.Gamma (3 - u.re) := Real.Gamma_pos_of_pos (by linarith)
          positivity
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hS_int hS_nn]
        exact ENNReal.ofReal_lt_top
      have hΨ_prod : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ Ψ q)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict S)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hΨ_int
      have h_inner_x : ∀ x : ℝ, (∫ p in S, Ψ (x, p)) = (x : ℂ) ^ (u - 1) * (h x : ℂ) := fun x ↦ by
        dsimp [Ψ, h]; rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
      refine ⟨hΨ_prod.integral_prod_left.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [h_inner_x x, smul_eq_mul]), ?_⟩
      rw [mellin]
      have h_swap : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) • (h x : ℂ)) =
          ∫ p in S, ∫ x in Ioi (0 : ℝ), Ψ (x, p) :=
        (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [smul_eq_mul, h_inner_x x]).trans
          (MeasureTheory.integral_integral_swap hΨ_prod)
      have h_inner_p : ∀ p ∈ S, (∫ x in Ioi (0 : ℝ), Ψ (x, p)) =
            ((Real.exp (-(p.1 + p.2)) : ℝ) : ℂ) * ((p.1 : ℂ) ^ (u - 1) * (p.2 : ℂ) ^ (u - 1) *
              (Complex.Gamma u * Complex.Gamma (3 - u))) := by
        intro p hp
        have hp1 : 0 < p.1 := hp.1; have hp2 : 0 < p.2 := hp.2
        have hP : 0 < p.1 * p.2 := mul_pos hp1 hp2
        have hΨ_eq : ∀ x ∈ Ioi (0 : ℝ), Ψ (x, p) = ((Real.exp (-(p.1 + p.2)) : ℝ) : ℂ) *
            ((x : ℂ) ^ (u - 1) * (2 * ((p.1 * p.2 : ℝ) : ℂ) ^ 2 /
              (((p.1 * p.2 : ℝ) : ℂ) + x) ^ 3)) := fun x _ ↦ by dsimp [Ψ, Φ]; push_cast; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hΨ_eq, MeasureTheory.integral_const_mul,
          (integral_rpow_div_add_cubed hP hu1 hu3).2, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hp1.le hp2.le]
      rw [h_swap, setIntegral_congr_fun hS_meas h_inner_p]
      have hfact : ∀ p : ℝ × ℝ, ((Real.exp (-(p.1 + p.2)) : ℝ) : ℂ) *
            ((p.1 : ℂ) ^ (u - 1) * (p.2 : ℂ) ^ (u - 1) * (Complex.Gamma u * Complex.Gamma (3 -
              u))) =
          (Complex.Gamma u * Complex.Gamma (3 - u)) *
            ((((Real.exp (-p.1) : ℝ) : ℂ) * (p.1 : ℂ) ^ (u - 1)) *
             (((Real.exp (-p.2) : ℝ) : ℂ) * (p.2 : ℂ) ^ (u - 1))) := fun p ↦ by
        rw [neg_add, Real.exp_add, Complex.ofReal_mul]; ring
      have hgam_eq : (∫ x in Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (u - 1)) =
          Complex.GammaIntegral u := by
        rw [Complex.GammaIntegral]
      dsimp only [S]
      simp_rw [hfact]
      rw [MeasureTheory.integral_const_mul, Measure.volume_eq_prod,
        MeasureTheory.setIntegral_prod_mul
          (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (u - 1))
          (fun y : ℝ ↦ ((Real.exp (-y) : ℝ) : ℂ) * (y : ℂ) ^ (u - 1)),
        hgam_eq, ← Complex.Gamma_eq_integral hu1]
      have hK_eq : weightMeijerKernel 1 2 u = Complex.Gamma u ^ 3 * Complex.Gamma (3 - u) := by
        rw [weightMeijerKernel_def, Complex.meijerGKernel_def, Fin.prod_univ_one]
        simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, weightAParam_def,
          Matrix.cons_val_zero]
        have hb0 : weightBParams 1 2 0 = 0 := by simp [weightBParams_def]
        have hb1 : weightBParams 1 2 1 = 0 := by simp [weightBParams_def]
        have hb2 : weightBParams 1 2 2 = 0 := by simp [weightBParams_def]
        have hq : (∏ j : Fin (2 * 2 - 1), if j.1 < 2 * 2 - 1 then
            Complex.Gamma ((weightBParams 1 2 j : ℂ) + u)
            else (Complex.Gamma (1 - (weightBParams 1 2 j : ℂ) - u))⁻¹) = Complex.Gamma u ^ 3 := by
          rw [Fin.prod_univ_three]
          simp [hb0, hb1, hb2]
          ring
        rw [hq, show (1 : ℂ) - ((-(((1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) - u = 3 - u by push_cast; ring]
      rw [hK_eq]; ring
    have hvert : Complex.VerticalIntegrable (Complex.meijerGKernel 3 1
        (fun j ↦ (weightAParam 1 j : ℂ)) (fun k ↦ (weightBParams 1 2 k : ℂ))) σ := by
      have hσ3' : σ < ((1 : ℕ) : ℝ) + 2 := by norm_num; exact hσ3
      obtain ⟨C, _, hbound⟩ := norm_weightMeijerKernel_vertical_le (n := 1) (r := 2)
        (by decide) (by decide) hσ1 hσ3'
      refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (Eventually.of_forall fun t ↦ by
        simpa [weightMeijerKernel_def] using hbound t)
      refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t ↦ ?_)
      have hre1 : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ1]
      have hre2 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < ((1 : ℕ) : ℝ) + 2 := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        norm_num; exact hσ3
      have hK := differentiableAt_weightMeijerKernel (n := 1) (r := 2) (by decide) (by decide)
        hre1 hre2
      have hL : DifferentiableAt ℂ (fun x : ℂ ↦ (σ : ℂ) + x * Complex.I) (t : ℂ) :=
        (differentiableAt_id.mul (differentiableAt_const _)).const_add _
      have hcont_t : ContinuousAt
          (fun t' : ℝ ↦ weightMeijerKernel 1 2 ((σ : ℂ) + (t' : ℂ) * Complex.I)) t :=
        ((hK.comp (t : ℂ) hL).hasDerivAt.comp_ofReal).continuousAt
      exact hcont_t.congr (Eventually.of_forall fun t' ↦
        weightMeijerKernel_def 1 2 ((σ : ℂ) + (t' : ℂ) * Complex.I))
    have h_pos_eq : Real.meijerG 3 1 (weightAParam 1) (weightBParams 1 2) 2 = h 2 :=
      Real.meijerG_eq_of_mellin zero_lt_two hsep hcont (hmellin_strip σ hσ1 hσ3).1
        (fun t ↦ (hmellin_strip ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ1])
          (by simp [hσ3])).2.trans (weightMeijerKernel_def 1 2 _)) hvert
    rw [h_pos_eq]
    exact MeasureTheory.setIntegral_nonneg hS_meas fun p hp ↦ hΦ_nonneg 2 zero_lt_two p hp
  have hpref_neg : 2 * Hypergeometric.generalized ![-(1 : ℝ)] (lowerParamsM 1 2) 2 /
        (Real.pi * (∏ l ∈ Finset.Icc 1 (2 - 1), Real.Gamma ((1 + l - 1 : ℕ) : ℝ)) ^ 2) < 0 := by
    rw [h1F2, show (∏ l ∈ Finset.Icc 1 (2 - 1), Real.Gamma ((1 + l - 1 : ℕ) : ℝ)) = 1 by
      (simp [Real.Gamma_one])]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hwa : (![-(((1 : ℕ) : ℝ) + 1)] : Fin 1 → ℝ) = weightAParam 1 :=
    (weightAParam_def 1).symm
  have hwb : (fun j : Fin (2 * 2 - 1) ↦
      if j.1 = 0 then 0 else ((1 + (j.1 - 1) / 2 - 1 : ℕ) : ℝ)) = weightBParams 1 2 :=
    funext fun j ↦ (weightBParams_def 1 2 j).symm
  rw [literalEq18Weight_def, hwa, hwb]
  have h1 : (2 * Hypergeometric.generalized ![-(1 : ℝ)] (lowerParamsM 1 2) 2 /
        (Real.pi * (∏ l ∈ Finset.Icc 1 (2 - 1), Real.Gamma ((1 + l - 1 : ℕ) : ℝ)) ^ 2) : ℝ) ≤
      0 := hpref_neg.le
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num at h1 ⊢; exact h1) hG_nonneg

end
end
end Papers.arxiv_1404_3838
