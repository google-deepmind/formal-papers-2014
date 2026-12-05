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

public import Papers.arxiv_1411_3488.InverseStableSubordination
public import Papers.arxiv_1411_3488.ParentProcess
public import Papers.arxiv_1411_3488.Subordinator

import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Section 2 Non-Vacuity Witness and Free-Field Mean Square Displacement (Eq. (18))

Continuation of Section 2 of Shi, Yu, Huang, Mao, and Xiao (`arXiv:1411.3488v1`):
- Global non-vacuity witness for `fpe_section2` on the smooth shifted free-field parent density
  `shiftedFreeParentPDF τ₀` (`τ₀ > 0`) in a free force field (`F = 0`).
- Free-field mean square displacement $\langle x^2 \rangle(t) = \frac{2}{\Gamma(\alpha+1)}
  t^\alpha$ (Eq. (18)), derived both directly from subordination and via the time-fractional FPE,
  establishing subdiffusion for $0 < \alpha < 1$, plus shifted-parent MSD consistency.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set LaplaceTransform TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_1411_3488

private lemma integrableOn_exp_neg_mul_rpow_Ioi {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ p) (Ioi 0) := by
  simpa [Real.rpow_one, mul_comm, neg_mul, one_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow hp one_pos one_pos

private lemma abs_integral_mul_posStablePDF_le {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : ℝ → ℝ} (hφ_m : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hφ_b : ∀ z ∈ Ioi (0 : ℝ), |φ z| ≤ B) :
    |∫ z in Ioi (0 : ℝ), φ z * posStablePDF α z| ≤ B := by
  have hi : IntegrableOn (fun z : ℝ ↦ B * posStablePDF α z) (Ioi 0) :=
    (integrable_posStablePDF α).integrableOn.const_mul B
  have hle : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖φ z * posStablePDF α z‖ ≤ B * posStablePDF α z :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z)]
      exact mul_le_mul_of_nonneg_right (hφ_b z hz) (posStablePDF_nonneg α z)
  have hmono := integral_mono_ae
    (hi.mono' (hφ_m.mul (measurable_posStablePDF α).aestronglyMeasurable) hle).norm hi hle
  rw [integral_const_mul, integral_posStablePDF_eq_one hα0 hα1, mul_one] at hmono
  exact (norm_integral_le_integral_norm _).trans hmono

private lemma subord_integral_continuousOn {α B : ℝ} {φ : ℝ → ℝ}
    (hφ_c : ContinuousOn φ (Ici 0)) (hφ_b : ∀ τ ∈ Ici (0 : ℝ), |φ τ| ≤ B) :
    ContinuousOn (fun t : ℝ ↦ ∫ z in Ioi (0 : ℝ), φ (t ^ α * z ^ (-α)) * posStablePDF α z)
      (Ioi 0) := by
  intro t₀ (ht₀ : 0 < t₀)
  refine (continuousAt_of_dominated (bound := fun z ↦ B * posStablePDF α z)
    (F := fun t z ↦ φ (t ^ α * z ^ (-α)) * posStablePDF α z) (x₀ := t₀)
    (eventually_of_mem (Ioi_mem_nhds ht₀) fun t (ht : 0 < t) ↦
      ContinuousOn.aestronglyMeasurable
        ((hφ_c.comp (ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
          fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
            (Real.rpow_nonneg hz.le _)).mul (continuous_posStablePDF α).continuousOn)
        measurableSet_Ioi)
    (eventually_of_mem (Ioi_mem_nhds ht₀) fun t (ht : 0 < t) ↦
      ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z)]
        exact mul_le_mul_of_nonneg_right
          (hφ_b _ (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _)))
          (posStablePDF_nonneg α z))
    ((integrable_posStablePDF α).integrableOn.const_mul B)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
      have harg : Tendsto (fun t : ℝ ↦ t ^ α * z ^ (-α)) (𝓝 t₀)
          (𝓝[Ici 0] (t₀ ^ α * z ^ (-α))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuousAt_id.rpow_const (Or.inl ht₀.ne')).mul_const _)
          (eventually_of_mem (Ioi_mem_nhds ht₀) fun t (ht : 0 < t) ↦
            mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _))
      exact ((hφ_c _ (mul_nonneg (Real.rpow_nonneg ht₀.le _)
        (Real.rpow_nonneg hz.le _))).tendsto.comp harg).mul_const
        (posStablePDF α z))).continuousWithinAt

private lemma subord_integral_deriv_and_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ φ' : ℝ → ℝ} {B₀ B₁ : ℝ} (hB₁ : 0 ≤ B₁) (hφ_c : ContinuousOn φ (Ici 0))
    (hφ'_c : ContinuousOn φ' (Ici 0)) (hφ_d : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt φ (φ' τ) τ)
    (hφ_b : ∀ τ ∈ Ici (0 : ℝ), |φ τ| ≤ B₀) (hφ'_b : ∀ τ ∈ Ici (0 : ℝ), |φ' τ| ≤ B₁) :
    let F : ℝ → ℝ := fun t ↦ ∫ z in Ioi (0 : ℝ), φ (t ^ α * z ^ (-α)) * posStablePDF α z
    let F' : ℝ → ℝ := fun t ↦ ∫ z in Ioi (0 : ℝ),
      α * t ^ (α - 1) * z ^ (-α) * φ' (t ^ α * z ^ (-α)) * posStablePDF α z
    (∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t) ∧ ContinuousOn F' (Ioi 0) ∧
      (∀ t ∈ Ioi (0 : ℝ), |F' t| ≤ (B₁ / Real.Gamma α) * t ^ (α - 1)) := by
  intro F F'
  have h_zα : IntegrableOn (fun z : ℝ ↦ z ^ (-α) * posStablePDF α z) (Ioi 0) :=
    integrableOn_rpow_neg_mul_posStablePDF hα0 hα1 hα0
  have hF_m (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable
      (fun z : ℝ ↦ φ (t ^ α * z ^ (-α)) * posStablePDF α z) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable
      ((hφ_c.comp (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id
        fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne')) fun z (hz : 0 < z) ↦
          mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _)).mul
        (continuous_posStablePDF α).continuousOn) measurableSet_Ioi
  have hF'_m (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable
      (fun z : ℝ ↦ α * t ^ (α - 1) * z ^ (-α) * φ' (t ^ α * z ^ (-α)) * posStablePDF α z)
      (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun z : ℝ ↦
        (α * t ^ (α - 1) * z ^ (-α)) * φ' (t ^ α * z ^ (-α)) * posStablePDF α z) (Ioi 0) :=
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun z hz ↦
        Or.inl (mem_Ioi.mp hz).ne')).mul (hφ'_c.comp (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun z hz ↦ Or.inl (mem_Ioi.mp hz).ne'))
        fun z (hz : 0 < z) ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
          (Real.rpow_nonneg hz.le _))).mul (continuous_posStablePDF α).continuousOn
    exact (hc.aestronglyMeasurable measurableSet_Ioi).congr (.of_forall fun z ↦ by ring)
  have hnorm_le (t z : ℝ) (ht : 0 < t) (hz : 0 < z) :
      ‖α * t ^ (α - 1) * z ^ (-α) * φ' (t ^ α * z ^ (-α)) * posStablePDF α z‖ ≤
        (α * t ^ (α - 1) * B₁) * (z ^ (-α) * posStablePDF α z) := by
    rw [Real.norm_eq_abs, show α * t ^ (α - 1) * z ^ (-α) * φ' (t ^ α * z ^ (-α)) *
        posStablePDF α z = (α * t ^ (α - 1) * φ' (t ^ α * z ^ (-α))) *
        (z ^ (-α) * posStablePDF α z) by ring, abs_mul, abs_mul, abs_mul, abs_of_pos hα0,
      abs_of_pos (Real.rpow_pos_of_pos ht _),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hφ'_b _ (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _)))
      (by positivity)) (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))
  have h_deriv : ∀ t₀ ∈ Ioi (0 : ℝ), HasDerivAt F (F' t₀) t₀ := fun t₀ (ht₀ : 0 < t₀) ↦ by
    have hF_int : IntegrableOn (fun z ↦ φ (t₀ ^ α * z ^ (-α)) * posStablePDF α z) (Ioi 0) :=
      ((integrable_posStablePDF α).integrableOn.const_mul B₀).mono' (hF_m t₀ ht₀)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z)]
          exact mul_le_mul_of_nonneg_right
            (hφ_b _ (mul_nonneg (Real.rpow_nonneg ht₀.le _) (Real.rpow_nonneg hz.le _)))
            (posStablePDF_nonneg α z))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t₀ (half_pos ht₀))
      (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        hF_m t (by linarith [(abs_lt.mp (Metric.mem_ball.mp ht)).1]))
      hF_int (hF'_m t₀ ht₀)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) t ht ↦ by
        have ht_lo : t₀ / 2 < t := by linarith [(abs_lt.mp (Metric.mem_ball.mp ht)).1]
        have hrp := Real.rpow_le_rpow_of_nonpos (half_pos ht₀) ht_lo.le (by linarith : α - 1 ≤ 0)
        exact (hnorm_le t z (by linarith) hz).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrp hα0.le) hB₁)
            (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))))
      (h_zα.const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) t ht ↦ by
        have htp : 0 < t := by linarith [(abs_lt.mp (Metric.mem_ball.mp ht)).1]
        have harg : HasDerivAt (fun s : ℝ ↦ s ^ α * z ^ (-α)) (α * t ^ (α - 1) * z ^ (-α)) t :=
          (Real.hasDerivAt_rpow_const (Or.inl htp.ne')).mul_const _
        exact ((hφ_d _ (mul_nonneg (Real.rpow_nonneg htp.le _)
          (Real.rpow_nonneg hz.le _))).comp t harg |>.mul_const
          (posStablePDF α z)).congr_deriv (by ring))).2
  have h_cont : ContinuousOn F' (Ioi 0) := fun t₀ (ht₀ : 0 < t₀) ↦ by
    refine (continuousAt_of_dominated
      (bound := fun z ↦ (α * (t₀ / 2) ^ (α - 1) * B₁) * (z ^ (-α) * posStablePDF α z))
      (x₀ := t₀) (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun s hs ↦
        hF'_m s (by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]))
      (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun s hs ↦
        ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          have hs_lo : t₀ / 2 < s := by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]
          have hrp :=
            Real.rpow_le_rpow_of_nonpos (half_pos ht₀) hs_lo.le (by linarith : α - 1 ≤ 0)
          exact (hnorm_le s z (by linarith) hz).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hα0.le) hB₁)
            (mul_nonneg (Real.rpow_nonneg hz.le _) (posStablePDF_nonneg α z))))
      (h_zα.const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
        have hpow : Tendsto (fun s : ℝ ↦ α * s ^ (α - 1) * z ^ (-α)) (𝓝 t₀)
            (𝓝 (α * t₀ ^ (α - 1) * z ^ (-α))) :=
          ((continuousAt_id.rpow_const (Or.inl ht₀.ne')).const_mul α).mul_const _
        have harg : Tendsto (fun s : ℝ ↦ s ^ α * z ^ (-α)) (𝓝 t₀)
            (𝓝[Ici 0] (t₀ ^ α * z ^ (-α))) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuousAt_id.rpow_const (Or.inl ht₀.ne')).mul_const _)
            (eventually_of_mem (Ioi_mem_nhds ht₀) fun s (hs : 0 < s) ↦
              mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _))
        exact (hpow.mul ((hφ'_c _ (mul_nonneg (Real.rpow_nonneg ht₀.le _)
          (Real.rpow_nonneg hz.le _))).tendsto.comp harg)).mul_const
          (posStablePDF α z))).continuousWithinAt
  have h_bd : ∀ t ∈ Ioi (0 : ℝ), |F' t| ≤ (B₁ / Real.Gamma α) * t ^ (α - 1) := fun t ht ↦ by
    have hi : IntegrableOn (fun z : ℝ ↦ (α * t ^ (α - 1) * B₁) * (z ^ (-α) * posStablePDF α z))
        (Ioi 0) := h_zα.const_mul _
    have hint : IntegrableOn (fun z : ℝ ↦
        α * t ^ (α - 1) * z ^ (-α) * φ' (t ^ α * z ^ (-α)) * posStablePDF α z) (Ioi 0) :=
      hi.mono' (hF'_m t ht) (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
        hnorm_le t z ht hz)
    have hmono : ∫ z in Ioi (0 : ℝ),
          ‖α * t ^ (α - 1) * z ^ (-α) * φ' (t ^ α * z ^ (-α)) * posStablePDF α z‖ ≤
        ∫ z in Ioi (0 : ℝ), (α * t ^ (α - 1) * B₁) * (z ^ (-α) * posStablePDF α z) :=
      integral_mono_ae hint.norm hi (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
        hnorm_le t z ht hz)
    rw [integral_const_mul, integral_rpow_neg_mul_posStablePDF hα0 hα1 hα0,
      div_self hα0.ne', Real.Gamma_one] at hmono
    refine (norm_integral_le_integral_norm _).trans (hmono.trans_eq ?_)
    field_simp [hα0.ne', (Real.Gamma_pos_of_pos hα0).ne']
  exact ⟨h_deriv, h_cont, h_bd⟩

private lemma riemannLiouvilleIntegral_scale_Ioo {α : ℝ} {q : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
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

private lemma riemannLiouvilleDeriv_of_Ioi_bounds {α B₀ C₁ : ℝ} {q q' : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC₁ : 0 ≤ C₁)
    (hq_c : ContinuousOn q (Ioi 0)) (hq'_c : ContinuousOn q' (Ioi 0))
    (hq_d : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt q (q' s) s) (hq_b : ∀ s ∈ Ioi (0 : ℝ), |q s| ≤ B₀)
    (hq'_b : ∀ s ∈ Ioi (0 : ℝ), |q' s| ≤ C₁ * s ^ (α - 1)) :
    DifferentiableOn ℝ (riemannLiouvilleIntegral α 0 q) (Ioi 0) ∧
      ContinuousOn (riemannLiouvilleDeriv (1 - α) 0 q) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-1 * t) * riemannLiouvilleDeriv (1 - α) 0 q t) (Ioi 0) ∧
      Tendsto (riemannLiouvilleIntegral α 0 q) (𝓝[>] 0) (𝓝 0) := by
  have hk_int : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α - 1)) (Ioo 0 1) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (by simpa [sub_zero, sub_self] using (h0.comp_sub_left 1).symm)
  let H : ℝ → ℝ := fun t ↦ ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (α - 1) * q (t * r)
  let H' : ℝ → ℝ := fun t ↦ ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (α - 1) * (r * q' (t * r))
  have hker_c : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (α - 1)) (Ioo 0 1) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr hr.2).ne'
  have hH_m (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable
      (fun r : ℝ ↦ (1 - r) ^ (α - 1) * q (t * r)) (volume.restrict (Ioo 0 1)) :=
    ContinuousOn.aestronglyMeasurable (hker_c.mul (hq_c.comp (continuousOn_const.mul
      continuousOn_id) fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ mul_pos ht hr.1)) measurableSet_Ioo
  have hH'_m (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable
      (fun r : ℝ ↦ (1 - r) ^ (α - 1) * (r * q' (t * r))) (volume.restrict (Ioo 0 1)) :=
    ContinuousOn.aestronglyMeasurable (hker_c.mul (continuousOn_id.mul (hq'_c.comp
      (continuousOn_const.mul continuousOn_id) fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦
        mul_pos ht hr.1))) measurableSet_Ioo
  have hH_le (t r : ℝ) (ht : 0 < t) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ‖(1 - r) ^ (α - 1) * q (t * r)‖ ≤ B₀ * (1 - r) ^ (α - 1) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hq_b _ (mul_pos ht hr.1))
      (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
  have hH'_le (t r : ℝ) (ht : 0 < t) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ‖(1 - r) ^ (α - 1) * (r * q' (t * r))‖ ≤ (C₁ * t ^ (α - 1)) * (1 - r) ^ (α - 1) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _),
      abs_of_pos hr.1]
    have hq' := mul_le_mul_of_nonneg_left (hq'_b _ (mul_pos ht hr.1)) hr.1.le
    rw [Real.mul_rpow ht.le hr.1.le, show r * (C₁ * (t ^ (α - 1) * r ^ (α - 1))) =
      C₁ * t ^ (α - 1) * (r * r ^ (α - 1)) by ring, show r * r ^ (α - 1) = r ^ α by
      nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr.1]; ring_nf] at hq'
    have hr1 : r ^ α ≤ 1 := Real.rpow_le_one hr.1.le hr.2.le hα0.le
    exact (mul_le_mul_of_nonneg_left (hq'.trans (mul_le_mul_of_nonneg_left hr1 (by positivity)))
      (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)).trans_eq (by ring)
  have hH_cont : ContinuousOn H (Ioi 0) := fun t₀ (ht₀ : 0 < t₀) ↦
    (continuousAt_of_dominated (bound := fun r ↦ B₀ * (1 - r) ^ (α - 1)) (x₀ := t₀)
      (eventually_of_mem (Ioi_mem_nhds ht₀) fun t ht ↦ hH_m t ht)
      (eventually_of_mem (Ioi_mem_nhds ht₀) fun t ht ↦
        ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hH_le t r ht hr)
      (hk_int.const_mul B₀) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        (((hq_c _ (mul_pos ht₀ hr.1)).continuousAt (Ioi_mem_nhds (mul_pos ht₀ hr.1))).comp
          (f := fun s : ℝ ↦ s * r)
          (continuousAt_id.mul continuousAt_const)).const_mul _)).continuousWithinAt
  have hH_deriv : ∀ t₀ ∈ Ioi (0 : ℝ), HasDerivAt H (H' t₀) t₀ := fun t₀ (ht₀ : 0 < t₀) ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ (half_pos ht₀))
      (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        hH_m t (by linarith [(abs_lt.mp (Metric.mem_ball.mp ht)).1]))
      ((hk_int.const_mul B₀).mono' (hH_m t₀ ht₀) (ae_restrict_of_forall_mem measurableSet_Ioo
        fun r hr ↦ hH_le t₀ r ht₀ hr)) (hH'_m t₀ ht₀)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr t ht ↦ by
        have ht_lo : t₀ / 2 < t := by linarith [(abs_lt.mp (Metric.mem_ball.mp ht)).1]
        have hrp := Real.rpow_le_rpow_of_nonpos (half_pos ht₀) ht_lo.le (by linarith : α - 1 ≤ 0)
        exact (hH'_le t r (by linarith) hr).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrp hC₁) (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)))
      (hk_int.const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr t ht ↦ by
        have htp : 0 < t := by linarith [(abs_lt.mp (Metric.mem_ball.mp ht)).1]
        exact (((hq_d _ (mul_pos htp hr.1)).comp t ((hasDerivAt_id t).mul_const r)).congr_deriv
          (by ring)).const_mul _)).2
  have hH'_cont : ContinuousOn H' (Ioi 0) := fun t₀ (ht₀ : 0 < t₀) ↦
    (continuousAt_of_dominated (bound := fun r ↦ (C₁ * (t₀ / 2) ^ (α - 1)) * (1 - r) ^ (α - 1))
      (x₀ := t₀) (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        hH'_m t (by linarith [(abs_lt.mp (Metric.mem_ball.mp ht)).1]))
      (eventually_of_mem (Metric.ball_mem_nhds t₀ (half_pos ht₀)) fun t ht ↦
        ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          have ht_lo : t₀ / 2 < t := by linarith [(abs_lt.mp (Metric.mem_ball.mp ht)).1]
          have hrp := Real.rpow_le_rpow_of_nonpos (half_pos ht₀) ht_lo.le (by linarith : α - 1 ≤ 0)
          exact (hH'_le t r (by linarith) hr).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrp hC₁) (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)))
      (hk_int.const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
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
      fun s hs ↦ riemannLiouvilleIntegral_scale_Ioo hs)
  have hD_eq : EqOn (riemannLiouvilleDeriv (1 - α) 0 q) D (Ioi 0) := fun t ht ↦ by
    rw [riemannLiouvilleDeriv_def, sub_sub_cancel]; exact (hI_d t ht).deriv
  have hD_cont : ContinuousOn (riemannLiouvilleDeriv (1 - α) 0 q) (Ioi 0) :=
    ((((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
      Or.inl (mem_Ioi.mp ht).ne')).div_const _).mul hH_cont).add
      (((ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (mem_Ioi.mp ht).ne').div_const _).mul hH'_cont)).congr hD_eq
  let I₀ : ℝ := ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (α - 1)
  have hI₀ : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
    Real.rpow_nonneg (sub_pos.mpr hr.2).le _
  have hD_int : IntegrableOn (fun t ↦ Real.exp (-1 * t) * riemannLiouvilleDeriv (1 - α) 0 q t)
      (Ioi 0) := by
    have hdom := ((integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < α - 1)).const_mul
      (α * B₀ * I₀ / Real.Gamma α)).add
      ((integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < 2 * α - 1)).const_mul
        (C₁ * I₀ / Real.Gamma α))
    refine hdom.mono' ((by fun_prop : Continuous fun t ↦ Real.exp (-1 * t)).aestronglyMeasurable.mul
      (hD_cont.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hHt : |H t| ≤ B₀ * I₀ := (norm_integral_le_integral_norm _).trans (by
      simpa only [I₀, integral_const_mul] using integral_mono_ae
        ((hk_int.const_mul B₀).mono' (hH_m t ht) (ae_restrict_of_forall_mem measurableSet_Ioo
          fun r hr ↦ hH_le t r ht hr)).norm (hk_int.const_mul B₀)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hH_le t r ht hr))
    have hH't : |H' t| ≤ (C₁ * t ^ (α - 1)) * I₀ := (norm_integral_le_integral_norm _).trans (by
      simpa only [I₀, integral_const_mul] using integral_mono_ae
        ((hk_int.const_mul _).mono' (hH'_m t ht) (ae_restrict_of_forall_mem measurableSet_Ioo
          fun r hr ↦ hH'_le t r ht hr)).norm (hk_int.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hH'_le t r ht hr))
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hDt : |D t| ≤ (α * B₀ * I₀ / Real.Gamma α) * t ^ (α - 1) +
        (C₁ * I₀ / Real.Gamma α) * t ^ (2 * α - 1) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_mul, abs_of_pos hα0, abs_of_pos (Real.rpow_pos_of_pos ht _),
          abs_of_pos hG]
        exact (mul_le_mul_of_nonneg_left hHt (by positivity)).trans_eq (by ring)
      · rw [abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos hG]
        refine (mul_le_mul_of_nonneg_left hH't (by positivity)).trans_eq ?_
        rw [show t ^ α / Real.Gamma α * (C₁ * t ^ (α - 1) * I₀) =
          (C₁ * I₀ / Real.Gamma α) * (t ^ α * t ^ (α - 1)) by ring, ← Real.rpow_add ht]
        ring_nf
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hD_eq ht,
      show Real.exp (-1 * t) = Real.exp (-t) by ring_nf]
    exact (mul_le_mul_of_nonneg_left hDt (Real.exp_pos _).le).trans_eq
      (by dsimp [Pi.add_apply]; ring)
  exact ⟨fun t ht ↦ (hI_d t ht).differentiableAt.differentiableWithinAt, hD_cont, hD_int,
    tendsto_riemannLiouvilleIntegral_nhdsGT_zero_of_bdd hα0
      ⟨1, one_pos, B₀, fun s hs ↦ hq_b s hs.1⟩⟩

private lemma shiftedFreeParentPDF_section2_bundle {α τ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ₀ : 0 < τ₀) (x : ℝ) :
    let W := subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α)
    DifferentiableOn ℝ (W x) (Ioi 0) ∧
      DifferentiableOn ℝ (riemannLiouvilleIntegral α 0
        (fun s ↦ fokkerPlanck1D 0 (fun y ↦ W y s) x)) (Ioi 0) ∧
      (∀ t ∈ Ioi (0 : ℝ), deriv (W x) t =
        riemannLiouvilleDeriv (1 - α) 0 (fun s ↦ fokkerPlanck1D 0 (fun y ↦ W y s) x) t) := by
  intro W
  let B₀ : ℝ := (4 * Real.pi * τ₀) ^ (-1 / 2 : ℝ)
  let B₁ : ℝ := ((|x| + 1) / (2 * τ₀)) * B₀
  let B₂ : ℝ := ((|x| + 1) ^ 2 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀)) * B₀
  let B₃ : ℝ := (x ^ 2 / (2 * τ₀ ^ 3) + 1 / (2 * τ₀ ^ 2) +
    (x ^ 2 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀)) ^ 2) * B₀
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  have hB₃ : 0 ≤ B₃ := by positivity
  let f := shiftedFreeParentPDF τ₀
  have hfp_le : ∀ τ ∈ Ici (0 : ℝ), ∀ y : ℝ, |f y τ| ≤ B₀ := fun τ hτ y ↦ by
    rw [abs_of_nonneg (shiftedFreeParentPDF_nonneg (by linarith [mem_Ici.mp hτ]) y)]
    exact shiftedFreeParentPDF_le hτ₀ hτ y
  have hf1_eq : ∀ τ y : ℝ, HasDerivAt (fun z ↦ f z τ) (-(y / (2 * (τ + τ₀))) * f y τ) y :=
    fun τ y ↦ by
      dsimp only [f]; simp_rw [shiftedFreeParentPDF_apply]
      exact hasDerivAt_freeParentPDF_space y (τ + τ₀)
  have hf1_le : ∀ τ ∈ Ici (0 : ℝ), ∀ y ∈ Metric.ball x (1 : ℝ),
      |deriv (fun z ↦ f z τ) y| ≤ B₁ := fun τ hτ y hy ↦ by
    have hτp : 0 < τ + τ₀ := by linarith [mem_Ici.mp hτ]
    rw [(hf1_eq τ y).deriv, abs_mul, abs_neg, abs_div,
      abs_of_pos (by positivity : 0 < 2 * (τ + τ₀))]
    have hdist := abs_sub_lt_iff.mp (Metric.mem_ball.mp hy)
    have hy_le : |y| ≤ |x| + 1 := abs_le.mpr
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    exact mul_le_mul (div_le_div₀ (by positivity) hy_le (by positivity)
      (by linarith [mem_Ici.mp hτ])) (hfp_le τ hτ y) (abs_nonneg _) (by positivity)
  have hf2_eq : ∀ τ y : ℝ, HasDerivAt (fun z ↦ deriv (fun w ↦ f w τ) z)
      ((y ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) * f y τ) y := fun τ y ↦ by
    rw [show deriv (fun w ↦ f w τ) = fun w ↦ -(w / (2 * (τ + τ₀))) * f w τ from
      funext fun w ↦ (hf1_eq τ w).deriv]
    have hlin : HasDerivAt (fun w : ℝ ↦ -(w / (2 * (τ + τ₀)))) (-(1 / (2 * (τ + τ₀)))) y := by
      simpa using ((hasDerivAt_id y).div_const (2 * (τ + τ₀))).fun_neg
    refine (hlin.mul (hf1_eq τ y)).congr_deriv ?_
    by_cases h0 : τ + τ₀ = 0
    · simp [h0]
    · field_simp [h0]; ring
  have hf2_le : ∀ τ ∈ Ici (0 : ℝ), ∀ y ∈ Metric.ball x (1 : ℝ),
      |deriv (deriv (fun z ↦ f z τ)) y| ≤ B₂ := fun τ hτ y hy ↦ by
    have hτp : 0 < τ + τ₀ := by linarith [mem_Ici.mp hτ]
    rw [(hf2_eq τ y).deriv, abs_mul]
    have hdist := abs_sub_lt_iff.mp (Metric.mem_ball.mp hy)
    have hy_le : |y| ≤ |x| + 1 := abs_le.mpr
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hy2 : y ^ 2 ≤ (|x| + 1) ^ 2 := by
      rw [← sq_abs y]; exact sq_le_sq' (by linarith [abs_nonneg y]) hy_le
    have hq_le : |y ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))| ≤
        (|x| + 1) ^ 2 / (4 * τ₀ ^ 2) + 1 / (2 * τ₀) :=
      (abs_sub _ _).trans (add_le_add
        (by rw [abs_div, abs_of_nonneg (sq_nonneg y), abs_of_pos (by positivity)]
            exact div_le_div₀ (by positivity) hy2 (by positivity)
              (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [mem_Ici.mp hτ])
                (by linarith [mem_Ici.mp hτ])) (by norm_num)))
        (by rw [abs_div, abs_one, abs_of_pos (by positivity)]
            exact div_le_div₀ zero_le_one le_rfl (by positivity) (by linarith [mem_Ici.mp hτ])))
    exact mul_le_mul hq_le (hfp_le τ hτ y) (abs_nonneg _) (by positivity)
  have hf_cont_x : ContinuousOn (f x) (Ici 0) :=
    (contDiffOn_shiftedFreeParentPDF_time hτ₀ x (k := 1)).continuousOn
  let g : ℝ → ℝ := fun τ ↦ fokkerPlanck1D 0 (fun y ↦ f y τ) x
  have hg_eq (τ : ℝ) : g τ = (x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) * f x τ := by
    dsimp [g]; rw [fokkerPlanck1D_zero_force, (hf2_eq τ x).deriv]
  let g' : ℝ → ℝ := fun τ ↦ ((-x ^ 2 / (2 * (τ + τ₀) ^ 3) + 1 / (2 * (τ + τ₀) ^ 2)) +
    (x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) ^ 2) * f x τ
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
    have hv : HasDerivAt (f x) ((x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) * f x τ) τ := by
      convert hasDerivAt_shiftedFreeParentPDF hτ₀ hτ x using 1
      dsimp only [f]; rw [fokkerPlanck1D_zero_force, (hf2_eq τ x).deriv]
    rw [show g = fun s ↦ (x ^ 2 / (4 * (s + τ₀) ^ 2) - 1 / (2 * (s + τ₀))) * f x s from
      funext hg_eq]
    exact (hu.mul hv).congr_deriv (by dsimp [g']; ring)
  have hinv_c (k : ℕ) (c : ℝ) (hc : 0 < c) :
      ContinuousOn (fun τ : ℝ ↦ c * (τ + τ₀) ^ k) (Ici 0) :=
    continuousOn_const.mul ((continuousOn_id.add continuousOn_const).pow k)
  have hinv_ne (k : ℕ) (c : ℝ) (hc : 0 < c) :
      ∀ τ ∈ Ici (0 : ℝ), c * (τ + τ₀) ^ k ≠ 0 := fun τ hτ ↦ by
    have hτp : 0 < τ + τ₀ := by linarith [mem_Ici.mp hτ]
    positivity
  have hg_cont : ContinuousOn g (Ici 0) :=
    (ContinuousOn.congr (f := fun τ ↦ (x ^ 2 / (4 * (τ + τ₀) ^ 2) - 1 / (2 * (τ + τ₀))) * f x τ)
      (((continuousOn_const.div (hinv_c 2 4 (by norm_num)) (hinv_ne 2 4 (by norm_num))).sub
        (continuousOn_const.div (by simpa using hinv_c 1 2 (by norm_num))
          (by simpa using hinv_ne 1 2 (by norm_num)))).mul hf_cont_x) fun τ _ ↦ hg_eq τ)
  have hg'_cont : ContinuousOn g' (Ici 0) :=
    (((continuousOn_const.div (hinv_c 3 2 (by norm_num)) (hinv_ne 3 2 (by norm_num))).add
      (continuousOn_const.div (hinv_c 2 2 (by norm_num)) (hinv_ne 2 2 (by norm_num)))).add
      (((continuousOn_const.div (hinv_c 2 4 (by norm_num)) (hinv_ne 2 4 (by norm_num))).sub
        (continuousOn_const.div (by simpa using hinv_c 1 2 (by norm_num))
          (by simpa using hinv_ne 1 2 (by norm_num)))).pow 2)).mul hf_cont_x
  have hg_b : ∀ τ ∈ Ici (0 : ℝ), |g τ| ≤ B₂ := fun τ hτ ↦ by
    dsimp [g]; rw [fokkerPlanck1D_zero_force]
    exact hf2_le τ hτ x (Metric.mem_ball_self zero_lt_one)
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
    exact mul_le_mul h1 (hfp_le τ hτ x) (abs_nonneg _) (by positivity)
  have hW_eq (y : ℝ) {s : ℝ} (hs : 0 < s) :
      W y s = ∫ z in Ioi (0 : ℝ), f y (s ^ α * z ^ (-α)) * posStablePDF α z := by
    rw [show W y s = subordinatedPDF f (section2PDF α) y s from rfl, subordinatedPDF_apply,
      section2PDF_def]
    exact integral_mul_powerSubordinatorPDF_eq hα0 hs (f y)
  obtain ⟨hW_t_deriv, hW'_t_cont, hW'_t_bd⟩ :=
    subord_integral_deriv_and_bound hα0 hα1 hB₂ hf_cont_x hg_cont
      (fun τ hτ ↦ by simpa only [g] using hasDerivAt_shiftedFreeParentPDF hτ₀ hτ x)
      (fun τ hτ ↦ hfp_le τ hτ x) hg_b
  have hW_t_eq : EqOn (W x) (fun s ↦ ∫ z in Ioi (0 : ℝ), f x (s ^ α * z ^ (-α)) * posStablePDF α z)
      (Ioi 0) := fun s hs ↦ hW_eq x hs
  have hW_diff : DifferentiableOn ℝ (W x) (Ioi 0) := fun s hs ↦
    ((hW_t_deriv s hs).congr_of_eventuallyEq (hW_t_eq.eventuallyEq_of_mem
      (Ioi_mem_nhds hs))).differentiableAt.differentiableWithinAt
  have hW'_eq : EqOn (deriv (W x)) (fun s ↦ ∫ z in Ioi (0 : ℝ),
      α * s ^ (α - 1) * z ^ (-α) * g (s ^ α * z ^ (-α)) * posStablePDF α z) (Ioi 0) :=
    fun s hs ↦ ((hW_t_deriv s hs).congr_of_eventuallyEq (hW_t_eq.eventuallyEq_of_mem
      (Ioi_mem_nhds hs))).deriv
  have hW'_cont : ContinuousOn (deriv (W x)) (Ioi 0) := hW'_t_cont.congr hW'_eq
  have hW'_int : IntegrableOn (fun s ↦ Real.exp (-1 * s) * deriv (W x) s) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < α - 1)).const_mul
      (B₂ / Real.Gamma α)).mono' ((by fun_prop : Continuous fun s ↦ Real.exp (-1 * s)
        ).aestronglyMeasurable.mul (hW'_cont.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hW'_eq hs,
      show Real.exp (-s) = Real.exp (-1 * s) by ring_nf, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hW'_t_bd s hs) (Real.exp_pos _).le
  have hf_m_z (w s : ℝ) :
      AEStronglyMeasurable (fun z : ℝ ↦ f w (s ^ α * z ^ (-α))) (volume.restrict (Ioi 0)) := by
    simp_rw [f, shiftedFreeParentPDF_apply, freeParentPDF_apply]; fun_prop
  have hf1_m_z (w s : ℝ) : AEStronglyMeasurable
      (fun z : ℝ ↦ -(w / (2 * (s ^ α * z ^ (-α) + τ₀))) * f w (s ^ α * z ^ (-α)))
      (volume.restrict (Ioi 0)) := by
    simp_rw [f, shiftedFreeParentPDF_apply, freeParentPDF_apply]; fun_prop
  have hf2_m_z (w s : ℝ) : AEStronglyMeasurable
      (fun z : ℝ ↦ (w ^ 2 / (4 * (s ^ α * z ^ (-α) + τ₀) ^ 2) - 1 / (2 * (s ^ α * z ^ (-α) + τ₀))) *
        f w (s ^ α * z ^ (-α))) (volume.restrict (Ioi 0)) := by
    simp_rw [f, shiftedFreeParentPDF_apply, freeParentPDF_apply]; fun_prop
  have hW_x1 (s : ℝ) (hs : 0 < s) :
      (∀ y ∈ Metric.ball x (1 : ℝ), HasDerivAt (fun w ↦ W w s) (∫ z in Ioi (0 : ℝ),
        (-(y / (2 * (s ^ α * z ^ (-α) + τ₀))) * f y (s ^ α * z ^ (-α))) *
          posStablePDF α z) y) ∧
      (∀ y ∈ Metric.ball x (1 : ℝ), HasDerivAt (fun w ↦ deriv (fun z ↦ W z s) w)
        (∫ z in Ioi (0 : ℝ), ((y ^ 2 / (4 * (s ^ α * z ^ (-α) + τ₀) ^ 2) -
          1 / (2 * (s ^ α * z ^ (-α) + τ₀))) * f y (s ^ α * z ^ (-α))) *
            posStablePDF α z) y) := by
    have h1 : ∀ y ∈ Metric.ball x (1 : ℝ), HasDerivAt (fun w ↦ W w s) (∫ z in Ioi (0 : ℝ),
        (-(y / (2 * (s ^ α * z ^ (-α) + τ₀))) * f y (s ^ α * z ^ (-α))) *
          posStablePDF α z) y := fun y hy ↦ by
      rw [show (fun w ↦ W w s) = fun w ↦ ∫ z in Ioi (0 : ℝ),
          f w (s ^ α * z ^ (-α)) * posStablePDF α z from funext fun w ↦ hW_eq w hs]
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun w z ↦ f w (s ^ α * z ^ (-α)) * posStablePDF α z)
        (F' := fun w z ↦ (-(w / (2 * (s ^ α * z ^ (-α) + τ₀))) * f w (s ^ α * z ^ (-α))) *
          posStablePDF α z)
        (bound := fun z ↦ B₁ * posStablePDF α z) (Metric.isOpen_ball.mem_nhds hy)
        (.of_forall fun w ↦ (hf_m_z w s).mul (measurable_posStablePDF α).aestronglyMeasurable)
        (((integrable_posStablePDF α).integrableOn.const_mul B₀).mono'
          ((hf_m_z y s).mul (measurable_posStablePDF α).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z)]
            exact mul_le_mul_of_nonneg_right
              (hfp_le _ (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _)) y)
              (posStablePDF_nonneg α z)))
        ((hf1_m_z y s).mul (measurable_posStablePDF α).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) w hw ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z),
            ← (hf1_eq (s ^ α * z ^ (-α)) w).deriv]
          exact mul_le_mul_of_nonneg_right
            (hf1_le _ (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _)) w hw)
            (posStablePDF_nonneg α z))
        ((integrable_posStablePDF α).integrableOn.const_mul B₁)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ w _ ↦
          (hf1_eq (s ^ α * z ^ (-α)) w).mul_const (posStablePDF α z))).2
    refine ⟨h1, fun y hy ↦ ?_⟩
    have hev : deriv (fun w ↦ W w s) =ᶠ[𝓝 y] fun w ↦ ∫ z in Ioi (0 : ℝ),
        (-(w / (2 * (s ^ α * z ^ (-α) + τ₀))) * f w (s ^ α * z ^ (-α))) *
          posStablePDF α z :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun w hw ↦ (h1 w hw).deriv
    refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w z ↦ (-(w / (2 * (s ^ α * z ^ (-α) + τ₀))) * f w (s ^ α * z ^ (-α))) *
        posStablePDF α z)
      (F' := fun w z ↦ ((w ^ 2 / (4 * (s ^ α * z ^ (-α) + τ₀) ^ 2) -
        1 / (2 * (s ^ α * z ^ (-α) + τ₀))) * f w (s ^ α * z ^ (-α))) * posStablePDF α z)
      (bound := fun z ↦ B₂ * posStablePDF α z) (Metric.isOpen_ball.mem_nhds hy)
      (.of_forall fun w ↦ (hf1_m_z w s).mul (measurable_posStablePDF α).aestronglyMeasurable)
      (((integrable_posStablePDF α).integrableOn.const_mul B₁).mono'
        ((hf1_m_z y s).mul (measurable_posStablePDF α).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z),
            ← (hf1_eq (s ^ α * z ^ (-α)) y).deriv]
          exact mul_le_mul_of_nonneg_right
            (hf1_le _ (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _)) y hy)
            (posStablePDF_nonneg α z)))
      ((hf2_m_z y s).mul (measurable_posStablePDF α).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) w hw ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posStablePDF_nonneg α z),
          ← (hf2_eq (s ^ α * z ^ (-α)) w).deriv]
        exact mul_le_mul_of_nonneg_right
          (hf2_le _ (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _)) w hw)
          (posStablePDF_nonneg α z))
      ((integrable_posStablePDF α).integrableOn.const_mul B₂)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ w _ ↦ by
        have hhd := (hf2_eq (s ^ α * z ^ (-α)) w).congr_of_eventuallyEq
          (.of_forall fun u ↦ (hf1_eq (s ^ α * z ^ (-α)) u).deriv.symm)
        exact hhd.mul_const (posStablePDF α z))).2).congr_of_eventuallyEq hev
  have hW_d1 (s : ℝ) (hs : 0 < s) (y : ℝ) (hy : y ∈ Metric.ball x (1 : ℝ)) :
      DifferentiableAt ℝ (fun z ↦ W z s) y := ((hW_x1 s hs).1 y hy).differentiableAt
  have hW_d2 (s : ℝ) (hs : 0 < s) (y : ℝ) (hy : y ∈ Metric.ball x (1 : ℝ)) :
      DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ W w s) z) y :=
    ((hW_x1 s hs).2 y hy).differentiableAt
  have hc1_le (s : ℝ) (hs : 0 < s) (y : ℝ) (hy : y ∈ Metric.ball x (1 : ℝ)) :
      |deriv (fun z ↦ W z s) y| ≤ B₁ := by
    rw [((hW_x1 s hs).1 y hy).deriv]
    exact abs_integral_mul_posStablePDF_le hα0 hα1 (hf1_m_z y s) fun z hz ↦ by
      rw [← (hf1_eq (s ^ α * z ^ (-α)) y).deriv]
      exact hf1_le _ (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _)) y hy
  have hc2_le (s : ℝ) (hs : 0 < s) (y : ℝ) (hy : y ∈ Metric.ball x (1 : ℝ)) :
      |deriv (deriv (fun z ↦ W z s)) y| ≤ B₂ := by
    rw [((hW_x1 s hs).2 y hy).deriv]
    exact abs_integral_mul_posStablePDF_le hα0 hα1 (hf2_m_z y s) fun z hz ↦ by
      rw [← (hf2_eq (s ^ α * z ^ (-α)) y).deriv]
      exact hf2_le _ (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hz.le _)) y hy
  let q : ℝ → ℝ := fun s ↦ fokkerPlanck1D 0 (fun y ↦ W y s) x
  have hq_eq : EqOn q (fun s ↦ ∫ z in Ioi (0 : ℝ), g (s ^ α * z ^ (-α)) * posStablePDF α z)
      (Ioi 0) := fun s hs ↦ by
    dsimp [q]; rw [fokkerPlanck1D_zero_force, ((hW_x1 s hs).2 x
      (Metric.mem_ball_self zero_lt_one)).deriv]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [hg_eq]
  obtain ⟨hq_t_deriv, hq'_t_cont, hq'_t_bd⟩ :=
    subord_integral_deriv_and_bound hα0 hα1 hB₃ hg_cont hg'_cont hg_deriv hg_b hg'_b
  have hq_cont : ContinuousOn q (Ioi 0) := (subord_integral_continuousOn hg_cont hg_b).congr hq_eq
  have hq_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt q
      (∫ z in Ioi (0 : ℝ), α * s ^ (α - 1) * z ^ (-α) * g' (s ^ α * z ^ (-α)) *
        posStablePDF α z) s := fun s hs ↦
    (hq_t_deriv s hs).congr_of_eventuallyEq (hq_eq.eventuallyEq_of_mem (Ioi_mem_nhds hs))
  have hq_b : ∀ s ∈ Ioi (0 : ℝ), |q s| ≤ B₂ := fun s hs ↦ by
    dsimp [q]; rw [fokkerPlanck1D_zero_force]
    exact hc2_le s hs x (Metric.mem_ball_self zero_lt_one)
  obtain ⟨hI_diff, hD_cont, hD_int, hI_tend⟩ := riemannLiouvilleDeriv_of_Ioi_bounds hα0 hα1
    (div_nonneg hB₃ (Real.Gamma_pos_of_pos hα0).le) hq_cont hq'_t_cont hq_deriv hq_b hq'_t_bd
  have hW_m : ∀ y ∈ Metric.ball x (1 : ℝ),
      AEStronglyMeasurable (W y) (volume.restrict (Ioi 0)) := fun y _ ↦
    (subord_integral_continuousOn (contDiffOn_shiftedFreeParentPDF_time hτ₀ y (k := 1)).continuousOn
      (fun τ hτ ↦ hfp_le τ hτ y) |>.congr fun s hs ↦ hW_eq y hs).aestronglyMeasurable
      measurableSet_Ioi
  have hW1_m : ∀ y ∈ Metric.ball x (1 : ℝ),
      AEStronglyMeasurable (fun s ↦ deriv (fun z ↦ W z s) y) (volume.restrict (Ioi 0)) :=
    fun y hy ↦ by
      have hc : ContinuousOn (fun τ : ℝ ↦ -(y / (2 * (τ + τ₀))) * f y τ) (Ici 0) :=
        ((continuousOn_const.div (by simpa using hinv_c 1 2 (by norm_num))
          (by simpa using hinv_ne 1 2 (by norm_num))).neg).mul
          (contDiffOn_shiftedFreeParentPDF_time hτ₀ y (k := 1)).continuousOn
      have hb : ∀ τ ∈ Ici (0 : ℝ), |-(y / (2 * (τ + τ₀))) * f y τ| ≤ B₁ := fun τ hτ ↦ by
        rw [← (hf1_eq τ y).deriv]; exact hf1_le τ hτ y hy
      exact ((subord_integral_continuousOn hc hb).congr fun s hs ↦
        ((hW_x1 s hs).1 y hy).deriv).aestronglyMeasurable measurableSet_Ioi
  have hW2_m : AEStronglyMeasurable (fun s ↦ deriv (deriv (fun z ↦ W z s)) x)
      (volume.restrict (Ioi 0)) :=
    (hq_cont.congr fun s _ ↦ by dsimp [q]; rw [fokkerPlanck1D_zero_force]).aestronglyMeasurable
      measurableSet_Ioi
  have hb_int {v B : ℝ} (hv : 0 < v) (hB : 0 ≤ B) :
      IntegrableOn (fun τ ↦ Real.exp (-v * τ) * B) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_bdd_Ioi (f := fun _ ↦ B) (C := B) (σ := 0) (p := v)
      aestronglyMeasurable_const (fun _ _ ↦ by simp [abs_of_nonneg hB]) hv
  have hf2_m' : AEStronglyMeasurable (fun τ ↦ deriv (deriv (fun z ↦ f z τ)) x)
      (volume.restrict (Ioi 0)) :=
    ((hg_cont.mono Ioi_subset_Ici_self).congr fun τ _ ↦ by
      dsimp [g]; exact (fokkerPlanck1D_zero_force (fun y ↦ f y τ) x).symm).aestronglyMeasurable
      measurableSet_Ioi
  refine ⟨hW_diff, hI_diff, fpe_section2 hα0 hα1 one_pos (Metric.ball_mem_nhds x one_pos)
    (differentiableAt_const 0) hf_cont_x (fun τ hτ ↦ hasDerivAt_shiftedFreeParentPDF hτ₀ hτ.le x)
    (fun y _ ↦ (contDiffOn_shiftedFreeParentPDF_time hτ₀ y (k := 1)).continuousOn.mono
      Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_exp_neg_mul_of_bdd_Ioi (C := B₀) (σ := 0) (p := 1 ^ α)
      (hf_cont_x.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
      (fun τ hτ ↦ by rw [zero_mul, Real.exp_zero, mul_one]; exact hfp_le τ hτ.le x)
      (by positivity))
    (fun y _ ↦ by
      have hc : ContinuousOn (fun τ : ℝ ↦ -(y / (2 * (τ + τ₀))) * f y τ) (Ioi 0) :=
        (((continuousOn_const.div (by simpa using hinv_c 1 2 (by norm_num))
          (by simpa using hinv_ne 1 2 (by norm_num))).neg).mul
          (contDiffOn_shiftedFreeParentPDF_time hτ₀ y (k := 1)).continuousOn).mono
          Ioi_subset_Ici_self
      exact (hc.congr fun τ _ ↦ (hf1_eq τ y).deriv).aestronglyMeasurable measurableSet_Ioi)
    hf2_m'
    (fun τ _ y _ ↦ (hf1_eq τ y).differentiableAt) (fun τ _ y _ ↦ (hf2_eq τ y).differentiableAt)
    (hb_int (by positivity) hB₁) (fun τ hτ y hy ↦ hf1_le τ hτ.le y hy)
    (hb_int (by positivity) hB₂) (fun τ hτ y hy ↦ hf2_le τ hτ.le y hy)
    (tendsto_subordinatedPDF_section2_zero hα0 hα1 hf_cont_x ⟨B₀, fun τ hτ ↦ hfp_le τ hτ x⟩)
    hW_diff hW'_cont hW'_int hW_m hW1_m hW2_m hW_d1 hW_d2 (hb_int one_pos hB₁) hc1_le
    (hb_int one_pos hB₂) hc2_le hD_cont hI_diff hI_tend hD_int⟩

/-- Temporal differentiability on `(0, ∞)` of `subordinatedPDF (shiftedFreeParentPDF τ₀)
(section2PDF α) x`. -/
theorem differentiableOn_subordinated_shiftedFreeParentPDF_section2 {α τ₀ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hτ₀ : 0 < τ₀) (x : ℝ) :
    DifferentiableOn ℝ (subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α) x) (Ioi 0) :=
  (shiftedFreeParentPDF_section2_bundle hα0 hα1 hτ₀ x).1

/-- Temporal differentiability on `(0, ∞)` of the Riemann–Liouville integral
`riemannLiouvilleIntegral α 0 (fun s ↦ fokkerPlanck1D 0 (fun y ↦ W y s) x)` for the shifted
free-field Section 2 process. -/
theorem differentiableOn_riemannLiouvilleIntegral_shiftedFreeParentPDF_section2 {α τ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ₀ : 0 < τ₀) (x : ℝ) :
    DifferentiableOn ℝ (riemannLiouvilleIntegral α 0 (fun s ↦
      fokkerPlanck1D 0 (fun y ↦ subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α) y s)
        x)) (Ioi 0) :=
  (shiftedFreeParentPDF_section2_bundle hα0 hα1 hτ₀ x).2.1

/-- Non-vacuity witness for `fpe_section2` on the global smooth parent density
`shiftedFreeParentPDF τ₀` (`τ₀ > 0`) in a free force field (`F = 0`), valid for all `x : ℝ`
and `t > 0`. -/
theorem fpe_section2_shiftedFreeParentPDF {α τ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ₀ : 0 < τ₀) (x : ℝ) :
    let W := subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α)
    ∀ t ∈ Ioi (0 : ℝ),
      deriv (W x) t =
        riemannLiouvilleDeriv (1 - α) 0 (fun s ↦ fokkerPlanck1D 0 (fun y ↦ W y s) x) t :=
  (shiftedFreeParentPDF_section2_bundle hα0 hα1 hτ₀ x).2.2

/-! ### Part 4: Free-Field Mean Square Displacement and Subdiffusion (Eq. (18)) -/

/-- Integrability of $x \mapsto x^2 W(x, t)$ for `subordinatedPDF freeParentPDF (section2PDF α)`. -/
theorem integrable_sq_mul_subordinated_freeParentPDF_section2 {α t : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ x ^ 2 * subordinatedPDF freeParentPDF (section2PDF α) x t) :=
  integrable_sq_mul_subordinated_freeParentPDF (fun _ _ ↦ section2PDF_nonneg hα0.le) (by
    simpa only [section2PDF_def] using integrableOn_id_mul_powerSubordinatorPDF hα0 hα1 hα0 ht)

/-- Direct evaluation of the free-field mean square displacement (Eq. (18)):
$\langle x^2 \rangle(t) = \frac{2}{\Gamma(\alpha + 1)} t^\alpha$. -/
theorem msd_subordinated_freeParentPDF_section2 {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    msd (subordinatedPDF freeParentPDF (section2PDF α)) t = (2 / Real.Gamma (α + 1)) * t ^ α := by
  have hint : IntegrableOn (fun τ ↦ τ * section2PDF α τ t) (Ioi 0) := by
    simpa only [section2PDF_def] using integrableOn_id_mul_powerSubordinatorPDF hα0 hα1 hα0 ht
  rw [msd_subordinated_freeParentPDF (fun _ _ ↦ section2PDF_nonneg hα0.le) hint]
  have hid : ∫ τ in Ioi (0 : ℝ), τ * section2PDF α τ t =
      t ^ α * (Real.Gamma (α / α) / (α * Real.Gamma α)) := by
    simpa only [section2PDF_def] using integral_id_mul_powerSubordinatorPDF hα0 hα1 hα0 ht
  rw [hid, div_self hα0.ne', Real.Gamma_one, Real.Gamma_add_one hα0.ne']; ring

/-- Subdiffusive classification of the Section 2 subordinated process ($0 < \alpha < 1$). -/
theorem diffusiveRegimeOfExponent_section2 {α : ℝ} (hα1 : α < 1) :
    diffusiveRegimeOfExponent α = .subdiffusive :=
  (diffusiveRegimeOfExponent_eq_subdiffusive_iff α).mpr hα1

/-- Spatial integration by parts for the free-field Fokker–Planck operator:
$\int_{\mathbb{R}} x^2 L_{\mathrm{FP},0} u(x)\,\mathrm{d}x = 2$. -/
theorem integral_sq_mul_fokkerPlanck1D_zero {u : ℝ → ℝ}
    (hu_d : ∀ x : ℝ, HasDerivAt u (deriv u x) x)
    (hu'_d : ∀ x : ℝ, HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu_int : Integrable u)
    (hu_fp_int : Integrable (fun x : ℝ ↦ x ^ 2 * fokkerPlanck1D 0 u x))
    (hu_lim : Tendsto (fun x : ℝ ↦ x ^ 2 * deriv u x - 2 * x * u x) (cocompact ℝ) (𝓝 0))
    (hu_mass : ∫ x : ℝ, u x = 1) :
    ∫ x : ℝ, x ^ 2 * fokkerPlanck1D 0 u x = 2 := by
  have hzero := integral_of_hasDerivAt_of_tendsto
    (f := fun x : ℝ ↦ x ^ 2 * deriv u x - 2 * x * u x)
    (f' := fun x : ℝ ↦ x ^ 2 * fokkerPlanck1D 0 u x - 2 * u x)
    (fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 * deriv u y)
          (2 * x * deriv u x + x ^ 2 * deriv (deriv u) x) x := by
        simpa using (hasDerivAt_pow 2 x).fun_mul (hu'_d x)
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y * u y) (2 * u x + 2 * x * deriv u x) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).fun_mul (hu_d x)
      exact (h1.fun_sub h2).congr_deriv (by rw [fokkerPlanck1D_zero_force]; ring))
    (hu_fp_int.sub (hu_int.const_mul 2)) (hu_lim.mono_left atBot_le_cocompact)
    (hu_lim.mono_left atTop_le_cocompact)
  rw [sub_self, integral_sub hu_fp_int (hu_int.const_mul 2), integral_const_mul, hu_mass,
    mul_one, sub_eq_zero] at hzero
  exact hzero

/-- Derivative identity in the FPE-based MSD derivation (Eqs. (16)–(18)):
`deriv (msd W) t = 2 * t ^ (α - 1) / Real.Gamma α`. -/
theorem deriv_msd_of_fpe_section2 {α t : ℝ} {W : ℝ → ℝ → ℝ} (hα0 : 0 < α) (ht : 0 < t)
    (h_fpe : deriv (msd W) t = riemannLiouvilleDeriv (1 - α) 0 (fun _ ↦ (2 : ℝ)) t) :
    deriv (msd W) t = 2 * t ^ (α - 1) / Real.Gamma α := by
  rw [h_fpe, riemannLiouvilleDeriv_const hα0 ht 2]

/-- Derivation of the Section 2 free-field MSD (Eq. (18)) from the time-fractional FPE
$\partial_t \langle x^2 \rangle(t) = {}_0 D_t^{1-\alpha}(2)$ with initial condition
$\langle x^2 \rangle(0^+) = 0$. -/
theorem msd_of_fpe_section2 {α : ℝ} {W : ℝ → ℝ → ℝ} (hα0 : 0 < α)
    (h_diff : DifferentiableOn ℝ (msd W) (Ioi 0))
    (h_fpe : ∀ t ∈ Ioi (0 : ℝ),
      deriv (msd W) t = riemannLiouvilleDeriv (1 - α) 0 (fun _ ↦ (2 : ℝ)) t)
    (h_tend : Tendsto (msd W) (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioi (0 : ℝ), msd W t = (2 / Real.Gamma (α + 1)) * t ^ α := by
  intro t (ht : 0 < t)
  have hderiv (s : ℝ) (hs : 0 < s) : deriv (msd W) s = 2 * s ^ (α - 1) / Real.Gamma α :=
    deriv_msd_of_fpe_section2 hα0 hs (h_fpe s hs)
  have hlim_eps : Tendsto (fun ε : ℝ ↦ msd W ε + (2 / Real.Gamma (α + 1)) * (t ^ α - ε ^ α))
      (𝓝[>] 0) (𝓝 ((2 / Real.Gamma (α + 1)) * t ^ α)) := by
    have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα0.ne'] using
        (continuousAt_id.rpow_const (Or.inr hα0.le)).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [zero_add, sub_zero] using
      h_tend.add (((tendsto_const_nhds.sub hrpow).const_mul (2 / Real.Gamma (α + 1))))
  have hev : (fun ε : ℝ ↦ msd W ε + (2 / Real.Gamma (α + 1)) * (t ^ α - ε ^ α)) =ᶠ[𝓝[>] 0]
      fun _ ↦ msd W t := by
    filter_upwards [Ioo_mem_nhdsGT ht] with ε ⟨hε0, hεt⟩
    have hint_d : IntervalIntegrable (deriv (msd W)) volume ε t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεt.le]
      have hir := ((intervalIntegral.intervalIntegrable_rpow' (a := ε) (b := t)
        (by linarith : -1 < α - 1)).const_mul (2 / Real.Gamma α))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεt.le] at hir
      exact hir.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [hderiv s (hε0.trans hs.1)]; ring)
    have hftc := intervalIntegral.integral_deriv_eq_sub (a := ε) (b := t) (f := msd W)
      (fun s hs ↦ h_diff.differentiableAt (Ioi_mem_nhds (by
        rw [uIcc_of_le hεt.le] at hs; linarith [hs.1]))) hint_d
    have hrpow_int : ∫ s in ε..t, (2 / Real.Gamma α) * s ^ (α - 1) =
        (2 / Real.Gamma (α + 1)) * (t ^ α - ε ^ α) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel,
        Real.Gamma_add_one hα0.ne']
      field_simp [hα0.ne', (Real.Gamma_pos_of_pos hα0).ne']
    have heq_int : ∫ s in ε..t, deriv (msd W) s = ∫ s in ε..t, (2 / Real.Gamma α) * s ^ (α - 1) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hεt.le] at hs; rw [hderiv s (by linarith [hs.1])]; ring
    rw [heq_int, hrpow_int] at hftc
    linarith
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim_eps

/-- Exact MSD of the subordinated shifted free-field parent process (`τ₀ > 0`):
$\mathrm{msd}(W)(t) = 2\tau_0 + \frac{2}{\Gamma(\alpha + 1)} t^\alpha$. -/
theorem msd_subordinated_shiftedFreeParentPDF_section2 {α τ₀ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ₀ : 0 < τ₀) (ht : 0 < t) :
    msd (subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α)) t =
      2 * τ₀ + (2 / Real.Gamma (α + 1)) * t ^ α := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hg_int1 : IntegrableOn (fun τ ↦ section2PDF α τ t) (Ioi 0) :=
    integrableOn_section2PDF hα0 ht
  have hg_int2 : IntegrableOn (fun τ ↦ τ * section2PDF α τ t) (Ioi 0) := by
    simpa only [section2PDF_def] using integrableOn_id_mul_powerSubordinatorPDF hα0 hα1 hα0 ht
  have hτ_int : IntegrableOn (fun τ ↦ (τ + τ₀) * section2PDF α τ t) (Ioi 0) :=
    (hg_int2.add (hg_int1.const_mul τ₀)).congr (.of_forall fun τ ↦ by dsimp [Pi.add_apply]; ring)
  have hf_m : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 * shiftedFreeParentPDF τ₀ p.1 p.2) (volume.prod μ₀) := by
    simp_rw [shiftedFreeParentPDF_apply, freeParentPDF_apply]
    exact ((measurable_fst.pow_const 2).mul (((measurable_const.mul (measurable_snd.add
      measurable_const)).pow_const _).mul ((measurable_fst.pow_const 2).neg.div
      (measurable_const.mul (measurable_snd.add measurable_const))).exp)).aestronglyMeasurable
  have hg_m : AEStronglyMeasurable (fun τ ↦ section2PDF α τ t) μ₀ :=
    (measurable_section2PDF_left α t).aestronglyMeasurable
  have hH : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 * shiftedFreeParentPDF τ₀ p.1 p.2 * section2PDF α p.2 t)
      (volume.prod μ₀) := hf_m.mul hg_m.comp_snd
  have hprod : Integrable
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 * shiftedFreeParentPDF τ₀ p.1 p.2 * section2PDF α p.2 t)
      (volume.prod μ₀) := by
    refine (integrable_prod_iff' hH).mpr ⟨ae_restrict_of_forall_mem measurableSet_Ioi
      fun τ (hτ : 0 < τ) ↦ ((integrable_sq_mul_shiftedFreeParentPDF hτ₀ hτ.le).mul_const
        (section2PDF α τ t)).congr (.of_forall fun _ ↦ rfl),
      (hτ_int.const_mul 2).mono' hH.norm.prod_swap.integral_prod_right' ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans (abs_of_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg x)
          (shiftedFreeParentPDF_nonneg (by linarith) x)) (section2PDF_nonneg hα0.le)))),
      integral_mul_const, show ∫ x : ℝ, x ^ 2 * shiftedFreeParentPDF τ₀ x τ =
        msd (shiftedFreeParentPDF τ₀) τ by rw [msd_apply], msd_shiftedFreeParentPDF hτ₀ hτ.le]
    exact le_of_eq (by ring)
  rw [msd_apply, show (∫ x : ℝ, x ^ 2 * subordinatedPDF (shiftedFreeParentPDF τ₀)
      (section2PDF α) x t) =
      ∫ x : ℝ, ∫ τ in Ioi (0 : ℝ),
        x ^ 2 * shiftedFreeParentPDF τ₀ x τ * section2PDF α τ t from
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [subordinatedPDF_apply, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring),
    integral_integral_swap hprod,
    show ∫ τ in Ioi (0 : ℝ), ∫ x : ℝ, x ^ 2 * shiftedFreeParentPDF τ₀ x τ * section2PDF α τ t =
      ∫ τ in Ioi (0 : ℝ), 2 * ((τ + τ₀) * section2PDF α τ t) from
    setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
      rw [integral_mul_const, show ∫ x : ℝ, x ^ 2 * shiftedFreeParentPDF τ₀ x τ =
          msd (shiftedFreeParentPDF τ₀) τ by rw [msd_apply], msd_shiftedFreeParentPDF hτ₀ hτ.le]
      ring,
    integral_const_mul,
    show ∫ τ in Ioi (0 : ℝ), (τ + τ₀) * section2PDF α τ t =
      ∫ τ in Ioi (0 : ℝ), (τ * section2PDF α τ t + τ₀ * section2PDF α τ t) from
    setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring,
    integral_add hg_int2 (hg_int1.const_mul τ₀), integral_const_mul,
    integral_section2PDF_eq_one hα0 hα1 ht]
  have hid : ∫ τ in Ioi (0 : ℝ), τ * section2PDF α τ t =
      t ^ α * (Real.Gamma (α / α) / (α * Real.Gamma α)) := by
    simpa only [section2PDF_def] using integral_id_mul_powerSubordinatorPDF hα0 hα1 hα0 ht
  rw [hid, div_self hα0.ne', Real.Gamma_one, Real.Gamma_add_one hα0.ne']; ring

/-- Derivative consistency of the MSD for `shiftedFreeParentPDF τ₀` with the time-fractional
FPE rate ${}_0 D_t^{1-\alpha}(2)$. -/
theorem deriv_msd_subordinated_shiftedFreeParentPDF_section2 {α τ₀ t : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hτ₀ : 0 < τ₀) (ht : 0 < t) :
    deriv (msd (subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α))) t =
      riemannLiouvilleDeriv (1 - α) 0 (fun _ ↦ (2 : ℝ)) t := by
  have hev : msd (subordinatedPDF (shiftedFreeParentPDF τ₀) (section2PDF α)) =ᶠ[𝓝 t]
      fun s ↦ 2 * τ₀ + (2 / Real.Gamma (α + 1)) * s ^ α :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      msd_subordinated_shiftedFreeParentPDF_section2 hα0 hα1 hτ₀ hs
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * τ₀ + (2 / Real.Gamma (α + 1)) * s ^ α)
      (2 * t ^ (α - 1) / Real.Gamma α) t := by
    refine (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul
      (2 / Real.Gamma (α + 1))).const_add (2 * τ₀)).congr_deriv ?_
    rw [Real.Gamma_add_one hα0.ne']; field_simp [hα0.ne', (Real.Gamma_pos_of_pos hα0).ne']
  rw [(hd.congr_of_eventuallyEq hev).deriv, riemannLiouvilleDeriv_const hα0 ht 2]

end Papers.arxiv_1411_3488
