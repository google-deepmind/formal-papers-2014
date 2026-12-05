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

public import Papers.arxiv_1404_4325.CoulombLogKernel
public import Papers.arxiv_1404_4325.JostConstraint

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuum Coulomb Energy Identity and Joint Domain Witnesses

Endpoint logarithmic integrability, integration-by-parts reduction of the endpoint Coulomb
charges $q_1 = q_2 = -1/2$, proof of Rutkevich's continuum Coulomb energy equality
Eq. (4.30), and joint non-vacuity and bound-state failure witnesses verifying Eq. (4.1),
Eq. (4.2), charge neutrality, and Eq. (4.30), under standard Lean axioms.

## Main declarations

- `coulomb_continuum_energy_eq`: continuum Coulomb energy equality Eq. (4.30):
  $-\frac{1}{2}\int_0^4 \rho(\lambda_1)\int_0^4 \rho(\lambda_2)\ln|\lambda_1 - \lambda_2|\,
  \mathrm{d}\lambda_2\,\mathrm{d}\lambda_1 -
  \int_0^4 \rho(\lambda)[q_1 \ln\lambda + q_2 \ln(4 - \lambda)]\,\mathrm{d}\lambda -
  q_1 q_2 \ln 4 = -\frac{\ln 2}{2}$ for $q_1 = q_2 = -1/2$.
- `witness_singleSite_threeTenths_spectral_jost_coulomb`: joint non-vacuity witness on
  `singleSitePotential (3 / 10)` ($J = 1$).
- `witness_degreeThree_spectral_jost_coulomb`: joint non-vacuity witness on
  `degreeThreeCounterexamplePotential` ($J = 2$, $\deg \hat{F} = 3$).
- `witness_singleSite_neg_two_boundState_failure`: bound-state failure witness on
  `singleSitePotential (-2)` ($J = 1$) with explicit $\ell^2(\mathbb{N})$ eigenstate.
- `sma_misprinted_denominator_counterexample`,
  `coulomb_continuum_energy_support_interval_counterexample`: counterexamples witnessing the
  printed denominator $4 - \omega(k_{2m})$ in Eq. (4.26) and support interval $(0, \lambda)$
  after Eq. (4.30).

## Source correspondence

Corresponds to Section 4 (Eqs. (4.26) and (4.30), lines 586–631) of
`main.tex` (`arXiv:1404.4325v1`).

## Formalization notes

1. In Eq. (4.26) (line 588 of `arXiv:1404.4325v1`), the denominator of the $k$-integral is
   printed as $4 - \omega(k_{2m})$ instead of $4 - \omega(k)$; witnessed by
   `sma_misprinted_denominator_counterexample`.
2. In the prose following Eq. (4.30) (line 630 of `arXiv:1404.4325v1`), the interval of the
   continuum charge distribution is printed as $(0, \lambda)$ instead of $(0, 4)$; witnessed by
   `coulomb_continuum_energy_support_interval_counterexample` (see `README.md`,
   `## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Papers.arxiv_1404_4325

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ}
    (hfg : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi, f q = g q) :
    ∫ q in (0 : ℝ)..Real.pi, f q = ∫ q in (0 : ℝ)..Real.pi, g q := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

private lemma intervalIntegrable_congr_Ioo {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 Real.pi)
    (hfg : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi, f q = g q) :
    IntervalIntegrable g volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hf ⊢
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hf ⊢
  exact hf.congr_fun hfg measurableSet_Ioo

private lemma intervalIntegrable_log_realDispersion :
    IntervalIntegrable (fun q : ℝ ↦ Real.log (realDispersion q)) volume 0 Real.pi ∧
      IntervalIntegrable (fun q : ℝ ↦ Real.log (4 - realDispersion q)) volume 0 Real.pi := by
  have hi_sin : IntervalIntegrable (fun q : ℝ ↦ Real.log (Real.sin (q / 2))) volume 0 Real.pi := by
    have h := IntervalIntegrable.comp_mul_right
      (intervalIntegrable_log_sin (a := 0) (b := Real.pi / 2)) (c := (1 / 2 : ℝ))
    simpa only [Function.comp_def, zero_div, show (Real.pi / 2) / (1 / 2 : ℝ) = Real.pi by ring,
      show ∀ q : ℝ, q * (1 / 2 : ℝ) = q / 2 from fun _ ↦ by ring] using h
  have hi_cos : IntervalIntegrable (fun q : ℝ ↦ Real.log (Real.cos (q / 2))) volume 0 Real.pi := by
    have h := IntervalIntegrable.comp_mul_right
      (intervalIntegrable_log_cos (a := 0) (b := Real.pi / 2)) (c := (1 / 2 : ℝ))
    simpa only [Function.comp_def, zero_div, show (Real.pi / 2) / (1 / 2 : ℝ) = Real.pi by ring,
      show ∀ q : ℝ, q * (1 / 2 : ℝ) = q / 2 from fun _ ↦ by ring] using h
  refine ⟨?_, ?_⟩
  · refine intervalIntegrable_congr_Ioo ((intervalIntegrable_const (c := Real.log 4)).add
        (hi_sin.const_mul 2)) fun q hq ↦ ?_
    have hsin_pos : 0 < Real.sin (q / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.1]) (by linarith [hq.2, Real.pi_pos])
    rw [realDispersion_eq_four_sin_sq_half,
      Real.log_mul (by norm_num) (pow_ne_zero 2 hsin_pos.ne'), Real.log_pow]
    push_cast; ring
  · refine intervalIntegrable_congr_Ioo ((intervalIntegrable_const (c := Real.log 4)).add
        (hi_cos.const_mul 2)) fun q hq ↦ ?_
    have hcos_pos : 0 < Real.cos (q / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1, Real.pi_pos], by linarith [hq.2]⟩
    have h4sub : 4 - realDispersion q = 4 * Real.cos (q / 2) ^ 2 := by
      rw [realDispersion_eq_four_sin_sq_half]
      linarith [Real.sin_sq_add_cos_sq (q / 2)]
    rw [h4sub, Real.log_mul (by norm_num) (pow_ne_zero 2 hcos_pos.ne'), Real.log_pow]
    push_cast; ring

private lemma tendsto_integral_eps_pi_sub {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 Real.pi) :
    Tendsto (fun ε : ℝ ↦ ∫ q in ε..(Real.pi - ε), f q) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ q in (0 : ℝ)..Real.pi, f q)) := by
  have hprim : ContinuousOn (fun x : ℝ ↦ ∫ q in (0 : ℝ)..x, f q) (Set.Icc 0 Real.pi) := by
    simpa only [Set.uIcc_of_le Real.pi_pos.le] using
      intervalIntegral.continuousOn_primitive_interval' hf
        (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 Real.pi)
  have hsplit : (fun ε : ℝ ↦ ∫ q in ε..(Real.pi - ε), f q) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (∫ q in (0 : ℝ)..(Real.pi - ε), f q) - ∫ q in (0 : ℝ)..ε, f q) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 2)] with ε ⟨hε0, hεpi⟩
    have hsub1 : Set.uIcc (0 : ℝ) (Real.pi - ε) ⊆ Set.uIcc 0 Real.pi := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le Real.pi_pos.le]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    have hsub2 : Set.uIcc (0 : ℝ) ε ⊆ Set.uIcc 0 Real.pi := by
      rw [Set.uIcc_of_le hε0.le, Set.uIcc_of_le Real.pi_pos.le]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    exact (intervalIntegral.integral_interval_sub_left
      (hf.mono_set hsub1) (hf.mono_set hsub2)).symm
  have ht1 : Tendsto (fun ε : ℝ ↦ ∫ q in (0 : ℝ)..(Real.pi - ε), f q) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ q in (0 : ℝ)..Real.pi, f q)) := by
    have hmaps : Tendsto (fun ε : ℝ ↦ Real.pi - ε) (𝓝[>] (0 : ℝ))
        (𝓝[Set.Icc 0 Real.pi] Real.pi) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [sub_zero, id_eq] using
          ((tendsto_const_nhds (x := Real.pi)).sub
            (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 2)] with ε ⟨hε0, hεpi⟩
        exact ⟨by linarith, by linarith⟩
    exact (hprim Real.pi ⟨Real.pi_pos.le, le_rfl⟩).tendsto.comp hmaps
  have ht2 : Tendsto (fun ε : ℝ ↦ ∫ q in (0 : ℝ)..ε, f q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmaps : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc 0 Real.pi] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nhdsWithin_le_nhds ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 2)] with ε ⟨hε0, hεpi⟩
      dsimp; exact ⟨hε0.le, by linarith [Real.pi_pos]⟩
    simpa only [Function.comp_def, id_eq, intervalIntegral.integral_same] using
      (hprim 0 ⟨le_rfl, Real.pi_pos.le⟩).tendsto.comp hmaps
  simpa only [sub_zero] using (ht1.sub ht2).congr' (Filter.EventuallyEq.symm hsplit)

private lemma integral_coulombChargeDensity_endpoints {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    IntervalIntegrable (fun lam ↦ coulombChargeDensity v J lam *
        ((-1 / 2 : ℝ) * Real.log lam + (-1 / 2 : ℝ) * Real.log (4 - lam))) volume 0 4 ∧
      -(∫ lam in (0 : ℝ)..4, coulombChargeDensity v J lam *
          ((-1 / 2 : ℝ) * Real.log lam + (-1 / 2 : ℝ) * Real.log (4 - lam))) =
        -(2 / Real.pi) * ∫ lam in (0 : ℝ)..4,
          spectralPhase v J lam * (lam - 2) / (lam * (lam - 4)) := by
  have hη' : Continuous (deriv (scatteringPhase v J)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2).continuous
  obtain ⟨hi_ω, hi_4ω⟩ := intervalIntegrable_log_realDispersion
  have hi_base : IntervalIntegrable (fun q ↦ (-(1 / Real.pi)) *
      (deriv (scatteringPhase v J) q * (Real.log (realDispersion q) +
        Real.log (4 - realDispersion q)))) volume 0 Real.pi :=
    ((hi_ω.add hi_4ω).continuousOn_mul hη'.continuousOn).const_mul (-(1 / Real.pi))
  have hi_q : IntervalIntegrable (fun q ↦ (2 * Real.sin q) *
      (coulombChargeDensity v J (realDispersion q) *
        ((-1 / 2 : ℝ) * Real.log (realDispersion q) +
          (-1 / 2 : ℝ) * Real.log (4 - realDispersion q)))) volume 0 Real.pi := by
    refine intervalIntegrable_congr_Ioo hi_base fun q hq ↦ ?_
    rw [coulombChargeDensity_def, ← deriv_spectralPhase_realDispersion hv hq]; ring
  have hi_lam := (intervalIntegrable_comp_realDispersion_iff
    (fun lam ↦ coulombChargeDensity v J lam *
      ((-1 / 2 : ℝ) * Real.log lam + (-1 / 2 : ℝ) * Real.log (4 - lam)))).mpr hi_q
  refine ⟨hi_lam, ?_⟩
  rw [integral_realDispersion_change]
  have hlog_eq : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi,
      Real.log (realDispersion q) + Real.log (4 - realDispersion q) =
        Real.log (4 * Real.sin q ^ 2) := fun q hq ↦ by
    have hω_pos : 0 < realDispersion q := by
      rw [← realDispersion_zero]
      exact strictMonoOn_realDispersion ⟨le_rfl, Real.pi_pos.le⟩ ⟨hq.1.le, hq.2.le⟩ hq.1
    have hω_lt4 : realDispersion q < 4 := by
      rw [← realDispersion_pi]
      exact strictMonoOn_realDispersion ⟨hq.1.le, hq.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hq.2
    have hprod : realDispersion q * (4 - realDispersion q) = 4 * Real.sin q ^ 2 := by
      rw [realDispersion_def]; linarith [Real.cos_sq_add_sin_sq q]
    rw [← Real.log_mul hω_pos.ne' (sub_pos.mpr hω_lt4).ne', hprod]
  have hcongr1 : ∫ q in (0 : ℝ)..Real.pi, (2 * Real.sin q) *
      (coulombChargeDensity v J (realDispersion q) *
        ((-1 / 2 : ℝ) * Real.log (realDispersion q) +
          (-1 / 2 : ℝ) * Real.log (4 - realDispersion q))) =
      (-(1 / Real.pi)) * ∫ q in (0 : ℝ)..Real.pi,
        deriv (scatteringPhase v J) q * Real.log (4 * Real.sin q ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
    rw [coulombChargeDensity_def, ← hlog_eq q hq, ← deriv_spectralPhase_realDispersion hv hq]; ring
  have hi_logsin : IntervalIntegrable (fun q ↦ deriv (scatteringPhase v J) q *
      Real.log (4 * Real.sin q ^ 2)) volume 0 Real.pi := by
    refine intervalIntegrable_congr_Ioo ((hi_ω.add hi_4ω).continuousOn_mul hη'.continuousOn)
      fun q hq ↦ ?_
    rw [hlog_eq q hq]
  let G : ℝ → ℝ := fun q ↦ 2 * Real.cos q * jostOmegaFactor v J (realDispersion q)
  have hG_cont : Continuous G :=
    (continuous_const.mul Real.continuous_cos).mul
      ((contDiff_jostOmegaFactor v J).continuous.comp continuous_realDispersion)
  have hLHS_lim := tendsto_integral_eps_pi_sub hi_logsin
  have hG_lim := tendsto_integral_eps_pi_sub (hG_cont.intervalIntegrable 0 Real.pi)
  have hbd_lim_gen : ∀ {x₀ s : ℝ}, (x₀ = 0 ∧ s = 1 ∨ x₀ = Real.pi ∧ s = -1) →
      Tendsto (fun ε : ℝ ↦ scatteringPhase v J (x₀ + s * ε) *
        Real.log (4 * Real.sin (x₀ + s * ε) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro x₀ s hxs
    have hx₀_η : scatteringPhase v J x₀ = 0 := by
      rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact scatteringPhase_zero hv
      · exact scatteringPhase_pi hv
    have hsin_eq : ∀ ε : ℝ, Real.sin (x₀ + s * ε) ^ 2 = Real.sin ε ^ 2 := fun ε ↦ by
      rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · rw [show Real.pi + -1 * ε = Real.pi - ε by ring, Real.sin_pi_sub]
    have hη_deriv : HasDerivAt (fun ε : ℝ ↦ scatteringPhase v J (x₀ + s * ε))
        (s * deriv (scatteringPhase v J) x₀) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ ↦ x₀ + s * ε) s 0 := by
        simpa using ((hasDerivAt_id 0).const_mul s).const_add x₀
      have hd : HasDerivAt (scatteringPhase v J) (deriv (scatteringPhase v J) x₀) (x₀ + s * 0) := by
        simpa only [mul_zero, add_zero] using
          ((contDiff_scatteringPhase hv).differentiable (by simp) x₀).hasDerivAt
      simpa only [Function.comp_def, mul_comm] using hd.comp 0 hlin
    have hslope_η : Tendsto (fun ε : ℝ ↦ scatteringPhase v J (x₀ + s * ε) / ε) (𝓝[>] (0 : ℝ))
        (𝓝 (s * deriv (scatteringPhase v J) x₀)) := by
      have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hη_deriv).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ h ↦ ne_of_gt h)
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [hx₀_η, div_eq_inv_mul]
    have hslope_sin : Tendsto (fun ε : ℝ ↦ Real.sin ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have ht := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ h ↦ ne_of_gt h)
      rw [Real.cos_zero] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [div_eq_inv_mul]
    have hlog_ratio : Tendsto (fun ε : ℝ ↦ Real.log (4 * (Real.sin ε / ε) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 4)) := by
      have h4 : Tendsto (fun ε : ℝ ↦ 4 * (Real.sin ε / ε) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 4) := by
        simpa using tendsto_const_nhds.mul (hslope_sin.pow 2)
      exact (Real.continuousAt_log (by norm_num : (4 : ℝ) ≠ 0)).tendsto.comp h4
    have hcont_η : Tendsto (fun ε : ℝ ↦ scatteringPhase v J (x₀ + s * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [hx₀_η] using hη_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul_log : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using
        (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := ((hslope_η.mul (hmul_log.const_mul 2)).add (hcont_η.mul hlog_ratio))
    simp only [mul_zero, zero_mul, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 2)] with ε ⟨hε0, hεpi⟩
    have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
    rw [hsin_eq, show 4 * Real.sin ε ^ 2 = ε ^ 2 * (4 * (Real.sin ε / ε) ^ 2) by
        field_simp [hε0.ne'],
      Real.log_mul (pow_ne_zero 2 hε0.ne') (by positivity), Real.log_pow]
    push_cast; field_simp [hε0.ne']
  have hIBP_ev : (fun ε : ℝ ↦ ∫ q in ε..(Real.pi - ε),
        deriv (scatteringPhase v J) q * Real.log (4 * Real.sin q ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ scatteringPhase v J (Real.pi - ε) * Real.log (4 * Real.sin (Real.pi - ε) ^ 2) -
        scatteringPhase v J ε * Real.log (4 * Real.sin ε ^ 2) -
        ∫ q in ε..(Real.pi - ε), G q) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 2)] with ε ⟨hε0, hεpi⟩
    have hle : ε ≤ Real.pi - ε := by linarith
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := scatteringPhase v J) (u' := deriv (scatteringPhase v J))
      (v := fun q ↦ Real.log (4 * Real.sin q ^ 2))
      (v' := fun q ↦ 2 * Real.cos q / Real.sin q)
      (fun q _ ↦ ((contDiff_scatteringPhase hv).differentiable (by simp) q).hasDerivAt)
      (fun q hq ↦ by
        rw [Set.uIcc_of_le hle] at hq
        have hsin_pos : 0 < Real.sin q :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.1]) (by linarith [hq.2])
        have harg_pos : 0 < 4 * Real.sin q ^ 2 := by positivity
        have hd_sin : HasDerivAt (fun t ↦ 4 * Real.sin t ^ 2) (8 * Real.sin q * Real.cos q) q := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            (((Real.hasDerivAt_sin q).pow 2).const_mul 4).congr_deriv (by ring)
        refine (hd_sin.log harg_pos.ne').congr_deriv ?_
        field_simp [hsin_pos.ne']; ring)
      (hη'.intervalIntegrable ε (Real.pi - ε))
      (ContinuousOn.intervalIntegrable_of_Icc hle fun q hq ↦ by
        have hsin_pos : 0 < Real.sin q :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.1]) (by linarith [hq.2])
        exact (continuous_const.mul Real.continuous_cos).continuousWithinAt.div
          Real.continuous_sin.continuousWithinAt hsin_pos.ne')
    have hG_eq : ∫ q in ε..(Real.pi - ε),
        scatteringPhase v J q * (2 * Real.cos q / Real.sin q) =
        ∫ q in ε..(Real.pi - ε), G q := by
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [Set.uIcc_of_le hle] at hq
      have hsin_pos : 0 < Real.sin q :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.1]) (by linarith [hq.2])
      dsimp only [G]
      rw [scatteringPhase_eq_sin_mul hv q]
      field_simp [hsin_pos.ne']
    linarith
  have hRHS_lim : Tendsto (fun ε : ℝ ↦
      scatteringPhase v J (Real.pi - ε) * Real.log (4 * Real.sin (Real.pi - ε) ^ 2) -
        scatteringPhase v J ε * Real.log (4 * Real.sin ε ^ 2) -
        ∫ q in ε..(Real.pi - ε), G q) (𝓝[>] (0 : ℝ))
      (𝓝 (-∫ q in (0 : ℝ)..Real.pi, G q)) := by
    have h1 := hbd_lim_gen (x₀ := Real.pi) (s := -1) (Or.inr ⟨rfl, rfl⟩)
    have h2 := hbd_lim_gen (x₀ := 0) (s := 1) (Or.inl ⟨rfl, rfl⟩)
    simp only [zero_add, one_mul] at h2
    simp only [show ∀ ε : ℝ, Real.pi + -1 * ε = Real.pi - ε from fun _ ↦ by ring] at h1
    simpa only [sub_self, zero_sub] using (h1.sub h2).sub hG_lim
  have hInt_eq := tendsto_nhds_unique (hLHS_lim.congr' hIBP_ev) hRHS_lim
  have hG_lam : ∫ q in (0 : ℝ)..Real.pi, G q =
      2 * ∫ lam in (0 : ℝ)..4, spectralPhase v J lam * (lam - 2) / (lam * (lam - 4)) := by
    rw [integral_realDispersion_change, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
    have hsin_pos : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
    have h1 : realDispersion q - 2 = -2 * Real.cos q := by rw [realDispersion_def]; ring
    have h2 : realDispersion q * (realDispersion q - 4) = -4 * Real.sin q ^ 2 := by
      rw [realDispersion_def]; linarith [Real.cos_sq_add_sin_sq q]
    dsimp only [G]
    rw [spectralPhase_realDispersion v J ⟨hq.1.le, hq.2.le⟩, scatteringPhase_eq_sin_mul hv q,
      h1, h2]
    field_simp [hsin_pos.ne']; ring
  rw [hcongr1, hInt_eq, hG_lam]; ring

/-- **Continuum Coulomb energy identity (Eq. (4.30))** with $q_1 = q_2 = -1/2$:
$-\frac{1}{2}\int_0^4 \rho(\lambda_1)\int_0^4 \rho(\lambda_2)\ln|\lambda_1-\lambda_2|\,
\mathrm{d}\lambda_2\,\mathrm{d}\lambda_1 -
\int_0^4 \rho(\lambda)\bigl[q_1\ln\lambda + q_2\ln(4-\lambda)\bigr]\,\mathrm{d}\lambda -
q_1 q_2 \ln 4 = -\frac{\ln 2}{2}$. -/
theorem coulomb_continuum_energy_eq {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    -(1 / 2 : ℝ) * (∫ lam₁ in (0 : ℝ)..4, coulombChargeDensity v J lam₁ *
        ∫ lam₂ in (0 : ℝ)..4, coulombChargeDensity v J lam₂ * Real.log |lam₁ - lam₂|) -
      (∫ lam in (0 : ℝ)..4, coulombChargeDensity v J lam *
        ((-1 / 2 : ℝ) * Real.log lam + (-1 / 2 : ℝ) * Real.log (4 - lam))) -
      (-1 / 2 : ℝ) * (-1 / 2 : ℝ) * Real.log 4 =
      -(Real.log 2 / 2) := by
  have hTermA : -(1 / 2 : ℝ) * (∫ lam₁ in (0 : ℝ)..4, coulombChargeDensity v J lam₁ *
      ∫ lam₂ in (0 : ℝ)..4, coulombChargeDensity v J lam₂ * Real.log |lam₁ - lam₂|) =
      -(2 / Real.pi) * ((1 / Real.pi) * ∫ lam₁ in (0 : ℝ)..4,
        spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁) := by
    rw [integral_realDispersion_change]
    have hcongr : ∫ k in (0 : ℝ)..Real.pi, (2 * Real.sin k) *
        (coulombChargeDensity v J (realDispersion k) *
          ∫ lam₂ in (0 : ℝ)..4,
            coulombChargeDensity v J lam₂ * Real.log |realDispersion k - lam₂|) =
        (4 / Real.pi) * ∫ k in (0 : ℝ)..Real.pi,
          deriv (scatteringPhase v J) k * scatteringLogAmp v J k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral_congr_Ioo fun k hk ↦ ?_
      rw [coulombChargeDensity_def, (integral_coulombChargeDensity_mul_log_sub hv hk).2,
        ← deriv_spectralPhase_realDispersion hv hk]
      ring
    have hσ' : Continuous (deriv (scatteringLogAmp v J)) :=
      ((contDiff_infty_iff_deriv.mp (contDiff_scatteringLogAmp hv)).2).continuous
    have hη' : Continuous (deriv (scatteringPhase v J)) :=
      ((contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2).continuous
    have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := scatteringLogAmp v J) (u' := deriv (scatteringLogAmp v J))
      (v := scatteringPhase v J) (v' := deriv (scatteringPhase v J))
      (fun k _ ↦ ((contDiff_scatteringLogAmp hv).differentiable (by simp) k).hasDerivAt)
      (fun k _ ↦ ((contDiff_scatteringPhase hv).differentiable (by simp) k).hasDerivAt)
      (hσ'.intervalIntegrable 0 Real.pi)
      (hη'.intervalIntegrable 0 Real.pi)
    rw [scatteringPhase_pi hv, scatteringPhase_zero hv, mul_zero, mul_zero, sub_self, zero_sub]
      at hIBP
    have hIBP' : ∫ k in (0 : ℝ)..Real.pi,
        deriv (scatteringPhase v J) k * scatteringLogAmp v J k =
        -∫ k in (0 : ℝ)..Real.pi, scatteringPhase v J k * deriv (scatteringLogAmp v J) k := by
      calc ∫ k in (0 : ℝ)..Real.pi, deriv (scatteringPhase v J) k * scatteringLogAmp v J k
          = ∫ k in (0 : ℝ)..Real.pi, scatteringLogAmp v J k * deriv (scatteringPhase v J) k :=
            intervalIntegral.integral_congr fun k _ ↦ by ring
        _ = -∫ k in (0 : ℝ)..Real.pi, deriv (scatteringLogAmp v J) k * scatteringPhase v J k := hIBP
        _ = -∫ k in (0 : ℝ)..Real.pi, scatteringPhase v J k * deriv (scatteringLogAmp v J) k := by
            congr 1; exact intervalIntegral.integral_congr fun k _ ↦ by ring
    have hPV := congrArg (· * Real.pi) (integral_spectralPhase_mul_deriv_PV_eq hv)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hcongr, hIBP']
    field_simp [hpi] at hPV ⊢
    linarith
  have hTermB := (integral_coulombChargeDensity_endpoints hv).2
  have hEQ := spectralPhase_integral_constraint hv
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [sub_eq_add_neg _ (∫ lam in (0 : ℝ)..4, _), hTermA, hTermB, hlog4]
  linear_combination -(2 / Real.pi) * hEQ

/-! ### Joint Non-Vacuity and Bound-State Failure Witnesses -/

/-- Joint non-vacuity witness on `singleSitePotential (3 / 10)` ($J = 1$): verifies admissibility,
$\mathrm{Re}\,\hat{F}(z) > 0$ on $|z| = 1$, Eq. (4.1), Eq. (4.2) (`Real.log` and
`Complex.log`), continuum charge neutrality, and Eq. (4.30). -/
theorem witness_singleSite_threeTenths_spectral_jost_coulomb :
    let v := singleSitePotential (3 / 10)
    IsAdmissiblePotential v 1 ∧
      (jostPoly v 1).natDegree = 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 < (Polynomial.aeval z (jostPoly v 1)).re) ∧
      ((∫ lam in (0 : ℝ)..4, spectralPhase v 1 lam * (lam - 2) / (lam * (lam - 4))) +
        (1 / Real.pi) * ∫ lam₁ in (0 : ℝ)..4,
          spectralPhase v 1 lam₁ * spectralPhaseDerivPV v 1 lam₁ = 0) ∧
      ((Real.log ((jostPoly v 1).eval 1) : ℂ) + (Real.log ((jostPoly v 1).eval (-1)) : ℂ) +
        jostContourTerm v 1 = 0) ∧
      (Complex.log (((jostPoly v 1).eval 1 : ℝ) : ℂ) +
        Complex.log (((jostPoly v 1).eval (-1) : ℝ) : ℂ) +
        (∮ z in C(0, 1), Complex.log (Polynomial.aeval z⁻¹ (jostPoly v 1)) *
          (Polynomial.aeval z (Polynomial.derivative (jostPoly v 1)) /
            Polynomial.aeval z (jostPoly v 1))) / (2 * Real.pi * Complex.I) = 0) ∧
      (∫ lam in (0 : ℝ)..4, coulombChargeDensity v 1 lam = 0) ∧
      (-(1 / 2 : ℝ) * (∫ lam₁ in (0 : ℝ)..4, coulombChargeDensity v 1 lam₁ *
          ∫ lam₂ in (0 : ℝ)..4, coulombChargeDensity v 1 lam₂ * Real.log |lam₁ - lam₂|) -
        (∫ lam in (0 : ℝ)..4, coulombChargeDensity v 1 lam *
          ((-1 / 2 : ℝ) * Real.log lam + (-1 / 2 : ℝ) * Real.log (4 - lam))) -
        (-1 / 2 : ℝ) * (-1 / 2 : ℝ) * Real.log 4 = -(Real.log 2 / 2)) := by
  dsimp only
  have hv := isAdmissiblePotential_singleSitePotential_witness
  have hdeg : (jostPoly (singleSitePotential (3 / 10)) 1).natDegree = 1 := by
    rw [jostPoly_singleSitePotential]
    compute_degree!
  have hre : ∀ z : ℂ, ‖z‖ = 1 →
      0 < (Polynomial.aeval z (jostPoly (singleSitePotential (3 / 10)) 1)).re := fun z hz ↦ by
    rw [jostPoly_singleSitePotential]
    simp only [map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Complex.coe_algebraMap, Complex.add_re, Complex.one_re]
    have hnorm : ‖((3 / 10 : ℝ) : ℂ) * z‖ = 3 / 10 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one]; norm_num
    have hle := neg_le_of_abs_le (Complex.abs_re_le_norm (((3 / 10 : ℝ) : ℂ) * z))
    linarith
  exact ⟨hv, hdeg, hre, spectralPhase_integral_constraint hv,
    jostPoly_log_contour_constraint hv, jostPoly_complexLog_contour_constraint hv hre,
    (coulomb_continuum_charge_neutrality hv).2, coulomb_continuum_energy_eq hv⟩

/-- Joint non-vacuity witness on `degreeThreeCounterexamplePotential` ($J = 2$, $\deg \hat{F} = 3$):
verifies admissibility, degree $3$, $\mathrm{Re}\,\hat{F}(z) > 0$ on $|z| = 1$, Eq. (4.1),
Eq. (4.2), and Eq. (4.30). -/
theorem witness_degreeThree_spectral_jost_coulomb :
    let v := degreeThreeCounterexamplePotential
    IsAdmissiblePotential v 2 ∧
      (jostPoly v 2).natDegree = 3 ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 < (Polynomial.aeval z (jostPoly v 2)).re) ∧
      ((∫ lam in (0 : ℝ)..4, spectralPhase v 2 lam * (lam - 2) / (lam * (lam - 4))) +
        (1 / Real.pi) * ∫ lam₁ in (0 : ℝ)..4,
          spectralPhase v 2 lam₁ * spectralPhaseDerivPV v 2 lam₁ = 0) ∧
      ((Real.log ((jostPoly v 2).eval 1) : ℂ) + (Real.log ((jostPoly v 2).eval (-1)) : ℂ) +
        jostContourTerm v 2 = 0) ∧
      (Complex.log (((jostPoly v 2).eval 1 : ℝ) : ℂ) +
        Complex.log (((jostPoly v 2).eval (-1) : ℝ) : ℂ) +
        (∮ z in C(0, 1), Complex.log (Polynomial.aeval z⁻¹ (jostPoly v 2)) *
          (Polynomial.aeval z (Polynomial.derivative (jostPoly v 2)) /
            Polynomial.aeval z (jostPoly v 2))) / (2 * Real.pi * Complex.I) = 0) ∧
      (-(1 / 2 : ℝ) * (∫ lam₁ in (0 : ℝ)..4, coulombChargeDensity v 2 lam₁ *
          ∫ lam₂ in (0 : ℝ)..4, coulombChargeDensity v 2 lam₂ * Real.log |lam₁ - lam₂|) -
        (∫ lam in (0 : ℝ)..4, coulombChargeDensity v 2 lam *
          ((-1 / 2 : ℝ) * Real.log lam + (-1 / 2 : ℝ) * Real.log (4 - lam))) -
        (-1 / 2 : ℝ) * (-1 / 2 : ℝ) * Real.log 4 = -(Real.log 2 / 2)) := by
  dsimp only
  obtain ⟨hv, hdeg, _⟩ := isAdmissiblePotential_degreeThreeCounterexample
  have hre : ∀ z : ℂ, ‖z‖ = 1 →
      0 < (Polynomial.aeval z (jostPoly degreeThreeCounterexamplePotential 2)).re := fun z hz ↦ by
    rw [jostPoly_degreeThreeCounterexamplePotential]
    simp only [map_add, map_one, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Complex.coe_algebraMap, Complex.add_re, Complex.one_re]
    have hnorm : ‖((1 / 4 : ℝ) : ℂ) * z * (z ^ 2 + 1)‖ ≤ 1 / 2 := by
      calc ‖((1 / 4 : ℝ) : ℂ) * z * (z ^ 2 + 1)‖
          = (1 / 4 : ℝ) * ‖z‖ * ‖z ^ 2 + 1‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
        _ ≤ (1 / 4 : ℝ) * ‖z‖ * (‖z‖ ^ 2 + 1) := by
              gcongr; exact (norm_add_le _ _).trans (by rw [norm_pow, norm_one])
        _ = 1 / 2 := by rw [hz]; norm_num
    have hle := neg_le_of_abs_le (Complex.abs_re_le_norm (((1 / 4 : ℝ) : ℂ) * z * (z ^ 2 + 1)))
    linarith
  exact ⟨hv, hdeg, hre, spectralPhase_integral_constraint hv,
    jostPoly_log_contour_constraint hv, jostPoly_complexLog_contour_constraint hv hre,
    coulomb_continuum_energy_eq hv⟩

/-- Concrete failure witness showing necessity of `HasNoBoundStates`: for
`singleSitePotential (-2)` at $J = 1$, compact support holds, $\hat{F}(1) = -1 < 0$,
`¬ HasNoBoundStates`, and `halfLineSchrodingerOp` possesses a non-zero $\ell^2(\mathbb{N})$ bound
state with eigenvalue $\lambda = -1/2 < 0$. -/
theorem witness_singleSite_neg_two_boundState_failure :
    let v := singleSitePotential (-2)
    HasCompactSupportAt v 1 ∧
      (jostPoly v 1).eval 1 = -1 ∧
      ¬ HasNoBoundStates v 1 ∧
      (∃ (hv : HasCompactSupportAt v 1) (ψ : lp (fun _ : ℕ ↦ ℂ) 2),
        ψ ≠ 0 ∧
        halfLineSchrodingerOp (potentialToLp v 1 hv) ψ = dispersion (1 / 2 : ℂ) • ψ ∧
        (dispersion (1 / 2 : ℂ)).re < 0) := by
  dsimp only
  have hv : HasCompactSupportAt (singleSitePotential (-2)) 1 := by
    rw [hasCompactSupportAt_iff]
    intro j hj
    rw [singleSitePotential_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  have heval1 : (jostPoly (singleSitePotential (-2)) 1).eval 1 = -1 := by
    rw [jostPoly_singleSitePotential]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_one]
    norm_num
  have hroot : Polynomial.aeval (1 / 2 : ℂ) (jostPoly (singleSitePotential (-2)) 1) = 0 := by
    rw [jostPoly_singleSitePotential]
    simp only [map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Complex.coe_algebraMap]
    norm_num
  have hnorm0 : 0 < ‖(1 / 2 : ℂ)‖ := by norm_num
  have hnorm1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hfail : ¬ HasNoBoundStates (singleSitePotential (-2)) 1 := by
    rw [hasNoBoundStates_iff]
    intro hno
    exact hno (1 / 2 : ℂ) hnorm1 hroot
  obtain ⟨ψ, hψne, heig, _, _, _⟩ :=
    exists_boundState_of_aeval_jostPoly_eq_zero hv hnorm0 hnorm1 hroot
  have hlam : (dispersion (1 / 2 : ℂ)).re < 0 := by
    rw [dispersion_def]
    norm_num
  exact ⟨hv, heval1, hfail, hv, ψ, hψne, heig, hlam⟩

private lemma scatteringPhase_singleSite_threeTenths_neg {k : ℝ}
    (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    scatteringPhase (singleSitePotential (3 / 10)) 1 k < 0 := by
  let v := singleSitePotential (3 / 10)
  have hv := isAdmissiblePotential_singleSitePotential_witness
  have hdeg : (jostPoly v 1).natDegree = 1 := by
    rw [jostPoly_singleSitePotential]; compute_degree!
  have hderiv_lb : ∀ p : ℝ, -(1 / 2 : ℝ) ≤ deriv (scatteringPhase v 1) p := fun p ↦ by
    have h := neg_half_natDegree_le_deriv_scatteringPhase hv p
    change -(((jostPoly v 1).natDegree : ℝ) / 2) ≤ deriv (scatteringPhase v 1) p at h
    rw [hdeg] at h; push_cast at h; linarith
  have hη_diff : Differentiable ℝ (scatteringPhase v 1) :=
    (contDiff_scatteringPhase hv).differentiable (by simp)
  have hgt_neg_pi : -Real.pi < scatteringPhase v 1 k := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (scatteringPhase v 1)
      (deriv (scatteringPhase v 1)) hk.1 hη_diff.continuous.continuousOn
      (fun x _ ↦ (hη_diff x).hasDerivAt)
    rw [scatteringPhase_zero hv, sub_zero, sub_zero, eq_div_iff hk.1.ne'] at hc
    have hlb := hderiv_lb c
    have hk_lt := hk.2
    nlinarith [hk.1]
  have hlt_pi : scatteringPhase v 1 k < Real.pi := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (scatteringPhase v 1)
      (deriv (scatteringPhase v 1)) hk.2 hη_diff.continuous.continuousOn
      (fun x _ ↦ (hη_diff x).hasDerivAt)
    rw [scatteringPhase_pi hv, zero_sub, eq_div_iff (sub_pos.mpr hk.2).ne'] at hc
    have hlb := hderiv_lb c
    have hk_gt := hk.1
    nlinarith [sub_pos.mpr hk.2]
  have hsin_neg : Real.sin (scatteringPhase v 1 k) < 0 := by
    have hexp := exp_scatteringLogAmp_sub_I_mul_scatteringPhase hv k
    rw [jostFun_apply, jostPoly_singleSitePotential] at hexp
    have him := congrArg Complex.im hexp
    have hsplit : (scatteringLogAmp v 1 k : ℂ) - Complex.I * (scatteringPhase v 1 k : ℂ) =
        (scatteringLogAmp v 1 k : ℂ) + ((-scatteringPhase v 1 k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hexp_k : Complex.exp (Complex.I * (k : ℂ)) =
        (Real.cos k : ℂ) + (Real.sin k : ℂ) * Complex.I := by
      simpa [mul_comm, Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.exp_add_mul_I (0 : ℝ) k
    rw [hsplit, Complex.exp_add_mul_I, hexp_k] at him
    simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Complex.coe_algebraMap, Real.sin_neg] at him
    have him' : -(Real.exp (scatteringLogAmp v 1 k) * Real.sin (scatteringPhase v 1 k)) =
        (3 / 10 : ℝ) * Real.sin k := by
      simpa [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_re, Complex.sin_ofReal_re] using him
    have hsin_k : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
    have hexp_pos : 0 < Real.exp (scatteringLogAmp v 1 k) := Real.exp_pos _
    nlinarith
  by_contra hge
  push Not at hge
  exact not_le_of_gt hsin_neg (Real.sin_nonneg_of_nonneg_of_le_pi hge hlt_pi.le)

/-- Counterexample witnessing the denominator typo $4 - \omega(k_{2m})$ in Eq. (4.26): on
`singleSitePotential (3 / 10)` ($J = 1$), evaluating the misprinted integral
$-\frac{1}{2\pi}\int_0^\pi \frac{\omega'(k)\eta(k)}{4 - \omega(k_{2m})}\,\mathrm{d}k$ at
$m = M$ diverges to $+\infty$ as $M \to \infty$ (and therefore differs from $\frac{I(4)}{2\pi}$
for sufficiently large $M$, hence for some $M \ge 1$), whereas the corrected integral with
$4 - \omega(k)$ equals $\frac{I(4)}{2\pi}$. -/
theorem sma_misprinted_denominator_counterexample :
    let v := singleSitePotential (3 / 10)
    IsAdmissiblePotential v 1 ∧
      Tendsto (fun M : ℕ ↦ -(1 / (2 * Real.pi)) * ∫ k in (0 : ℝ)..Real.pi,
        (deriv realDispersion k * scatteringPhase v 1 k) /
          (4 - realDispersion (unperturbedMomentum (2 * M) (2 * M)))) atTop atTop ∧
      (∃ M : ℕ, 1 ≤ M ∧
        -(1 / (2 * Real.pi)) * ∫ k in (0 : ℝ)..Real.pi,
          (deriv realDispersion k * scatteringPhase v 1 k) /
            (4 - realDispersion (unperturbedMomentum (2 * M) (2 * M))) ≠
          spectralPV v 1 4 / (2 * Real.pi)) := by
  dsimp only
  have hv := isAdmissiblePotential_singleSitePotential_witness
  have hint_neg : ∫ k in (0 : ℝ)..Real.pi,
      deriv realDispersion k * scatteringPhase (singleSitePotential (3 / 10)) 1 k < 0 := by
    have hcont : Continuous (fun k : ℝ ↦
        deriv realDispersion k * scatteringPhase (singleSitePotential (3 / 10)) 1 k) := by
      have hd : deriv realDispersion = fun k : ℝ ↦ 2 * Real.sin k := funext deriv_realDispersion
      rw [hd]
      exact (continuous_const.mul Real.continuous_sin).mul (contDiff_scatteringPhase hv).continuous
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g := fun _ ↦ (0 : ℝ)) Real.pi_pos hcont.continuousOn continuousOn_const
      (fun k hk ↦ by
        rw [deriv_realDispersion]
        rcases eq_or_lt_of_le hk.2 with rfl | hlt_pi
        · simp
        · exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hk.1.le hlt_pi.le))
            (scatteringPhase_singleSite_threeTenths_neg ⟨hk.1, hlt_pi⟩).le)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
        rw [deriv_realDispersion, Real.sin_pi_div_two]
        have hneg := scatteringPhase_singleSite_threeTenths_neg (k := Real.pi / 2)
          ⟨by linarith [Real.pi_pos], half_lt_self Real.pi_pos⟩
        linarith⟩
    simpa only [intervalIntegral.integral_zero] using hlt
  set C₀ : ℝ := -(1 / (2 * Real.pi)) * ∫ k in (0 : ℝ)..Real.pi,
    deriv realDispersion k * scatteringPhase (singleSitePotential (3 / 10)) 1 k
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity)) hint_neg
  have hden_pos : ∀ M : ℕ, 0 < 4 - realDispersion (unperturbedMomentum (2 * M) (2 * M)) := by
    intro M
    have hlt_pi : unperturbedMomentum (2 * M) (2 * M) < Real.pi := by
      rw [unperturbedMomentum_def]
      have hden : 0 < 2 * (M : ℝ) + 1 := by positivity
      push_cast; rw [div_lt_iff₀ hden]
      have hcast : (2 * (M : ℝ)) < 2 * (M : ℝ) + 1 := by linarith
      nlinarith [Real.pi_pos]
    have hmem : unperturbedMomentum (2 * M) (2 * M) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by rw [unperturbedMomentum_def]; positivity, hlt_pi.le⟩
    rw [← realDispersion_pi]
    exact sub_pos.mpr (strictMonoOn_realDispersion hmem ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi)
  have hden_lim : Tendsto (fun M : ℕ ↦ 4 - realDispersion (unperturbedMomentum (2 * M) (2 * M)))
      atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall hden_pos)
    have hmom : Tendsto (fun M : ℕ ↦ unperturbedMomentum (2 * M) (2 * M)) atTop (𝓝 Real.pi) := by
      have hrew : (fun M : ℕ ↦ unperturbedMomentum (2 * M) (2 * M)) =
          (fun M : ℕ ↦ Real.pi - Real.pi / (2 * (M : ℝ) + 1)) := by
        ext M; rw [unperturbedMomentum_def]
        have hden : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hden]; ring
      rw [hrew]
      simpa only [sub_zero] using (tendsto_const_nhds (x := Real.pi)).sub
        ((tendsto_const_nhds (x := Real.pi)).div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop
            (two_pos : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds))
    simpa only [Function.comp_def, realDispersion_pi, sub_self] using
      (tendsto_const_nhds (x := (4 : ℝ))).sub
        (continuous_realDispersion.continuousAt.tendsto.comp hmom)
  have ht_top : Tendsto (fun M : ℕ ↦ -(1 / (2 * Real.pi)) * ∫ k in (0 : ℝ)..Real.pi,
      (deriv realDispersion k * scatteringPhase (singleSitePotential (3 / 10)) 1 k) /
        (4 - realDispersion (unperturbedMomentum (2 * M) (2 * M)))) atTop atTop := by
    have hrew : (fun M : ℕ ↦ -(1 / (2 * Real.pi)) * ∫ k in (0 : ℝ)..Real.pi,
        (deriv realDispersion k * scatteringPhase (singleSitePotential (3 / 10)) 1 k) /
          (4 - realDispersion (unperturbedMomentum (2 * M) (2 * M)))) =
        (fun M : ℕ ↦ C₀ * (4 - realDispersion (unperturbedMomentum (2 * M) (2 * M)))⁻¹) := by
      ext M; rw [intervalIntegral.integral_div]; dsimp only [C₀]; ring
    rw [hrew]
    exact (tendsto_inv_nhdsGT_zero.comp hden_lim).const_mul_atTop hC₀_pos
  refine ⟨hv, ht_top, ?_⟩
  by_contra h_all
  push Not at h_all
  have hconst : Tendsto (fun M : ℕ ↦ -(1 / (2 * Real.pi)) * ∫ k in (0 : ℝ)..Real.pi,
      (deriv realDispersion k * scatteringPhase (singleSitePotential (3 / 10)) 1 k) /
        (4 - realDispersion (unperturbedMomentum (2 * M) (2 * M))))
      atTop (𝓝 (spectralPV (singleSitePotential (3 / 10)) 1 4 / (2 * Real.pi))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact (h_all M hM).symm
  exact not_tendsto_nhds_of_tendsto_atTop ht_top _ hconst

/-- Counterexample witnessing the support-interval typo $(0, \lambda)$ in the prose after
Eq. (4.30): on `singleSitePotential (3 / 10)` ($J = 1$), integrating the continuum charge
density $\rho(\lambda')$ over $(0, 2)$ ($\lambda = 2 \in (0, 4)$) gives
$\frac{2}{\pi}\eta(\pi/2) < 0$, violating charge neutrality, whereas on $(0, 4)$ the total
charge $\int_0^4 \rho(\lambda')\,\mathrm{d}\lambda' = 0$. -/
theorem coulomb_continuum_energy_support_interval_counterexample :
    let v := singleSitePotential (3 / 10)
    IsAdmissiblePotential v 1 ∧
      ∫ lam in (0 : ℝ)..2, coulombChargeDensity v 1 lam =
        (2 / Real.pi) * scatteringPhase v 1 (Real.pi / 2) ∧
      ∫ lam in (0 : ℝ)..2, coulombChargeDensity v 1 lam ≠ 0 ∧
      ∫ lam in (0 : ℝ)..4, coulombChargeDensity v 1 lam = 0 := by
  dsimp only
  have hv := isAdmissiblePotential_singleSitePotential_witness
  have hpi2 : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcov : ∫ lam in (0 : ℝ)..2, coulombChargeDensity (singleSitePotential (3 / 10)) 1 lam =
      ∫ q in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sin q) * coulombChargeDensity (singleSitePotential (3 / 10)) 1
          (realDispersion q) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le hpi2.1.le,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    have h := integral_Icc_deriv_smul_of_deriv_nonneg
      (f := realDispersion) (f' := fun q ↦ 2 * Real.sin q)
      (g := coulombChargeDensity (singleSitePotential (3 / 10)) 1) (a := 0) (b := Real.pi / 2)
      continuous_realDispersion.continuousOn (fun q _ ↦ hasDerivAt_realDispersion q)
      (fun q hq ↦ by linarith [Real.sin_pos_of_pos_of_lt_pi hq.1 (hq.2.trans hpi2.2)]) hpi2.1.le
    have hωpi2 : realDispersion (Real.pi / 2) = 2 := by
      rw [realDispersion_def, Real.cos_pi_div_two]; ring
    rw [realDispersion_zero, hωpi2] at h
    simpa only [smul_eq_mul] using h.symm
  have hη' : Continuous (deriv (scatteringPhase (singleSitePotential (3 / 10)) 1)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2).continuous
  have hcongr : ∫ q in (0 : ℝ)..(Real.pi / 2),
      (2 * Real.sin q) * coulombChargeDensity (singleSitePotential (3 / 10)) 1
        (realDispersion q) =
      (2 / Real.pi) * ∫ q in (0 : ℝ)..(Real.pi / 2),
        deriv (scatteringPhase (singleSitePotential (3 / 10)) 1) q := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hpi2.1.le, intervalIntegral.integral_of_le hpi2.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq ↦ ?_
    rw [coulombChargeDensity_def,
      ← deriv_spectralPhase_realDispersion hv ⟨hq.1, hq.2.trans hpi2.2⟩]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q _ ↦ ((contDiff_scatteringPhase hv).differentiable (by simp) q).hasDerivAt)
    (hη'.intervalIntegrable 0 (Real.pi / 2))
  have heval : ∫ lam in (0 : ℝ)..2, coulombChargeDensity (singleSitePotential (3 / 10)) 1 lam =
      (2 / Real.pi) * scatteringPhase (singleSitePotential (3 / 10)) 1 (Real.pi / 2) := by
    rw [hcov, hcongr, hFTC, scatteringPhase_zero hv, sub_zero]
  have hneg : (2 / Real.pi) * scatteringPhase (singleSitePotential (3 / 10)) 1 (Real.pi / 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (scatteringPhase_singleSite_threeTenths_neg hpi2)
  exact ⟨hv, heval, heval ▸ hneg.ne, (coulomb_continuum_charge_neutrality hv).2⟩

end Papers.arxiv_1404_4325
