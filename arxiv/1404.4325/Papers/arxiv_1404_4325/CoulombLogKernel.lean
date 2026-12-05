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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1404_4325.LargeMAsymptotics

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuum Coulomb Charge Density and Logarithmic Kernel Potential

Definition of the effective continuum Coulomb charge density
$\rho(\lambda) = \frac{2}{\pi}\delta'(\lambda)$ on $(0, 4)$, proof of total charge neutrality
$\int_0^4 \rho(\lambda)\,\mathrm{d}\lambda = 0$, and evaluation of the logarithmic Coulomb
potential $\int_0^4 \rho(\lambda_2)\ln|\omega(k) - \lambda_2|\,\mathrm{d}\lambda_2 = 2\sigma(k)$
for $k \in (0, \pi)$, under standard Lean axioms.

## Main declarations

- `coulombChargeDensity`, `coulombChargeDensity_def`: continuum charge density
  $\rho(\lambda) = \frac{2}{\pi}\delta'(\lambda)$.
- `coulomb_continuum_charge_neutrality`: integrability of $\rho$ on $[0, 4]$ and
  $\int_0^4 \rho(\lambda)\,\mathrm{d}\lambda = 0$.
- `integral_coulombChargeDensity_mul_log_sub`: integrability and exact potential evaluation
  $\int_0^4 \rho(\lambda_2)\ln|\omega(k) - \lambda_2|\,\mathrm{d}\lambda_2 = 2\sigma(k)$ for
  $k \in (0, \pi)$.

## Source correspondence

Corresponds to Section 4 (lines 613–627) of `main.tex`
(`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Papers.arxiv_1404_4325

/-- Effective continuum Coulomb charge density $\rho(\lambda) = \frac{2}{\pi}\delta'(\lambda)$ on
$(0, 4)$. -/
def coulombChargeDensity (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) : ℝ :=
  (2 / Real.pi) * deriv (spectralPhase v J) lam

/-- Definitional formula for `coulombChargeDensity`. -/
theorem coulombChargeDensity_def (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) :
    coulombChargeDensity v J lam = (2 / Real.pi) * deriv (spectralPhase v J) lam := by rfl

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

/-- Charge neutrality of the continuum Coulomb density: $\rho$ is integrable on $[0, 4]$ and
$\int_0^4 \rho(\lambda)\,\mathrm{d}\lambda = 0$. -/
theorem coulomb_continuum_charge_neutrality {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    IntervalIntegrable (coulombChargeDensity v J) volume 0 4 ∧
      ∫ lam in (0 : ℝ)..4, coulombChargeDensity v J lam = 0 := by
  have hη' : Continuous (deriv (scatteringPhase v J)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2).continuous
  have hi_base : IntervalIntegrable (fun q ↦ (2 / Real.pi) * deriv (scatteringPhase v J) q)
      volume 0 Real.pi :=
    (continuous_const.mul hη').intervalIntegrable 0 Real.pi
  have hi_q : IntervalIntegrable
      (fun q ↦ (2 * Real.sin q) * coulombChargeDensity v J (realDispersion q))
      volume 0 Real.pi := by
    refine intervalIntegrable_congr_Ioo hi_base fun q hq ↦ ?_
    rw [coulombChargeDensity_def, ← deriv_spectralPhase_realDispersion hv hq]; ring
  refine ⟨(intervalIntegrable_comp_realDispersion_iff (coulombChargeDensity v J)).mpr hi_q, ?_⟩
  rw [integral_realDispersion_change]
  have hcongr : ∫ q in (0 : ℝ)..Real.pi,
      (2 * Real.sin q) * coulombChargeDensity v J (realDispersion q) =
      (2 / Real.pi) * ∫ q in (0 : ℝ)..Real.pi, deriv (scatteringPhase v J) q := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
    rw [coulombChargeDensity_def, ← deriv_spectralPhase_realDispersion hv hq]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q _ ↦ ((contDiff_scatteringPhase hv).differentiable (by simp) q).hasDerivAt)
    (hη'.intervalIntegrable 0 Real.pi)
  rw [hcongr, hFTC, scatteringPhase_pi hv, scatteringPhase_zero hv, sub_self, mul_zero]

private lemma intervalIntegrable_abs_sub_log (k : ℝ) :
    IntervalIntegrable (fun q : ℝ ↦ Real.log |q - k|) volume 0 Real.pi := by
  have hi1 : IntervalIntegrable (fun q : ℝ ↦ Real.log |q - k|) volume 0 k := by
    have hlog : IntervalIntegrable Real.log volume (k - 0) (k - k) :=
      intervalIntegral.intervalIntegrable_log'
    have hi_sub : IntervalIntegrable (fun q : ℝ ↦ Real.log (k - q)) volume 0 k := by
      simpa only [sub_zero, sub_self] using (hlog.comp_sub_left k)
    exact hi_sub.congr fun q _ ↦ by rw [abs_sub_comm, Real.log_abs]
  have hi2 : IntervalIntegrable (fun q : ℝ ↦ Real.log |q - k|) volume k Real.pi := by
    have hlog : IntervalIntegrable Real.log volume 0 (Real.pi - k) :=
      intervalIntegral.intervalIntegrable_log'
    have hi_sub : IntervalIntegrable (fun q : ℝ ↦ Real.log (q - k)) volume k Real.pi := by
      simpa only [zero_add, sub_add_cancel] using (hlog.comp_sub_right k)
    exact hi_sub.congr fun q _ ↦ by rw [Real.log_abs]
  exact hi1.trans hi2

private lemma intervalIntegrable_deriv_scatteringPhase_mul_log_sub {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    IntervalIntegrable (fun q ↦ deriv (scatteringPhase v J) q *
      Real.log |realDispersion q - realDispersion k|) volume 0 Real.pi := by
  let g : ℝ → ℝ := fun q ↦ dslope realDispersion k q
  have hg_cont : Continuous g :=
    (contDiff_dslope_of_contDiff contDiff_realDispersion).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hg_pos : ∀ q ∈ Set.Icc (0 : ℝ) Real.pi, 0 < g q := fun q hq ↦ by
    dsimp only [g]
    rcases lt_trichotomy q k with hlt | rfl | hgt
    · rw [dslope_of_ne _ hlt.ne, slope_def_field]
      exact div_pos_of_neg_of_neg
        (sub_neg.mpr (strictMonoOn_realDispersion hq ⟨hk.1.le, hk.2.le⟩ hlt))
        (sub_neg.mpr hlt)
    · rw [dslope_same, deriv_realDispersion]
      exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2)
    · rw [dslope_of_ne _ hgt.ne', slope_def_field]
      exact div_pos
        (sub_pos.mpr (strictMonoOn_realDispersion ⟨hk.1.le, hk.2.le⟩ hq hgt))
        (sub_pos.mpr hgt)
  have hlog_g : ContinuousOn (fun q ↦ Real.log (g q)) (Set.Icc 0 Real.pi) :=
    fun q hq ↦ (Real.continuousAt_log (hg_pos q hq).ne').comp_continuousWithinAt
      hg_cont.continuousWithinAt
  have hη' : Continuous (deriv (scatteringPhase v J)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2).continuous
  have hi_1 : IntervalIntegrable (fun q ↦ deriv (scatteringPhase v J) q * Real.log |q - k|)
      volume 0 Real.pi :=
    (intervalIntegrable_abs_sub_log k).continuousOn_mul hη'.continuousOn
  have hi_2 : IntervalIntegrable (fun q ↦ deriv (scatteringPhase v J) q * Real.log (g q))
      volume 0 Real.pi :=
    (hη'.continuousOn.mul hlog_g).intervalIntegrable_of_Icc Real.pi_pos.le
  refine (hi_1.add hi_2).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  have hae : ∀ᵐ q : ℝ, q ≠ k := ae_iff.mpr (by simp)
  filter_upwards [hae] with q hne hq
  rw [Set.uIoc_of_le Real.pi_pos.le, Set.mem_Ioc] at hq
  have hqIcc : q ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hq.1.le, hq.2⟩
  have hprod : |realDispersion q - realDispersion k| = |q - k| * g q := by
    have hgq : realDispersion q - realDispersion k = (q - k) * g q := by
      dsimp only [g]; rw [dslope_of_ne _ hne, slope_def_field]
      field_simp [sub_ne_zero.mpr hne]
    rw [hgq, abs_mul, abs_of_pos (hg_pos q hqIcc)]
  rw [hprod, Real.log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr hne)) (hg_pos q hqIcc).ne']
  ring

private lemma tendsto_cutoff_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 Real.pi) (k : ℝ) (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Tendsto (fun ε : ℝ ↦
        ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k| then f q else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ q in (0 : ℝ)..Real.pi, f q)) := by
  have hEq : ∀ ε : ℝ, (∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |realDispersion q - realDispersion k| then f q else 0) =
      ∫ q in Set.Ioc 0 Real.pi, (if ε ≤ |realDispersion q - realDispersion k| then f q else 0) :=
    fun ε ↦ intervalIntegral.integral_of_le Real.pi_pos.le
  simp_rw [hEq, intervalIntegral.integral_of_le Real.pi_pos.le]
  have hfI : IntegrableOn f (Set.Ioc 0 Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hf
  have hnull : ∀ᵐ q : ℝ ∂(volume.restrict (Set.Ioc 0 Real.pi)),
      realDispersion q ≠ realDispersion k := by
    have hae : ∀ᵐ q : ℝ ∂(volume.restrict (Set.Ioc 0 Real.pi)), q ≠ k :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with q hq hqk
    rcases lt_or_gt_of_ne hqk with hlt | hgt
    · exact (strictMonoOn_realDispersion ⟨hq.1.le, hq.2⟩ ⟨hk.1.le, hk.2.le⟩ hlt).ne
    · exact (strictMonoOn_realDispersion ⟨hk.1.le, hk.2.le⟩ ⟨hq.1.le, hq.2⟩ hgt).ne'
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖f q‖) ?_ ?_
    hfI.norm ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    have hm : MeasurableSet {q : ℝ | ε ≤ |realDispersion q - realDispersion k|} :=
      measurableSet_le measurable_const
        ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable)
    rw [show (fun q : ℝ ↦ if ε ≤ |realDispersion q - realDispersion k| then f q else 0) =
        {q : ℝ | ε ≤ |realDispersion q - realDispersion k|}.indicator f from
      (funext fun q ↦ by by_cases h : ε ≤ |realDispersion q - realDispersion k| <;> simp [h])]
    exact hfI.aestronglyMeasurable.indicator hm
  · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun q ↦ ?_
    by_cases h : ε ≤ |realDispersion q - realDispersion k| <;> simp [h]
  · refine hnull.mono fun q hq ↦ ?_
    have hpos : 0 < |realDispersion q - realDispersion k| := abs_pos.mpr (sub_ne_zero.mpr hq)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    simp [hε.2.le]

/-- Integrability and exact evaluation of the inner logarithmic Coulomb potential on $(0, 4)$:
for every $k \in (0, \pi)$, $\int_0^4 \rho(\lambda_2)\ln|\omega(k) - \lambda_2|\,\mathrm{d}\lambda_2
= 2\sigma(k)$. -/
theorem integral_coulombChargeDensity_mul_log_sub {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    IntervalIntegrable
        (fun lam₂ ↦ coulombChargeDensity v J lam₂ * Real.log |realDispersion k - lam₂|)
        volume 0 4 ∧
      ∫ lam₂ in (0 : ℝ)..4,
          coulombChargeDensity v J lam₂ * Real.log |realDispersion k - lam₂| =
        2 * scatteringLogAmp v J k := by
  have hi_q_base : IntervalIntegrable (fun q ↦ (2 / Real.pi) *
      (deriv (scatteringPhase v J) q * Real.log |realDispersion q - realDispersion k|))
      volume 0 Real.pi :=
    (intervalIntegrable_deriv_scatteringPhase_mul_log_sub hv hk).const_mul (2 / Real.pi)
  have hi_q : IntervalIntegrable (fun q ↦ (2 * Real.sin q) *
      (coulombChargeDensity v J (realDispersion q) *
        Real.log |realDispersion k - realDispersion q|)) volume 0 Real.pi := by
    refine intervalIntegrable_congr_Ioo hi_q_base fun q hq ↦ ?_
    rw [coulombChargeDensity_def, abs_sub_comm, ← deriv_spectralPhase_realDispersion hv hq]; ring
  have hi_lam := (intervalIntegrable_comp_realDispersion_iff
    (fun lam₂ ↦ coulombChargeDensity v J lam₂ * Real.log |realDispersion k - lam₂|)).mpr hi_q
  refine ⟨hi_lam, ?_⟩
  rw [integral_realDispersion_change]
  have hcongr : ∫ q in (0 : ℝ)..Real.pi, (2 * Real.sin q) *
      (coulombChargeDensity v J (realDispersion q) *
        Real.log |realDispersion k - realDispersion q|) =
      (2 / Real.pi) * ∫ q in (0 : ℝ)..Real.pi,
        deriv (scatteringPhase v J) q * Real.log |realDispersion q - realDispersion k| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
    rw [coulombChargeDensity_def, abs_sub_comm, ← deriv_spectralPhase_realDispersion hv hq]; ring
  rw [hcongr]
  have hω_pos : 0 < realDispersion k := by
    rw [← realDispersion_zero]
    exact strictMonoOn_realDispersion ⟨le_rfl, Real.pi_pos.le⟩ ⟨hk.1.le, hk.2.le⟩ hk.1
  have hω_lt4 : realDispersion k < 4 := by
    rw [← realDispersion_pi]
    exact strictMonoOn_realDispersion ⟨hk.1.le, hk.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hk.2
  let ε₀ : ℝ := min (realDispersion k) (4 - realDispersion k)
  have hε₀ : 0 < ε₀ := lt_min hω_pos (sub_pos.mpr hω_lt4)
  let a : ℝ → ℝ := fun ε ↦ Real.arccos (Real.cos k + ε / 2)
  let b : ℝ → ℝ := fun ε ↦ Real.arccos (Real.cos k - ε / 2)
  have hLHS_lim := tendsto_cutoff_intervalIntegrable
    (intervalIntegrable_deriv_scatteringPhase_mul_log_sub hv hk) k hk
  have hPV := (hasSymmetricCauchyPV_def (spectralPhase v J) 0 4 (realDispersion k)
    (spectralPV v J (realDispersion k))).mp
    (spectralPV_realDispersion_eq hv ⟨hk.1.le, hk.2.le⟩ ▸
      hasSymmetricCauchyPV_spectralPhase_realDispersion hv ⟨hk.1.le, hk.2.le⟩)
  rw [spectralPV_realDispersion_eq_neg_pi_mul_scatteringLogAmp hv k] at hPV
  have hbd_lim : Tendsto (fun ε : ℝ ↦ (scatteringPhase v J (a ε) - scatteringPhase v J (b ε)) *
      Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let D : ℝ → ℝ := fun ε ↦ scatteringPhase v J (a ε) - scatteringPhase v J (b ε)
    have hcos_gt : -1 < Real.cos k := by
      simpa only [Real.cos_pi] using Real.strictAntiOn_cos ⟨hk.1.le, hk.2.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hk.2
    have hcos_lt : Real.cos k < 1 := by
      simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hk.1.le, hk.2.le⟩ hk.1
    have harc_a : HasDerivAt a (-(1 / √(1 - Real.cos k ^ 2)) * (1 / 2 : ℝ)) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ ↦ Real.cos k + ε / 2) (1 / 2 : ℝ) 0 := by
        simpa using ((hasDerivAt_id 0).div_const 2).const_add (Real.cos k)
      have ha' := Real.hasDerivAt_arccos (x := Real.cos k + 0 / 2)
        (by simpa using hcos_gt.ne') (by simpa using hcos_lt.ne)
      simpa only [Function.comp_def, zero_div, add_zero] using ha'.comp 0 hlin
    have harc_b : HasDerivAt b (-(1 / √(1 - Real.cos k ^ 2)) * (-1 / 2 : ℝ)) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ ↦ Real.cos k - ε / 2) (-1 / 2 : ℝ) 0 := by
        refine (((hasDerivAt_id' 0).div_const 2).const_sub (Real.cos k)).congr_deriv (by ring)
      have hb' := Real.hasDerivAt_arccos (x := Real.cos k - 0 / 2)
        (by simpa using hcos_gt.ne') (by simpa using hcos_lt.ne)
      simpa only [Function.comp_def, zero_div, sub_zero] using hb'.comp 0 hlin
    have ha0 : a 0 = k := by
      dsimp only [a]; rw [zero_div, add_zero, Real.arccos_cos hk.1.le hk.2.le]
    have hb0 : b 0 = k := by
      dsimp only [b]; rw [zero_div, sub_zero, Real.arccos_cos hk.1.le hk.2.le]
    have hη_diff := ((contDiff_scatteringPhase hv).differentiable (by simp) k).hasDerivAt
    have hDa : HasDerivAt (fun ε ↦ scatteringPhase v J (a ε))
        (deriv (scatteringPhase v J) k * (-(1 / √(1 - Real.cos k ^ 2)) * (1 / 2))) 0 := by
      have h := (ha0 ▸ hη_diff).comp 0 harc_a
      rw [ha0] at h
      exact h
    have hDb : HasDerivAt (fun ε ↦ scatteringPhase v J (b ε))
        (deriv (scatteringPhase v J) k * (-(1 / √(1 - Real.cos k ^ 2)) * (-1 / 2))) 0 := by
      have h := (hb0 ▸ hη_diff).comp 0 harc_b
      rw [hb0] at h
      exact h
    obtain ⟨L, hDL⟩ : ∃ L : ℝ, HasDerivAt D L 0 := ⟨_, hDa.sub hDb⟩
    have hD0 : D 0 = 0 := by dsimp only [D]; rw [ha0, hb0, sub_self]
    have hslope : Tendsto (fun ε : ℝ ↦ D ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hDL).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ h ↦ ne_of_gt h)
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp only [zero_add, hD0, sub_zero, smul_eq_mul, div_eq_inv_mul]
    have hmul_log : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using
        (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hslope.mul hmul_log
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [D]
    field_simp [hε.ne']
  have hRHS_lim : Tendsto (fun ε : ℝ ↦
      (scatteringPhase v J (a ε) - scatteringPhase v J (b ε)) * Real.log ε -
        ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k| then
          (2 * Real.sin q * scatteringPhase v J q) / (realDispersion q - realDispersion k)
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * scatteringLogAmp v J k)) := by
    have hPV' : Tendsto (fun ε : ℝ ↦
        ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k| then
          (2 * Real.sin q * scatteringPhase v J q) / (realDispersion q - realDispersion k)
        else 0) (𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi * scatteringLogAmp v J k)) := by
      refine hPV.congr fun ε ↦ ?_
      rw [integral_realDispersion_change]
      refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
      by_cases hεq : ε ≤ |realDispersion q - realDispersion k|
      · simp only [hεq, ↓reduceIte, spectralPhase_realDispersion v J ⟨hq.1.le, hq.2.le⟩]; ring
      · simp [hεq]
    simpa only [zero_sub, neg_neg, neg_mul] using hbd_lim.sub hPV'
  have hEq_ev : (fun ε : ℝ ↦ ∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |realDispersion q - realDispersion k| then
          deriv (scatteringPhase v J) q * Real.log |realDispersion q - realDispersion k|
        else 0) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (scatteringPhase v J (a ε) - scatteringPhase v J (b ε)) * Real.log ε -
        ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k| then
          (2 * Real.sin q * scatteringPhase v J q) / (realDispersion q - realDispersion k)
        else 0) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε_pos, hε_lt⟩
    have hε1 : ε < realDispersion k := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε2 : ε < 4 - realDispersion k := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hcos_a : Real.cos k + ε / 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hgt : -1 < Real.cos k := by
        simpa only [Real.cos_pi] using Real.strictAntiOn_cos ⟨hk.1.le, hk.2.le⟩
          ⟨Real.pi_pos.le, le_rfl⟩ hk.2
      rw [realDispersion_def] at hε1
      exact ⟨by linarith, by linarith⟩
    have hcos_b : Real.cos k - ε / 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hlt : Real.cos k < 1 := by
        simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hk.1.le, hk.2.le⟩ hk.1
      rw [realDispersion_def] at hε2
      exact ⟨by linarith, by linarith⟩
    have ha_Icc : a ε ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hb_Icc : b ε ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hωa : realDispersion (a ε) = realDispersion k - ε := by
      rw [realDispersion_def, realDispersion_def, Real.cos_arccos hcos_a.1.le hcos_a.2.le]; ring
    have hωb : realDispersion (b ε) = realDispersion k + ε := by
      rw [realDispersion_def, realDispersion_def, Real.cos_arccos hcos_b.1.le hcos_b.2.le]; ring
    have ha_lt_k : a ε < k := by
      rw [show k = Real.arccos (Real.cos k) from (Real.arccos_cos hk.1.le hk.2.le).symm]
      exact Real.arccos_lt_arccos (Real.neg_one_le_cos k) (by linarith) hcos_a.2.le
    have hk_lt_b : k < b ε := by
      rw [show k = Real.arccos (Real.cos k) from (Real.arccos_cos hk.1.le hk.2.le).symm]
      exact Real.arccos_lt_arccos hcos_b.1.le (by linarith) (Real.cos_le_one k)
    have ha_lt_b : a ε < b ε := ha_lt_k.trans hk_lt_b
    have hη' : Continuous (deriv (scatteringPhase v J)) :=
      ((contDiff_infty_iff_deriv.mp (contDiff_scatteringPhase hv)).2).continuous
    have hpos_left : ∀ q ∈ Set.Icc (0 : ℝ) (a ε), 0 < realDispersion k - realDispersion q := by
      intro q hq
      rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
      · linarith
      · exact sub_pos.mpr (by
          linarith [strictMonoOn_realDispersion ⟨hq.1, hq.2.trans ha_Icc.2⟩ ha_Icc hq_lt])
    have hpos_right : ∀ q ∈ Set.Icc (b ε) Real.pi, 0 < realDispersion q - realDispersion k := by
      intro q hq
      rcases eq_or_lt_of_le hq.1 with rfl | hq_gt
      · linarith
      · exact sub_pos.mpr (by
          linarith [strictMonoOn_realDispersion hb_Icc ⟨hb_Icc.1.trans hq.1, hq.2⟩ hq_gt])
    have hi_sub1 : IntervalIntegrable (fun q ↦ deriv (scatteringPhase v J) q *
        Real.log (realDispersion k - realDispersion q)) volume 0 (a ε) := by
      refine (hη'.continuousOn.mul ?_).intervalIntegrable_of_Icc ha_Icc.1
      intro q hq
      have hcont : ContinuousWithinAt (fun x ↦ realDispersion k - realDispersion x)
          (Set.Icc 0 (a ε)) q :=
        continuousWithinAt_const.sub continuous_realDispersion.continuousWithinAt
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun x ↦ realDispersion k - realDispersion x) (g := Real.log)
        (Real.continuousAt_log (hpos_left q hq).ne') hcont
    have hi_sub2 : IntervalIntegrable (fun q ↦ deriv (scatteringPhase v J) q *
        Real.log (realDispersion q - realDispersion k)) volume (b ε) Real.pi := by
      refine (hη'.continuousOn.mul ?_).intervalIntegrable_of_Icc hb_Icc.2
      intro q hq
      have hcont : ContinuousWithinAt (fun x ↦ realDispersion x - realDispersion k)
          (Set.Icc (b ε) Real.pi) q :=
        continuous_realDispersion.continuousWithinAt.sub continuousWithinAt_const
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun x ↦ realDispersion x - realDispersion k) (g := Real.log)
        (Real.continuousAt_log (hpos_right q hq).ne') hcont
    have hi_pv1 : IntervalIntegrable
        (fun q ↦ (2 * Real.sin q * scatteringPhase v J q) / (realDispersion q - realDispersion k))
        volume 0 (a ε) := by
      refine ContinuousOn.intervalIntegrable_of_Icc ha_Icc.1 fun q hq ↦ ?_
      exact ((continuous_const.mul Real.continuous_sin).mul
        (contDiff_scatteringPhase hv).continuous).continuousWithinAt.div
        (continuous_realDispersion.continuousWithinAt.sub continuousWithinAt_const)
        (by linarith [hpos_left q hq])
    have hi_pv2 : IntervalIntegrable
        (fun q ↦ (2 * Real.sin q * scatteringPhase v J q) / (realDispersion q - realDispersion k))
        volume (b ε) Real.pi := by
      refine ContinuousOn.intervalIntegrable_of_Icc hb_Icc.2 fun q hq ↦ ?_
      exact ((continuous_const.mul Real.continuous_sin).mul
        (contDiff_scatteringPhase hv).continuous).continuousWithinAt.div
        (continuous_realDispersion.continuousWithinAt.sub continuousWithinAt_const)
        (hpos_right q hq).ne'
    have hIBP1 : ∫ q in (0 : ℝ)..(a ε), deriv (scatteringPhase v J) q *
        Real.log (realDispersion k - realDispersion q) =
        scatteringPhase v J (a ε) * Real.log ε -
          ∫ q in (0 : ℝ)..(a ε),
            (2 * Real.sin q * scatteringPhase v J q) / (realDispersion q - realDispersion k) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := scatteringPhase v J) (u' := deriv (scatteringPhase v J))
        (v := fun q ↦ Real.log (realDispersion k - realDispersion q))
        (v' := fun q ↦ (2 * Real.sin q) / (realDispersion q - realDispersion k))
        (fun q _ ↦ ((contDiff_scatteringPhase hv).differentiable (by simp) q).hasDerivAt)
        (fun q hq ↦ by
          rw [Set.uIcc_of_le ha_Icc.1] at hq
          have hpos := hpos_left q hq
          have hd_log := ((hasDerivAt_realDispersion q).const_sub (realDispersion k)).log
            hpos.ne'
          refine hd_log.congr_deriv ?_
          have hne := hpos.ne'
          have hne' : realDispersion q - realDispersion k ≠ 0 := by linarith
          field_simp [hne, hne']; ring)
        (hη'.intervalIntegrable 0 (a ε))
        (ContinuousOn.intervalIntegrable_of_Icc ha_Icc.1 fun q hq ↦
          (continuous_const.mul Real.continuous_sin).continuousWithinAt.div
            (continuous_realDispersion.continuousWithinAt.sub continuousWithinAt_const)
            (by linarith [hpos_left q hq]))
      rw [scatteringPhase_zero hv, zero_mul, sub_zero, hωa,
        show realDispersion k - (realDispersion k - ε) = ε by ring] at h
      have hswap : ∫ x in (0 : ℝ)..(a ε),
          deriv (scatteringPhase v J) x * Real.log (realDispersion k - realDispersion x) =
          scatteringPhase v J (a ε) * Real.log ε - ∫ x in (0 : ℝ)..(a ε),
            scatteringPhase v J x * ((2 * Real.sin x) / (realDispersion x - realDispersion k)) := by
        linarith
      rw [hswap]
      congr 1
      exact intervalIntegral.integral_congr fun q _ ↦ by ring
    have hIBP2 : ∫ q in (b ε)..Real.pi, deriv (scatteringPhase v J) q *
        Real.log (realDispersion q - realDispersion k) =
        -(scatteringPhase v J (b ε) * Real.log ε) -
          ∫ q in (b ε)..Real.pi,
            (2 * Real.sin q * scatteringPhase v J q) / (realDispersion q - realDispersion k) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := scatteringPhase v J) (u' := deriv (scatteringPhase v J))
        (v := fun q ↦ Real.log (realDispersion q - realDispersion k))
        (v' := fun q ↦ (2 * Real.sin q) / (realDispersion q - realDispersion k))
        (fun q _ ↦ ((contDiff_scatteringPhase hv).differentiable (by simp) q).hasDerivAt)
        (fun q hq ↦ by
          rw [Set.uIcc_of_le hb_Icc.2] at hq
          exact ((hasDerivAt_realDispersion q).sub_const (realDispersion k)).log
            (hpos_right q hq).ne')
        (hη'.intervalIntegrable (b ε) Real.pi)
        (ContinuousOn.intervalIntegrable_of_Icc hb_Icc.2 fun q hq ↦
          (continuous_const.mul Real.continuous_sin).continuousWithinAt.div
            (continuous_realDispersion.continuousWithinAt.sub continuousWithinAt_const)
            (hpos_right q hq).ne')
      rw [scatteringPhase_pi hv, zero_mul, zero_sub, hωb,
        show realDispersion k + ε - realDispersion k = ε by ring] at h
      have hswap : ∫ x in (b ε)..Real.pi,
          deriv (scatteringPhase v J) x * Real.log (realDispersion x - realDispersion k) =
          -(scatteringPhase v J (b ε) * Real.log ε) - ∫ x in (b ε)..Real.pi,
            scatteringPhase v J x * ((2 * Real.sin x) / (realDispersion x - realDispersion k)) := by
        linarith
      rw [hswap]
      congr 1
      exact intervalIntegral.integral_congr fun q _ ↦ by ring
    have hsplit_fun : ∀ (g : ℝ → ℝ) (hg_pos : IntervalIntegrable g volume 0 (a ε))
        (hg_neg : IntervalIntegrable g volume (b ε) Real.pi),
        (∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - realDispersion k| then g q else 0) =
          (∫ q in (0 : ℝ)..(a ε), g q) + (∫ q in (b ε)..Real.pi, g q) := by
      intro g hg_pos hg_neg
      let gc : ℝ → ℝ := fun q ↦ if ε ≤ |realDispersion q - realDispersion k| then g q else 0
      have hcut1 : ∀ q ∈ Set.Ioo (0 : ℝ) (a ε), ε ≤ |realDispersion q - realDispersion k| :=
        fun q hq ↦ by
          have hlt := strictMonoOn_realDispersion ⟨hq.1.le, hq.2.le.trans ha_Icc.2⟩ ha_Icc hq.2
          rw [hωa] at hlt; rw [abs_of_neg (by linarith)]; linarith
      have hcut2 : ∀ q ∈ Set.Ioo (a ε) (b ε), ¬(ε ≤ |realDispersion q - realDispersion k|) :=
        fun q hq ↦ by
          have h1 := strictMonoOn_realDispersion ha_Icc
            ⟨ha_Icc.1.trans hq.1.le, hq.2.le.trans hb_Icc.2⟩ hq.1
          have h2 := strictMonoOn_realDispersion
            ⟨ha_Icc.1.trans hq.1.le, hq.2.le.trans hb_Icc.2⟩ hb_Icc hq.2
          rw [hωa] at h1; rw [hωb] at h2
          rw [not_le, abs_lt]; exact ⟨by linarith, by linarith⟩
      have hcut3 : ∀ q ∈ Set.Ioo (b ε) Real.pi, ε ≤ |realDispersion q - realDispersion k| :=
        fun q hq ↦ by
          have hgt := strictMonoOn_realDispersion hb_Icc ⟨hb_Icc.1.trans hq.1.le, hq.2.le⟩ hq.1
          rw [hωb] at hgt; rw [abs_of_pos (by linarith)]; linarith
      have hc1 : IntervalIntegrable gc volume 0 (a ε) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_Icc.1,
          integrableOn_Ioc_iff_integrableOn_Ioo] at hg_pos ⊢
        exact hg_pos.congr_fun (fun q hq ↦ by simp [gc, hcut1 q hq]) measurableSet_Ioo
      have hc2 : IntervalIntegrable gc volume (a ε) (b ε) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt_b.le,
          integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (integrableOn_zero (μ := volume) (s := Set.Ioo (a ε) (b ε))).congr_fun
          (fun q hq ↦ by simp [gc, hcut2 q hq]) measurableSet_Ioo
      have hc3 : IntervalIntegrable gc volume (b ε) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_Icc.2,
          integrableOn_Ioc_iff_integrableOn_Ioo] at hg_neg ⊢
        exact hg_neg.congr_fun (fun q hq ↦ by simp [gc, hcut3 q hq]) measurableSet_Ioo
      have hcomb : ∫ q in (0 : ℝ)..Real.pi, gc q =
          (∫ q in (0 : ℝ)..(a ε), gc q) +
            ((∫ q in (a ε)..(b ε), gc q) + (∫ q in (b ε)..Real.pi, gc q)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals hc2 hc3,
          intervalIntegral.integral_add_adjacent_intervals hc1 (hc2.trans hc3)]
      have hint1 : ∫ q in (0 : ℝ)..(a ε), gc q = ∫ q in (0 : ℝ)..(a ε), g q := by
        rw [intervalIntegral.integral_of_le ha_Icc.1, intervalIntegral.integral_of_le ha_Icc.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun q hq ↦ by simp [gc, hcut1 q hq]
      have hint2 : ∫ q in (a ε)..(b ε), gc q = 0 := by
        rw [intervalIntegral.integral_of_le ha_lt_b.le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ by simp [gc, hcut2 q hq]
      have hint3 : ∫ q in (b ε)..Real.pi, gc q = ∫ q in (b ε)..Real.pi, g q := by
        rw [intervalIntegral.integral_of_le hb_Icc.2, intervalIntegral.integral_of_le hb_Icc.2,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun q hq ↦ by simp [gc, hcut3 q hq]
      change ∫ q in (0 : ℝ)..Real.pi, gc q = _
      rw [hcomb, hint1, hint2, hint3, zero_add]
    have hsplitL := hsplit_fun (fun q ↦ deriv (scatteringPhase v J) q *
        Real.log |realDispersion q - realDispersion k|)
      (hi_sub1.congr fun q hq ↦ by
        rw [Set.uIoc_of_le ha_Icc.1] at hq
        have hpos := hpos_left q ⟨hq.1.le, hq.2⟩
        rw [abs_of_neg (by linarith), neg_sub])
      (hi_sub2.congr fun q hq ↦ by
        rw [Set.uIoc_of_le hb_Icc.2] at hq
        have hpos := hpos_right q ⟨hq.1.le, hq.2⟩
        rw [abs_of_pos hpos])
    have hL1 : ∫ q in (0 : ℝ)..(a ε), deriv (scatteringPhase v J) q *
        Real.log |realDispersion q - realDispersion k| =
        ∫ q in (0 : ℝ)..(a ε), deriv (scatteringPhase v J) q *
          Real.log (realDispersion k - realDispersion q) := by
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [Set.uIcc_of_le ha_Icc.1] at hq
      have hpos := hpos_left q hq
      rw [abs_of_neg (by linarith), neg_sub]
    have hL2 : ∫ q in (b ε)..Real.pi, deriv (scatteringPhase v J) q *
        Real.log |realDispersion q - realDispersion k| =
        ∫ q in (b ε)..Real.pi, deriv (scatteringPhase v J) q *
          Real.log (realDispersion q - realDispersion k) := by
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [Set.uIcc_of_le hb_Icc.2] at hq
      rw [abs_of_pos (hpos_right q hq)]
    have hsplitR := hsplit_fun
      (fun q ↦ (2 * Real.sin q * scatteringPhase v J q) / (realDispersion q - realDispersion k))
      hi_pv1 hi_pv2
    rw [hsplitL, hL1, hL2, hIBP1, hIBP2, hsplitR]; ring
  have hEq_val := tendsto_nhds_unique (hLHS_lim.congr' hEq_ev) hRHS_lim
  rw [hEq_val]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

end Papers.arxiv_1404_4325
