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
public import Papers.arxiv_1404_4325.SpectralCauchyIdentity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spectral Derivative Principal Value and Contour Hilbert Transform

Smooth $\omega$-representation `phaseDerivOmega` of $\eta'(q)$, Cauchy principal value
`spectralPhaseDerivPV` of $\delta'(\lambda)$, contour-integral Hilbert identity
$2\sin k\,\mathcal{P}\!\int_0^4 \frac{\delta'(\lambda)}{\lambda - \omega(k)}\,\mathrm{d}\lambda
= -\pi \sigma'(k)$, and the change-of-variables equivalence
$\frac{1}{\pi^2}\int_0^4 \delta(\lambda_1)\,\mathcal{P}\!\int_0^4
\frac{\delta'(\lambda_2)}{\lambda_2 - \lambda_1}\,\mathrm{d}\lambda_2\,\mathrm{d}\lambda_1
= -\frac{1}{\pi}\int_0^\pi \eta(k)\,\sigma'(k)\,\mathrm{d}k$, proved under standard Lean axioms.

## Main declarations

- `phaseDerivOmega`, `phaseDerivOmega_def`, `contDiff_phaseDerivOmega`,
  `deriv_scatteringPhase_eq_phaseDerivOmega`: smooth $\omega$-representation of $\eta'(q)$.
- `spectralPhaseDerivPV`, `spectralPhaseDerivPV_def`, `hasSymmetricCauchyPV_deriv_spectralPhase`,
  `spectralPhaseDerivPV_realDispersion_eq`: Cauchy principal value of $\delta'(\lambda)$.
- `two_mul_sin_mul_spectralPhaseDerivPV_eq_neg_pi_mul_deriv_scatteringLogAmp`: contour identity
  linking `spectralPhaseDerivPV` to $\sigma'(k)$.
- `integral_spectralPhase_mul_deriv_PV_eq`: integral reduction to $\int_0^\pi \eta\sigma'$.

## Source correspondence

Corresponds to Section 4 (Eqs. (4.23)–(4.25), lines 558–584) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Papers.arxiv_1404_4325

private lemma null_realDispersion_ne {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ∀ᵐ (q : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)),
      realDispersion q ≠ realDispersion k := by
  have hae : ∀ᵐ (q : ℝ), q ≠ k := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with q hq hqk
  rcases lt_or_gt_of_ne hqk with hlt | hgt
  · exact (strictMonoOn_realDispersion ⟨hq.1.le, hq.2⟩ ⟨hk.1.le, hk.2.le⟩ hlt).ne
  · exact (strictMonoOn_realDispersion ⟨hk.1.le, hk.2.le⟩ ⟨hq.1.le, hq.2⟩ hgt).ne'

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ}
    (hfg : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi, f q = g q) :
    ∫ q in (0 : ℝ)..Real.pi, f q = ∫ q in (0 : ℝ)..Real.pi, g q := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

private lemma intervalIntegrable_cutoff_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (c ε : ℝ) :
    IntervalIntegrable (fun q ↦ if ε ≤ |realDispersion q - c| then f q else 0)
      volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  have hfI : IntegrableOn f (Set.Ioc 0 Real.pi) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hm : MeasurableSet {q : ℝ | ε ≤ |realDispersion q - c|} :=
    measurableSet_le measurable_const
      ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable)
  rw [show (fun q : ℝ ↦ if ε ≤ |realDispersion q - c| then f q else 0) =
      {q : ℝ | ε ≤ |realDispersion q - c|}.indicator f from
    (funext fun q ↦ by by_cases h : ε ≤ |realDispersion q - c| <;> simp [h])]
  exact hfI.indicator hm

private lemma tendsto_cutoff_continuous {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ)
    (hc_null : ∀ᵐ q ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)), realDispersion q ≠ c) :
    Tendsto (fun ε : ℝ ↦
        ∫ q in (0 : ℝ)..Real.pi, if ε ≤ |realDispersion q - c| then f q else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ q in (0 : ℝ)..Real.pi, f q)) := by
  have hEq : ∀ ε : ℝ, (∫ q in (0 : ℝ)..Real.pi,
        if ε ≤ |realDispersion q - c| then f q else 0) =
      ∫ q in Set.Ioc 0 Real.pi, (if ε ≤ |realDispersion q - c| then f q else 0) :=
    fun ε ↦ intervalIntegral.integral_of_le Real.pi_pos.le
  simp_rw [hEq, intervalIntegral.integral_of_le Real.pi_pos.le]
  have hfI : IntegrableOn f (Set.Ioc 0 Real.pi) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖f q‖) ?_ ?_
    hfI.norm ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    have hm : MeasurableSet {q : ℝ | ε ≤ |realDispersion q - c|} :=
      measurableSet_le measurable_const
        ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable)
    rw [show (fun q : ℝ ↦ if ε ≤ |realDispersion q - c| then f q else 0) =
        {q : ℝ | ε ≤ |realDispersion q - c|}.indicator f from
      (funext fun q ↦ by by_cases h : ε ≤ |realDispersion q - c| <;> simp [h])]
    exact hfI.aestronglyMeasurable.indicator hm
  · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun q ↦ ?_
    by_cases h : ε ≤ |realDispersion q - c| <;> simp [h]
  · refine hc_null.mono fun q hq ↦ ?_
    have hpos : 0 < |realDispersion q - c| := abs_pos.mpr (sub_ne_zero.mpr hq)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    simp [hε.2.le]

/-- Smooth $\omega$-factorization of $\eta'(q)$:
$\psi_{\mathrm{deriv}}(\lambda) = (1 - \lambda/2)\psi(\lambda) +
\frac{1}{2}\lambda(4 - \lambda)\psi'(\lambda)$. -/
def phaseDerivOmega (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) : ℝ :=
  (1 - lam / 2) * jostOmegaFactor v J lam +
    (1 / 2) * lam * (4 - lam) * deriv (jostOmegaFactor v J) lam

/-- Definitional formula for `phaseDerivOmega`. -/
theorem phaseDerivOmega_def (v : ℕ → ℝ) (J : ℕ) :
    phaseDerivOmega v J = fun lam : ℝ ↦ (1 - lam / 2) * jostOmegaFactor v J lam +
      (1 / 2) * lam * (4 - lam) * deriv (jostOmegaFactor v J) lam := by rfl

/-- Smoothness ($C^\infty$) of `phaseDerivOmega v J` on $\mathbb{R}$. -/
theorem contDiff_phaseDerivOmega (v : ℕ → ℝ) (J : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (phaseDerivOmega v J) := by
  have hψ := contDiff_jostOmegaFactor v J
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) (deriv (jostOmegaFactor v J)) :=
    (contDiff_infty_iff_deriv.mp hψ).2
  rw [phaseDerivOmega_def]
  exact ((contDiff_const.sub (contDiff_id.div_const 2)).mul hψ).add
    ((((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).mul hψ'))

/-- Exact identity $\eta'(q) = \mathrm{phaseDerivOmega}(\omega(q))$ on $\mathbb{R}$. -/
theorem deriv_scatteringPhase_eq_phaseDerivOmega {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) (q : ℝ) :
    deriv (scatteringPhase v J) q = phaseDerivOmega v J (realDispersion q) := by
  have hfun : scatteringPhase v J =
      fun t ↦ Real.sin t * jostOmegaFactor v J (realDispersion t) :=
    funext (scatteringPhase_eq_sin_mul hv)
  rw [hfun]
  have hψ := contDiff_jostOmegaFactor v J
  have hd_ψ : HasDerivAt (jostOmegaFactor v J) (deriv (jostOmegaFactor v J) (realDispersion q))
      (realDispersion q) := (hψ.differentiable (by simp) _).hasDerivAt
  have htot := (Real.hasDerivAt_sin q).mul (hd_ψ.comp q (hasDerivAt_realDispersion q))
  rw [show (fun t ↦ Real.sin t * jostOmegaFactor v J (realDispersion t)) =
      Real.sin * (jostOmegaFactor v J ∘ realDispersion) from rfl, htot.deriv, phaseDerivOmega]
  have hcos : 1 - realDispersion q / 2 = Real.cos q := by rw [realDispersion_def]; ring
  have hsin2 : (1 / 2 : ℝ) * realDispersion q * (4 - realDispersion q) = 2 * Real.sin q ^ 2 := by
    rw [realDispersion_def]; linarith [Real.cos_sq_add_sin_sq q]
  simp only [Function.comp_apply, hcos, hsin2]; ring

/-- Principal-value integral $\mathcal{P}\!\int_0^4 \frac{\delta'(\lambda_2)}
{\lambda_2 - \lambda_1}\,\mathrm{d}\lambda_2$. -/
def spectralPhaseDerivPV (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) : ℝ :=
  symmetricCauchyPV (deriv (spectralPhase v J)) 0 4 lam

/-- Definitional formula for `spectralPhaseDerivPV`. -/
theorem spectralPhaseDerivPV_def (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) :
    spectralPhaseDerivPV v J lam = symmetricCauchyPV (deriv (spectralPhase v J)) 0 4 lam := by rfl

/-- Existence and smooth `dslope` integral value of `HasSymmetricCauchyPV
(deriv (spectralPhase v J)) 0 4 (realDispersion k)` for every $k \in (0, \pi)$. -/
theorem hasSymmetricCauchyPV_deriv_spectralPhase {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    HasSymmetricCauchyPV (deriv (spectralPhase v J)) 0 4 (realDispersion k)
      (∫ q in (0 : ℝ)..Real.pi,
        dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q)) := by
  rw [hasSymmetricCauchyPV_def]
  let P := phaseDerivOmega v J
  have hd_cont : Continuous fun q : ℝ ↦ dslope P (realDispersion k) (realDispersion q) :=
    (contDiff_dslope_of_contDiff (contDiff_phaseDerivOmega v J)).continuous.comp
      (continuous_const.prodMk continuous_realDispersion)
  have h_prod : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi,
      2 * Real.sin q * deriv (spectralPhase v J) (realDispersion q) = P (realDispersion q) :=
    fun q hq ↦ by
      rw [mul_comm, deriv_spectralPhase_realDispersion hv hq,
        deriv_scatteringPhase_eq_phaseDerivOmega hv q]
  have h1 := tendsto_cutoff_continuous hd_cont (realDispersion k) (null_realDispersion_ne hk)
  have h2 := (tendsto_symmetric_dispersion_inv_realDispersion_sub hk).const_mul
    (P (realDispersion k))
  rw [mul_zero] at h2
  simpa only [add_zero] using (h1.add h2).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi1 := intervalIntegrable_cutoff_of_continuous hd_cont (realDispersion k) ε
    have hi2_base : IntervalIntegrable (fun q ↦
        if ε ≤ |realDispersion q - realDispersion k|
          then (realDispersion q - realDispersion k)⁻¹ else 0) volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
      have hm : MeasurableSet {q : ℝ | ε ≤ |realDispersion q - realDispersion k|} :=
        measurableSet_le measurable_const
          ((continuous_abs.comp (continuous_realDispersion.sub continuous_const)).measurable)
      have hmeas : AEStronglyMeasurable (fun q ↦ if ε ≤ |realDispersion q - realDispersion k|
          then (realDispersion q - realDispersion k)⁻¹ else 0)
          (volume.restrict (Set.Ioc 0 Real.pi)) := by
        have hm1 : Measurable (fun q : ℝ ↦ (realDispersion q - realDispersion k)⁻¹) :=
          (continuous_realDispersion.sub continuous_const).measurable.inv
        rw [show (fun q : ℝ ↦ if ε ≤ |realDispersion q - realDispersion k|
            then (realDispersion q - realDispersion k)⁻¹ else 0) =
            {q : ℝ | ε ≤ |realDispersion q - realDispersion k|}.indicator
              (fun q : ℝ ↦ (realDispersion q - realDispersion k)⁻¹) from
          (funext fun q ↦ by
            by_cases h : ε ≤ |realDispersion q - realDispersion k| <;> simp [h])]
        exact (hm1.indicator hm).aestronglyMeasurable
      have hbd : ∀ᵐ q ∂(volume.restrict (Set.Ioc 0 Real.pi)),
          ‖if ε ≤ |realDispersion q - realDispersion k|
            then (realDispersion q - realDispersion k)⁻¹ else 0‖ ≤ ε⁻¹ :=
        Filter.Eventually.of_forall fun q ↦ by
          by_cases hq : ε ≤ |realDispersion q - realDispersion k|
          · simp only [hq, ↓reduceIte, Real.norm_eq_abs, abs_inv]; exact inv_anti₀ hε hq
          · simp only [hq, ↓reduceIte, norm_zero]; positivity
      exact (integrableOn_const (C := ε⁻¹) (hs := measure_Ioc_lt_top.ne)).mono' hmeas hbd
    have hi2 := hi2_base.const_mul (P (realDispersion k))
    have hLHS :
        (∫ q in (0 : ℝ)..Real.pi,
            if ε ≤ |realDispersion q - realDispersion k|
              then dslope P (realDispersion k) (realDispersion q) else 0) +
          P (realDispersion k) * (∫ q in (0 : ℝ)..Real.pi,
            if ε ≤ |realDispersion q - realDispersion k|
              then (realDispersion q - realDispersion k)⁻¹ else 0) =
        ∫ q in (0 : ℝ)..Real.pi,
          (if ε ≤ |realDispersion q - realDispersion k|
            then dslope P (realDispersion k) (realDispersion q) else 0) +
          P (realDispersion k) * (if ε ≤ |realDispersion q - realDispersion k|
            then (realDispersion q - realDispersion k)⁻¹ else 0) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
    rw [hLHS, integral_realDispersion_change]
    refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
    by_cases hεq : ε ≤ |realDispersion q - realDispersion k|
    · have hωne : realDispersion q - realDispersion k ≠ 0 := abs_pos.mp (hε.trans_le hεq)
      simp only [hεq, ↓reduceIte, ← mul_div_assoc, h_prod q hq]
      rw [dslope_of_ne _ (sub_ne_zero.mp hωne), slope_def_field]
      field_simp [sub_ne_zero.mp hωne]; ring
    · simp [hεq]

/-- Evaluation of `spectralPhaseDerivPV v J (realDispersion k)` for $k \in (0, \pi)$. -/
theorem spectralPhaseDerivPV_realDispersion_eq {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    spectralPhaseDerivPV v J (realDispersion k) =
      ∫ q in (0 : ℝ)..Real.pi,
        dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) :=
  (hasSymmetricCauchyPV_deriv_spectralPhase hv hk).symmetricCauchyPV_eq

private lemma exists_radius_gt_one_lt_norm_roots {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ r : ℝ, 1 < r ∧ ∀ a ∈ ((jostPoly v J).map (algebraMap ℝ ℂ)).roots, r < ‖a‖ := by
  have hgen : ∀ s : Multiset ℂ, (∀ a ∈ s, 1 < ‖a‖) → ∃ r : ℝ, 1 < r ∧ ∀ a ∈ s, r < ‖a‖ := by
    intro s hs; induction s using Multiset.induction_on with
    | empty => exact ⟨2, by norm_num, fun _ ha ↦ by simp at ha⟩
    | cons a t ih =>
      obtain ⟨r₁, hr₁, ht⟩ := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
      have ha1 := hs a (Multiset.mem_cons_self _ _)
      refine ⟨min r₁ ((1 + ‖a‖) / 2), lt_min hr₁ (by linarith), fun b hb ↦ ?_⟩
      rcases Multiset.mem_cons.mp hb with rfl | hbt
      · exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (ht b hbt)
  exact hgen _ fun a ha ↦ one_lt_norm_of_mem_roots_jostPoly hv ha

private lemma differentiableOn_jostLog_ball {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    ∃ r : ℝ, 1 < r ∧ DifferentiableOn ℂ (jostLog v J) (Metric.ball 0 r) := by
  obtain ⟨r, hr, hroots⟩ := exists_radius_gt_one_lt_norm_roots hv
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [jostLog_def]
  have hgen : ∀ s : Multiset ℂ, (∀ a ∈ s, r < ‖a‖) →
      DifferentiableAt ℂ (fun w : ℂ ↦ (s.map (fun a ↦ Complex.log (1 - w / a))).sum) z := by
    intro s hs; induction s using Multiset.induction_on with
    | empty => simp [differentiableAt_const]
    | cons a t ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have hre : 0 < (1 - z / a).re := by
        have hza : ‖z / a‖ < 1 := by
          rw [norm_div]; exact (div_lt_one (by linarith)).mpr (hzr.trans ha)
        have hre_le : (z / a).re ≤ ‖z / a‖ := Complex.re_le_norm _
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w / a) (-(a⁻¹)) z := by
        simpa only [div_eq_mul_inv, one_mul] using
          ((hasDerivAt_id' z).div_const a).const_sub (1 : ℂ)
      have hterm : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 - w / a)) z := by
        have hd := (Complex.hasDerivAt_log (z := 1 - z / a) (Or.inl hre)).comp z hlin
        exact hd.differentiableAt
      simpa only [Multiset.map_cons, Multiset.sum_cons] using
        hterm.fun_add (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
  exact (hgen _ hroots).differentiableWithinAt

private lemma realDispersion_sub_eq_circle {q k : ℝ} :
    (realDispersion q : ℂ) - (realDispersion k : ℂ) =
      -((Complex.exp (Complex.I * (q : ℂ)) - Complex.exp (Complex.I * (k : ℂ))) *
        (Complex.exp (Complex.I * (q : ℂ)) - (Complex.exp (Complex.I * (k : ℂ)))⁻¹)) /
        Complex.exp (Complex.I * (q : ℂ)) := by
  let z := Complex.exp (Complex.I * (q : ℂ))
  let w := Complex.exp (Complex.I * (k : ℂ))
  have hzne : z ≠ 0 := Complex.exp_ne_zero _
  have hwne : w ≠ 0 := Complex.exp_ne_zero _
  have hcos_eq : ∀ t : ℝ, 2 * (Real.cos t : ℂ) =
      Complex.exp (Complex.I * (t : ℂ)) + (Complex.exp (Complex.I * (t : ℂ)))⁻¹ := fun t ↦ by
    rw [Complex.ofReal_cos, Complex.cos, show (t : ℂ) * Complex.I = Complex.I * (t : ℂ) by ring,
      show -(t : ℂ) * Complex.I = -(Complex.I * (t : ℂ)) by ring, Complex.exp_neg]; ring
  simp only [realDispersion_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hcos_eq q, hcos_eq k]
  change (2 - (z + z⁻¹)) - (2 - (w + w⁻¹)) = -( (z - w) * (z - w⁻¹) ) / z
  field_simp [hzne, hwne]; ring

private lemma jostLog_exp_polar {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) (p : ℝ) :
    jostLog v J (Complex.exp (Complex.I * (p : ℂ))) =
        (scatteringLogAmp v J p : ℂ) - Complex.I * (scatteringPhase v J p : ℂ) ∧
      jostLog v J (Complex.exp (Complex.I * (p : ℂ)))⁻¹ =
        (scatteringLogAmp v J p : ℂ) + Complex.I * (scatteringPhase v J p : ℂ) := by
  let z := Complex.exp (Complex.I * (p : ℂ))
  have hz1 : ‖z‖ ≤ 1 := by dsimp [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h1 : jostLog v J z =
      (scatteringLogAmp v J p : ℂ) - Complex.I * (scatteringPhase v J p : ℂ) := by
    rw [scatteringLogAmp_def, scatteringPhase_def]; dsimp only
    conv_lhs => rw [← Complex.re_add_im (jostLog v J z)]
    push_cast; ring
  have hinv : z⁻¹ = starRingEnd ℂ z := by
    dsimp [z]
    rw [← Complex.exp_neg, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  have h2 : jostLog v J z⁻¹ =
      (scatteringLogAmp v J p : ℂ) + Complex.I * (scatteringPhase v J p : ℂ) := by
    rw [hinv, jostLog_star hv hz1, h1]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  exact ⟨h1, h2⟩

private lemma mul_deriv_jostLog_exp_polar {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    {r : ℝ} (hr : 1 < r) (hg_diff : DifferentiableOn ℂ (jostLog v J) (Metric.ball 0 r)) (p : ℝ) :
    let G := fun z : ℂ ↦ z * deriv (jostLog v J) z
    G (Complex.exp (Complex.I * (p : ℂ))) =
        -((deriv (scatteringPhase v J) p : ℝ) : ℂ) -
          Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) ∧
      G (Complex.exp (Complex.I * (p : ℂ)))⁻¹ =
        -((deriv (scatteringPhase v J) p : ℝ) : ℂ) +
          Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) := by
  intro G
  let z := Complex.exp (Complex.I * (p : ℂ))
  have hσ := (contDiff_scatteringLogAmp hv).differentiable (by simp)
  have hη := (contDiff_scatteringPhase hv).differentiable (by simp)
  have hz_mem : z ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, z, mul_comm, Complex.norm_exp_ofReal_mul_I] using hr
  have hzi_mem : z⁻¹ ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, norm_inv, z, mul_comm,
      Complex.norm_exp_ofReal_mul_I] using hr
  have hd_z : HasDerivAt (jostLog v J) (deriv (jostLog v J) z) z :=
    (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)).hasDerivAt
  have hd_zi : HasDerivAt (jostLog v J) (deriv (jostLog v J) z⁻¹) z⁻¹ :=
    (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hzi_mem)).hasDerivAt
  have hexp1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) (Complex.I * z) p := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I p := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := p)).const_mul Complex.I
    exact h1.cexp.congr_deriv (by dsimp [z]; ring)
  have hexp2 : HasDerivAt (fun t : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ)))⁻¹)
      (-Complex.I * z⁻¹) p := by
    refine (hexp1.inv (Complex.exp_ne_zero _)).congr_deriv ?_
    have hzne : z ≠ 0 := Complex.exp_ne_zero _
    dsimp [z]; field_simp [hzne]
  have hc1 : HasDerivAt (fun t : ℝ ↦ jostLog v J (Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I * G z) p := by
    refine ((hd_z.scomp p hexp1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp [G, smul_eq_mul, mul_assoc]
  have hc2 : HasDerivAt (fun t : ℝ ↦ jostLog v J (Complex.exp (Complex.I * (t : ℂ)))⁻¹)
      (-Complex.I * G z⁻¹) p := by
    refine ((hd_zi.scomp p hexp2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp [G, smul_eq_mul, mul_assoc]
  have hp1 : HasDerivAt (fun t : ℝ ↦ jostLog v J (Complex.exp (Complex.I * (t : ℂ))))
      (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) -
        Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ)) p := by
    have h : HasDerivAt (fun t : ℝ ↦ (scatteringLogAmp v J t : ℂ) -
        Complex.I * (scatteringPhase v J t : ℂ))
        (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) -
          Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ)) p :=
      (hσ p).hasDerivAt.ofReal_comp.sub ((hη p).hasDerivAt.ofReal_comp.const_mul Complex.I)
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (jostLog_exp_polar hv t).1)
  have hp2 : HasDerivAt (fun t : ℝ ↦ jostLog v J (Complex.exp (Complex.I * (t : ℂ)))⁻¹)
      (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) +
        Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ)) p := by
    have h : HasDerivAt (fun t : ℝ ↦ (scatteringLogAmp v J t : ℂ) +
        Complex.I * (scatteringPhase v J t : ℂ))
        (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) +
          Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ)) p :=
      (hσ p).hasDerivAt.ofReal_comp.add ((hη p).hasDerivAt.ofReal_comp.const_mul Complex.I)
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (jostLog_exp_polar hv t).2)
  have heq1 := hc1.unique hp1
  have heq2 := hc2.unique hp2
  refine ⟨?_, ?_⟩
  · calc G z = -Complex.I * (Complex.I * G z) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) -
            Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ)) := by rw [heq1]
      _ = -((deriv (scatteringPhase v J) p : ℝ) : ℂ) -
            Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) := by
            calc -Complex.I * (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) -
                  Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ))
                = -Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) +
                    (Complex.I * Complex.I) * ((deriv (scatteringPhase v J) p : ℝ) : ℂ) := by ring
              _ = -((deriv (scatteringPhase v J) p : ℝ) : ℂ) -
                    Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) := by
                  rw [Complex.I_mul_I]; ring
  · calc G z⁻¹ = (-Complex.I * Complex.I) * G z⁻¹ := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = Complex.I * (-Complex.I * G z⁻¹) := by ring
      _ = Complex.I * (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) +
            Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ)) := by rw [heq2]
      _ = -((deriv (scatteringPhase v J) p : ℝ) : ℂ) +
            Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) := by
          calc Complex.I * (((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) +
                Complex.I * ((deriv (scatteringPhase v J) p : ℝ) : ℂ))
              = Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) +
                  (Complex.I * Complex.I) * ((deriv (scatteringPhase v J) p : ℝ) : ℂ) := by ring
            _ = -((deriv (scatteringPhase v J) p : ℝ) : ℂ) +
                  Complex.I * ((deriv (scatteringLogAmp v J) p : ℝ) : ℂ) := by
                rw [Complex.I_mul_I]; ring

/-- Contour-integral Hilbert transform identity
$2\sin k\,\mathcal{P}\!\int_0^4 \frac{\delta'(\lambda)}{\lambda - \omega(k)}\,\mathrm{d}\lambda
= -\pi \sigma'(k)$ for $k \in (0, \pi)$. -/
theorem two_mul_sin_mul_spectralPhaseDerivPV_eq_neg_pi_mul_deriv_scatteringLogAmp
    {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {k : ℝ}
    (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    2 * Real.sin k * spectralPhaseDerivPV v J (realDispersion k) =
      -Real.pi * deriv (scatteringLogAmp v J) k := by
  obtain ⟨r, hr, hg_diff⟩ := differentiableOn_jostLog_ball hv
  let G : ℂ → ℂ := fun z ↦ z * deriv (jostLog v J) z
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 r) :=
    differentiableOn_id.mul (hg_diff.deriv Metric.isOpen_ball)
  let w := Complex.exp (Complex.I * (k : ℂ))
  have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, w, mul_comm, Complex.norm_exp_ofReal_mul_I] using hr
  have hwinv_mem : w⁻¹ ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, norm_inv, w, mul_comm,
      Complex.norm_exp_ofReal_mul_I] using hr
  have hd_w : DifferentiableOn ℂ (dslope G w) (Metric.ball 0 r) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hw_mem)).mpr hG_diff
  have hd_winv : DifferentiableOn ℂ (dslope G w⁻¹) (Metric.ball 0 r) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hwinv_mem)).mpr hG_diff
  let B : ℂ → ℂ := fun z ↦ dslope G w z - dslope G w⁻¹ z
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 r) := hd_w.sub hd_winv
  have hcl_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hr
  have hB_circle : ∮ z in C(0, 1), B z = 0 :=
    (⟨hB_diff.mono (Metric.ball_subset_closedBall.trans hcl_sub), by
      rw [closure_ball 0 one_ne_zero]; exact (hB_diff.mono hcl_sub).continuousOn⟩ :
      DiffContOnCl ℂ B (Metric.ball 0 1)).circleIntegral_eq_zero zero_le_one
  have hB_cont : Continuous fun q : ℝ ↦
      Complex.exp (Complex.I * (q : ℂ)) * B (Complex.exp (Complex.I * (q : ℂ))) := by
    have hmap : ∀ q : ℝ, Complex.exp (Complex.I * (q : ℂ)) ∈ Metric.ball (0 : ℂ) r := fun q ↦ by
      simpa [Metric.mem_ball, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I] using hr
    have hcont_exp : Continuous fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ)) := by fun_prop
    exact hcont_exp.mul (hB_diff.continuousOn.comp_continuous hcont_exp hmap)
  have hcircle_eq : ∮ z in C(0, 1), B z =
      Complex.I * ∫ q in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (q : ℂ)) * B (Complex.exp (Complex.I * (q : ℂ))) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q _ ↦ ?_
    simp only [deriv_circleMap, smul_eq_mul, circleMap_zero, Complex.ofReal_one, one_mul,
      mul_comm (q : ℂ) Complex.I]
    ring
  rw [hcircle_eq, mul_eq_zero] at hB_circle
  have hInt_zero : ∫ q in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (q : ℂ)) * B (Complex.exp (Complex.I * (q : ℂ))) = 0 :=
    hB_circle.resolve_left Complex.I_ne_zero
  have hIm_zero : ∫ q in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * (q : ℂ)) * B (Complex.exp (Complex.I * (q : ℂ)))).im = 0 := by
    have hi : IntervalIntegrable _ volume 0 (2 * Real.pi) :=
      hB_cont.intervalIntegrable 0 (2 * Real.pi)
    simp_rw [← Complex.imCLM_apply]
    change ∫ q in (0 : ℝ)..(2 * Real.pi), Complex.imCLM _ = 0
    rw [Complex.imCLM.intervalIntegral_comp_comm hi, hInt_zero, map_zero]
  have hnull : ∀ᵐ (q : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
      realDispersion q ≠ realDispersion k := by
    have hae₁ : ∀ᵐ (q : ℝ), q ≠ k := ae_iff.mpr (by simp)
    have hae₂ : ∀ᵐ (q : ℝ), q ≠ 2 * Real.pi - k := ae_iff.mpr (by simp)
    have hae := ae_restrict_of_ae (s := Set.Ioc (0 : ℝ) (2 * Real.pi)) (hae₁.and hae₂)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with q hq ⟨hqk, hq2⟩
    rcases le_total q Real.pi with hqp | hqp
    · rcases lt_or_gt_of_ne hqk with hlt | hgt
      · exact (strictMonoOn_realDispersion ⟨hq.1.le, hqp⟩ ⟨hk.1.le, hk.2.le⟩ hlt).ne
      · exact (strictMonoOn_realDispersion ⟨hk.1.le, hk.2.le⟩ ⟨hq.1.le, hqp⟩ hgt).ne'
    · rw [← realDispersion_two_pi_sub q]
      have hq' : 2 * Real.pi - q ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hq.2], by linarith⟩
      rcases lt_or_gt_of_ne (show 2 * Real.pi - q ≠ k from fun heq ↦ hq2 (by linarith)) with
          hlt | hgt
      · exact (strictMonoOn_realDispersion hq' ⟨hk.1.le, hk.2.le⟩ hlt).ne
      · exact (strictMonoOn_realDispersion ⟨hk.1.le, hk.2.le⟩ hq' hgt).ne'
  have hGw := mul_deriv_jostLog_exp_polar hv hr hg_diff k
  dsimp only at hGw
  have hIm_eq : ∀ᵐ (q : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
      (Complex.exp (Complex.I * (q : ℂ)) * B (Complex.exp (Complex.I * (q : ℂ)))).im =
        deriv (scatteringLogAmp v J) k + 2 * Real.sin k *
          dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) := by
    refine hnull.mono fun (q : ℝ) hωne ↦ ?_
    let z := Complex.exp (Complex.I * (q : ℂ))
    have hzne : z ≠ 0 := Complex.exp_ne_zero _
    have hwne : w ≠ 0 := Complex.exp_ne_zero _
    have hsubC : -((z - w) * (z - w⁻¹)) / z ≠ 0 := by
      rw [← realDispersion_sub_eq_circle, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hωne)
    have hzw : z ≠ w := fun h ↦ hsubC (by simp [h])
    have hzwi : z ≠ w⁻¹ := fun h ↦ hsubC (by simp [h])
    have hziw : z⁻¹ ≠ w := fun h ↦ hzwi (by rw [← h, inv_inv])
    have hziwi : z⁻¹ ≠ w⁻¹ := fun h ↦ hzw (inv_inj.mp h)
    have hGq := mul_deriv_jostLog_exp_polar hv hr hg_diff q
    dsimp only at hGq
    have hstar : z⁻¹ * B z⁻¹ = -starRingEnd ℂ (z * B z) := by
      have hz_s : starRingEnd ℂ z = z⁻¹ := by
        dsimp [z]; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_neg]; congr 1; ring
      have hw_s : starRingEnd ℂ w = w⁻¹ := by
        dsimp [w]; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_neg]; congr 1; ring
      have hwi_s : starRingEnd ℂ w⁻¹ = w := by rw [← hw_s, Complex.conj_conj]
      have hGzc : starRingEnd ℂ (G z) = G z⁻¹ := by
        dsimp only [G]; rw [hGq.1, hGq.2]
        simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      have hGwc : starRingEnd ℂ (G w) = G w⁻¹ := by
        dsimp only [G]; rw [hGw.1, hGw.2]
        simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      have hGwic : starRingEnd ℂ (G w⁻¹) = G w := by rw [← hGwc, Complex.conj_conj]
      dsimp only [B]
      rw [dslope_of_ne _ hzw, dslope_of_ne _ hzwi, dslope_of_ne _ hziw, dslope_of_ne _ hziwi,
        slope_def_field, slope_def_field, slope_def_field, slope_def_field]
      simp only [map_mul, map_sub, map_div₀, hz_s, hw_s, hwi_s, hGzc, hGwc, hGwic]
      ring
    have h2im : ((2 * (z * B z).im : ℝ) : ℂ) * Complex.I = z * B z + z⁻¹ * B z⁻¹ := by
      rw [hstar, ← sub_eq_add_neg, Complex.sub_conj]
    have hsin_w : (2 * Complex.sin (k : ℂ) : ℂ) = (-Complex.I) * (w - w⁻¹) := by
      rw [Complex.sin, show -(k : ℂ) * Complex.I = -(Complex.I * (k : ℂ)) by ring,
        show (k : ℂ) * Complex.I = Complex.I * (k : ℂ) by ring, Complex.exp_neg]
      change 2 * ((w⁻¹ - w) * Complex.I / 2) = (-Complex.I) * (w - w⁻¹); ring
    have hcalc : z * B z + z⁻¹ * B z⁻¹ =
        ((2 * deriv (scatteringLogAmp v J) k + 4 * Real.sin k *
          dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) : ℝ) : ℂ) *
          Complex.I := by
      dsimp only [B, G]
      rw [dslope_of_ne _ hzw, dslope_of_ne _ hzwi, dslope_of_ne _ hziw, dslope_of_ne _ hziwi,
        slope_def_field, slope_def_field, slope_def_field, slope_def_field,
        hGq.1, hGq.2, hGw.1, hGw.2, dslope_of_ne _ hωne, slope_def_field,
        ← deriv_scatteringPhase_eq_phaseDerivOmega hv q,
        ← deriv_scatteringPhase_eq_phaseDerivOmega hv k]
      push_cast
      rw [realDispersion_sub_eq_circle,
        show (4 : ℂ) * Complex.sin (k : ℂ) = 2 * (2 * Complex.sin (k : ℂ)) by ring, hsin_w,
        show Complex.exp (Complex.I * (q : ℂ)) = z from rfl,
        show Complex.exp (Complex.I * (k : ℂ)) = w from rfl,
        show z - w⁻¹ = (z * w - 1) / w from (by field_simp [hwne]),
        show z⁻¹ - w = -(z * w - 1) / z from (by field_simp [hzne]; ring),
        show z⁻¹ - w⁻¹ = -(z - w) / (z * w) from (by field_simp [hzne, hwne]; ring)]
      have hzw_sub : z - w ≠ 0 := sub_ne_zero.mpr hzw
      have hzwi_sub : z - w⁻¹ ≠ 0 := sub_ne_zero.mpr hzwi
      have hzw1 : z * w - 1 ≠ 0 := fun h ↦ hzwi_sub (by
        rw [show z - w⁻¹ = (z * w - 1) / w from (by field_simp [hwne]), h, zero_div])
      field_simp [hzne, hwne, hzw_sub, hzw1]
      ring_nf; rw [Complex.I_sq]; ring
    have hfin := congrArg (fun x : ℂ ↦ (-Complex.I * x).re) (h2im.trans hcalc)
    simp only [show ∀ r : ℝ, (-Complex.I * ((r : ℂ) * Complex.I)).re = r from (fun r ↦ by
      rw [show -Complex.I * ((r : ℂ) * Complex.I) = -(Complex.I * Complex.I) * (r : ℂ) by ring,
        Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_re])] at hfin
    linarith
  have hInt_eq : ∫ q in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * (q : ℂ)) * B (Complex.exp (Complex.I * (q : ℂ)))).im =
      ∫ q in (0 : ℝ)..(2 * Real.pi), (deriv (scatteringLogAmp v J) k + 2 * Real.sin k *
        dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q)) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    exact integral_congr_ae hIm_eq
  have hd_cont : Continuous fun q ↦
      dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) :=
    (contDiff_dslope_of_contDiff (contDiff_phaseDerivOmega v J)).continuous.comp
      (continuous_const.prodMk continuous_realDispersion)
  have hadd_int : ∫ q in (0 : ℝ)..(2 * Real.pi),
      (deriv (scatteringLogAmp v J) k + 2 * Real.sin k *
        dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q)) =
      2 * Real.pi * deriv (scatteringLogAmp v J) k +
        2 * Real.sin k * ∫ q in (0 : ℝ)..(2 * Real.pi),
          dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((hd_cont.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul]
  have hsym : ∫ q in (0 : ℝ)..(2 * Real.pi),
        dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) =
      2 * ∫ q in (0 : ℝ)..Real.pi,
        dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hd_cont.intervalIntegrable 0 Real.pi) (hd_cont.intervalIntegrable Real.pi (2 * Real.pi))]
    have h2nd : ∫ q in Real.pi..(2 * Real.pi),
        dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) =
        ∫ q in (0 : ℝ)..Real.pi,
          dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun q ↦
          dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q)) (2 * Real.pi)
        (a := Real.pi) (b := 2 * Real.pi)
      have hsym' : ∫ q in Real.pi..(2 * Real.pi),
          dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion (2 * Real.pi - q)) =
          ∫ q in Real.pi..(2 * Real.pi),
            dslope (phaseDerivOmega v J) (realDispersion k) (realDispersion q) :=
        intervalIntegral.integral_congr fun q _ ↦ by rw [realDispersion_two_pi_sub]
      rw [show 2 * Real.pi - 2 * Real.pi = (0 : ℝ) by ring,
        show 2 * Real.pi - Real.pi = Real.pi by ring, hsym'] at hsub
      exact hsub
    rw [h2nd, two_mul]
  rw [hIm_zero, hadd_int, hsym] at hInt_eq
  rw [spectralPhaseDerivPV_realDispersion_eq hv hk]
  linarith

/-- Change-of-variables equivalence
$\frac{1}{\pi^2}\int_0^4 \delta(\lambda_1)\,\mathcal{P}\!\int_0^4
\frac{\delta'(\lambda_2)}{\lambda_2 - \lambda_1}\,\mathrm{d}\lambda_2\,\mathrm{d}\lambda_1
= -\frac{1}{\pi}\int_0^\pi \eta(k)\,\sigma'(k)\,\mathrm{d}k$. -/
theorem integral_spectralPhase_mul_deriv_PV_eq {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    (1 / Real.pi ^ 2) * ∫ lam₁ in (0 : ℝ)..4,
        spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁ =
      -(1 / Real.pi) * ∫ k in (0 : ℝ)..Real.pi,
        scatteringPhase v J k * deriv (scatteringLogAmp v J) k := by
  rw [integral_realDispersion_change]
  have hcongr : ∫ k in (0 : ℝ)..Real.pi,
      (2 * Real.sin k) * (spectralPhase v J (realDispersion k) *
        spectralPhaseDerivPV v J (realDispersion k)) =
      (-Real.pi) * ∫ k in (0 : ℝ)..Real.pi,
        scatteringPhase v J k * deriv (scatteringLogAmp v J) k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo fun k hk ↦ ?_
    rw [spectralPhase_realDispersion v J ⟨hk.1.le, hk.2.le⟩,
      show 2 * Real.sin k * (scatteringPhase v J k * spectralPhaseDerivPV v J (realDispersion k)) =
        scatteringPhase v J k * (2 * Real.sin k * spectralPhaseDerivPV v J (realDispersion k)) by
        ring,
      two_mul_sin_mul_spectralPhaseDerivPV_eq_neg_pi_mul_deriv_scatteringLogAmp hv hk]
    ring
  rw [hcongr]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

end Papers.arxiv_1404_4325
