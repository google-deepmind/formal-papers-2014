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
public import Mathlib.Analysis.Calculus.DSlope
public import Papers.arxiv_1404_4325.PhaseFactorization
public import Papers.arxiv_1404_4325.PrincipalValueCauchy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Spectral Cauchy Principal Value and Jost Log-Amplitude Identity

Principal-value integral $I(\Lambda) = \mathcal{P}\!\int_0^4 \frac{\delta(\lambda)}
{\lambda - \Lambda}\,\mathrm{d}\lambda$ (Eq. (4.19)), smooth difference-quotient
representation on all of $[0, \pi]$ (including the endpoints $0$ and $4$), $C^\infty$ smoothness
and $2\pi$-periodicity of $k \mapsto I(\omega(k))$, exact Cauchy contour identity
$I(\omega(k)) = -\pi \sigma(k)$, and mean-zero property (Eq. (4.28)), proved under standard
Lean axioms.

## Main declarations

- `dslope_eq_integral_deriv`: smooth integral representation of `dslope` for $C^1$ functions.
- `spectralPV`, `spectralPV_def`, `hasSymmetricCauchyPV_spectralPhase_realDispersion`,
  `spectralPV_realDispersion_eq`, `spectralPV_realDispersion_eq_all`: principal value
  $I(\Lambda)$ (Eq. (4.19)) and its smooth `dslope` formula.
- `spectralPV_zero_eq`, `spectralPV_four_eq`, `spectralPV_four_eq_neg_integral`: band-edge
  evaluations $I(0)$ and $I(4)$.
- `contDiff_spectralPV_comp_realDispersion`, `periodic_spectralPV_comp_realDispersion`:
  $C^\infty(\mathbb{R}/2\pi\mathbb{Z})$ regularity of $k \mapsto I(\omega(k))$.
- `spectralPV_realDispersion_eq_neg_pi_mul_scatteringLogAmp`, `spectralPV_zero_eq_neg_pi_log`,
  `spectralPV_four_eq_neg_pi_log`: Cauchy contour identity $I(\omega(k)) = -\pi \sigma(k)$ and
  endpoint formulas $I(0) = -\pi\ln\hat{F}(1)$, $I(4) = -\pi\ln\hat{F}(-1)$.
- `integral_scatteringLogAmp_eq_zero`, `integral_spectralPV_realDispersion_eq_zero`: vanishing
  mean identities (Eq. (4.28)).

## Source correspondence

Corresponds to Section 4 (Eqs. (4.19), (4.26), (4.28), and (4.29), lines 532–608) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Papers.arxiv_1404_4325

/-- Smooth integral representation $\mathrm{dslope}(f, a, b) = \int_0^1 f'(a + t(b - a))\,
\mathrm{d}t$ for any $f \in C^1(\mathbb{R}, \mathbb{R})$. -/
theorem dslope_eq_integral_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    dslope f a b = ∫ t in (0 : ℝ)..1, deriv f (a + t * (b - a)) := by
  by_cases hab : b = a
  · subst hab; simp [dslope_same]
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (a + s * (b - a))) ((b - a) * deriv f (a + t * (b - a))) t :=
      fun t _ ↦ by
        have hd : HasDerivAt f (deriv f (a + t * (b - a))) (a + t * (b - a)) :=
          ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ ↦ a + s * (b - a)) (b - a) t := by
          simpa using ((hasDerivAt_id' t).mul_const (b - a)).const_add a
        exact (hd.comp t hlin).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ ↦ deriv f (a + t * (b - a))) volume 0 1 :=
      ((hf.continuous_deriv le_rfl).comp
        (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.const_mul (b - a))
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hftc
    have hmul : (b - a) * dslope f a b = (b - a) *
        ∫ t in (0 : ℝ)..1, deriv f (a + t * (b - a)) := by
      simpa only [smul_eq_mul] using (sub_smul_dslope f a b).trans hftc.symm
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab) hmul

private lemma continuous_dslope_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ ↦ dslope f p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ dslope f p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, deriv f (p.1 + t * (p.2 - p.1)) from
    funext fun p ↦ dslope_eq_integral_deriv hf p.1 p.2]
  have hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ deriv f (q.1.1 + q.2 * (q.1.2 - q.1.1)))
      Set.univ :=
    ((hf.continuous_deriv le_rfl).comp (by fun_prop)).continuousOn
  rw [continuous_iff_continuousAt]; intro p
  have hc := TauCeti.continuousAt_integral_smul_of_continuousOn
    (g := fun _ : unitInterval ↦ (1 : ℝ)) (ι := (Subtype.val : unitInterval → ℝ))
    (integrable_const (1 : ℝ) : Integrable _ (volume : Measure unitInterval))
    continuous_subtype_val isOpen_univ hF (x₀ := p) fun _ ↦ Set.mem_univ _
  simpa only [one_smul, TauCeti.intervalIntegral_eq_integral_unitInterval] using hc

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

private lemma exists_mem_Icc_realDispersion_eq {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) (k : ℝ) :
    ∃ k₀ ∈ Set.Icc (0 : ℝ) Real.pi,
      realDispersion k₀ = realDispersion k ∧ scatteringLogAmp v J k₀ = scatteringLogAmp v J k := by
  have hT : 0 < 2 * Real.pi := by positivity
  let m : ℤ := ⌊k / (2 * Real.pi)⌋
  let k₁ : ℝ := k - (m : ℝ) * (2 * Real.pi)
  have hk₁0 : 0 ≤ k₁ := by
    have h := (le_div_iff₀ hT).mp (Int.floor_le (k / (2 * Real.pi)))
    dsimp [k₁, m]; linarith
  have hk₁2pi : k₁ < 2 * Real.pi := by
    have h := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (k / (2 * Real.pi)))
    dsimp [k₁, m]; linarith
  have hk_eq : k₁ + (m : ℝ) * (2 * Real.pi) = k := by dsimp [k₁]; ring
  have hcos₁ : Real.cos k₁ = Real.cos k := by
    simpa [hk_eq] using (Real.cos_add_int_mul_two_pi k₁ m).symm
  have hsig₁ : scatteringLogAmp v J k₁ = scatteringLogAmp v J k := by
    simpa [hk_eq] using ((scatteringLogAmp_periodic v J).int_mul m k₁).symm
  by_cases hle : k₁ ≤ Real.pi
  · exact ⟨k₁, ⟨hk₁0, hle⟩, by simp only [realDispersion_def, hcos₁], hsig₁⟩
  · refine ⟨2 * Real.pi - k₁, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [realDispersion_def, realDispersion_def, Real.cos_two_pi_sub, hcos₁]
    · have h1 := scatteringLogAmp_periodic v J (-k₁)
      rw [show -k₁ + 2 * Real.pi = 2 * Real.pi - k₁ by ring, scatteringLogAmp_neg hv] at h1
      exact h1.trans hsig₁

/-- Spectral principal-value integral
$I(\Lambda) = \mathcal{P}\!\int_0^4 \frac{\delta(\lambda)}{\lambda - \Lambda}\,\mathrm{d}\lambda$
(Eq. (4.19)). -/
def spectralPV (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) : ℝ :=
  symmetricCauchyPV (spectralPhase v J) 0 4 lam

/-- Definitional formula for `spectralPV`. -/
theorem spectralPV_def (v : ℕ → ℝ) (J : ℕ) (lam : ℝ) :
    spectralPV v J lam = symmetricCauchyPV (spectralPhase v J) 0 4 lam := by rfl

private lemma tendsto_cutoff_of_intervalIntegrable {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 4) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..4, if ε ≤ |t - c| then g t else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..4, g t)) := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have hEq : ∀ ε : ℝ, (∫ t in (0 : ℝ)..4, if ε ≤ |t - c| then g t else 0) =
      ∫ t in Set.Ioc 0 4, (if ε ≤ |t - c| then g t else 0) :=
    fun ε ↦ intervalIntegral.integral_of_le h4
  simp_rw [hEq, intervalIntegral.integral_of_le h4]
  have hgI : IntegrableOn g (Set.Ioc 0 4) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h4).mp hg
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖) ?_ ?_
    hgI.norm ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    have hm : MeasurableSet {t : ℝ | ε ≤ |t - c|} :=
      measurableSet_le measurable_const
        ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
    rw [show (fun t : ℝ ↦ if ε ≤ |t - c| then g t else 0) =
        {t : ℝ | ε ≤ |t - c|}.indicator g from
      (funext fun t ↦ by by_cases h : ε ≤ |t - c| <;> simp [h])]
    exact hgI.aestronglyMeasurable.indicator hm
  · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun t ↦ ?_
    by_cases h : ε ≤ |t - c| <;> simp [h]
  · have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 4)), t ≠ c :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    refine hae.mono fun t ht ↦ ?_
    have hpos : 0 < |t - c| := abs_pos.mpr (sub_ne_zero.mpr ht)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    simp [hε.2.le]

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
      (funext fun q ↦ by
        by_cases h : ε ≤ |realDispersion q - c| <;> simp [h])]
    exact hfI.aestronglyMeasurable.indicator hm
  · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun q ↦ ?_
    by_cases h : ε ≤ |realDispersion q - c| <;> simp [h]
  · refine hc_null.mono fun q hq ↦ ?_
    have hpos : 0 < |realDispersion q - c| := abs_pos.mpr (sub_ne_zero.mpr hq)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    simp [hε.2.le]

/-- Existence and smooth `dslope` integral value of `HasSymmetricCauchyPV (spectralPhase v J) 0 4
(realDispersion k)` for every $k \in [0, \pi]$ (including endpoints $0$ and $\pi$). -/
theorem hasSymmetricCauchyPV_spectralPhase_realDispersion {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) Real.pi) :
    HasSymmetricCauchyPV (spectralPhase v J) 0 4 (realDispersion k)
      (∫ q in (0 : ℝ)..Real.pi,
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q)) := by
  rw [hasSymmetricCauchyPV_def]
  have hΦ := contDiff_dispersionPhaseProd v J
  have hd_cont : Continuous fun q ↦
      dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) :=
    (continuous_dslope_of_contDiff (hΦ.of_le (by simp))).comp
      (continuous_const.prodMk continuous_realDispersion)
  have h_prod : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi,
      2 * Real.sin q * spectralPhase v J (realDispersion q) =
        dispersionPhaseProd v J (realDispersion q) := fun q hq ↦ by
    rw [spectralPhase_realDispersion v J ⟨hq.1.le, hq.2.le⟩,
      deriv_realDispersion_mul_scatteringPhase hv q]
  rcases eq_or_lt_of_le hk.1 with rfl | hk0
  · have hint0 := (integrableOn_spectralPhase_div_endpoints hv).2.1
    have hlim := tendsto_cutoff_of_intervalIntegrable hint0 0
    have hlim' : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..4,
          if ε ≤ |t - realDispersion 0| then spectralPhase v J t / (t - realDispersion 0) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..4, spectralPhase v J t / t)) := by
      simpa only [realDispersion_zero, sub_zero] using hlim
    have heq_int : ∫ lam in (0 : ℝ)..4, spectralPhase v J lam / lam =
        ∫ q in (0 : ℝ)..Real.pi,
          dslope (dispersionPhaseProd v J) (realDispersion 0) (realDispersion q) := by
      rw [integral_realDispersion_change]
      refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
      have hω0 : realDispersion q ≠ realDispersion 0 :=
        (strictMonoOn_realDispersion ⟨le_rfl, Real.pi_pos.le⟩ ⟨hq.1.le, hq.2.le⟩ hq.1).ne'
      rw [← mul_div_assoc, h_prod q hq, dslope_of_ne _ hω0, slope_def_field,
        realDispersion_zero, dispersionPhaseProd_zero, sub_zero, sub_zero]
    rwa [heq_int] at hlim'
  · rcases eq_or_lt_of_le hk.2 with hk_pi | hk_lt
    · subst hk_pi
      have hint4 := (integrableOn_spectralPhase_div_endpoints hv).2.2
      have hlim := tendsto_cutoff_of_intervalIntegrable hint4 4
      have hlim' : Tendsto (fun ε : ℝ ↦
          ∫ t in (0 : ℝ)..4,
            if ε ≤ |t - realDispersion Real.pi| then
              spectralPhase v J t / (t - realDispersion Real.pi)
            else 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..4, spectralPhase v J t / (t - 4))) := by
        simpa only [realDispersion_pi] using hlim
      have heq_int : ∫ lam in (0 : ℝ)..4, spectralPhase v J lam / (lam - 4) =
          ∫ q in (0 : ℝ)..Real.pi,
            dslope (dispersionPhaseProd v J) (realDispersion Real.pi) (realDispersion q) := by
        rw [integral_realDispersion_change]
        refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
        have hω4 : realDispersion q ≠ realDispersion Real.pi :=
          (strictMonoOn_realDispersion ⟨hq.1.le, hq.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hq.2).ne
        rw [← mul_div_assoc, h_prod q hq, dslope_of_ne _ hω4, slope_def_field,
          realDispersion_pi, dispersionPhaseProd_four, sub_zero]
      rwa [heq_int] at hlim'
    · have hk_oo : k ∈ Set.Ioo 0 Real.pi := ⟨hk0, hk_lt⟩
      have hnull : ∀ᵐ q ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)),
          realDispersion q ≠ realDispersion k := by
        have hae : ∀ᵐ q ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)), q ≠ k :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with q hq hqk
        rcases lt_or_gt_of_ne hqk with hlt | hgt
        · exact (strictMonoOn_realDispersion ⟨hq.1.le, hq.2⟩ ⟨hk_oo.1.le, hk_oo.2.le⟩ hlt).ne
        · exact (strictMonoOn_realDispersion ⟨hk_oo.1.le, hk_oo.2.le⟩ ⟨hq.1.le, hq.2⟩ hgt).ne'
      have h1 := tendsto_cutoff_continuous hd_cont (realDispersion k) hnull
      have h2 := (tendsto_symmetric_dispersion_inv_realDispersion_sub hk_oo).const_mul
        (dispersionPhaseProd v J (realDispersion k))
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
              · simp only [hq, ↓reduceIte, Real.norm_eq_abs, abs_inv]
                exact inv_anti₀ hε hq
              · simp only [hq, ↓reduceIte, norm_zero]
                exact inv_nonneg.mpr hε.le
          exact (integrableOn_const (C := ε⁻¹) (hs := measure_Ioc_lt_top.ne)).mono' hmeas hbd
        have hi2 := hi2_base.const_mul (dispersionPhaseProd v J (realDispersion k))
        have hLHS :
            (∫ q in (0 : ℝ)..Real.pi,
                if ε ≤ |realDispersion q - realDispersion k|
                  then dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q)
                  else 0) +
              dispersionPhaseProd v J (realDispersion k) *
                (∫ q in (0 : ℝ)..Real.pi,
                  if ε ≤ |realDispersion q - realDispersion k|
                    then (realDispersion q - realDispersion k)⁻¹ else 0) =
            ∫ q in (0 : ℝ)..Real.pi,
              (if ε ≤ |realDispersion q - realDispersion k|
                then dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q)
                else 0) +
              dispersionPhaseProd v J (realDispersion k) *
                (if ε ≤ |realDispersion q - realDispersion k|
                  then (realDispersion q - realDispersion k)⁻¹ else 0) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
        rw [hLHS, integral_realDispersion_change]
        refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
        by_cases hεq : ε ≤ |realDispersion q - realDispersion k|
        · have hωne : realDispersion q - realDispersion k ≠ 0 :=
            abs_pos.mp (hε.trans_le hεq)
          simp only [hεq, ↓reduceIte, ← mul_div_assoc, h_prod q hq]
          rw [dslope_of_ne _ (sub_ne_zero.mp hωne), slope_def_field]
          field_simp [sub_ne_zero.mp hωne]; ring
        · simp [hεq]

/-- Evaluation of `spectralPV v J (realDispersion k)` for $k \in [0, \pi]$. -/
theorem spectralPV_realDispersion_eq {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) Real.pi) :
    spectralPV v J (realDispersion k) =
      ∫ q in (0 : ℝ)..Real.pi,
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) :=
  (hasSymmetricCauchyPV_spectralPhase_realDispersion hv hk).symmetricCauchyPV_eq

/-- Evaluation of `spectralPV v J (realDispersion k)` for all $k \in \mathbb{R}$. -/
theorem spectralPV_realDispersion_eq_all {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    (k : ℝ) :
    spectralPV v J (realDispersion k) =
      ∫ q in (0 : ℝ)..Real.pi,
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) := by
  obtain ⟨k₀, hk₀, hω, _⟩ := exists_mem_Icc_realDispersion_eq hv k
  rw [← hω, spectralPV_realDispersion_eq hv hk₀]

/-- Band-edge principal-value formula $I(0) = \int_0^4 \frac{\delta(\lambda)}{\lambda}\,
\mathrm{d}\lambda$. -/
theorem spectralPV_zero_eq {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    spectralPV v J 0 = ∫ lam in (0 : ℝ)..4, spectralPhase v J lam / lam := by
  have h0 := spectralPV_realDispersion_eq hv ⟨le_rfl, Real.pi_pos.le⟩
  rw [realDispersion_zero] at h0
  rw [h0, integral_realDispersion_change]
  refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
  have hω0 : realDispersion q ≠ 0 := by
    have hlt := strictMonoOn_realDispersion ⟨le_rfl, Real.pi_pos.le⟩ ⟨hq.1.le, hq.2.le⟩ hq.1
    rw [realDispersion_zero] at hlt; exact hlt.ne'
  rw [dslope_of_ne _ hω0, slope_def_field, dispersionPhaseProd_zero, sub_zero, sub_zero,
    ← deriv_realDispersion_mul_scatteringPhase hv q,
    ← spectralPhase_realDispersion v J ⟨hq.1.le, hq.2.le⟩, mul_div_assoc]

/-- Band-edge principal-value formula $I(4) = \int_0^4 \frac{\delta(\lambda)}{\lambda - 4}\,
\mathrm{d}\lambda$. -/
theorem spectralPV_four_eq {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    spectralPV v J 4 = ∫ lam in (0 : ℝ)..4, spectralPhase v J lam / (lam - 4) := by
  have h4 := spectralPV_realDispersion_eq hv ⟨Real.pi_pos.le, le_rfl⟩
  rw [realDispersion_pi] at h4
  rw [h4, integral_realDispersion_change]
  refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
  have hω4 : realDispersion q ≠ 4 := by
    have hlt := strictMonoOn_realDispersion ⟨hq.1.le, hq.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hq.2
    rw [realDispersion_pi] at hlt; exact hlt.ne
  rw [dslope_of_ne _ hω4, slope_def_field, dispersionPhaseProd_four, sub_zero,
    ← deriv_realDispersion_mul_scatteringPhase hv q,
    ← spectralPhase_realDispersion v J ⟨hq.1.le, hq.2.le⟩, mul_div_assoc]

/-- Negative integral representation $I(4) = -\int_0^\pi \frac{2\sin q\,\eta(q)}
{4 - \omega(q)}\,\mathrm{d}q$. -/
theorem spectralPV_four_eq_neg_integral {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    spectralPV v J 4 =
      -∫ q in (0 : ℝ)..Real.pi,
        2 * Real.sin q * scatteringPhase v J q / (4 - realDispersion q) := by
  rw [spectralPV_four_eq hv, integral_realDispersion_change, ← intervalIntegral.integral_neg]
  refine intervalIntegral_congr_Ioo fun q hq ↦ ?_
  have hω4 : realDispersion q ≠ 4 := by
    have hlt := strictMonoOn_realDispersion ⟨hq.1.le, hq.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hq.2
    rw [realDispersion_pi] at hlt; exact hlt.ne
  rw [spectralPhase_realDispersion v J ⟨hq.1.le, hq.2.le⟩, mul_div_assoc]
  have hsub : 4 - realDispersion q ≠ 0 := sub_ne_zero.mpr hω4.symm
  have hsub' : realDispersion q - 4 ≠ 0 := sub_ne_zero.mpr hω4
  field_simp [hsub, hsub']; ring

/-- Smoothness ($C^\infty$) of the two-variable difference quotient $(a, b) \mapsto
\mathrm{dslope}(f, a, b)$ for any $f \in C^\infty(\mathbb{R}, \mathbb{R})$. -/
theorem contDiff_dslope_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ dslope f p.1 p.2) := by
  have hFun : (fun p : ℝ × ℝ ↦ dslope f p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫ t : unitInterval, (1 : ℝ) • deriv f (p.1 + (t : ℝ) * (p.2 - p.1)) := by
    ext p
    rw [dslope_eq_integral_deriv (hf.of_le (by simp)),
      TauCeti.intervalIntegral_eq_integral_unitInterval]
    simp only [one_smul]
  rw [hFun]
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ deriv f (q.1.1 + q.2 * (q.1.2 - q.1.1))) Set.univ :=
    (hd.comp ((contDiff_fst.comp contDiff_fst).add
      (contDiff_snd.mul ((contDiff_snd.comp contDiff_fst).sub
        (contDiff_fst.comp contDiff_fst))))).contDiffOn
  simpa only [← contDiffOn_univ] using TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (g := fun _ : unitInterval ↦ (1 : ℝ)) (ι := (Subtype.val : unitInterval → ℝ))
    (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF (fun _ _ _ ↦ Set.mem_univ _)

/-- Smoothness ($C^\infty$) of $k \mapsto I(\omega(k))$ on $\mathbb{R}$. -/
theorem contDiff_spectralPV_comp_realDispersion {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ContDiff ℝ (⊤ : ℕ∞) (fun k : ℝ ↦ spectralPV v J (realDispersion k)) := by
  have hEq : (fun k : ℝ ↦ spectralPV v J (realDispersion k)) =
      fun k : ℝ ↦ Real.pi * ∫ u : unitInterval, (1 : ℝ) •
        dslope (dispersionPhaseProd v J) (realDispersion k)
          (realDispersion (Real.pi * (u : ℝ))) := by
    ext k
    rw [spectralPV_realDispersion_eq_all hv k]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun q ↦ dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q))
      Real.pi_ne_zero (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hmul
    simp only [one_smul]
    rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (f := fun t : ℝ ↦
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion (Real.pi * t))),
      hmul, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  rw [hEq]
  have hd_prod : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ dslope (dispersionPhaseProd v J) p.1 p.2) :=
    contDiff_dslope_of_contDiff (contDiff_dispersionPhaseProd v J)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦
        dslope (dispersionPhaseProd v J) (realDispersion p.1) (realDispersion (Real.pi * p.2)))
      Set.univ :=
    (hd_prod.comp ((contDiff_realDispersion.comp contDiff_fst).prodMk
      (contDiff_realDispersion.comp (contDiff_const.mul contDiff_snd)))).contDiffOn
  have hInt : ContDiff ℝ (⊤ : ℕ∞) (fun k : ℝ ↦ ∫ u : unitInterval, (1 : ℝ) •
      dslope (dispersionPhaseProd v J) (realDispersion k)
        (realDispersion (Real.pi * (u : ℝ)))) := by
    simpa only [← contDiffOn_univ] using TauCeti.contDiffOn_integral_smul_of_contDiffOn
      (g := fun _ : unitInterval ↦ (1 : ℝ)) (ι := (Subtype.val : unitInterval → ℝ))
      (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF
      (fun _ _ _ ↦ Set.mem_univ _)
  exact contDiff_const.mul hInt

/-- $2\pi$-periodicity of $k \mapsto I(\omega(k))$. -/
theorem periodic_spectralPV_comp_realDispersion (v : ℕ → ℝ) (J : ℕ) :
    Function.Periodic (fun k : ℝ ↦ spectralPV v J (realDispersion k)) (2 * Real.pi) :=
  fun k ↦ by simp only [realDispersion_add_two_pi]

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

private lemma spectralPV_realDispersion_eq_neg_pi_mul_scatteringLogAmp_Ioo {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) Real.pi) :
    spectralPV v J (realDispersion k) = -Real.pi * scatteringLogAmp v J k := by
  obtain ⟨r, hr, hg_diff⟩ := differentiableOn_jostLog_ball hv
  let g := jostLog v J
  let w := Complex.exp (Complex.I * (k : ℂ))
  have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, w, mul_comm, Complex.norm_exp_ofReal_mul_I] using hr
  have hwinv_mem : w⁻¹ ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, norm_inv, w, mul_comm,
      Complex.norm_exp_ofReal_mul_I] using hr
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball] using zero_lt_one.trans hr
  have hd_w : DifferentiableOn ℂ (dslope g w) (Metric.ball 0 r) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hw_mem)).mpr hg_diff
  have hd_winv : DifferentiableOn ℂ (dslope g w⁻¹) (Metric.ball 0 r) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hwinv_mem)).mpr hg_diff
  have hd_0 : DifferentiableOn ℂ (dslope g 0) (Metric.ball 0 r) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds h0_mem)).mpr hg_diff
  let A : ℂ → ℂ := fun z ↦ -dslope g w z - dslope g w⁻¹ z + dslope g 0 z
  have hA_diff : DifferentiableOn ℂ A (Metric.ball 0 r) :=
    ((hd_w.neg).sub hd_winv).add hd_0
  have hcl_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hr
  have hA_circle : ∮ z in C(0, 1), A z = 0 :=
    (⟨hA_diff.mono (Metric.ball_subset_closedBall.trans hcl_sub), by
      rw [closure_ball 0 one_ne_zero]; exact (hA_diff.mono hcl_sub).continuousOn⟩ :
      DiffContOnCl ℂ A (Metric.ball 0 1)).circleIntegral_eq_zero zero_le_one
  have hA_cont : Continuous fun q : ℝ ↦
      Complex.exp (Complex.I * (q : ℂ)) * A (Complex.exp (Complex.I * (q : ℂ))) := by
    have hmap : ∀ q : ℝ, Complex.exp (Complex.I * (q : ℂ)) ∈ Metric.ball (0 : ℂ) r := fun q ↦ by
      simpa [Metric.mem_ball, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I] using hr
    have hcont_exp : Continuous fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ)) := by fun_prop
    exact hcont_exp.mul (hA_diff.continuousOn.comp_continuous hcont_exp hmap)
  have hcircle_eq : ∮ z in C(0, 1), A z =
      Complex.I * ∫ q in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (q : ℂ)) * A (Complex.exp (Complex.I * (q : ℂ))) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q _ ↦ ?_
    simp only [deriv_circleMap, smul_eq_mul, circleMap_zero, Complex.ofReal_one, one_mul,
      mul_comm (q : ℂ) Complex.I]
    ring
  rw [hcircle_eq, mul_eq_zero] at hA_circle
  have hInt_zero : ∫ q in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (q : ℂ)) * A (Complex.exp (Complex.I * (q : ℂ))) = 0 :=
    hA_circle.resolve_left Complex.I_ne_zero
  have hRe_zero : ∫ q in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * (q : ℂ)) * A (Complex.exp (Complex.I * (q : ℂ)))).re = 0 := by
    have hi : IntervalIntegrable _ volume 0 (2 * Real.pi) :=
      hA_cont.intervalIntegrable 0 (2 * Real.pi)
    simp_rw [← Complex.reCLM_apply]
    change ∫ q in (0 : ℝ)..(2 * Real.pi), Complex.reCLM _ = 0
    rw [Complex.reCLM.intervalIntegral_comp_comm hi, hInt_zero, map_zero]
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
  have hRe_eq : ∀ᵐ (q : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
      (Complex.exp (Complex.I * (q : ℂ)) * A (Complex.exp (Complex.I * (q : ℂ)))).re =
        scatteringLogAmp v J k +
          dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) := by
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
    have hzi0 : z⁻¹ ≠ 0 := inv_ne_zero hzne
    have hstar : z⁻¹ * A z⁻¹ = starRingEnd ℂ (z * A z) := by
      have hz_s : starRingEnd ℂ z = z⁻¹ := by
        dsimp [z]; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_neg]; congr 1; ring
      have hw_s : starRingEnd ℂ w = w⁻¹ := by
        dsimp [w]; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_neg]; congr 1; ring
      have hwi_s : starRingEnd ℂ w⁻¹ = w := by rw [← hw_s, Complex.conj_conj]
      have hz1 : ‖z‖ ≤ 1 := by dsimp [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hw1 : ‖w‖ ≤ 1 := by dsimp [w]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hjz : jostLog v J z⁻¹ = starRingEnd ℂ (jostLog v J z) := by
        rw [← hz_s]; exact jostLog_star hv hz1
      have hjw : jostLog v J w⁻¹ = starRingEnd ℂ (jostLog v J w) := by
        rw [← hw_s]; exact jostLog_star hv hw1
      have hjwi : jostLog v J w = starRingEnd ℂ (jostLog v J w⁻¹) := by
        rw [hjw, Complex.conj_conj]
      dsimp only [A]
      rw [dslope_of_ne _ hzw, dslope_of_ne _ hzwi, dslope_of_ne _ hzne,
        dslope_of_ne _ hziw, dslope_of_ne _ hziwi, dslope_of_ne _ hzi0,
        slope_def_field, slope_def_field, slope_def_field,
        slope_def_field, slope_def_field, slope_def_field,
        show g = jostLog v J from rfl, jostLog_zero]
      simp only [sub_zero, map_mul, map_add, map_sub, map_neg, map_div₀, hz_s, hw_s, hwi_s]
      rw [← hjz, ← hjw, ← hjwi]
      ring
    have h2re : ((2 * (z * A z).re : ℝ) : ℂ) = z * A z + z⁻¹ * A z⁻¹ := by
      rw [hstar, Complex.add_conj]
    have hg_z := jostLog_exp_polar hv q
    have hg_w := jostLog_exp_polar hv k
    have hsin_z : (2 * Complex.sin (q : ℂ) : ℂ) = (-Complex.I) * (z - z⁻¹) := by
      rw [Complex.sin, show -(q : ℂ) * Complex.I = -(Complex.I * (q : ℂ)) by ring,
        show (q : ℂ) * Complex.I = Complex.I * (q : ℂ) by ring, Complex.exp_neg]
      change 2 * ((z⁻¹ - z) * Complex.I / 2) = (-Complex.I) * (z - z⁻¹); ring
    have hsin_w : (2 * Complex.sin (k : ℂ) : ℂ) = (-Complex.I) * (w - w⁻¹) := by
      rw [Complex.sin, show -(k : ℂ) * Complex.I = -(Complex.I * (k : ℂ)) by ring,
        show (k : ℂ) * Complex.I = Complex.I * (k : ℂ) by ring, Complex.exp_neg]
      change 2 * ((w⁻¹ - w) * Complex.I / 2) = (-Complex.I) * (w - w⁻¹); ring
    have hcalc : z * A z + z⁻¹ * A z⁻¹ =
        ((2 * scatteringLogAmp v J k +
          2 * dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) : ℝ) : ℂ) := by
      dsimp only [A]
      rw [dslope_of_ne _ hzw, dslope_of_ne _ hzwi, dslope_of_ne _ hzne,
        dslope_of_ne _ hziw, dslope_of_ne _ hziwi, dslope_of_ne _ hzi0,
        slope_def_field, slope_def_field, slope_def_field,
        slope_def_field, slope_def_field, slope_def_field, sub_zero, sub_zero,
        show g = jostLog v J from rfl, jostLog_zero, sub_zero, sub_zero,
        hg_z.1, hg_z.2, hg_w.1, hg_w.2,
        dslope_of_ne _ hωne, slope_def_field,
        ← deriv_realDispersion_mul_scatteringPhase hv q,
        ← deriv_realDispersion_mul_scatteringPhase hv k]
      push_cast
      rw [realDispersion_sub_eq_circle, hsin_z, hsin_w,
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
      ring
    have hfin := congrArg Complex.re (h2re.trans hcalc)
    simp only [Complex.ofReal_re] at hfin
    linarith
  have hInt_eq : ∫ q in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * (q : ℂ)) * A (Complex.exp (Complex.I * (q : ℂ)))).re =
      ∫ q in (0 : ℝ)..(2 * Real.pi),
        (scatteringLogAmp v J k +
          dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q)) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    exact integral_congr_ae hRe_eq
  have hd_cont : Continuous fun q ↦
      dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) :=
    (continuous_dslope_of_contDiff ((contDiff_dispersionPhaseProd v J).of_le (by simp))).comp
      (continuous_const.prodMk continuous_realDispersion)
  have hadd_int : ∫ q in (0 : ℝ)..(2 * Real.pi),
        (scatteringLogAmp v J k +
          dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q)) =
      2 * Real.pi * scatteringLogAmp v J k +
        ∫ q in (0 : ℝ)..(2 * Real.pi),
          dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hd_cont.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hsym : ∫ q in (0 : ℝ)..(2 * Real.pi),
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) =
      2 * ∫ q in (0 : ℝ)..Real.pi,
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hd_cont.intervalIntegrable 0 Real.pi) (hd_cont.intervalIntegrable Real.pi (2 * Real.pi))]
    have h2nd : ∫ q in Real.pi..(2 * Real.pi),
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) =
        ∫ q in (0 : ℝ)..Real.pi,
          dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun q ↦
          dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q)) (2 * Real.pi)
        (a := Real.pi) (b := 2 * Real.pi)
      have hsym' : ∫ q in Real.pi..(2 * Real.pi),
          dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion (2 * Real.pi - q)) =
          ∫ q in Real.pi..(2 * Real.pi),
            dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) :=
        intervalIntegral.integral_congr fun q _ ↦ by rw [realDispersion_two_pi_sub]
      rw [show 2 * Real.pi - 2 * Real.pi = (0 : ℝ) by ring,
        show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
      rw [← hsym', hsub]
    rw [h2nd, two_mul]
  rw [hRe_zero] at hInt_eq
  rw [hadd_int, hsym, ← spectralPV_realDispersion_eq hv ⟨hk.1.le, hk.2.le⟩] at hInt_eq
  linarith

/-- **Exact Cauchy identity $I(\omega(k)) = -\pi \sigma(k)$** for every admissible potential
$(v, J)$ and every real momentum $k \in \mathbb{R}$. -/
theorem spectralPV_realDispersion_eq_neg_pi_mul_scatteringLogAmp {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) (k : ℝ) :
    spectralPV v J (realDispersion k) = -Real.pi * scatteringLogAmp v J k := by
  have hclosed : IsClosed
      {t : ℝ | spectralPV v J (realDispersion t) = -Real.pi * scatteringLogAmp v J t} :=
    isClosed_eq (contDiff_spectralPV_comp_realDispersion hv).continuous
      (continuous_const.mul (contDiff_scatteringLogAmp hv).continuous)
  have hIcc : Set.Icc (0 : ℝ) Real.pi ⊆
      {t : ℝ | spectralPV v J (realDispersion t) = -Real.pi * scatteringLogAmp v J t} := by
    rw [← closure_Ioo Real.pi_pos.ne]
    exact hclosed.closure_subset_iff.mpr fun t ht ↦
      spectralPV_realDispersion_eq_neg_pi_mul_scatteringLogAmp_Ioo hv ht
  obtain ⟨k₀, hk₀, hω, hσ⟩ := exists_mem_Icc_realDispersion_eq hv k
  rw [← hω, ← hσ]; exact hIcc hk₀

/-- Endpoint formula $I(0) = -\pi \ln \hat{F}(1)$. -/
theorem spectralPV_zero_eq_neg_pi_log {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    spectralPV v J 0 = -Real.pi * Real.log ((jostPoly v J).eval 1) := by
  have h := spectralPV_realDispersion_eq_neg_pi_mul_scatteringLogAmp hv 0
  rw [realDispersion_zero] at h
  have hlog := (jostLog_ofReal_eq_log hv (by norm_num : |(1 : ℝ)| ≤ 1)).2
  rw [scatteringLogAmp_def] at h; dsimp only at h
  rw [show Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) by simp, hlog] at h
  simpa only [Complex.ofReal_re] using h

/-- Endpoint formula $I(4) = -\pi \ln \hat{F}(-1)$. -/
theorem spectralPV_four_eq_neg_pi_log {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    spectralPV v J 4 = -Real.pi * Real.log ((jostPoly v J).eval (-1)) := by
  have h := spectralPV_realDispersion_eq_neg_pi_mul_scatteringLogAmp hv Real.pi
  rw [realDispersion_pi] at h
  have hlog := (jostLog_ofReal_eq_log hv (by norm_num : |(-1 : ℝ)| ≤ 1)).2
  rw [scatteringLogAmp_def] at h; dsimp only at h
  rw [show Complex.exp (Complex.I * (Real.pi : ℂ)) = ((-1 : ℝ) : ℂ) by
      rw [mul_comm, Complex.exp_pi_mul_I]; norm_num, hlog] at h
  simpa only [Complex.ofReal_re] using h

/-- Mean-zero identity $\int_0^{2\pi} \sigma(k)\,\mathrm{d}k = 0$ via Cauchy's theorem for
$(\mathrm{jostLog}(z) - 0) / z$. -/
theorem integral_scatteringLogAmp_eq_zero {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∫ k in (0 : ℝ)..(2 * Real.pi), scatteringLogAmp v J k = 0 := by
  obtain ⟨r, hr, hg_diff⟩ := differentiableOn_jostLog_ball hv
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball] using zero_lt_one.trans hr
  have hd_0 : DifferentiableOn ℂ (dslope (jostLog v J) 0) (Metric.ball 0 r) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds h0_mem)).mpr hg_diff
  have hcl_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hr
  have hcircle : ∮ z in C(0, 1), dslope (jostLog v J) 0 z = 0 :=
    (⟨hd_0.mono (Metric.ball_subset_closedBall.trans hcl_sub), by
      rw [closure_ball 0 one_ne_zero]; exact (hd_0.mono hcl_sub).continuousOn⟩ :
      DiffContOnCl ℂ (dslope (jostLog v J) 0) (Metric.ball 0 1)).circleIntegral_eq_zero
      zero_le_one
  have hcont_g : Continuous fun k : ℝ ↦ jostLog v J (Complex.exp (Complex.I * (k : ℂ))) := by
    have hmap : ∀ k : ℝ, Complex.exp (Complex.I * (k : ℂ)) ∈ Metric.ball (0 : ℂ) r := fun k ↦ by
      simpa [Metric.mem_ball, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I] using hr
    exact hg_diff.continuousOn.comp_continuous (by fun_prop) hmap
  have heq_I : ∮ z in C(0, 1), dslope (jostLog v J) 0 z =
      Complex.I * ∫ k in (0 : ℝ)..(2 * Real.pi),
        jostLog v J (Complex.exp (Complex.I * (k : ℂ))) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    let z := Complex.exp (Complex.I * (k : ℂ))
    have hzne : z ≠ 0 := Complex.exp_ne_zero _
    simp only [deriv_circleMap, smul_eq_mul, circleMap_zero, Complex.ofReal_one, one_mul,
      mul_comm (k : ℂ) Complex.I]
    change (z * Complex.I) * dslope (jostLog v J) 0 z = Complex.I * jostLog v J z
    rw [dslope_of_ne _ hzne, slope_def_field, sub_zero, jostLog_zero, sub_zero]
    field_simp [hzne]
  rw [heq_I, mul_eq_zero] at hcircle
  have hzero := hcircle.resolve_left Complex.I_ne_zero
  have hre := congrArg Complex.re hzero
  rw [← Complex.reCLM_apply] at hre
  change Complex.reCLM (∫ k in (0 : ℝ)..(2 * Real.pi),
      jostLog v J (Complex.exp (Complex.I * (k : ℂ)))) = 0 at hre
  rw [← Complex.reCLM.intervalIntegral_comp_comm (hcont_g.intervalIntegrable 0 (2 * Real.pi))]
    at hre
  simpa only [scatteringLogAmp_def, Complex.reCLM_apply] using hre

/-- **Mean-zero theorem (Eq. (4.28))**: $\int_0^{2\pi} I(\omega(k))\,\mathrm{d}k = 0$. -/
theorem integral_spectralPV_realDispersion_eq_zero {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∫ k in (0 : ℝ)..(2 * Real.pi), spectralPV v J (realDispersion k) = 0 := by
  simp_rw [spectralPV_realDispersion_eq_neg_pi_mul_scatteringLogAmp hv,
    intervalIntegral.integral_const_mul, integral_scatteringLogAmp_eq_zero hv, mul_zero]

end Papers.arxiv_1404_4325
