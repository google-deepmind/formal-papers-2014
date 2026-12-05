module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.Defs

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Oscillatory Estimates

Uniform Riemann–Lebesgue decay of indefinite oscillatory integrals, lower bounds and mean-zero
invariance of the oscillatory moduli $\rho(m)$, the oscillatory decay ratio predicate, and
discrete harmonic convolution estimates for Alp Arslan Kıraç, *On the Riesz Basisness of Systems
Composed of Root Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.tendstoUniformlyOn_oscillatoryIntegral`,
  `SturmLiouville.tendsto_sSup_norm_oscillatoryIntegral`,
  `SturmLiouville.tendsto_potentialFourierCoeff_cocompact`,
  `SturmLiouville.tendsto_oscillatoryModulus_zero`,
  `SturmLiouville.tendsto_periodicRho_zero`,
  `SturmLiouville.tendsto_antiperiodicRho_zero`: uniform Riemann–Lebesgue convergence on $[0, 1]$
  and vanishing at infinity of Fourier coefficients and oscillatory moduli for $q \in L^1([0, 1])$.
* `SturmLiouville.meanZeroPotential`,
  `SturmLiouville.norm_oscillatoryIntegral_zero_le_oscillatoryModulus`,
  `SturmLiouville.exists_pos_oscillatoryModulus_ge_inv`,
  `SturmLiouville.exists_pos_periodicRho_ge_inv`,
  `SturmLiouville.exists_pos_antiperiodicRho_ge_inv`,
  `SturmLiouville.oscillatoryModulus_meanZeroPotential_le`,
  `SturmLiouville.HasOscillatoryDecayRatio`: zero-mean potential shift, $K^{-1}$ lower bound for
  non-a.e.-zero potentials, and the oscillatory decay ratio hypothesis.
* `SturmLiouville.summable_inv_natAbs_mul_sub`,
  `SturmLiouville.exists_tsum_inv_natAbs_mul_sub_le`,
  `SturmLiouville.exists_tsum_inv_natAbs_mul_sub_le_of_two_le`,
  `SturmLiouville.summable_inv_sq_mul_sub_sq`,
  `SturmLiouville.exists_tsum_inv_sq_mul_sub_sq_le`: discrete harmonic and squared-harmonic
  convolution bounds over $\mathbb{Z} \setminus \{0, K\}$.

## Source correspondence

* Uniform Riemann–Lebesgue lemma (Lemma 1) and vanishing of $\rho(m)$ (lines 333–340):
  `SturmLiouville.tendstoUniformlyOn_oscillatoryIntegral`,
  `SturmLiouville.tendsto_sSup_norm_oscillatoryIntegral`,
  `SturmLiouville.tendsto_potentialFourierCoeff_cocompact`,
  `SturmLiouville.tendsto_oscillatoryModulus_zero`,
  `SturmLiouville.tendsto_periodicRho_zero`,
  `SturmLiouville.tendsto_antiperiodicRho_zero`.
* Mean-zero reduction, oscillatory decay ratio Eq. (8), and lower bound
  Eq. (43) (lines 137, 167–170, 412–424, 538–550):
  `SturmLiouville.meanZeroPotential`, `SturmLiouville.oscillatoryModulus_meanZeroPotential_le`,
  `SturmLiouville.norm_oscillatoryIntegral_zero_le_oscillatoryModulus`,
  `SturmLiouville.exists_pos_oscillatoryModulus_ge_inv`,
  `SturmLiouville.exists_pos_periodicRho_ge_inv`,
  `SturmLiouville.exists_pos_antiperiodicRho_ge_inv`,
  `SturmLiouville.HasOscillatoryDecayRatio`,
  `SturmLiouville.HasOscillatoryDecayRatio.of_asympSim`.
* Discrete harmonic convolution estimate Eq. (22) (line 282):
  `SturmLiouville.summable_inv_natAbs_mul_sub`,
  `SturmLiouville.exists_tsum_inv_natAbs_mul_sub_le`,
  `SturmLiouville.exists_tsum_inv_natAbs_mul_sub_le_of_two_le`,
  `SturmLiouville.summable_inv_sq_mul_sub_sq`,
  `SturmLiouville.exists_tsum_inv_sq_mul_sub_sq_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Uniform Riemann–Lebesgue lemma and decay of oscillatory moduli -/

private lemma intervalIntegrable_of_integrableOn_unit {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IntegrableOn f (Icc (0 : ℝ) 1) volume) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hf.mono_set Ioc_subset_Icc_self

private lemma norm_cexp_two_pi_int_mul (n : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * x)‖ = 1 := by
  have h : Complex.I * 2 * (n : ℂ) * Real.pi * x =
      ((2 * (n : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma hasDerivAt_cexp_linear (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  rw [mul_comm c (Complex.exp (c * (x : ℂ)))]
  exact hlin.cexp

private lemma intervalIntegrable_oscillatory_unit {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) :
    IntervalIntegrable (fun t ↦ q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t))
      volume 0 1 := by
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)) := by
    have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
    fun_prop
  exact (intervalIntegrable_of_integrableOn_unit hq).mul_continuousOn hcont.continuousOn

private lemma norm_oscillatoryIntegral_sub_le_l1 {p q : ℝ → ℂ}
    (hp : IntegrableOn p (Icc (0 : ℝ) 1) volume)
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (n : ℤ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖oscillatoryIntegral p n x - oscillatoryIntegral q n x‖ ≤
      ∫ t in Icc (0 : ℝ) 1, ‖p t - q t‖ := by
  have hsub_uIcc : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2
  have hp_int := (intervalIntegrable_oscillatory_unit hp n).mono_set hsub_uIcc
  have hq_int := (intervalIntegrable_oscillatory_unit hq n).mono_set hsub_uIcc
  rw [oscillatoryIntegral_def, oscillatoryIntegral_def,
    ← intervalIntegral.integral_sub hp_int hq_int]
  have hnorm_eq : ∀ t : ℝ,
      ‖p t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) -
        q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)‖ = ‖p t - q t‖ := fun t ↦ by
    rw [← sub_mul, norm_mul, norm_cexp_two_pi_int_mul, mul_one]
  have hnorm_int : IntervalIntegrable (fun t ↦ ‖p t - q t‖) volume 0 1 :=
    intervalIntegrable_of_integrableOn_unit (Integrable.norm (hp.sub hq))
  calc
    ‖∫ t in (0 : ℝ)..x, (p t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) -
        q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t))‖
        ≤ ∫ t in (0 : ℝ)..x, ‖p t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) -
            q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hx.1
    _ = ∫ t in (0 : ℝ)..x, ‖p t - q t‖ := by simp_rw [hnorm_eq]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖p t - q t‖ :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_int
    _ = ∫ t in Icc (0 : ℝ) 1, ‖p t - q t‖ := by
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]

private lemma norm_integral_cexp_two_pi_le {m : ℤ} (hm : m ≠ 0) (x : ℝ) :
    ‖∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * 2 * (m : ℂ) * Real.pi * t)‖ ≤
      1 / (Real.pi * |(m : ℝ)|) := by
  set ω : ℂ := Complex.I * 2 * (m : ℂ) * Real.pi
  have hω_norm : ‖ω‖ = 2 * Real.pi * |(m : ℝ)| := by
    dsimp only [ω]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat,
      Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  have hω_pos : 0 < ‖ω‖ := by
    rw [hω_norm]
    have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
    positivity
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp hω_pos.ne'
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (ω * (s : ℂ)) / ω)
        (Complex.exp (ω * (t : ℂ))) t := fun t _ ↦ by
    convert (hasDerivAt_cexp_linear ω t).div_const ω using 1
    exact (mul_div_cancel_left₀ _ hω_ne).symm
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (ω * (t : ℂ))) := by
    have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
    fun_prop
  have heq : (∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * 2 * (m : ℂ) * Real.pi * t)) =
      Complex.exp (ω * (x : ℂ)) / ω - Complex.exp (ω * ((0 : ℝ) : ℂ)) / ω := by
    have hcongr : (∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * 2 * (m : ℂ) * Real.pi * t)) =
        ∫ t in (0 : ℝ)..x, Complex.exp (ω * (t : ℂ)) :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp only [ω]
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  rw [heq, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← sub_div, norm_div, hω_norm]
  have hnum : ‖Complex.exp (ω * (x : ℂ)) - 1‖ ≤ 2 := by
    have hexp1 : ‖Complex.exp (ω * (x : ℂ))‖ = 1 := by
      have hωx : ω * (x : ℂ) = Complex.I * 2 * (m : ℂ) * Real.pi * x := by dsimp only [ω]
      rw [hωx, norm_cexp_two_pi_int_mul]
    calc
      ‖Complex.exp (ω * (x : ℂ)) - 1‖ ≤ ‖Complex.exp (ω * (x : ℂ))‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [hexp1, norm_one]; norm_num
  calc
    ‖Complex.exp (ω * (x : ℂ)) - 1‖ / (2 * Real.pi * |(m : ℝ)|)
        ≤ 2 / (2 * Real.pi * |(m : ℝ)|) := by gcongr
    _ = 1 / (Real.pi * |(m : ℝ)|) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hm)
        field_simp

private lemma l1_le_hillSpace_norm (h : HillSpace) :
    (∫ x in Icc (0 : ℝ) 1, ‖h x‖) ≤ ‖h‖ := by
  have hsq : (∫ x in Icc (0 : ℝ) 1, ‖h x‖ ^ 2) = ‖h‖ ^ 2 := by
    have hinner := MeasureTheory.L2.inner_def (𝕜 := ℂ) h h
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    rw [hre]
    have hint : Integrable (fun x ↦ (⟪h x, h x⟫_ℂ : ℂ)) (volume.restrict (Icc (0 : ℝ) 1)) :=
      MeasureTheory.L2.integrable_inner h h
    have hpull := (RCLike.reCLM (K := ℂ)).integral_comp_comm hint
    dsimp only [RCLike.reCLM_apply] at hpull
    rw [← hpull]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [inner_self_eq_norm_sq]
  have hint_norm : Integrable (fun x ↦ ‖h x‖) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (Lp.memLp h).integrable one_le_two |>.norm
  have hint_sq : Integrable (fun x ↦ ‖h x‖ ^ 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (Lp.memLp h).integrable_norm_pow (by norm_num)
  by_cases hh : ‖h‖ = 0
  · rw [hh]
    have h0 : h = 0 := norm_eq_zero.mp hh
    subst h0
    have hae : (fun x ↦ ‖(0 : HillSpace) x‖) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Icc (0 : ℝ) 1))] with x hx
      rw [hx, Pi.zero_apply, norm_zero]
    rw [integral_congr_ae hae, integral_zero]
  · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh)
    have hpt : ∀ x : ℝ, ‖h x‖ ≤ ‖h x‖ ^ 2 / (2 * ‖h‖) + ‖h‖ / 2 := fun x ↦ by
      have hnonneg : 0 ≤ (‖h x‖ - ‖h‖) ^ 2 := sq_nonneg _
      have hcomb : ‖h x‖ ^ 2 / (2 * ‖h‖) + ‖h‖ / 2 = (‖h x‖ ^ 2 + ‖h‖ ^ 2) / (2 * ‖h‖) := by
        field_simp
      rw [hcomb, le_div_iff₀ (by positivity)]
      nlinarith
    have hconst_int : Integrable (fun _ : ℝ ↦ ‖h‖ / 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hconst_val : (∫ _ in Icc (0 : ℝ) 1, (‖h‖ / 2)) = ‖h‖ / 2 := by simp
    calc
      (∫ x in Icc (0 : ℝ) 1, ‖h x‖)
          ≤ ∫ x in Icc (0 : ℝ) 1, (‖h x‖ ^ 2 / (2 * ‖h‖) + ‖h‖ / 2) :=
        integral_mono hint_norm ((hint_sq.div_const _).add hconst_int) hpt
      _ = (∫ x in Icc (0 : ℝ) 1, ‖h x‖ ^ 2) / (2 * ‖h‖) + ‖h‖ / 2 := by
        rw [integral_add (hint_sq.div_const _) hconst_int, integral_div, hconst_val]
      _ = ‖h‖ := by
        rw [hsq]
        field_simp
        ring

private lemma exists_trigPoly_approx_l1 {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℤ) (c : ℤ → ℂ),
      (∫ x in Icc (0 : ℝ) 1, ‖q x - ∑ k ∈ F, c k * hillModeFun 0 k x‖) < ε := by
  let clamp : ℕ → ℂ → ℂ := fun n z ↦ (((n + 1 : ℝ) / max (n + 1 : ℝ) ‖z‖ : ℝ) : ℂ) * z
  have hclamp_cont : ∀ n : ℕ, Continuous (clamp n) := fun n ↦ by
    have hne : ∀ z : ℂ, max (n + 1 : ℝ) ‖z‖ ≠ 0 := fun z ↦ by
      have : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      exact (lt_of_lt_of_le this (le_max_left _ _)).ne'
    have hreal : Continuous (fun z : ℂ ↦ (n + 1 : ℝ) / max (n + 1 : ℝ) ‖z‖) :=
      continuous_const.div (continuous_const.max continuous_norm) hne
    exact (Complex.continuous_ofReal.comp hreal).mul continuous_id
  have hclamp_le : ∀ (n : ℕ) (z : ℂ), ‖clamp n z‖ ≤ (n + 1 : ℝ) := fun n z ↦ by
    dsimp only [clamp]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hclamp_sub_le : ∀ (n : ℕ) (z : ℂ), ‖z - clamp n z‖ ≤ ‖z‖ := fun n z ↦ by
    dsimp only [clamp]
    by_cases hz : ‖z‖ ≤ (n + 1 : ℝ)
    · rw [max_eq_left hz, div_self (by positivity), Complex.ofReal_one, one_mul, sub_self,
        norm_zero]
      exact norm_nonneg z
    · push Not at hz
      have hz_pos : 0 < ‖z‖ := lt_trans (by positivity) hz
      rw [max_eq_right hz.le]
      have hfactor : z - (((n + 1 : ℝ) / ‖z‖ : ℝ) : ℂ) * z =
          (((1 - (n + 1 : ℝ) / ‖z‖ : ℝ) : ℂ)) * z := by push_cast; ring
      have hsub_nonneg : 0 ≤ 1 - (n + 1 : ℝ) / ‖z‖ := by
        rw [sub_nonneg, div_le_one hz_pos]
        exact hz.le
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsub_nonneg]
      nlinarith [div_mul_cancel₀ (n + 1 : ℝ) hz_pos.ne']
  have hclamp_tendsto : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ ‖q x - clamp n (q x)‖) atTop (𝓝 0) :=
    fun x ↦ tendsto_nhds_of_eventually_eq <| by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖q x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : ‖q x‖ ≤ (n + 1 : ℝ) := by
        calc ‖q x‖ ≤ (N : ℝ) := hN
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
          _ ≤ (n + 1 : ℝ) := by linarith
      dsimp only [clamp]
      rw [max_eq_left hle, div_self (by positivity), Complex.ofReal_one, one_mul, sub_self,
        norm_zero]
  have hdct : Tendsto (fun n : ℕ ↦ ∫ x in Icc (0 : ℝ) 1, ‖q x - clamp n (q x)‖)
      atTop (𝓝 (∫ _ in Icc (0 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖q x‖)
      (fun n ↦ (hq.aestronglyMeasurable.sub
        ((hclamp_cont n).comp_aestronglyMeasurable hq.aestronglyMeasurable)).norm)
      hq.norm
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hclamp_sub_le n (q x))
      (Eventually.of_forall hclamp_tendsto)
  rw [integral_zero] at hdct
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdct (ε / 2) (by positivity)
  have hN_lt : (∫ x in Icc (0 : ℝ) 1, ‖q x - clamp N (q x)‖) < ε / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
    exact h
  have hmemLp : MemLp (fun x ↦ clamp N (q x)) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound ((hclamp_cont N).comp_aestronglyMeasurable hq.aestronglyMeasurable) (N + 1 : ℝ)
      (Eventually.of_forall fun x ↦ hclamp_le N (q x))
  set g : HillSpace := hmemLp.toLp (fun x ↦ clamp N (q x))
  have hhasSum : HasSum (fun k : ℤ ↦ ((hillModeBasis 0).repr g k) • hillMode 0 k) g := by
    simpa only [hillModeBasis_apply] using (hillModeBasis 0).hasSum_repr g
  obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.mp hhasSum (ε / 2) (by positivity)).exists
  let c : ℤ → ℂ := fun k ↦ (hillModeBasis 0).repr g k
  refine ⟨F, c, ?_⟩
  let p : ℝ → ℂ := fun x ↦ ∑ k ∈ F, c k * hillModeFun 0 k x
  have hp_int : IntegrableOn p (Icc (0 : ℝ) 1) volume := by
    have hp_cont : Continuous p := by dsimp only [p]; fun_prop
    exact hp_cont.integrableOn_Icc
  have hsum_coe : ∀ G : Finset ℤ, ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      (∑ k ∈ G, c k • hillMode 0 k : HillSpace) x = ∑ k ∈ G, c k * hillModeFun 0 k x := by
    intro G
    classical
    induction G using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Icc (0 : ℝ) 1))] with x hx
      simpa using hx
    | insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (c a • hillMode 0 a) (∑ k ∈ s, c k • hillMode 0 k),
        Lp.coeFn_smul (c a) (hillMode 0 a), coeFn_hillMode 0 a, ih] with x hadd hsmul hm hs
      simp only [Finset.sum_insert ha]
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hm, smul_eq_mul, hs]
  have hgp_l1 : (∫ x in Icc (0 : ℝ) 1, ‖clamp N (q x) - p x‖) < ε / 2 := by
    have hae : (fun x ↦ ‖clamp N (q x) - p x‖) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun x ↦ ‖(g - ∑ k ∈ F, c k • hillMode 0 k : HillSpace) x‖ := by
      filter_upwards [Lp.coeFn_sub g (∑ k ∈ F, c k • hillMode 0 k), hmemLp.coeFn_toLp,
        hsum_coe F] with x hsub hg hp'
      rw [hsub, Pi.sub_apply, hg, hp']
    rw [integral_congr_ae hae]
    calc
      (∫ x in Icc (0 : ℝ) 1, ‖(g - ∑ k ∈ F, c k • hillMode 0 k : HillSpace) x‖)
          ≤ ‖g - ∑ k ∈ F, c k • hillMode 0 k‖ := l1_le_hillSpace_norm _
      _ = dist (∑ k ∈ F, c k • hillMode 0 k) g := by rw [dist_comm, dist_eq_norm]
      _ < ε / 2 := hF
  have hqp_int₁ : IntegrableOn (fun x ↦ ‖q x - clamp N (q x)‖) (Icc (0 : ℝ) 1) volume :=
    (hq.sub (hmemLp.integrable one_le_two)).norm
  have hqp_int₂ : IntegrableOn (fun x ↦ ‖clamp N (q x) - p x‖) (Icc (0 : ℝ) 1) volume :=
    ((hmemLp.integrable one_le_two).sub hp_int).norm
  have hqp_int₀ : IntegrableOn (fun x ↦ ‖q x - p x‖) (Icc (0 : ℝ) 1) volume :=
    (hq.sub hp_int).norm
  calc
    (∫ x in Icc (0 : ℝ) 1, ‖q x - p x‖)
        ≤ ∫ x in Icc (0 : ℝ) 1, (‖q x - clamp N (q x)‖ + ‖clamp N (q x) - p x‖) :=
      integral_mono hqp_int₀ (hqp_int₁.add hqp_int₂) fun x ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = (∫ x in Icc (0 : ℝ) 1, ‖q x - clamp N (q x)‖) +
          (∫ x in Icc (0 : ℝ) 1, ‖clamp N (q x) - p x‖) :=
      integral_add hqp_int₁ hqp_int₂
    _ < ε / 2 + ε / 2 := add_lt_add hN_lt hgp_l1
    _ = ε := add_halves ε

/-- **Uniform Riemann–Lebesgue lemma on $[0, 1]$.** For $q \in L^1([0, 1])$, the indefinite
oscillatory integrals $x \mapsto \int_0^x q(t) e^{i 2 n \pi t}\,dt$ converge to $0$ uniformly on
$[0, 1]$ as $|n| \to \infty$. -/
theorem tendstoUniformlyOn_oscillatoryIntegral {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    TendstoUniformlyOn (fun n : ℤ ↦ oscillatoryIntegral q n) 0
      (Filter.cocompact ℤ) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨F, c, hFc⟩ := exists_trigPoly_approx_l1 hq (half_pos hε)
  let p : ℝ → ℂ := fun x ↦ ∑ k ∈ F, c k * hillModeFun 0 k x
  have hp_cont : Continuous p := by
    dsimp only [p]
    fun_prop
  have hp_int : IntegrableOn p (Icc (0 : ℝ) 1) volume :=
    hp_cont.integrableOn_Icc
  let S : ℝ := ∑ k ∈ F, ‖c k‖
  let K₀ : ℕ := F.sup Int.natAbs
  obtain ⟨M, hM⟩ := exists_nat_gt (S / (ε / 2))
  have hM_pos : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le M)
  let B : ℤ := (K₀ + M + 1 : ℕ)
  have hcomp : (Set.Icc (-B) B)ᶜ ∈ Filter.cocompact ℤ :=
    (Set.finite_Icc (-B) B).isCompact.compl_mem_cocompact
  filter_upwards [hcomp] with n hn x hx
  rw [Pi.zero_apply, dist_zero_left]
  have hn_abs : (B : ℤ) < |n| := by
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hlt | hgt
    · exact lt_abs.mpr (Or.inr (by omega))
    · exact lt_abs.mpr (Or.inl hgt)
  have hp_osc : ‖oscillatoryIntegral p n x‖ < ε / 2 := by
    have hp_sum : oscillatoryIntegral p n x =
        ∑ k ∈ F, c k * ∫ t in (0 : ℝ)..x,
          Complex.exp (Complex.I * 2 * ((k + n : ℤ) : ℂ) * Real.pi * t) := by
      rw [oscillatoryIntegral_def]
      have hterm : ∀ t : ℝ,
          p t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) =
            ∑ k ∈ F, c k *
              Complex.exp (Complex.I * 2 * ((k + n : ℤ) : ℂ) * Real.pi * t) := fun t ↦ by
        dsimp only [p]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hillModeFun_def, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hterm]
      have hint_sum : ∀ G : Finset ℤ,
          (∫ t in (0 : ℝ)..x, ∑ k ∈ G, c k *
            Complex.exp (Complex.I * 2 * ((k + n : ℤ) : ℂ) * Real.pi * t)) =
            ∑ k ∈ G, c k * ∫ t in (0 : ℝ)..x,
              Complex.exp (Complex.I * 2 * ((k + n : ℤ) : ℂ) * Real.pi * t) := by
        intro G
        classical
        induction G using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have ha_cont : Continuous (fun t : ℝ ↦
              c a * Complex.exp (Complex.I * 2 * ((a + n : ℤ) : ℂ) * Real.pi * t)) := by
            have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
            fun_prop
          have hs_cont : Continuous (fun t : ℝ ↦ ∑ k ∈ s,
              c k * Complex.exp (Complex.I * 2 * ((k + n : ℤ) : ℂ) * Real.pi * t)) := by
            have hcoe : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
            fun_prop
          simp_rw [Finset.sum_insert ha]
          rw [intervalIntegral.integral_add (ha_cont.intervalIntegrable 0 x)
            (hs_cont.intervalIntegrable 0 x), intervalIntegral.integral_const_mul, ih]
      exact hint_sum F
    rw [hp_sum]
    have hterm_le : ∀ k ∈ F,
        ‖c k * ∫ t in (0 : ℝ)..x,
          Complex.exp (Complex.I * 2 * ((k + n : ℤ) : ℂ) * Real.pi * t)‖ ≤
          ‖c k‖ / (M + 1 : ℝ) := fun k hk ↦ by
      have hk_le : |k| ≤ (K₀ : ℤ) := by
        have h1 : k.natAbs ≤ K₀ := Finset.le_sup (f := Int.natAbs) hk
        have h2 : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
        omega
      have hkn_gt : (M + 1 : ℤ) ≤ |k + n| := by
        have htri : |n| ≤ |k + n| + |k| := by
          have := abs_add_le (k + n) (-k)
          simpa using this
        omega
      have hkn_ne : k + n ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hkn_gt
        omega
      rw [norm_mul]
      have hint_le := norm_integral_cexp_two_pi_le hkn_ne x
      have hden_ge : (M + 1 : ℝ) ≤ Real.pi * |((k + n : ℤ) : ℝ)| := by
        have hcast : (M + 1 : ℝ) ≤ |((k + n : ℤ) : ℝ)| := by
          exact_mod_cast hkn_gt
        have hpi_gt : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        nlinarith
      calc
        ‖c k‖ * ‖∫ t in (0 : ℝ)..x,
            Complex.exp (Complex.I * 2 * ((k + n : ℤ) : ℂ) * Real.pi * t)‖
            ≤ ‖c k‖ * (1 / (Real.pi * |((k + n : ℤ) : ℝ)|)) := by gcongr
        _ ≤ ‖c k‖ * (1 / (M + 1 : ℝ)) := by
            gcongr
        _ = ‖c k‖ / (M + 1 : ℝ) := mul_one_div _ _
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc
      ‖∑ k ∈ F, c k * ∫ t in (0 : ℝ)..x,
          Complex.exp (Complex.I * 2 * ((k + n : ℤ) : ℂ) * Real.pi * t)‖
          ≤ ∑ k ∈ F, ‖c k * ∫ t in (0 : ℝ)..x,
              Complex.exp (Complex.I * 2 * ((k + n : ℤ) : ℂ) * Real.pi * t)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ F, ‖c k‖ / (M + 1 : ℝ) := Finset.sum_le_sum hterm_le
      _ = S / (M + 1 : ℝ) := (Finset.sum_div F (fun k ↦ ‖c k‖) (M + 1 : ℝ)).symm
      _ < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hM' := (div_lt_iff₀ (half_pos hε)).mp hM
        nlinarith
  have hdiff := norm_oscillatoryIntegral_sub_le_l1 hq hp_int n hx
  have htri : ‖oscillatoryIntegral q n x‖ ≤
      ‖oscillatoryIntegral q n x - oscillatoryIntegral p n x‖ + ‖oscillatoryIntegral p n x‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (oscillatoryIntegral q n x - oscillatoryIntegral p n x)
        (oscillatoryIntegral p n x)
  linarith

/-- Uniform vanishing of $\sup_{0 \le x \le 1} |\int_0^x q(t) e^{i 2 n \pi t}\,dt|$ as
$|n| \to \infty$ for $q \in L^1([0, 1])$. -/
theorem tendsto_sSup_norm_oscillatoryIntegral {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    Tendsto (fun n : ℤ ↦ sSup ((fun x ↦ ‖oscillatoryIntegral q n x‖) '' Set.Icc (0 : ℝ) 1))
      (Filter.cocompact ℤ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_oscillatoryIntegral hq)
    (ε / 2) (half_pos hε)] with n hn
  have hnonneg : 0 ≤ sSup ((fun x ↦ ‖oscillatoryIntegral q n x‖) '' Icc (0 : ℝ) 1) :=
    Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)
  have hle : sSup ((fun x ↦ ‖oscillatoryIntegral q n x‖) '' Icc (0 : ℝ) 1) ≤ ε / 2 := by
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hn x hx
    rw [Pi.zero_apply, dist_zero_left] at hx'
    exact hx'.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- Classical Riemann–Lebesgue decay $q_n \to 0$ as $|n| \to \infty$ for $q \in L^1([0, 1])$. -/
theorem tendsto_potentialFourierCoeff_cocompact {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    Tendsto (potentialFourierCoeff q) (Filter.cocompact ℤ) (𝓝 0) := by
  have hneg : Tendsto (fun m : ℤ ↦ -m) (Filter.cocompact ℤ) (Filter.cocompact ℤ) :=
    (Homeomorph.neg ℤ).isClosedEmbedding.tendsto_cocompact
  have h1 := ((tendstoUniformlyOn_oscillatoryIntegral hq).tendsto_at
    (right_mem_Icc.mpr zero_le_one)).comp hneg
  simpa only [Function.comp_def, Pi.zero_apply, oscillatoryIntegral_one_eq_potentialFourierCoeff]
    using h1

private lemma tendsto_natCast_cocompact_int :
    Tendsto (fun K : ℕ ↦ (K : ℤ)) Filter.atTop (Filter.cocompact ℤ) := by
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro s hs
  obtain ⟨B, hB⟩ := hs.bddAbove
  filter_upwards [eventually_gt_atTop B.natAbs] with K hK hsK
  have hle : (K : ℤ) ≤ B := hB hsK
  have habs : B ≤ (B.natAbs : ℤ) := le_trans (le_abs_self B) (Int.natCast_natAbs B).ge
  omega

/-- Decay $\mathrm{oscillatoryModulus}(q, K) \to 0$ as $K \to \infty$ for $q \in L^1([0, 1])$. -/
theorem tendsto_oscillatoryModulus_zero {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    Tendsto (oscillatoryModulus q) Filter.atTop (𝓝 0) := by
  have hpos := (tendsto_sSup_norm_oscillatoryIntegral hq).comp tendsto_natCast_cocompact_int
  have hneg_map : Tendsto (fun K : ℕ ↦ -(K : ℤ)) Filter.atTop (Filter.cocompact ℤ) :=
    (Homeomorph.neg ℤ).isClosedEmbedding.tendsto_cocompact.comp tendsto_natCast_cocompact_int
  have hneg := (tendsto_sSup_norm_oscillatoryIntegral hq).comp hneg_map
  have hmax := hneg.max hpos
  rw [max_self] at hmax
  simpa only [Function.comp_def, ← oscillatoryModulus_def] using hmax

/-- Decay $\rho(m) \to 0$ as $m \to \infty$ for the periodic oscillatory modulus of
$q \in L^1([0, 1])$. -/
theorem tendsto_periodicRho_zero {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    Tendsto (periodicRho q) Filter.atTop (𝓝 0) := by
  have h2m : Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m two_pos) tendsto_id
  simpa only [Function.comp_def, ← periodicRho_def] using
    (tendsto_oscillatoryModulus_zero hq).comp h2m

/-- Decay $\rho(m) \to 0$ as $m \to \infty$ for the antiperiodic oscillatory modulus of
$q \in L^1([0, 1])$. -/
theorem tendsto_antiperiodicRho_zero {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    Tendsto (antiperiodicRho q) Filter.atTop (𝓝 0) := by
  have h2m1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun m : ℕ ↦ show m ≤ 2 * m + 1 by omega) tendsto_id
  simpa only [Function.comp_def, ← antiperiodicRho_def] using
    (tendsto_oscillatoryModulus_zero hq).comp h2m1

/-! ### Mean-zero potential, oscillatory modulus lower bound, and `HasOscillatoryDecayRatio` -/

/-- Potential shifted by its mean Fourier coefficient $q_0$ so that its zero-th Fourier coefficient
on $[0, 1]$ vanishes. -/
def meanZeroPotential (q : ℝ → ℂ) (x : ℝ) : ℂ :=
  q x - potentialFourierCoeff q 0

theorem meanZeroPotential_def (q : ℝ → ℂ) :
    meanZeroPotential q = fun x ↦ q x - potentialFourierCoeff q 0 := by rfl

@[simp, grind =]
theorem meanZeroPotential_apply (q : ℝ → ℂ) (x : ℝ) :
    meanZeroPotential q x = q x - potentialFourierCoeff q 0 := by rfl

/-- Integrability of `meanZeroPotential q` on $[0, 1]$ for $q \in L^1([0, 1])$. -/
theorem integrableOn_meanZeroPotential {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    IntegrableOn (meanZeroPotential q) (Set.Icc (0 : ℝ) 1) volume :=
  hq.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))

private lemma potentialFourierCoeff_const (c : ℂ) (m : ℤ) :
    potentialFourierCoeff (fun _ : ℝ ↦ c) m = if m = 0 then c else 0 := by
  rw [potentialFourierCoeff_def]
  have h := TauCeti.fourierCoeffOn_const_add_mul_fourier (a := (0 : ℝ)) (b := 1) zero_lt_one c 0 0 m
  simpa [Pi.single_apply, eq_comm] using h

/-- The zero-th Fourier coefficient of `meanZeroPotential q` vanishes for $q \in L^1([0, 1])$. -/
theorem potentialFourierCoeff_meanZeroPotential_zero {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    potentialFourierCoeff (meanZeroPotential q) 0 = 0 := by
  rw [meanZeroPotential_def,
    potentialFourierCoeff_sub hq (integrableOn_const (hs := measure_Icc_lt_top.ne)),
    potentialFourierCoeff_const]
  simp

/-- Nonzero Fourier coefficients of `meanZeroPotential q` agree with those of $q$ for
$q \in L^1([0, 1])$. -/
theorem potentialFourierCoeff_meanZeroPotential_of_ne_zero {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℤ} (hm : m ≠ 0) :
    potentialFourierCoeff (meanZeroPotential q) m = potentialFourierCoeff q m := by
  rw [meanZeroPotential_def,
    potentialFourierCoeff_sub hq (integrableOn_const (hs := measure_Icc_lt_top.ne)),
    potentialFourierCoeff_const]
  simp [hm]

/-- Uniform Fourier coefficient bound for `meanZeroPotential q`. -/
theorem potentialFourierSup_meanZeroPotential_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    potentialFourierSup (meanZeroPotential q) ≤ 2 * potentialFourierSup q := by
  have hle : potentialFourierSup (meanZeroPotential q) ≤ potentialFourierSup q := by
    rw [potentialFourierSup_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨m, rfl⟩
    dsimp only
    by_cases hm : m = 0
    · subst hm
      rw [potentialFourierCoeff_meanZeroPotential_zero hq, norm_zero]
      exact potentialFourierSup_nonneg q
    · rw [potentialFourierCoeff_meanZeroPotential_of_ne_zero hq hm]
      exact norm_potentialFourierCoeff_le_sup hq m
  linarith [potentialFourierSup_nonneg q]

/-- Integration-by-parts bound controlling the unmodulated indefinite integral $\int_0^x q(t)\,dt$
by $(1 + 2 \pi K) \mathrm{oscillatoryModulus}(q, K)$ on $[0, 1]$. -/
theorem norm_oscillatoryIntegral_zero_le_oscillatoryModulus {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖oscillatoryIntegral q 0 x‖ ≤ (1 + 2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set ω : ℂ := Complex.I * 2 * (K : ℂ) * Real.pi
  let e : ℝ → ℂ := fun t ↦ Complex.exp (ω * (t : ℂ))
  have he_ac : AbsolutelyContinuousOnInterval e 0 x := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiff.contDiffOn (𝕜 := ℝ) (n := 1)
    have hcoe : ContDiff ℝ 1 (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  have hsub_uIcc : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2
  have hF_ac : AbsolutelyContinuousOnInterval (oscillatoryIntegral q (-(K : ℤ))) 0 x :=
    (absolutelyContinuousOnInterval_oscillatoryIntegral hq (-(K : ℤ))).mono hsub_uIcc
  have he_deriv : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt e (ω * e t) t :=
    Eventually.of_forall fun t _ ↦ hasDerivAt_cexp_linear ω t
  have hF_deriv : ∀ᵐ t, t ∈ uIoc 0 x →
      HasDerivAt (oscillatoryIntegral q (-(K : ℤ)))
        (q t * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * t)) t := by
    filter_upwards [ae_hasDerivAt_oscillatoryIntegral hq (-(K : ℤ))] with t ht htu
    rw [uIoc_of_le hx.1] at htu
    exact ht ⟨htu.1.le, htu.2.trans hx.2⟩
  have hibp := he_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hF_ac he_deriv hF_deriv
  have hlhs : (∫ t in (0 : ℝ)..x,
      e t * (q t * Complex.exp (Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * t))) =
      oscillatoryIntegral q 0 x := by
    rw [oscillatoryIntegral_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [e, ω]
    rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
    have hsum : (Complex.I * 2 * (K : ℂ) * Real.pi) * (t : ℂ) +
        Complex.I * 2 * ((-(K : ℤ) : ℤ) : ℂ) * Real.pi * (t : ℂ) =
        Complex.I * 2 * ((0 : ℤ) : ℂ) * Real.pi * (t : ℂ) := by push_cast; ring
    rw [hsum]
  rw [hlhs, oscillatoryIntegral_zero_right, mul_zero, sub_zero] at hibp
  have he_norm : ∀ t : ℝ, ‖e t‖ = 1 := fun t ↦ by
    dsimp only [e, ω]
    have h : (Complex.I * 2 * (K : ℂ) * Real.pi) * (t : ℂ) =
        Complex.I * 2 * ((K : ℤ) : ℂ) * Real.pi * (t : ℂ) := by push_cast; ring
    rw [h, norm_cexp_two_pi_int_mul]
  have hbnd : ‖e x * oscillatoryIntegral q (-(K : ℤ)) x‖ ≤ oscillatoryModulus q K := by
    rw [norm_mul, he_norm, one_mul]
    exact norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K hx
  have hω_norm : ‖ω‖ = 2 * Real.pi * (K : ℝ) := by
    dsimp only [ω]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  have hint_bnd : ‖∫ t in (0 : ℝ)..x,
      (ω * e t) * oscillatoryIntegral q (-(K : ℤ)) t‖ ≤
      (2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) x,
        ‖(ω * e t) * oscillatoryIntegral q (-(K : ℤ)) t‖ ≤
          (2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K := fun t ht ↦ by
      rw [norm_mul, norm_mul, hω_norm, he_norm, mul_one]
      have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hx.2⟩
      exact mul_le_mul_of_nonneg_left
        (norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K htIcc)
        (mul_nonneg (by positivity) hK_pos.le)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := (2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K) fun t ht ↦ by
        rw [uIoc_of_le hx.1] at ht; exact hpt t ht
    rw [sub_zero, abs_of_nonneg hx.1] at h1
    have hmod_nonneg := oscillatoryModulus_nonneg q K
    have hcoeff_nonneg : 0 ≤ (2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K :=
      mul_nonneg (mul_nonneg (by positivity) hK_pos.le) hmod_nonneg
    exact h1.trans (mul_le_of_le_one_right hcoeff_nonneg hx.2)
  rw [hibp]
  calc
    ‖e x * oscillatoryIntegral q (-(K : ℤ)) x -
        ∫ t in (0 : ℝ)..x, (ω * e t) * oscillatoryIntegral q (-(K : ℤ)) t‖
        ≤ ‖e x * oscillatoryIntegral q (-(K : ℤ)) x‖ +
            ‖∫ t in (0 : ℝ)..x, (ω * e t) * oscillatoryIntegral q (-(K : ℤ)) t‖ :=
      norm_sub_le _ _
    _ ≤ oscillatoryModulus q K + (2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K :=
      add_le_add hbnd hint_bnd
    _ = (1 + 2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K := by ring

/-- Lower bound $\mathrm{oscillatoryModulus}(q, K) \ge C / K$ for $q \in L^1([0, 1])$ not almost
everywhere zero on $[0, 1]$. -/
theorem exists_pos_oscillatoryModulus_ge_inv {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq_ne : ¬ (q =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] 0)) :
    ∃ C > 0, ∀ K : ℕ, 1 ≤ K → C / (K : ℝ) ≤ oscillatoryModulus q K := by
  have hex : ∃ x₀ ∈ Icc (0 : ℝ) 1, oscillatoryIntegral q 0 x₀ ≠ 0 := by
    by_contra! hall
    apply hq_ne
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_hasDerivAt_oscillatoryIntegral hq 0,
      Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume (1 : ℝ)] with x hderiv hx0 hx1 hxIcc
    have hxoo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hx1⟩
    have hev0 : oscillatoryIntegral q 0 =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxoo.1 hxoo.2) fun t ht ↦
        hall t (Ioo_subset_Icc_self ht)
    have hd0 : HasDerivAt (oscillatoryIntegral q 0) 0 x :=
      (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev0
    have huniq := (hderiv hxIcc).unique hd0
    simpa using huniq
  obtain ⟨x₀, hx₀, hne⟩ := hex
  have hnorm_pos : 0 < ‖oscillatoryIntegral q 0 x₀‖ := norm_pos_iff.mpr hne
  refine ⟨‖oscillatoryIntegral q 0 x₀‖ / (1 + 2 * Real.pi), by positivity, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ge : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hbnd := norm_oscillatoryIntegral_zero_le_oscillatoryModulus hq hK hx₀
  rw [div_div, div_le_iff₀ (by positivity)]
  calc
    ‖oscillatoryIntegral q 0 x₀‖
        ≤ (1 + 2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K := hbnd
    _ ≤ ((1 + 2 * Real.pi) * (K : ℝ)) * oscillatoryModulus q K := by
        refine mul_le_mul_of_nonneg_right ?_ (oscillatoryModulus_nonneg q K)
        linarith
    _ = oscillatoryModulus q K * ((1 + 2 * Real.pi) * (K : ℝ)) := mul_comm _ _

/-- Lower bound $\rho(m) \ge C / m$ for the periodic oscillatory modulus of a non-a.e.-zero
potential $q \in L^1([0, 1])$. -/
theorem exists_pos_periodicRho_ge_inv {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq_ne : ¬ (q =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] 0)) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → C / (m : ℝ) ≤ periodicRho q m := by
  obtain ⟨C₀, hC₀, hbnd⟩ := exists_pos_oscillatoryModulus_ge_inv hq hq_ne
  refine ⟨C₀ / 2, half_pos hC₀, fun m hm ↦ ?_⟩
  rw [periodicRho_def]
  have h2m : 1 ≤ 2 * m := by omega
  have h := hbnd (2 * m) h2m
  have heq : (C₀ / 2) / (m : ℝ) = C₀ / ((2 * m : ℕ) : ℝ) := by
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rwa [heq]

/-- Lower bound $\rho(m) \ge C / m$ for the antiperiodic oscillatory modulus of a non-a.e.-zero
potential $q \in L^1([0, 1])$. -/
theorem exists_pos_antiperiodicRho_ge_inv {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq_ne : ¬ (q =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] 0)) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → C / (m : ℝ) ≤ antiperiodicRho q m := by
  obtain ⟨C₀, hC₀, hbnd⟩ := exists_pos_oscillatoryModulus_ge_inv hq hq_ne
  refine ⟨C₀ / 3, by positivity, fun m hm ↦ ?_⟩
  rw [antiperiodicRho_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hle : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by push_cast; linarith
  calc
    (C₀ / 3) / (m : ℝ) = C₀ / (3 * (m : ℝ)) := by rw [div_div]
    _ ≤ C₀ / ((2 * m + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hC₀.le (by positivity) hle
    _ ≤ oscillatoryModulus q (2 * m + 1) := hbnd (2 * m + 1) (by omega)

/-- Subtracting the mean $q_0$ increases `oscillatoryModulus` by at most a factor of $4$ for all
$K \ge 1$. -/
theorem oscillatoryModulus_meanZeroPotential_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {K : ℕ} (hK : 1 ≤ K) :
    oscillatoryModulus (meanZeroPotential q) K ≤ 4 * oscillatoryModulus q K := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ge : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hq0_le : ‖potentialFourierCoeff q 0‖ ≤
      (1 + 2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K := by
    have h1 : oscillatoryIntegral q 0 1 = potentialFourierCoeff q 0 := by
      simpa using oscillatoryIntegral_one_eq_potentialFourierCoeff q 0
    rw [← h1]
    exact norm_oscillatoryIntegral_zero_le_oscillatoryModulus hq hK (right_mem_Icc.mpr zero_le_one)
  have hbranch : ∀ (n : ℤ), |n| = (K : ℤ) →
      (∀ x ∈ Icc (0 : ℝ) 1, ‖oscillatoryIntegral q n x‖ ≤ oscillatoryModulus q K) →
      sSup ((fun x ↦ ‖oscillatoryIntegral (meanZeroPotential q) n x‖) '' Icc (0 : ℝ) 1) ≤
        4 * oscillatoryModulus q K := fun n hn hq_n ↦ by
    have hn_ne : n ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hn; omega
    have hn_abs : |(n : ℝ)| = (K : ℝ) := by
      have hcast : ((|n| : ℤ) : ℝ) = ((K : ℤ) : ℝ) := congrArg Int.cast hn
      simpa [Int.cast_abs] using hcast
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hsub_uIcc : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hx.2
    have hq_int := (intervalIntegrable_oscillatory_unit hq n).mono_set hsub_uIcc
    have hc_on : IntegrableOn (fun _ : ℝ ↦ potentialFourierCoeff q 0) (Icc (0 : ℝ) 1) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hc_int := (intervalIntegrable_oscillatory_unit hc_on n).mono_set hsub_uIcc
    have hsplit : oscillatoryIntegral (meanZeroPotential q) n x =
        oscillatoryIntegral q n x -
          potentialFourierCoeff q 0 *
            ∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) := by
      rw [oscillatoryIntegral_def, oscillatoryIntegral_def]
      have hcongr : (∫ t in (0 : ℝ)..x,
          meanZeroPotential q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)) =
          ∫ t in (0 : ℝ)..x,
            (q t * Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t) -
              potentialFourierCoeff q 0 *
                Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by simp [sub_mul]
      rw [hcongr, intervalIntegral.integral_sub hq_int hc_int, intervalIntegral.integral_const_mul]
    dsimp only
    rw [hsplit]
    have hexp_le := norm_integral_cexp_two_pi_le hn_ne x
    rw [hn_abs] at hexp_le
    have hpiK : 1 ≤ Real.pi * (K : ℝ) := by nlinarith [Real.two_le_pi]
    have hprod_le : ‖potentialFourierCoeff q 0 *
        ∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)‖ ≤
        3 * oscillatoryModulus q K := by
      rw [norm_mul]
      calc
        ‖potentialFourierCoeff q 0‖ *
            ‖∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)‖
            ≤ ((1 + 2 * Real.pi * (K : ℝ)) * oscillatoryModulus q K) *
                (1 / (Real.pi * (K : ℝ))) :=
          mul_le_mul hq0_le hexp_le (norm_nonneg _)
            (mul_nonneg (by positivity) (oscillatoryModulus_nonneg q K))
        _ = ((1 + 2 * Real.pi * (K : ℝ)) / (Real.pi * (K : ℝ))) * oscillatoryModulus q K := by ring
        _ ≤ 3 * oscillatoryModulus q K := by
            refine mul_le_mul_of_nonneg_right ?_ (oscillatoryModulus_nonneg q K)
            rw [div_le_iff₀ (by positivity)]
            linarith
    calc
      ‖oscillatoryIntegral q n x -
          potentialFourierCoeff q 0 *
            ∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)‖
          ≤ ‖oscillatoryIntegral q n x‖ +
              ‖potentialFourierCoeff q 0 *
                ∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * 2 * (n : ℂ) * Real.pi * t)‖ :=
        norm_sub_le _ _
      _ ≤ oscillatoryModulus q K + 3 * oscillatoryModulus q K :=
        add_le_add (hq_n x hx) hprod_le
      _ = 4 * oscillatoryModulus q K := by ring
  rw [oscillatoryModulus_def]
  exact max_le
    (hbranch (-(K : ℤ)) (by simp) fun x hx ↦
      norm_oscillatoryIntegral_neg_le_oscillatoryModulus hq K hx)
    (hbranch (K : ℤ) (by simp) fun x hx ↦
      norm_oscillatoryIntegral_pos_le_oscillatoryModulus hq K hx)

/-- Oscillatory decay ratio condition $\lim_{m \to \infty} \rho(m) / (m c_m) = 0$ with eventually
nonvanishing Fourier coefficient sequence $c_m$. -/
def HasOscillatoryDecayRatio (ρ : ℕ → ℝ) (c : ℕ → ℂ) : Prop :=
  (∀ᶠ m in Filter.atTop, c m ≠ 0) ∧
    Filter.Tendsto (fun m : ℕ ↦ (ρ m : ℂ) / ((m : ℂ) * c m)) Filter.atTop (𝓝 0)

theorem hasOscillatoryDecayRatio_def (ρ : ℕ → ℝ) (c : ℕ → ℂ) :
    HasOscillatoryDecayRatio ρ c =
      ((∀ᶠ m in Filter.atTop, c m ≠ 0) ∧
        Filter.Tendsto (fun m : ℕ ↦ (ρ m : ℂ) / ((m : ℂ) * c m)) Filter.atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem hasOscillatoryDecayRatio_iff (ρ : ℕ → ℝ) (c : ℕ → ℂ) :
    HasOscillatoryDecayRatio ρ c ↔
      (∀ᶠ m in Filter.atTop, c m ≠ 0) ∧
        Filter.Tendsto (fun m : ℕ ↦ (ρ m : ℂ) / ((m : ℂ) * c m)) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Under `HasOscillatoryDecayRatio ρ c`, the denominator sequence $c_m$ is eventually nonzero. -/
theorem HasOscillatoryDecayRatio.eventually_ne_zero {ρ : ℕ → ℝ} {c : ℕ → ℂ}
    (h : HasOscillatoryDecayRatio ρ c) :
    ∀ᶠ m in Filter.atTop, c m ≠ 0 :=
  h.1

/-- Under `HasOscillatoryDecayRatio ρ c`, the ratio $\rho(m) / (m c_m)$ tends to $0$ as
$m \to \infty$. -/
theorem HasOscillatoryDecayRatio.tendsto {ρ : ℕ → ℝ} {c : ℕ → ℂ}
    (h : HasOscillatoryDecayRatio ρ c) :
    Filter.Tendsto (fun m : ℕ ↦ (ρ m : ℂ) / ((m : ℂ) * c m)) Filter.atTop (𝓝 0) :=
  h.2

/-- Two-sided asymptotic equivalence $\rho(m) \sim c_m$ implies `HasOscillatoryDecayRatio ρ c`. -/
theorem HasOscillatoryDecayRatio.of_asympSim {ρ : ℕ → ℝ} {c : ℕ → ℂ}
    (h : AsympSim (fun m ↦ (ρ m : ℂ)) c) :
    HasOscillatoryDecayRatio ρ c := by
  refine ⟨h.eventually_ne_zero_right, ?_⟩
  rcases asympSim_iff _ _ |>.mp h with ⟨c₁, c₂, hc₁, hc₁₂, hev⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun m : ℕ ↦ c₂ / (m : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrew : (ρ m : ℂ) / ((m : ℂ) * c m) = ((ρ m : ℂ) / c m) / (m : ℂ) := by
    rw [div_div, mul_comm]
  rw [hrew, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hm.2.le hm_pos.le

private lemma hasOscillatoryDecayRatio_of_le_mul {ρ₁ ρ₂ : ℕ → ℝ} {c₁ c₂ : ℕ → ℂ} {M : ℝ}
    (h : HasOscillatoryDecayRatio ρ₁ c₁) (hρ₂_nonneg : ∀ m, 0 ≤ ρ₂ m) (hM : 0 ≤ M)
    (hρ_le : ∀ᶠ m in Filter.atTop, ρ₂ m ≤ M * ρ₁ m)
    (hc_eq : ∀ᶠ m in Filter.atTop, c₂ m = c₁ m) :
    HasOscillatoryDecayRatio ρ₂ c₂ := by
  refine ⟨by filter_upwards [h.eventually_ne_zero, hc_eq] with m hne heq; rwa [heq], ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun m : ℕ ↦ M * ‖(ρ₁ m : ℂ) / ((m : ℂ) * c₁ m)‖) Filter.atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using h.tendsto.norm.const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hρ_le, hc_eq] with m hle heq
  rw [heq]
  by_cases hden : (m : ℂ) * c₁ m = 0
  · simp [hden]
  · have hden_pos : 0 < ‖(m : ℂ) * c₁ m‖ := norm_pos_iff.mpr hden
    rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hρ₂_nonneg m), mul_div_assoc']
    have hρ₁_le : ρ₂ m ≤ M * |ρ₁ m| :=
      hle.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM)
    exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hρ₁_le) hden_pos.le

/-- Transfer of `HasOscillatoryDecayRatio` for `periodicRho` from $q$ to `meanZeroPotential q`
along any eventually nonzero frequency sequence. -/
theorem HasOscillatoryDecayRatio.periodic_meanZeroPotential {q : ℝ → ℂ} {k : ℕ → ℤ}
    (h : HasOscillatoryDecayRatio (periodicRho q) (fun m ↦ potentialFourierCoeff q (k m)))
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hk : ∀ᶠ m in Filter.atTop, k m ≠ 0) :
    HasOscillatoryDecayRatio (periodicRho (meanZeroPotential q))
      (fun m ↦ potentialFourierCoeff (meanZeroPotential q) (k m)) := by
  refine hasOscillatoryDecayRatio_of_le_mul h (periodicRho_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    rw [periodicRho_def, periodicRho_def]
    exact oscillatoryModulus_meanZeroPotential_le hq (by omega)
  · filter_upwards [hk] with m hm
    exact potentialFourierCoeff_meanZeroPotential_of_ne_zero hq hm

/-- Transfer of `HasOscillatoryDecayRatio` for `antiperiodicRho` from $q$ to `meanZeroPotential q`
along any eventually nonzero frequency sequence. -/
theorem HasOscillatoryDecayRatio.antiperiodic_meanZeroPotential {q : ℝ → ℂ} {k : ℕ → ℤ}
    (h : HasOscillatoryDecayRatio (antiperiodicRho q) (fun m ↦ potentialFourierCoeff q (k m)))
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hk : ∀ᶠ m in Filter.atTop, k m ≠ 0) :
    HasOscillatoryDecayRatio (antiperiodicRho (meanZeroPotential q))
      (fun m ↦ potentialFourierCoeff (meanZeroPotential q) (k m)) := by
  refine hasOscillatoryDecayRatio_of_le_mul h (antiperiodicRho_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 4) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with m _
    rw [antiperiodicRho_def, antiperiodicRho_def]
    exact oscillatoryModulus_meanZeroPotential_le hq (by omega)
  · filter_upwards [hk] with m hm
    exact potentialFourierCoeff_meanZeroPotential_of_ne_zero hq hm

/-! ### Discrete harmonic convolution bounds -/

private lemma summable_inv_sq_int : Summable (fun m : ℤ ↦ 1 / (m : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    simpa only [one_div] using Real.summable_nat_pow_inv.mpr one_lt_two
  exact ⟨by simp, by simp⟩

/-- Summability of the discrete harmonic convolution kernel
$m_1 \mapsto 1 / (|m_1| |K - m_1|)$ over $\mathbb{Z} \setminus \{0, K\}$. -/
theorem summable_inv_natAbs_mul_sub (K : ℤ) :
    Summable (fun m₁ : ℤ ↦
      if m₁ = 0 ∨ m₁ = K then (0 : ℝ) else 1 / ((|m₁| : ℝ) * |K - m₁|)) := by
  have hshift : Summable (fun m₁ : ℤ ↦ 1 / ((K - m₁ : ℤ) : ℝ) ^ 2) :=
    (Equiv.subLeft K).summable_iff.mpr summable_inv_sq_int
  refine Summable.of_nonneg_of_le (fun m₁ ↦ by split_ifs <;> positivity) (fun m₁ ↦ ?_)
    ((summable_inv_sq_int.add hshift).div_const 2)
  split_ifs with h
  · positivity
  · rw [Int.cast_abs]
    set a : ℝ := |(m₁ : ℝ)|
    set b : ℝ := |((K - m₁ : ℤ) : ℝ)|
    have hsq1 : (1 / a) ^ 2 = 1 / (m₁ : ℝ) ^ 2 := by rw [one_div_pow, sq_abs]
    have hsq2 : (1 / b) ^ 2 = 1 / ((K - m₁ : ℤ) : ℝ) ^ 2 := by rw [one_div_pow, sq_abs]
    have hmul : 1 / (a * b) = (1 / a) * (1 / b) := (one_div_mul_one_div a b).symm
    nlinarith [sq_nonneg (1 / a - 1 / b)]

private lemma two_thirds_le_log_add_two (K : ℕ) (hK : 1 ≤ K) :
    (2 : ℝ) / 3 ≤ Real.log ((K : ℝ) + 2) := by
  have hlog3 : (2 : ℝ) / 3 ≤ Real.log 3 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hge3 : (3 : ℝ) ≤ (K : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    linarith
  exact hlog3.trans (Real.log_le_log (by norm_num) hge3)

private lemma harmonic_finset_sum_le_log (K : ℕ) (hK : 1 ≤ K) :
    (∑ j ∈ Finset.Icc 1 K, (1 / (j : ℝ))) ≤ (5 / 2 : ℝ) * Real.log ((K : ℝ) + 2) := by
  have hind : ∀ n : ℕ, 1 ≤ n → (∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hlog := Real.one_sub_inv_le_log_of_pos (x := ((k + 1 : ℕ) : ℝ) / (k : ℝ))
          (by positivity)
        rw [inv_div, Real.log_div (by positivity) hk_pos.ne'] at hlog
        have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlog_mono : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) + 2) :=
    Real.log_le_log hK_pos (by linarith)
  linarith [hind K hK, two_thirds_le_log_add_two K hK]

private lemma tail_harmonic_conv_le (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ))))) ≤
      (1 / (K : ℝ)) * ((∑ j ∈ Finset.Icc 1 K, (1 / (j : ℝ))) + 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsplit : (∑ j ∈ Finset.Icc 1 N, (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ))))) ≤
      (∑ j ∈ Finset.Icc 1 K, (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ))))) +
        ∑ i ∈ Finset.range N,
          (1 / (((K + i : ℕ) : ℝ) * (((K + i + 1 : ℕ) : ℝ)))) := by
    classical
    calc
      (∑ j ∈ Finset.Icc 1 N, (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ)))))
          = (∑ j ∈ (Finset.Icc 1 N).filter (· ≤ K),
              (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ))))) +
            (∑ j ∈ (Finset.Icc 1 N).filter (fun j ↦ ¬ j ≤ K),
              (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ))))) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ (∑ j ∈ Finset.Icc 1 K, (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ))))) +
            ∑ i ∈ Finset.range N,
              (1 / (((K + i : ℕ) : ℝ) * (((K + i + 1 : ℕ) : ℝ)))) := by
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
          intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
        · have hsub : (Finset.Icc 1 N).filter (fun j ↦ ¬ j ≤ K) ⊆
              (Finset.range N).image (fun i ↦ K + i) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_Icc, not_le] at hj
            simp only [Finset.mem_image, Finset.mem_range]
            exact ⟨j - K, by omega, by omega⟩
          calc
            (∑ j ∈ (Finset.Icc 1 N).filter (fun j ↦ ¬ j ≤ K),
                (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ)))))
                ≤ ∑ j ∈ (Finset.range N).image (fun i ↦ K + i),
                    (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ)))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ = ∑ i ∈ Finset.range N,
                  (1 / (((K + i : ℕ) : ℝ) * ((K : ℝ) + ((K + i : ℕ) : ℝ)))) :=
              Finset.sum_image fun a _ b _ hab ↦ by omega
            _ ≤ ∑ i ∈ Finset.range N,
                  (1 / (((K + i : ℕ) : ℝ) * (((K + i + 1 : ℕ) : ℝ)))) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hKi_pos : (0 : ℝ) < ((K + i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              have hle : (((K + i + 1 : ℕ) : ℝ)) ≤ (K : ℝ) + ((K + i : ℕ) : ℝ) := by
                push_cast; have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK; linarith
              exact one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hle hKi_pos.le)
  have hhead : (∑ j ∈ Finset.Icc 1 K, (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ))))) ≤
      (1 / (K : ℝ)) * ∑ j ∈ Finset.Icc 1 K, (1 / (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htail : (∑ i ∈ Finset.range N,
      (1 / (((K + i : ℕ) : ℝ) * (((K + i + 1 : ℕ) : ℝ))))) ≤ 1 / (K : ℝ) := by
    have htele : ∀ i : ℕ,
        1 / (((K + i : ℕ) : ℝ) * (((K + i + 1 : ℕ) : ℝ))) =
          1 / ((K + i : ℕ) : ℝ) - 1 / ((K + (i + 1) : ℕ) : ℝ) := fun i ↦ by
      have h1 : ((K + i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((K + (i + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3 : K + i + 1 = K + (i + 1) := by omega
      rw [h3]; push_cast; field_simp; ring
    simp_rw [htele]
    rw [Finset.sum_range_sub' (fun i ↦ 1 / ((K + i : ℕ) : ℝ)) N]
    simp only [add_zero]
    have hnonneg : (0 : ℝ) ≤ 1 / ((K + N : ℕ) : ℝ) := by positivity
    linarith
  linarith [hsplit, hhead, htail]

private lemma finset_sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have hunion : A ∪ B = A ∪ (B \ A) := (Finset.union_sdiff_self_eq_union).symm
  have hsdiff : (∑ x ∈ B \ A, f x) ≤ ∑ x ∈ B, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ ↦ hf x
  rw [hunion, Finset.sum_union Finset.disjoint_sdiff]
  linarith

/-- Discrete harmonic convolution bound
$\sum_{m_1 \ne 0, K} \frac{1}{|m_1| |K - m_1|} \le C \frac{\log(K + 2)}{K}$ for $K \ge 1$. -/
theorem exists_tsum_inv_natAbs_mul_sub_le :
    ∃ C > 0, ∀ K : ℕ, 1 ≤ K →
      (∑' m₁ : ℤ,
        if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ) else 1 / ((|m₁| : ℝ) * |(K : ℤ) - m₁|)) ≤
        C * Real.log ((K : ℝ) + 2) / (K : ℝ) := by
  refine ⟨14, by positivity, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let f : ℤ → ℝ := fun m₁ ↦
    if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ) else 1 / ((|m₁| : ℝ) * |(K : ℤ) - m₁|)
  have hf_sum : Summable f := summable_inv_natAbs_mul_sub (K : ℤ)
  have hf_nonneg : ∀ m₁ : ℤ, 0 ≤ f m₁ := fun m₁ ↦ by dsimp only [f]; split_ifs <;> positivity
  refine hf_sum.tsum_le_of_sum_le fun s ↦ ?_
  let N : ℕ := s.sup Int.natAbs + 1
  have hs_sub : s ⊆ Finset.Icc (-(N : ℤ)) ((K : ℤ) + (N : ℤ)) := by
    intro m hm
    simp only [Finset.mem_Icc]
    have h1 : m.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hm
    have h2 : |m| = (m.natAbs : ℤ) := (Int.natCast_natAbs m).symm
    have h3 : -(m.natAbs : ℤ) ≤ m ∧ m ≤ (m.natAbs : ℤ) := abs_le.mp (by omega)
    omega
  have hpart : Finset.Icc (-(N : ℤ)) ((K : ℤ) + (N : ℤ)) ⊆
      ((Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ))) ∪
        (((Finset.Ico 1 K).image (fun j : ℕ ↦ (j : ℤ))) ∪
          ((Finset.Icc 1 N).image (fun j : ℕ ↦ (K : ℤ) + (j : ℤ))) ∪ {0, (K : ℤ)}) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hm0 : m < 0
    · left; refine ⟨(-m).toNat, ?_, ?_⟩ <;> omega
    · right
      by_cases hm_eq0 : m = 0
      · right; left; exact hm_eq0
      · by_cases hmK : m < (K : ℤ)
        · left; left; refine ⟨m.toNat, ?_, ?_⟩ <;> omega
        · by_cases hm_eqK : m = (K : ℤ)
          · right; right; exact hm_eqK
          · left; right; refine ⟨(m - (K : ℤ)).toNat, ?_, ?_⟩ <;> omega
  have hneg_sum : (∑ m ∈ (Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ)), f m) =
      ∑ j ∈ Finset.Icc 1 N, (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ)))) := by
    rw [Finset.sum_image fun a _ b _ h ↦ by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    dsimp only [f]
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, Int.cast_abs]
    push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j), sub_neg_eq_add,
      abs_of_nonneg (by positivity)]
  have hpos_sum : (∑ m ∈ (Finset.Icc 1 N).image (fun j : ℕ ↦ (K : ℤ) + (j : ℤ)), f m) =
      ∑ j ∈ Finset.Icc 1 N, (1 / ((j : ℝ) * ((K : ℝ) + (j : ℝ)))) := by
    rw [Finset.sum_image fun a _ b _ h ↦ by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    dsimp only [f]
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, Int.cast_abs]
    push_cast
    have hsub : (K : ℝ) - ((K : ℝ) + (j : ℝ)) = -(j : ℝ) := by ring
    rw [abs_of_nonneg (by positivity), hsub, abs_neg, abs_of_nonneg (Nat.cast_nonneg j),
      mul_comm]
  have hmid_sum : (∑ m ∈ (Finset.Ico 1 K).image (fun j : ℕ ↦ (j : ℤ)), f m) ≤
      (2 / (K : ℝ)) * ∑ j ∈ Finset.Icc 1 K, (1 / (j : ℝ)) := by
    rw [Finset.sum_image fun a _ b _ h ↦ by omega]
    have hrew : ∀ j ∈ Finset.Ico 1 K,
        f (j : ℤ) = (1 / (K : ℝ)) * (1 / (j : ℝ) + 1 / ((K - j : ℕ) : ℝ)) := fun j hj ↦ by
      obtain ⟨hj1, hjK⟩ := Finset.mem_Ico.mp hj
      dsimp only [f]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, Int.cast_abs]
      push_cast
      have hKj_cast : (K : ℝ) - (j : ℝ) = ((K - j : ℕ) : ℝ) := (Nat.cast_sub hjK.le).symm
      rw [abs_of_nonneg (Nat.cast_nonneg j), hKj_cast, abs_of_nonneg (Nat.cast_nonneg _)]
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hKj0 : ((K - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
      field_simp
      linarith [hKj_cast]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hrefl : (∑ j ∈ Finset.Ico 1 K, (1 / ((K - j : ℕ) : ℝ))) =
        ∑ j ∈ Finset.Ico 1 K, (1 / (j : ℝ)) :=
      Finset.sum_bij (fun j _ ↦ K - j)
        (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun a ha b hb hab ↦ by simp only [Finset.mem_Ico] at ha hb; omega)
        (fun b hb ↦ ⟨K - b, by simp only [Finset.mem_Ico] at hb ⊢; omega,
          by simp only [Finset.mem_Ico] at hb; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hrefl]
    have hsub_Icc : (∑ j ∈ Finset.Ico 1 K, (1 / (j : ℝ))) ≤
        ∑ j ∈ Finset.Icc 1 K, (1 / (j : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun _ _ _ ↦ by positivity
    have hinvK : 0 ≤ 1 / (K : ℝ) := by positivity
    calc
      (1 / (K : ℝ)) * ((∑ j ∈ Finset.Ico 1 K, 1 / (j : ℝ)) +
          ∑ j ∈ Finset.Ico 1 K, 1 / (j : ℝ))
          ≤ (1 / (K : ℝ)) * (2 * ∑ j ∈ Finset.Icc 1 K, 1 / (j : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hinvK
      _ = (2 / (K : ℝ)) * ∑ j ∈ Finset.Icc 1 K, 1 / (j : ℝ) := by ring
  have hzero_sum : (∑ m ∈ ({0, (K : ℤ)} : Finset ℤ), f m) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    dsimp only [f]; exact ite_eq_left_iff.mpr fun h ↦ (h hm).elim
  classical
  calc
    (∑ m ∈ s, f m) ≤ ∑ m ∈ Finset.Icc (-(N : ℤ)) ((K : ℤ) + (N : ℤ)), f m :=
      Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ hf_nonneg _
    _ ≤ ∑ m ∈ ((Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ))) ∪
          (((Finset.Ico 1 K).image (fun j : ℕ ↦ (j : ℤ))) ∪
            ((Finset.Icc 1 N).image (fun j : ℕ ↦ (K : ℤ) + (j : ℤ))) ∪ {0, (K : ℤ)}), f m :=
      Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ ↦ hf_nonneg _
    _ ≤ (∑ m ∈ (Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ)), f m) +
          ((∑ m ∈ (Finset.Ico 1 K).image (fun j : ℕ ↦ (j : ℤ)), f m) +
            (∑ m ∈ (Finset.Icc 1 N).image (fun j : ℕ ↦ (K : ℤ) + (j : ℤ)), f m) +
              ∑ m ∈ ({0, (K : ℤ)} : Finset ℤ), f m) := by
      have u1 := finset_sum_union_le_of_nonneg ((Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ)))
        (((Finset.Ico 1 K).image (fun j : ℕ ↦ (j : ℤ))) ∪
          ((Finset.Icc 1 N).image (fun j : ℕ ↦ (K : ℤ) + (j : ℤ))) ∪ {0, (K : ℤ)}) hf_nonneg
      have u2 := finset_sum_union_le_of_nonneg
        (((Finset.Ico 1 K).image (fun j : ℕ ↦ (j : ℤ))) ∪
          ((Finset.Icc 1 N).image (fun j : ℕ ↦ (K : ℤ) + (j : ℤ))))
        {0, (K : ℤ)} hf_nonneg
      have u3 := finset_sum_union_le_of_nonneg
        ((Finset.Ico 1 K).image (fun j : ℕ ↦ (j : ℤ)))
        ((Finset.Icc 1 N).image (fun j : ℕ ↦ (K : ℤ) + (j : ℤ))) hf_nonneg
      linarith
    _ ≤ (1 / (K : ℝ)) * ((∑ j ∈ Finset.Icc 1 K, 1 / (j : ℝ)) + 1) +
          ((2 / (K : ℝ)) * (∑ j ∈ Finset.Icc 1 K, 1 / (j : ℝ)) +
            (1 / (K : ℝ)) * ((∑ j ∈ Finset.Icc 1 K, 1 / (j : ℝ)) + 1) + 0) := by
      rw [hneg_sum, hpos_sum, hzero_sum]
      linarith [tail_harmonic_conv_le K hK N, hmid_sum]
    _ ≤ 14 * Real.log ((K : ℝ) + 2) / (K : ℝ) := by
      have hH := harmonic_finset_sum_le_log K hK
      have hlog := two_thirds_le_log_add_two K hK
      have hcomb : (1 / (K : ℝ)) * ((∑ j ∈ Finset.Icc 1 K, 1 / (j : ℝ)) + 1) +
          ((2 / (K : ℝ)) * (∑ j ∈ Finset.Icc 1 K, 1 / (j : ℝ)) +
            (1 / (K : ℝ)) * ((∑ j ∈ Finset.Icc 1 K, 1 / (j : ℝ)) + 1) + 0) =
          (4 * (∑ j ∈ Finset.Icc 1 K, 1 / (j : ℝ)) + 2) / (K : ℝ) := by ring
      rw [hcomb]
      exact div_le_div_of_nonneg_right (by linarith) hK_pos.le

/-- Discrete harmonic convolution bound with $\log K / K$ on the natural domain $K \ge 2$. -/
theorem exists_tsum_inv_natAbs_mul_sub_le_of_two_le :
    ∃ C > 0, ∀ K : ℕ, 2 ≤ K →
      (∑' m₁ : ℤ,
        if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ) else 1 / ((|m₁| : ℝ) * |(K : ℤ) - m₁|)) ≤
        C * Real.log (K : ℝ) / (K : ℝ) := by
  obtain ⟨C₀, hC₀, hbnd⟩ := exists_tsum_inv_natAbs_mul_sub_le
  refine ⟨2 * C₀, by positivity, fun K hK ↦ ?_⟩
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hsq : (K : ℝ) + 2 ≤ (K : ℝ) ^ 2 := by nlinarith
  have hlog : Real.log ((K : ℝ) + 2) ≤ 2 * Real.log (K : ℝ) := by
    calc
      Real.log ((K : ℝ) + 2) ≤ Real.log ((K : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (K : ℝ) := Real.log_pow (K : ℝ) 2
  calc
    (∑' m₁ : ℤ,
        if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ) else 1 / ((|m₁| : ℝ) * |(K : ℤ) - m₁|))
        ≤ C₀ * Real.log ((K : ℝ) + 2) / (K : ℝ) := hbnd K (by omega)
    _ ≤ C₀ * (2 * Real.log (K : ℝ)) / (K : ℝ) := by gcongr
    _ = (2 * C₀) * Real.log (K : ℝ) / (K : ℝ) := by ring

/-- Summability of the squared discrete convolution kernel
$m_1 \mapsto 1 / (m_1^2 (K - m_1)^2)$ over $\mathbb{Z} \setminus \{0, K\}$. -/
theorem summable_inv_sq_mul_sub_sq (K : ℤ) :
    Summable (fun m₁ : ℤ ↦
      if m₁ = 0 ∨ m₁ = K then (0 : ℝ) else 1 / (((m₁ : ℝ) ^ 2) * ((K - m₁ : ℝ) ^ 2))) := by
  refine Summable.of_nonneg_of_le (fun m₁ ↦ by split_ifs <;> positivity) (fun m₁ ↦ ?_)
    summable_inv_sq_int
  split_ifs with h
  · positivity
  · push Not at h
    have hsub_ge1 : (1 : ℝ) ≤ (K - m₁ : ℝ) ^ 2 := by
      have hne : K - m₁ ≠ 0 := sub_ne_zero.mpr h.2.symm
      have habs : (1 : ℤ) ≤ |K - m₁| := Int.one_le_abs hne
      have habs_r : (1 : ℝ) ≤ |(K - m₁ : ℝ)| := by
        have : (1 : ℝ) ≤ ((|K - m₁| : ℤ) : ℝ) := by exact_mod_cast habs
        simpa [Int.cast_abs] using this
      nlinarith [sq_abs (K - m₁ : ℝ)]
    have hm_pos : 0 < (m₁ : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h.1)
    exact one_div_le_one_div_of_le hm_pos (le_mul_of_one_le_right hm_pos.le hsub_ge1)

/-- Squared discrete convolution bound
$\sum_{m_1 \ne 0, K} \frac{1}{m_1^2 (K - m_1)^2} \le \frac{C}{K^2}$ for $K \ge 1$. -/
theorem exists_tsum_inv_sq_mul_sub_sq_le :
    ∃ C > 0, ∀ K : ℕ, 1 ≤ K →
      (∑' m₁ : ℤ,
        if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ)
        else 1 / (((m₁ : ℝ) ^ 2) * (((K : ℤ) - m₁ : ℝ) ^ 2))) ≤ C / (K : ℝ) ^ 2 := by
  let S₂ : ℝ := ∑' m : ℤ, 1 / (m : ℝ) ^ 2
  have hS₂_nonneg : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  refine ⟨4 * S₂ + 1, by positivity, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hshift : Summable (fun m₁ : ℤ ↦ 1 / (((K : ℤ) - m₁ : ℝ) ^ 2)) := by
    have heq : (fun m₁ : ℤ ↦ 1 / (((K : ℤ) - m₁ : ℝ) ^ 2)) =
        fun m₁ : ℤ ↦ 1 / (((K : ℤ) - m₁ : ℤ) : ℝ) ^ 2 := by
      ext m₁; push_cast; rfl
    rw [heq]
    exact (Equiv.subLeft (K : ℤ)).summable_iff.mpr summable_inv_sq_int
  have hshift_tsum : (∑' m₁ : ℤ, 1 / (((K : ℤ) - m₁ : ℝ) ^ 2)) = S₂ := by
    have heq : (fun m₁ : ℤ ↦ 1 / (((K : ℤ) - m₁ : ℝ) ^ 2)) =
        fun m₁ : ℤ ↦ 1 / (((K : ℤ) - m₁ : ℤ) : ℝ) ^ 2 := by
      ext m₁; push_cast; rfl
    rw [heq]
    exact (Equiv.subLeft (K : ℤ)).tsum_eq (fun m : ℤ ↦ 1 / (m : ℝ) ^ 2)
  have hdom : Summable (fun m₁ : ℤ ↦
      (2 / (K : ℝ) ^ 2) * (1 / (m₁ : ℝ) ^ 2 + 1 / (((K : ℤ) - m₁ : ℝ) ^ 2))) :=
    (summable_inv_sq_int.add hshift).mul_left _
  have hpt : ∀ m₁ : ℤ,
      (if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ)
        else 1 / (((m₁ : ℝ) ^ 2) * (((K : ℤ) - m₁ : ℝ) ^ 2))) ≤
      (2 / (K : ℝ) ^ 2) * (1 / (m₁ : ℝ) ^ 2 + 1 / (((K : ℤ) - m₁ : ℝ) ^ 2)) := fun m₁ ↦ by
    split_ifs with h
    · positivity
    · push Not at h
      have hm0 : (m₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h.1
      have hKm0 : ((K : ℤ) - m₁ : ℝ) ≠ 0 := by
        have : (K : ℤ) - m₁ ≠ 0 := sub_ne_zero.mpr h.2.symm
        exact_mod_cast this
      have hpf : 1 / ((m₁ : ℝ) * ((K : ℤ) - m₁ : ℝ)) =
          (1 / (K : ℝ)) * (1 / (m₁ : ℝ) + 1 / ((K : ℤ) - m₁ : ℝ)) := by
        have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
        push_cast at hKm0 ⊢
        field_simp
        ring
      have hsq_eq : 1 / (((m₁ : ℝ) ^ 2) * (((K : ℤ) - m₁ : ℝ) ^ 2)) =
          (1 / ((m₁ : ℝ) * ((K : ℤ) - m₁ : ℝ))) ^ 2 := by
        rw [← mul_pow, one_div_pow]
      have hquad : (1 / (m₁ : ℝ) + 1 / ((K : ℤ) - m₁ : ℝ)) ^ 2 ≤
          2 * (1 / (m₁ : ℝ) ^ 2 + 1 / ((K : ℤ) - m₁ : ℝ) ^ 2) := by
        have h1 : (1 / (m₁ : ℝ)) ^ 2 = 1 / (m₁ : ℝ) ^ 2 := one_div_pow _ 2
        have h2 : (1 / ((K : ℤ) - m₁ : ℝ)) ^ 2 = 1 / ((K : ℤ) - m₁ : ℝ) ^ 2 := one_div_pow _ 2
        nlinarith [sq_nonneg (1 / (m₁ : ℝ) - 1 / ((K : ℤ) - m₁ : ℝ))]
      rw [hsq_eq, hpf, mul_pow, one_div_pow]
      calc
        (1 / (K : ℝ) ^ 2) * (1 / (m₁ : ℝ) + 1 / ((K : ℤ) - m₁ : ℝ)) ^ 2
            ≤ (1 / (K : ℝ) ^ 2) *
                (2 * (1 / (m₁ : ℝ) ^ 2 + 1 / ((K : ℤ) - m₁ : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = (2 / (K : ℝ) ^ 2) * (1 / (m₁ : ℝ) ^ 2 + 1 / ((K : ℤ) - m₁ : ℝ) ^ 2) := by ring
  calc
    (∑' m₁ : ℤ,
        if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ)
        else 1 / (((m₁ : ℝ) ^ 2) * (((K : ℤ) - m₁ : ℝ) ^ 2)))
        ≤ ∑' m₁ : ℤ,
            (2 / (K : ℝ) ^ 2) * (1 / (m₁ : ℝ) ^ 2 + 1 / (((K : ℤ) - m₁ : ℝ) ^ 2)) :=
      (summable_inv_sq_mul_sub_sq (K : ℤ)).tsum_le_tsum hpt hdom
    _ = (2 / (K : ℝ) ^ 2) * (S₂ + S₂) := by
      rw [tsum_mul_left, summable_inv_sq_int.tsum_add hshift, hshift_tsum]
    _ = (4 * S₂) / (K : ℝ) ^ 2 := by ring
    _ ≤ (4 * S₂ + 1) / (K : ℝ) ^ 2 := by gcongr; linarith


end Papers.arxiv_1407_0216.SturmLiouville

end
