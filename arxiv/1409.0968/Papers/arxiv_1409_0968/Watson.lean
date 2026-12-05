module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cao, Hongmin Xu, Xu You,
   "Multiple-correction and Faster Approximation", arXiv:1409.0968,
   https://arxiv.org/abs/1409.0968. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Filter.Defs

import PaperLib.Analysis.SpecialFunctions.EllipticLogBound
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

/-!
# Landau Constants and Watson's Asymptotic Formula

Formalizes the Landau constants `G(n)`, Watson's constant `c₀`, the initial-correction sequence
`u₀(n)` from `arXiv:1409.0968`, and Watson's asymptotic limit `u₀(n) → 0`:

* `landauConstant`: `G(n) = ∑ k ∈ Finset.range (n + 1), (1 / 16)^k * choose (2 * k) k ^ 2`.
* `c₀`: `c₀ = (γ + 4 * log 2) / π`.
* `u0`: `u₀(n) = G(n) - (1 / π) * log (n + 3 / 4) - c₀`.
* `tendsto_landauConstant_sub_harmonic`: `G(n) - (1 / π) * harmonic n → (4 * log 2) / π`.
* `tendsto_u0_atTop`: `u₀(n) → 0` as `n → ∞`.

## Source correspondence

* `main.tex`:
  - Eq. `(1.12)`: `landauConstant`.
  - Eq. `(1.15)`: `c₀`.
  - Eqs. `(4.27)` and `(1.14)`: `u0`, `tendsto_landauConstant_sub_harmonic`,
    `tendsto_u0_atTop`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_1409_0968

/-- **Landau constants**:
`G(n) = ∑ k ∈ Finset.range (n + 1), (1 / 16)^k * choose (2 * k) k ^ 2`. -/
noncomputable def landauConstant (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (1 / 16 : ℝ) ^ k * ((Nat.choose (2 * k) k : ℝ) ^ 2)

theorem landauConstant_def (n : ℕ) :
    landauConstant n =
      ∑ k ∈ Finset.range (n + 1), (1 / 16 : ℝ) ^ k * ((Nat.choose (2 * k) k : ℝ) ^ 2) := (rfl)

theorem landauConstant_zero : landauConstant 0 = 1 := by
  simp [landauConstant_def]

/-- Expression for `landauConstant n` as a sum of squared normalized central binomial ratios. -/
theorem landauConstant_eq_sum_centralBinomHalf_sq (n : ℕ) :
    landauConstant n = ∑ k ∈ Finset.range (n + 1), Real.centralBinomHalf k ^ 2 := by
  rw [landauConstant_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  have h16 : (1 / 16 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ ^ 2 := by
    rw [show (1 / 16 : ℝ) = ((4 : ℝ) ^ 2)⁻¹ by norm_num]
    simp only [inv_pow, ← pow_mul]
    ring_nf
  rw [h16, div_eq_mul_inv]
  ring

theorem landauConstant_succ (n : ℕ) :
    landauConstant (n + 1) = landauConstant n + Real.centralBinomHalf (n + 1) ^ 2 := by
  rw [landauConstant_eq_sum_centralBinomHalf_sq, landauConstant_eq_sum_centralBinomHalf_sq,
    Finset.sum_range_succ]

/-- **Watson's constant** `c₀ = (γ + 4 * log 2) / π`. -/
noncomputable def c₀ : ℝ :=
  (Real.eulerMascheroniConstant + 4 * Real.log 2) / Real.pi

theorem c₀_def : c₀ = (Real.eulerMascheroniConstant + 4 * Real.log 2) / Real.pi := (rfl)

/-- Initial correction remainder `u₀(n) = G(n) - (1 / π) * log (n + 3/4) - c₀`. -/
noncomputable def u0 (n : ℕ) : ℝ :=
  landauConstant n - (1 / Real.pi) * Real.log ((n : ℝ) + 3 / 4) - c₀

theorem u0_def (n : ℕ) :
    u0 n = landauConstant n - (1 / Real.pi) * Real.log ((n : ℝ) + 3 / 4) - c₀ := (rfl)

private lemma integral_sin_div_sqrt_cos_sq_add {ε : ℝ} (hε : 0 < ε) :
    (∫ θ in (0 : ℝ)..Real.pi / 2,
      Real.sin θ * (Real.sqrt (Real.cos θ ^ 2 + ε))⁻¹) =
      Real.log (1 + Real.sqrt (1 + ε)) - (1 / 2) * Real.log ε := by
  let F : ℝ → ℝ := fun θ ↦ -Real.log (Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + ε))
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (Real.sin θ * (Real.sqrt (Real.cos θ ^ 2 + ε))⁻¹) θ := by
    intro θ _
    have hs_pos : 0 < Real.cos θ ^ 2 + ε := by positivity
    have hsqrt_pos : 0 < Real.sqrt (Real.cos θ ^ 2 + ε) := Real.sqrt_pos.mpr hs_pos
    have hsum_pos : 0 < Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + ε) := by
      have hlt : |Real.cos θ| < Real.sqrt (Real.cos θ ^ 2 + ε) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      linarith [neg_abs_le (Real.cos θ)]
    have hinner : HasDerivAt (fun θ ↦ Real.cos θ ^ 2 + ε) (-2 * Real.cos θ * Real.sin θ) θ := by
      have h1 : HasDerivAt (fun θ ↦ Real.cos θ ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ := by
        simpa using (Real.hasDerivAt_cos θ).fun_pow 2
      convert h1.add_const ε using 1; ring
    have hsqrt : HasDerivAt (fun θ ↦ Real.sqrt (Real.cos θ ^ 2 + ε))
        ((-2 * Real.cos θ * Real.sin θ) / (2 * Real.sqrt (Real.cos θ ^ 2 + ε))) θ :=
      HasDerivAt.sqrt hinner hs_pos.ne'
    have harg : HasDerivAt (fun θ ↦ Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + ε))
        (-Real.sin θ + (-2 * Real.cos θ * Real.sin θ) / (2 * Real.sqrt (Real.cos θ ^ 2 + ε))) θ :=
      (Real.hasDerivAt_cos θ).add hsqrt
    have hlog := (harg.log hsum_pos.ne').neg
    convert hlog using 1
    field_simp [hsum_pos.ne', hsqrt_pos.ne']
    ring
  have hcont : ContinuousOn (fun θ ↦ Real.sin θ * (Real.sqrt (Real.cos θ ^ 2 + ε))⁻¹)
      (uIcc (0 : ℝ) (Real.pi / 2)) := by
    refine Continuous.continuousOn ?_
    refine Real.continuous_sin.mul ((Continuous.sqrt (by fun_prop)).inv₀ fun θ ↦ ?_)
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F]
  rw [Real.cos_pi_div_two, Real.cos_zero]
  norm_num
  rw [Real.sqrt_eq_rpow, Real.log_rpow hε]
  ring

private lemma integral_cos_div_one_add_sin :
    (∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ / (1 + Real.sin θ)) = Real.log 2 := by
  let F : ℝ → ℝ := fun θ ↦ Real.log (1 + Real.sin θ)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (Real.cos θ / (1 + Real.sin θ)) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    have hsin0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
    have hpos : 1 + Real.sin θ ≠ 0 := by linarith
    exact ((Real.hasDerivAt_sin θ).const_add 1).log hpos
  have hcont : ContinuousOn (fun θ ↦ Real.cos θ / (1 + Real.sin θ))
      (uIcc (0 : ℝ) (Real.pi / 2)) := by
    rw [Set.uIcc_of_le (by positivity)]
    refine Real.continuous_cos.continuousOn.div (by fun_prop) fun θ hθ ↦ ?_
    have hsin0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F]
  simp [Real.sin_pi_div_two, Real.sin_zero]
  norm_num

private noncomputable def ellipticSplitTerm1 (ε θ : ℝ) : ℝ :=
  (Real.sqrt (Real.cos θ ^ 2 + ε * Real.sin θ ^ 2))⁻¹ -
    (Real.sqrt (Real.cos θ ^ 2 + ε))⁻¹

private noncomputable def ellipticSplitTerm2 (ε θ : ℝ) : ℝ :=
  (1 - Real.sin θ) * (Real.sqrt (Real.cos θ ^ 2 + ε))⁻¹

private lemma ellipticSplitTerm1_bounds {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    0 ≤ ellipticSplitTerm1 ε θ ∧ ellipticSplitTerm1 ε θ ≤ 1 := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  set a : ℝ := Real.cos θ ^ 2 + ε * Real.sin θ ^ 2
  set b : ℝ := Real.cos θ ^ 2 + ε
  have ha_ge : Real.cos θ ^ 2 ≤ a := by
    have : 0 ≤ ε * Real.sin θ ^ 2 := by positivity
    linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (sq_pos_of_pos hcos_pos) ha_ge
  have hb_ge_a : a ≤ b := by
    have : ε * Real.sin θ ^ 2 ≤ ε := mul_le_of_le_one_right hε.le (Real.sin_sq_le_one θ)
    linarith
  have hb_ge_eps : ε ≤ b := by linarith [sq_nonneg (Real.cos θ)]
  have hsa_ge_cos : Real.cos θ ≤ Real.sqrt a := by
    rw [← Real.sqrt_sq hcos_pos.le]
    exact Real.sqrt_le_sqrt ha_ge
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (lt_of_lt_of_le ha_pos hb_ge_a)
  have hdiff_eq : ellipticSplitTerm1 ε θ =
      (ε * Real.cos θ ^ 2) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    dsimp [ellipticSplitTerm1]
    have hmul : (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) = b - a := by
      have hsq : Real.sqrt b ^ 2 - Real.sqrt a ^ 2 = b - a := by
        rw [Real.sq_sqrt (lt_of_lt_of_le ha_pos hb_ge_a).le, Real.sq_sqrt ha_pos.le]
      linarith
    have hba : b - a = ε * Real.cos θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      dsimp [a, b]; nlinarith
    have hsum_pos : Real.sqrt a + Real.sqrt b ≠ 0 := by positivity
    rw [inv_sub_inv hsa_pos.ne' hsb_pos.ne']
    have hinv : (Real.sqrt b - Real.sqrt a) / (Real.sqrt a * Real.sqrt b) =
        ((Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b)) /
          (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
      field_simp [hsa_pos.ne', hsb_pos.ne', hsum_pos]
    rw [hinv, hmul, hba]
  rw [hdiff_eq]
  refine ⟨by positivity, ?_⟩
  have hden : Real.sqrt a * b ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by
    have hsb_sq : Real.sqrt b * Real.sqrt b = b :=
      Real.mul_self_sqrt (lt_of_lt_of_le ha_pos hb_ge_a).le
    calc Real.sqrt a * b = Real.sqrt a * (Real.sqrt b * Real.sqrt b) := by rw [hsb_sq]
      _ = Real.sqrt a * Real.sqrt b * Real.sqrt b := by ring
      _ ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) :=
        mul_le_mul_of_nonneg_left (by linarith [hsa_pos]) (by positivity)
  have hnum : ε * Real.cos θ ^ 2 ≤ b * Real.sqrt a := by
    calc ε * Real.cos θ ^ 2 ≤ b * Real.cos θ ^ 2 :=
          mul_le_mul_of_nonneg_right hb_ge_eps (sq_nonneg _)
      _ = b * (Real.cos θ * Real.cos θ) := by ring
      _ ≤ b * (1 * Real.sqrt a) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.cos_le_one θ) hsa_ge_cos hcos_pos.le zero_le_one) (by positivity)
      _ = b * Real.sqrt a := by ring
  rw [div_le_one (by positivity)]
  linarith [hden, hnum]

private lemma ellipticSplitTerm2_bounds {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    0 ≤ ellipticSplitTerm2 ε θ ∧ ellipticSplitTerm2 ε θ ≤ 1 := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
  have hsb_ge : Real.cos θ ≤ Real.sqrt (Real.cos θ ^ 2 + ε) :=
    (Real.sqrt_sq hcos_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [hε]))
  have hsb_pos : 0 < Real.sqrt (Real.cos θ ^ 2 + ε) := by positivity
  dsimp [ellipticSplitTerm2]
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_one hsb_pos]
  have h1 : 1 - Real.sin θ ≤ Real.cos θ := by
    have hsq : (1 - Real.sin θ) ^ 2 ≤ Real.cos θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hmul : (1 - Real.sin θ - Real.cos θ) * (1 - Real.sin θ + Real.cos θ) ≤ 0 := by nlinarith
    have hsum : 0 < 1 - Real.sin θ + Real.cos θ := by linarith
    nlinarith [sq_nonneg (1 - Real.sin θ - Real.cos θ)]
  exact h1.trans hsb_ge

private lemma tendsto_legendreK_add_half_log :
    Tendsto (fun r : ℝ ↦ TauCeti.Real.legendreK (Real.sqrt r) + (1 / 2) * Real.log (1 - r))
      (𝓝[<] 1) (𝓝 (2 * Real.log 2)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))
  let g1 : ℝ → ℝ → ℝ := fun ε θ ↦ ellipticSplitTerm1 ε θ
  let g2 : ℝ → ℝ → ℝ := fun ε θ ↦ ellipticSplitTerm2 ε θ
  have hμ_finite : μ Set.univ < ⊤ := by
    simp [μ, Measure.restrict_apply]
  have : IsFiniteMeasure μ := ⟨hμ_finite⟩
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const (1 : ℝ)
  have hlim1 : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2, g1 ε θ) (𝓝[>] 0) (𝓝 0) := by
    have hcongr_eq : (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2, g1 ε θ) =
        fun ε : ℝ ↦ ∫ θ, g1 ε θ ∂μ := by
      ext ε
      rw [intervalIntegral.integral_of_le (by positivity),
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hzero_int : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ := by simp
    rw [hcongr_eq]
    conv_rhs => rw [hzero_int]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 : ℝ)) ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      have hcont : Continuous fun θ ↦ g1 ε θ := by
        dsimp [g1, ellipticSplitTerm1]
        refine ((Continuous.sqrt (by fun_prop)).inv₀ fun θ ↦ ?_).sub
          ((Continuous.sqrt (by fun_prop)).inv₀ fun θ ↦ ?_)
        · have hsc := Real.sin_sq_add_cos_sq θ
          have hpos : 0 < Real.cos θ ^ 2 + ε * Real.sin θ ^ 2 := by
            by_cases hs : Real.sin θ = 0
            · rw [hs] at hsc ⊢; linarith
            · have : 0 < ε * Real.sin θ ^ 2 := mul_pos hε' (sq_pos_of_ne_zero hs)
              linarith [sq_nonneg (Real.cos θ)]
          exact (Real.sqrt_pos.mpr hpos).ne'
        · exact (Real.sqrt_pos.mpr (by positivity)).ne'
      exact hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hb := ellipticSplitTerm1_bounds hε ⟨hθ.1.le, hθ.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      have hc : ContinuousAt (fun ε ↦ g1 ε θ) 0 := by
        dsimp [g1, ellipticSplitTerm1]
        refine (ContinuousAt.inv₀ (ContinuousAt.sqrt (by fun_prop)) ?_).sub
          (ContinuousAt.inv₀ (ContinuousAt.sqrt (by fun_prop)) ?_)
        · rw [zero_mul, add_zero, Real.sqrt_sq hcos_pos.le]; exact hcos_pos.ne'
        · rw [add_zero, Real.sqrt_sq hcos_pos.le]; exact hcos_pos.ne'
      have h0 : g1 0 θ = 0 := by simp [g1, ellipticSplitTerm1]
      rw [show (𝓝 (0 : ℝ)) = 𝓝 (g1 0 θ) by rw [h0]]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2, g2 ε θ)
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have hcongr_eq : (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2, g2 ε θ) =
        fun ε : ℝ ↦ ∫ θ, g2 ε θ ∂μ := by
      ext ε
      rw [intervalIntegral.integral_of_le (by positivity),
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hlim_eq : Real.log 2 = ∫ θ, Real.cos θ / (1 + Real.sin θ) ∂μ := by
      rw [← integral_cos_div_one_add_sin, intervalIntegral.integral_of_le (by positivity),
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    rw [hcongr_eq, hlim_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 : ℝ)) ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      have hcont : Continuous fun θ ↦ g2 ε θ := by
        dsimp [g2, ellipticSplitTerm2]
        exact (continuous_const.sub Real.continuous_sin).mul
          ((Continuous.sqrt (by fun_prop)).inv₀ fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
      exact hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hb := ellipticSplitTerm2_bounds hε ⟨hθ.1.le, hθ.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
      have hc : ContinuousAt (fun ε ↦ g2 ε θ) 0 := by
        dsimp [g2, ellipticSplitTerm2]
        refine continuousAt_const.mul (ContinuousAt.inv₀ (ContinuousAt.sqrt (by fun_prop)) ?_)
        rw [add_zero, Real.sqrt_sq hcos_pos.le]; exact hcos_pos.ne'
      have h0 : g2 0 θ = Real.cos θ / (1 + Real.sin θ) := by
        dsimp [g2, ellipticSplitTerm2]
        rw [add_zero, Real.sqrt_sq hcos_pos.le]
        have h1 : 1 + Real.sin θ ≠ 0 := by linarith
        have hsq : (1 - Real.sin θ) * (1 + Real.sin θ) = Real.cos θ ^ 2 := by
          have := Real.sin_sq_add_cos_sq θ; linarith
        field_simp [hcos_pos.ne', h1]
        linarith
      rw [← h0]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim3 : Tendsto (fun ε : ℝ ↦ Real.log (1 + Real.sqrt (1 + ε)))
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.log (1 + Real.sqrt (1 + ε))) 0 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    have hval : Real.log (1 + Real.sqrt (1 + 0)) = Real.log 2 := by norm_num
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_eps := (hlim1.add hlim2).add hlim3
  rw [zero_add, ← two_mul] at hsum_eps
  have hr_eps : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub continuousAt_id.tendsto
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
  have hcomp := hsum_eps.comp hr_eps
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hε : 0 < 1 - r := sub_pos.mpr hr1
  have hK : TauCeti.Real.legendreK (Real.sqrt r) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (Real.sqrt (Real.cos θ ^ 2 + (1 - r) * Real.sin θ ^ 2))⁻¹ := by
    rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, Real.sq_sqrt hr0.le]
    have htrig := Real.sin_sq_add_cos_sq θ
    congr 2; linarith
  have hi1 : IntervalIntegrable (g1 (1 - r)) volume 0 (Real.pi / 2) := by
    have hcont : Continuous (g1 (1 - r)) := by
      dsimp [g1, ellipticSplitTerm1]
      refine ((Continuous.sqrt (by fun_prop)).inv₀ fun θ ↦ ?_).sub
        ((Continuous.sqrt (by fun_prop)).inv₀ fun θ ↦ ?_)
      · have hsc := Real.sin_sq_add_cos_sq θ
        have hpos : 0 < Real.cos θ ^ 2 + (1 - r) * Real.sin θ ^ 2 := by
          by_cases hs : Real.sin θ = 0
          · rw [hs] at hsc ⊢; linarith
          · have : 0 < (1 - r) * Real.sin θ ^ 2 := mul_pos hε (sq_pos_of_ne_zero hs)
            linarith [sq_nonneg (Real.cos θ)]
        exact (Real.sqrt_pos.mpr hpos).ne'
      · positivity
    exact hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (g2 (1 - r)) volume 0 (Real.pi / 2) := by
    have hcont : Continuous (g2 (1 - r)) := by
      dsimp [g2, ellipticSplitTerm2]
      exact (continuous_const.sub Real.continuous_sin).mul
        ((Continuous.sqrt (by fun_prop)).inv₀ fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    exact hcont.intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun θ ↦ Real.sin θ * (Real.sqrt (Real.cos θ ^ 2 + (1 - r)))⁻¹) volume 0 (Real.pi / 2) := by
    have hcont : Continuous fun θ ↦ Real.sin θ * (Real.sqrt (Real.cos θ ^ 2 + (1 - r)))⁻¹ :=
      Real.continuous_sin.mul ((Continuous.sqrt (by fun_prop)).inv₀ fun θ ↦ by positivity)
    exact hcont.intervalIntegrable _ _
  simp only [Function.comp_def]
  have hsub_log := integral_sin_div_sqrt_cos_sq_add hε
  have hlog_eq : Real.log (1 + Real.sqrt (1 + (1 - r))) =
      (∫ θ in (0 : ℝ)..Real.pi / 2,
        Real.sin θ * (Real.sqrt (Real.cos θ ^ 2 + (1 - r)))⁻¹) + (1 / 2) * Real.log (1 - r) := by
    linarith [hsub_log]
  rw [← intervalIntegral.integral_add hi1 hi2, hlog_eq, ← add_assoc,
    ← intervalIntegral.integral_add (hi1.add hi2) hi3]
  have hsum_integrand : (fun θ ↦ g1 (1 - r) θ + g2 (1 - r) θ +
      Real.sin θ * (Real.sqrt (Real.cos θ ^ 2 + (1 - r)))⁻¹) =
      fun θ ↦ (Real.sqrt (Real.cos θ ^ 2 + (1 - r) * Real.sin θ ^ 2))⁻¹ := by
    ext θ; dsimp [g1, g2, ellipticSplitTerm1, ellipticSplitTerm2]; ring
  rw [hsum_integrand, ← hK]

private noncomputable def watsonDiffSeq (k : ℕ) : ℝ :=
  if k = 0 then 1 else Real.centralBinomHalf k ^ 2 - 1 / (Real.pi * (k : ℝ))

private lemma watsonDiffSeq_abs_le {k : ℕ} (hk : 1 ≤ k) :
    |watsonDiffSeq k| ≤ 1 / (2 * Real.pi * (k : ℝ) ^ 2) := by
  have hk_ne : k ≠ 0 := by omega
  have hpos_k : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlt := Real.wallis_centralBinom_sq_lt hk
  rw [← Real.centralBinomHalf_def] at hlt
  have hW_top := Real.Wallis.W_le k
  have hW_eq : Real.Wallis.W k =
      ((2 * (k : ℝ) + 1) * Real.centralBinomHalf k ^ 2)⁻¹ := by
    rw [Real.Wallis.W_eq_factorial_ratio, Real.centralBinomHalf_def,
      Nat.centralBinom_eq_two_mul_choose]
    have hbin_nat : (2 * k).choose k * k ! * k ! = (2 * k)! := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
      rwa [show 2 * k - k = k by omega] at this
    have hchoose : (Nat.choose (2 * k) k : ℝ) = ((2 * k)! : ℝ) / (k ! : ℝ) ^ 2 := by
      have hbin : (Nat.choose (2 * k) k : ℝ) * (k ! : ℝ) ^ 2 = ((2 * k)! : ℝ) := by
        exact_mod_cast (by linarith [hbin_nat] : (2 * k).choose k * k ! ^ 2 = (2 * k)!)
      have hne1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      exact eq_div_of_mul_eq (pow_ne_zero 2 hne1) hbin
    have h4 : (4 : ℝ) ^ k * (4 : ℝ) ^ k = (2 : ℝ) ^ (4 * k) := by
      rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    have hne1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hne2 : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have hne3 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hchoose, div_div, div_pow, mul_pow, ← h4]
    field_simp [hne1, hne2, hne3]
  have hcb_lower : 2 / (Real.pi * (2 * (k : ℝ) + 1)) ≤ Real.centralBinomHalf k ^ 2 := by
    have hW_pos : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
    have hinv : Real.centralBinomHalf k ^ 2 = ((2 * (k : ℝ) + 1) * Real.Wallis.W k)⁻¹ := by
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hc : Real.centralBinomHalf k ^ 2 ≠ 0 := (sq_pos_of_pos (Real.centralBinomHalf_pos k)).ne'
      rw [hW_eq]
      field_simp [hne, hc]
    rw [hinv, div_le_iff₀ (by positivity)]
    have hmul : 2 * ((2 * (k : ℝ) + 1) * Real.Wallis.W k) ≤ Real.pi * (2 * (k : ℝ) + 1) := by
      nlinarith [hW_top]
    rw [← one_div, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [hW_top]
  have hneg : watsonDiffSeq k < 0 := by
    simp only [watsonDiffSeq, hk_ne, ↓reduceIte]
    linarith
  rw [abs_of_neg hneg]
  simp only [watsonDiffSeq, hk_ne, ↓reduceIte, neg_sub]
  calc 1 / (Real.pi * (k : ℝ)) - Real.centralBinomHalf k ^ 2
      ≤ 1 / (Real.pi * (k : ℝ)) - 2 / (Real.pi * (2 * (k : ℝ) + 1)) := by linarith
    _ = 1 / (Real.pi * (k : ℝ) * (2 * (k : ℝ) + 1)) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi, hpos_k.ne']
        ring
    _ ≤ 1 / (2 * Real.pi * (k : ℝ) ^ 2) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [Real.pi_pos]

private lemma watsonDiffSeq_abs_le_one (k : ℕ) : |watsonDiffSeq k| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [watsonDiffSeq]
  · refine (watsonDiffSeq_abs_le hk).trans ?_
    rw [div_le_one (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    nlinarith [Real.two_le_pi]

private lemma summable_watsonDiffSeq : Summable watsonDiffSeq := by
  have hp : Summable (fun k : ℕ ↦ 1 / (2 * Real.pi * (k : ℝ) ^ 2)) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (1 / (2 * Real.pi))
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hp) fun k ↦ ?_
  simpa [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one] using
    watsonDiffSeq_abs_le (by omega : 1 ≤ k + 1)

/-- Watson's constant asymptotic for the partial sums of Landau's series:
`G(n) - (1 / π) * H_n → (4 * log 2) / π` as `n → ∞`. -/
theorem tendsto_landauConstant_sub_harmonic :
    Tendsto (fun n : ℕ ↦ landauConstant n - (1 / Real.pi) * (harmonic n : ℝ))
      atTop (𝓝 (4 * Real.log 2 / Real.pi)) := by
  have h_part : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), watsonDiffSeq k) =
      fun n : ℕ ↦ landauConstant n - (1 / Real.pi) * (harmonic n : ℝ) := by
    ext n
    rw [Finset.sum_range_succ', show watsonDiffSeq 0 = 1 by simp [watsonDiffSeq],
      landauConstant_eq_sum_centralBinomHalf_sq, Finset.sum_range_succ',
      Real.centralBinomHalf_zero, one_pow]
    have hharm : (harmonic n : ℝ) = ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)) := by
      induction n with
      | zero => simp [harmonic_zero]
      | succ n ih =>
        rw [harmonic_succ, Finset.sum_range_succ]
        push_cast [ih]
        ring
    have hdiff_sum : (∑ x ∈ Finset.range n, Real.centralBinomHalf (x + 1) ^ 2) -
        (1 / Real.pi) * ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)) =
        ∑ x ∈ Finset.range n, (Real.centralBinomHalf (x + 1) ^ 2 -
          1 / Real.pi * (1 / ((x : ℝ) + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsum : (∑ x ∈ Finset.range n, watsonDiffSeq (x + 1)) =
        ∑ x ∈ Finset.range n, (Real.centralBinomHalf (x + 1) ^ 2 -
          1 / Real.pi * (1 / ((x : ℝ) + 1))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [watsonDiffSeq, Nat.cast_add, Nat.cast_one]
      ring
    rw [hharm, hsum, ← hdiff_sum]
    ring
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    summable_watsonDiffSeq.hasSum.tendsto_sum_nat
  have heq_series : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∑' k : ℕ, watsonDiffSeq k * r ^ k) =
        (2 / Real.pi) * TauCeti.Real.legendreK (Real.sqrt r) +
          (1 / Real.pi) * Real.log (1 - r) := by
    intro r hr
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
    have hk_sq : (Real.sqrt r) ^ 2 < 1 := by rw [Real.sq_sqrt hr.1.le]; exact hr.2
    have hK := TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk_sq
    rw [ordinaryHypergeometric_eq_tsum] at hK
    have hterm_cb : ∀ n : ℕ,
        ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
          ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹) • ((Real.sqrt r) ^ 2) ^ n =
          Real.centralBinomHalf n ^ 2 * r ^ n := fun n ↦ by
      rw [smul_eq_mul, Real.sq_sqrt hr.1.le, ascPochhammer_eval_one,
        Real.centralBinomHalf_eq_ascPochhammer_div_factorial]
      ring
    simp_rw [hterm_cb] at hK
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hr_abs).mul_left (1 / Real.pi)
    have hlog_neg : HasSum (fun n : ℕ ↦ -(1 / Real.pi * (r ^ (n + 1) / ((n : ℝ) + 1))))
        ((1 / Real.pi) * Real.log (1 - r)) := by
      simpa [mul_neg, neg_mul] using hlog.neg
    have hsum_cb : Summable (fun n : ℕ ↦ Real.centralBinomHalf n ^ 2 * r ^ n) := by
      have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) * r ^ n) :=
        (summable_geometric_of_abs_lt_one hr_abs).mul_left 1
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le n)) (fun n ↦ ?_) h1
      exact mul_le_mul_of_nonneg_right
        (pow_le_one₀ (Real.centralBinomHalf_pos n).le (Real.centralBinomHalf_le_one n))
        (pow_nonneg hr.1.le n)
    have hsum_tail : (∑' n : ℕ, Real.centralBinomHalf (n + 1) ^ 2 * r ^ (n + 1)) =
        (2 / Real.pi) * TauCeti.Real.legendreK (Real.sqrt r) - 1 := by
      rw [hK, show (2 / Real.pi) * (Real.pi / 2 *
          ∑' n : ℕ, Real.centralBinomHalf n ^ 2 * r ^ n) =
          ∑' n : ℕ, Real.centralBinomHalf n ^ 2 * r ^ n by
        field_simp [Real.pi_ne_zero], hsum_cb.tsum_eq_zero_add]
      simp [Real.centralBinomHalf_zero]
    have hsum_w : Summable (fun k : ℕ ↦ watsonDiffSeq k * r ^ k) := by
      refine Summable.of_norm_bounded (summable_geometric_of_abs_lt_one hr_abs) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr.1]
      exact mul_le_of_le_one_left (pow_nonneg hr.1.le k) (watsonDiffSeq_abs_le_one k)
    rw [hsum_w.tsum_eq_zero_add]
    have hw_zero : watsonDiffSeq 0 * r ^ 0 = 1 := by simp [watsonDiffSeq]
    rw [hw_zero]
    have hsplit : (∑' k : ℕ, watsonDiffSeq (k + 1) * r ^ (k + 1)) =
        (∑' k : ℕ, Real.centralBinomHalf (k + 1) ^ 2 * r ^ (k + 1)) +
          ∑' k : ℕ, -(1 / Real.pi * (r ^ (k + 1) / ((k : ℝ) + 1))) := by
      have hs1 : Summable (fun k : ℕ ↦ Real.centralBinomHalf (k + 1) ^ 2 * r ^ (k + 1)) :=
        (summable_nat_add_iff 1).mpr hsum_cb
      have hs2 := hlog_neg.summable
      rw [← hs1.tsum_add hs2]
      congr 1; ext k
      simp [watsonDiffSeq, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit, hsum_tail, hlog_neg.tsum_eq]
    ring
  have hlim_rhs : Tendsto (fun r : ℝ ↦
      (2 / Real.pi) * TauCeti.Real.legendreK (Real.sqrt r) + (1 / Real.pi) * Real.log (1 - r))
      (𝓝[<] 1) (𝓝 (4 * Real.log 2 / Real.pi)) := by
    have hmul := tendsto_legendreK_add_half_log.const_mul (2 / Real.pi)
    convert hmul using 1
    · ext r; ring
    · field_simp [Real.pi_ne_zero]; ring
  have htsum_eq : (∑' k : ℕ, watsonDiffSeq k) = 4 * Real.log 2 / Real.pi := by
    have habel' : Tendsto (fun r : ℝ ↦
        (2 / Real.pi) * TauCeti.Real.legendreK (Real.sqrt r) + (1 / Real.pi) * Real.log (1 - r))
        (𝓝[<] 1) (𝓝 (∑' k : ℕ, watsonDiffSeq k)) := by
      refine habel.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
      exact heq_series r hr
    exact tendsto_nhds_unique habel' hlim_rhs
  have hpartial := summable_watsonDiffSeq.hasSum.tendsto_sum_nat
  rw [htsum_eq] at hpartial
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr hpartial
  simpa only [h_part] using hshift

/-- Watson's asymptotic limit: `u₀(n) = G(n) - (1 / π) * log (n + 3 / 4) - c₀ → 0`. -/
theorem tendsto_u0_atTop : Tendsto u0 atTop (𝓝 0) := by
  have h1 := tendsto_landauConstant_sub_harmonic
  have h2 := Real.tendsto_harmonic_sub_log.const_mul (1 / Real.pi)
  have hlog_diff : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) - Real.log ((n : ℝ) + 3 / 4))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (3 / 4 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (3 / 4))
    have hlog := (harg.log (by norm_num)).neg
    rw [Real.log_one, neg_zero] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have harg_eq : (n : ℝ) + 3 / 4 = (n : ℝ) * (1 + (3 / 4 : ℝ) * (n : ℝ)⁻¹) := by
      field_simp [hn_pos.ne']
    rw [harg_eq, Real.log_mul hn_pos.ne' (by positivity)]
    ring
  have h3 := hlog_diff.const_mul (1 / Real.pi)
  rw [mul_zero] at h3
  have hsum := ((h1.add h2).add h3).sub_const c₀
  refine (hsum.congr' ?_).trans_eq ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    rw [u0_def]
    ring
  · rw [c₀_def]
    congr 1
    field_simp [Real.pi_ne_zero]
    ring

end Papers.arxiv_1409_0968
