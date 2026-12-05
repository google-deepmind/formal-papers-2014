
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed M. Alaa, Omar A. Nasr, "Globally
   Optimal Cooperation in Dense Cognitive Radio Networks", arXiv:1402.6243,
   https://arxiv.org/abs/1402.6243. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# System Model for Cooperative Spectrum Sensing

Formalizes Section 2 (`template.tex:129-171`) and Equation (6) (`template.tex:184-187`) of
*Globally Optimal Cooperation in Dense Cognitive Radio Networks* (`arXiv:1402.6243v1`), covering
local energy detection under central and noncentral chi-squared laws, the generalized Marcum
Q-function, Rayleigh fading SNR density, and the Rayleigh-averaged local detection probability.

## Main declarations

- `Papers.«arxiv-1402.6243».localFalseAlarmProb`: local false alarm probability
  `P_F(M, λ) = Γ(M / 2, λ / 2) / Γ(M / 2)` (`template.tex:158`).
- `Papers.«arxiv-1402.6243».marcumQ`: generalized Marcum Q-function `Q_ν(a, b)` via the
  Poisson-weighted regularized upper incomplete Gamma expansion (`template.tex:162`).
- `Papers.«arxiv-1402.6243».localDetectionProb`: local detection probability
  `P_D(M, λ, γ) = Q_{M/2}(√(2γ), √λ)` (`template.tex:162`).
- `Papers.«arxiv-1402.6243».rayleighSnrPDF`: exponential Rayleigh fading SNR density
  `f_γ(γ) = (1 / γ̄) exp(-γ / γ̄)` (`template.tex:167`).
- `Papers.«arxiv-1402.6243».avgLocalDetectionProb`: Rayleigh-averaged local detection
  probability `P̄_D(M, λ, γ̄)` (`template.tex:186`) and its exact closed forms for `M = 2`
  and even `M = 2(m + 1)`.

## Source correspondence

- `template.tex:136-155` (Eqs. 1–2): `hasLaw_sum_sq_null`, `hasLaw_sum_sq_alt`.
- `template.tex:158`: `localFalseAlarmProb`, `null_energy_tail_eq_localFalseAlarmProb`.
- `template.tex:160-163` (Eq. 3): `marcumQ`, `localDetectionProb`,
  `localDetectionProb_eq_one_sub_cdf`, `alt_energy_tail_eq_localDetectionProb`.
- `template.tex:165-168` (Eq. 4): `rayleighSnrPDF`, `rayleighSnrPDF_of_nonneg`.
- `template.tex:184-187` (Eq. 6): `avgLocalDetectionProb`,
  `localFalseAlarmProb_lt_avgLocalDetectionProb`, `strictAntiOn_avgLocalDetectionProb`,
  `avgLocalDetectionProb_two`, `avgLocalDetectionProb_two_mul_succ`.

## Formalization notes

See `README.md#formalization-notes` for the Equation (2)–(3) SNR normalization note and Section
3 notes.
-/

public section

noncomputable section

namespace Papers.arxiv_1402_6243

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

private lemma hasSum_poisson_weight (x : ℝ) :
    HasSum (fun k : ℕ ↦ Real.exp (-x) * (x ^ k / (k.factorial : ℝ))) 1 := by
  have h1 : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).hasSum
  have h2 := h1.mul_left (Real.exp (-x))
  have hexp : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rwa [hexp] at h2

private lemma probReal_Ioi_eq_one_sub_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Ioi x) = 1 - cdf μ x := by
  rw [← compl_Iic, measureReal_def, measure_compl measurableSet_Iic (measure_ne_top μ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
    ← measureReal_def, ← cdf_eq_real]

private lemma setIntegral_tsum_of_nonneg {s : Set ℝ} {f : ℕ → ℝ → ℝ}
    (hnonneg : ∀ k x, 0 ≤ f k x) (hint : ∀ k, IntegrableOn (f k) s)
    (hsum : Summable (fun k ↦ ∫ x in s, f k x)) :
    ∫ x in s, ∑' k, f k x = ∑' k, ∫ x in s, f k x := by
  refine MeasureTheory.integral_tsum (fun k ↦ (hint k).aestronglyMeasurable) ?_
  have heq : (fun k ↦ ∫⁻ x in s, ‖f k x‖ₑ) =
      fun k ↦ ENNReal.ofReal (∫ x in s, f k x) := by
    ext k
    have hcongr : (∫⁻ x in s, ‖f k x‖ₑ) = ∫⁻ x in s, ENNReal.ofReal (f k x) := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg k x)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint k) (Eventually.of_forall (hnonneg k))]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hnonneg k)) hsum]
  exact ENNReal.ofReal_ne_top

/-! ### Local False Alarm Probability (`template.tex:158`) -/

/-- Local false alarm probability `P_F(M, λ) = Γ(M / 2, λ / 2) / Γ(M / 2)` for an `M`-sample
energy detector with decision threshold `λ` (`template.tex:158`). -/
@[expose] def localFalseAlarmProb (M : ℕ) (lam : ℝ) : ℝ :=
  Real.regularizedUpperGamma ((M : ℝ) / 2) (lam / 2)

/-- Unfolding lemma for `localFalseAlarmProb`. -/
theorem localFalseAlarmProb_def (M : ℕ) (lam : ℝ) :
    localFalseAlarmProb M lam = Real.regularizedUpperGamma ((M : ℝ) / 2) (lam / 2) :=
  rfl

/-- At threshold `λ = 0` with `M ≥ 1` samples, the local false alarm probability equals `1`. -/
theorem localFalseAlarmProb_zero_threshold {M : ℕ} (hM : 1 ≤ M) :
    localFalseAlarmProb M 0 = 1 := by
  have hs : (0 : ℝ) < (M : ℝ) / 2 := by positivity
  simp [localFalseAlarmProb_def, Real.regularizedUpperGamma_zero_right hs]

/-- `localFalseAlarmProb M lam` is always nonnegative. -/
theorem localFalseAlarmProb_nonneg (M : ℕ) (lam : ℝ) :
    0 ≤ localFalseAlarmProb M lam :=
  Real.regularizedUpperGamma_nonneg _ _

/-- For `M ≥ 1`, `localFalseAlarmProb M lam` is strictly positive for every threshold `lam`. -/
theorem localFalseAlarmProb_pos {M : ℕ} (hM : 1 ≤ M) (lam : ℝ) :
    0 < localFalseAlarmProb M lam :=
  Real.regularizedUpperGamma_pos (by positivity) _

/-- `localFalseAlarmProb M lam` never exceeds `1`. -/
theorem localFalseAlarmProb_le_one (M : ℕ) (lam : ℝ) :
    localFalseAlarmProb M lam ≤ 1 :=
  Real.regularizedUpperGamma_le_one _ _

/-- For `M ≥ 1` and positive threshold `lam > 0`, `localFalseAlarmProb M lam < 1`. -/
theorem localFalseAlarmProb_lt_one {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    localFalseAlarmProb M lam < 1 :=
  Real.regularizedUpperGamma_lt_one (by positivity) (by positivity)

/-- For `M ≥ 1`, `lam ↦ P_F(M, lam)` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_localFalseAlarmProb {M : ℕ} (hM : 1 ≤ M) :
    StrictAntiOn (localFalseAlarmProb M) (Ici 0) := by
  intro x hx y hy hxy
  exact Real.strictAntiOn_regularizedUpperGamma (by positivity)
    (div_nonneg hx zero_le_two) (div_nonneg hy zero_le_two)
    (div_lt_div_of_pos_right hxy zero_lt_two)

/-- For every `M`, `lam ↦ P_F(M, lam)` is continuous on `ℝ`. -/
theorem continuous_localFalseAlarmProb (M : ℕ) :
    Continuous (localFalseAlarmProb M) :=
  (Real.continuous_regularizedUpperGamma _).comp (continuous_id.div_const 2)

/-- As `lam → ∞`, `P_F(M, lam) → 0`. -/
theorem tendsto_localFalseAlarmProb_atTop (M : ℕ) :
    Tendsto (localFalseAlarmProb M) atTop (𝓝 0) :=
  (Real.tendsto_regularizedUpperGamma_atTop _).comp (tendsto_id.atTop_div_const zero_lt_two)

/-- Under the null hypothesis `H₀` (`r_{ji} ~ N(0, 1)` i.i.d. across `M` samples), the energy
statistic `Y_j = ∑ i, r_{ji}^2` follows the central chi-squared law `χ²_M` (`template.tex:151`). -/
theorem hasLaw_sum_sq_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {r : Fin M → Ω → ℝ} (hindep : iIndepFun r P)
    (hlaw : ∀ i, HasLaw (r i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ ∑ i, r i ω ^ 2) (TauCeti.Probability.chiSquaredMeasure M) P := by
  simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw

/-- Under `H₀` with `M ≥ 1` samples and threshold `λ`, the tail probability `P(Y_j > λ | H₀)`
equals `P_F(M, λ)` (`template.tex:158`). -/
theorem null_energy_tail_eq_localFalseAlarmProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {r : Fin M → Ω → ℝ} (hindep : iIndepFun r P)
    (hlaw : ∀ i, HasLaw (r i) (gaussianReal 0 1) P) (lam : ℝ) :
    P.real {ω | lam < ∑ i, r i ω ^ 2} = localFalseAlarmProb M lam := by
  have hY := hasLaw_sum_sq_null hindep hlaw
  have hMpos : (0 : ℝ) < M := by positivity
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure M) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hMpos.le
  have hmap : P.real {ω | lam < ∑ i, r i ω ^ 2} =
      (TauCeti.Probability.chiSquaredMeasure M).real (Ioi lam) := by
    rw [measureReal_def, measureReal_def, ← hY.map_eq,
      Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Ioi]
    rfl
  rw [hmap, probReal_Ioi_eq_one_sub_cdf, TauCeti.Probability.cdf_chiSquaredMeasure_eq hMpos,
    ← Real.regularizedUpperGamma_eq_one_sub (by positivity), localFalseAlarmProb_def]

/-! ### Generalized Marcum Q-Function & Local Detection Probability (`template.tex:160-163`) -/

/-- The generalized Marcum Q-function `Q_ν(a, b)` of order `ν`, defined by its Poisson-weighted
series of regularized upper incomplete Gamma functions (`template.tex:162`). -/
@[expose] def marcumQ (nu a b : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(a ^ 2) / 2) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
    Real.regularizedUpperGamma (nu + k) (b ^ 2 / 2)

/-- Unfolding lemma for `marcumQ`. -/
theorem marcumQ_def (nu a b : ℝ) :
    marcumQ nu a b = ∑' k : ℕ, Real.exp (-(a ^ 2) / 2) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
      Real.regularizedUpperGamma (nu + k) (b ^ 2 / 2) :=
  rfl

/-- Each term in the `marcumQ` series is dominated by the Poisson weight, hence summable. -/
theorem summable_marcumQ_term (nu a b : ℝ) :
    Summable (fun k : ℕ ↦ Real.exp (-(a ^ 2) / 2) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
      Real.regularizedUpperGamma (nu + k) (b ^ 2 / 2)) := by
  have hpois : Summable (fun k : ℕ ↦
      Real.exp (-(a ^ 2) / 2) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ))) := by
    simpa [neg_div] using (hasSum_poisson_weight (a ^ 2 / 2)).summable
  refine hpois.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))
      (Real.regularizedUpperGamma_nonneg _ _)
  · exact mul_le_of_le_one_right (mul_nonneg (Real.exp_nonneg _) (by positivity))
      (Real.regularizedUpperGamma_le_one _ _)

/-- `marcumQ nu a b` is always nonnegative. -/
theorem marcumQ_nonneg (nu a b : ℝ) : 0 ≤ marcumQ nu a b :=
  tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))
    (Real.regularizedUpperGamma_nonneg _ _)

/-- `marcumQ nu a b` never exceeds `1`. -/
theorem marcumQ_le_one (nu a b : ℝ) : marcumQ nu a b ≤ 1 := by
  have hpois : HasSum (fun k : ℕ ↦
      Real.exp (-(a ^ 2) / 2) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ))) 1 := by
    simpa [neg_div] using hasSum_poisson_weight (a ^ 2 / 2)
  calc marcumQ nu a b
      ≤ ∑' k : ℕ, Real.exp (-(a ^ 2) / 2) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) := by
        refine (summable_marcumQ_term nu a b).tsum_le_tsum (fun k ↦ ?_) hpois.summable
        exact mul_le_of_le_one_right (mul_nonneg (Real.exp_nonneg _) (by positivity))
          (Real.regularizedUpperGamma_le_one _ _)
    _ = 1 := hpois.tsum_eq

/-- At `a = 0`, `Q_ν(0, b) = Q(ν, b^2 / 2)`. -/
theorem marcumQ_zero_left (nu b : ℝ) :
    marcumQ nu 0 b = Real.regularizedUpperGamma nu (b ^ 2 / 2) := by
  rw [marcumQ_def, (summable_marcumQ_term nu 0 b).tsum_eq_zero_add]
  have htail : (∑' k : ℕ, Real.exp (-(0 : ℝ) ^ 2 / 2) *
      (((0 : ℝ) ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      Real.regularizedUpperGamma (nu + (k + 1 : ℕ)) (b ^ 2 / 2)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  rw [htail]
  simp

/-- Local detection probability `P_D(M, λ, γ_j) = Q_{M/2}(√(2γ_j), √λ)` for an `M`-sample energy
detector at threshold `λ` and instantaneous SNR `γ_j` (`template.tex:162`). -/
@[expose] def localDetectionProb (M : ℕ) (lam gamma : ℝ) : ℝ :=
  marcumQ ((M : ℝ) / 2) (Real.sqrt (2 * gamma)) (Real.sqrt lam)

/-- Unfolding lemma for `localDetectionProb`. -/
theorem localDetectionProb_def (M : ℕ) (lam gamma : ℝ) :
    localDetectionProb M lam gamma =
      marcumQ ((M : ℝ) / 2) (Real.sqrt (2 * gamma)) (Real.sqrt lam) :=
  rfl

/-- For `lam ≥ 0` and `gamma ≥ 0`, `P_D(M, lam, gamma)` simplifies to the Poisson series
`∑' k, exp(-gamma) * (gamma^k / k!) * Q(M/2 + k, lam/2)`. -/
theorem localDetectionProb_eq_tsum (M : ℕ) {lam gamma : ℝ} (hlam : 0 ≤ lam) (hgamma : 0 ≤ gamma) :
    localDetectionProb M lam gamma = ∑' k : ℕ,
      Real.exp (-gamma) * (gamma ^ k / (k.factorial : ℝ)) *
        Real.regularizedUpperGamma ((M : ℝ) / 2 + k) (lam / 2) := by
  rw [localDetectionProb_def, marcumQ_def]
  have h1 : Real.sqrt (2 * gamma) ^ 2 / 2 = gamma := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have h2 : -(Real.sqrt (2 * gamma) ^ 2) / 2 = -gamma := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have h3 : Real.sqrt lam ^ 2 / 2 = lam / 2 := by
    rw [Real.sq_sqrt hlam]
  simp_rw [h1, h2, h3]

/-- For `M ≥ 1`, `lam ≥ 0`, and `gamma ≥ 0`, `P_D(M, lam, gamma)` equals the survival function
`1 - cdf (noncentralChiSquaredMeasure M (2 * gamma)) lam` (`template.tex:162`). -/
theorem localDetectionProb_eq_one_sub_cdf {M : ℕ} (hM : 1 ≤ M) {lam gamma : ℝ}
    (hlam : 0 ≤ lam) (hgamma : 0 ≤ gamma) :
    localDetectionProb M lam gamma =
      1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure M
        (⟨2 * gamma, by positivity⟩ : ℝ≥0)) lam := by
  have hMpos : (0 : ℝ) < M := by positivity
  let ncp : ℝ≥0 := ⟨2 * gamma, by positivity⟩
  change localDetectionProb M lam gamma =
    1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure M ncp) lam
  rw [localDetectionProb_eq_tsum M hlam hgamma,
    TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq hMpos ncp lam]
  have h2g : (ncp : ℝ) / 2 = gamma := by
    change 2 * gamma / 2 = gamma; ring
  have hneg2g : -(ncp : ℝ) / 2 = -gamma := by
    change -(2 * gamma) / 2 = -gamma; ring
  simp_rw [h2g, hneg2g]
  have hpois := hasSum_poisson_weight gamma
  have hterm : ∀ k : ℕ, Real.exp (-gamma) * (gamma ^ k / (k.factorial : ℝ)) *
      Real.regularizedUpperGamma ((M : ℝ) / 2 + k) (lam / 2) =
      Real.exp (-gamma) * (gamma ^ k / (k.factorial : ℝ)) -
        Real.exp (-gamma) * (gamma ^ k) / (k.factorial : ℝ) *
          TauCeti.regularizedGamma (((M : ℝ) + 2 * k) / 2) (lam / 2) := by
    intro k
    have hs : ((M : ℝ) + 2 * k) / 2 = (M : ℝ) / 2 + k := by ring
    rw [hs, Real.regularizedUpperGamma_eq_one_sub (by positivity)]
    ring
  simp_rw [hterm]
  have hs1 := hpois.summable
  have hs2 : Summable (fun k : ℕ ↦ Real.exp (-gamma) * (gamma ^ k) / (k.factorial : ℝ) *
      TauCeti.regularizedGamma (((M : ℝ) + 2 * k) / 2) (lam / 2)) := by
    have hpois' : Summable (fun k : ℕ ↦ Real.exp (-gamma) * (gamma ^ k) / (k.factorial : ℝ)) := by
      simpa [mul_div_assoc] using hs1
    refine hpois'.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
      (TauCeti.regularizedGamma_nonneg _ _)) (fun k ↦ mul_le_of_le_one_right
      (by positivity) (TauCeti.regularizedGamma_le_one _ _))
  rw [hs1.tsum_sub hs2, hpois.tsum_eq]

/-- At zero SNR `γ = 0`, `P_D(M, λ, 0) = P_F(M, λ)`. -/
theorem localDetectionProb_zero_snr (M : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    localDetectionProb M lam 0 = localFalseAlarmProb M lam := by
  rw [localDetectionProb_def, mul_zero, Real.sqrt_zero, marcumQ_zero_left,
    Real.sq_sqrt hlam, localFalseAlarmProb_def]

/-- For `M ≥ 1`, positive threshold `lam > 0`, and positive SNR `gamma > 0`, the local detection
probability strictly exceeds the local false alarm probability: `P_F(M, λ) < P_D(M, λ, γ)`. -/
theorem localFalseAlarmProb_lt_localDetectionProb {M : ℕ} (hM : 1 ≤ M) {lam gamma : ℝ}
    (hlam : 0 < lam) (hgamma : 0 < gamma) :
    localFalseAlarmProb M lam < localDetectionProb M lam gamma := by
  rw [localDetectionProb_eq_tsum M hlam.le hgamma.le]
  let f : ℕ → ℝ := fun k ↦ Real.exp (-gamma) * (gamma ^ k / (k.factorial : ℝ)) *
    Real.regularizedUpperGamma ((M : ℝ) / 2 + k) (lam / 2)
  change localFalseAlarmProb M lam < ∑' k : ℕ, f k
  have hsum : Summable f := by
    have hpois := (hasSum_poisson_weight gamma).summable
    refine hpois.of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (by positivity)) (Real.regularizedUpperGamma_nonneg _ _))
      (fun k ↦ mul_le_of_le_one_right (mul_nonneg (Real.exp_nonneg _) (by positivity))
        (Real.regularizedUpperGamma_le_one _ _))
  rw [hsum.tsum_eq_zero_add]
  have hpois := hasSum_poisson_weight gamma
  have hpois_split := hpois.summable.tsum_eq_zero_add
  rw [hpois.tsum_eq] at hpois_split
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hpois_split
  have hmono : ∀ k : ℕ, Real.regularizedUpperGamma ((M : ℝ) / 2) (lam / 2) ≤
      Real.regularizedUpperGamma ((M : ℝ) / 2 + (k + 1 : ℕ)) (lam / 2) := by
    intro k
    induction k with
    | zero =>
      have hs : (0 : ℝ) < (M : ℝ) / 2 := by positivity
      rw [Nat.cast_one, Real.regularizedUpperGamma_add_one hs (by positivity)]
      linarith [show 0 ≤ (lam / 2) ^ ((M : ℝ) / 2) * Real.exp (-(lam / 2)) /
        Real.Gamma ((M : ℝ) / 2 + 1) by positivity]
    | succ k ih =>
      have hs : (0 : ℝ) < (M : ℝ) / 2 + (k + 1 : ℕ) := by positivity
      have hstep : Real.regularizedUpperGamma ((M : ℝ) / 2 + (k + 1 : ℕ)) (lam / 2) ≤
          Real.regularizedUpperGamma ((M : ℝ) / 2 + (k + 1 + 1 : ℕ)) (lam / 2) := by
        have hcast : (M : ℝ) / 2 + (k + 1 + 1 : ℕ) = ((M : ℝ) / 2 + (k + 1 : ℕ)) + 1 := by
          push_cast; ring
        rw [hcast, Real.regularizedUpperGamma_add_one hs (by positivity)]
        linarith [show 0 ≤ (lam / 2) ^ ((M : ℝ) / 2 + (k + 1 : ℕ)) * Real.exp (-(lam / 2)) /
          Real.Gamma (((M : ℝ) / 2 + (k + 1 : ℕ)) + 1) by positivity]
      exact ih.trans hstep
  have hstrict0 : Real.regularizedUpperGamma ((M : ℝ) / 2) (lam / 2) <
      Real.regularizedUpperGamma ((M : ℝ) / 2 + (1 : ℕ)) (lam / 2) := by
    have hs : (0 : ℝ) < (M : ℝ) / 2 := by positivity
    rw [Nat.cast_one, Real.regularizedUpperGamma_add_one hs (by positivity)]
    have hpos : 0 < (lam / 2) ^ ((M : ℝ) / 2) * Real.exp (-(lam / 2)) /
        Real.Gamma ((M : ℝ) / 2 + 1) := by positivity
    linarith
  have htail_lt : localFalseAlarmProb M lam *
      (∑' k : ℕ, Real.exp (-gamma) * (gamma ^ (k + 1) / ((k + 1).factorial : ℝ))) <
      ∑' k : ℕ, f (k + 1) := by
    have hs_tail : Summable (fun k : ℕ ↦
        Real.exp (-gamma) * (gamma ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
      (summable_nat_add_iff 1).2 hpois.summable
    have hs_lhs : Summable (fun k : ℕ ↦ localFalseAlarmProb M lam *
        (Real.exp (-gamma) * (gamma ^ (k + 1) / ((k + 1).factorial : ℝ)))) :=
      hs_tail.mul_left _
    have hs_rhs : Summable (fun k : ℕ ↦ f (k + 1)) := (summable_nat_add_iff 1).2 hsum
    rw [← hs_tail.tsum_mul_left (localFalseAlarmProb M lam)]
    refine hs_lhs.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ hs_rhs
    · rw [localFalseAlarmProb_def]
      calc Real.regularizedUpperGamma ((M : ℝ) / 2) (lam / 2) *
            (Real.exp (-gamma) * (gamma ^ (k + 1) / ((k + 1).factorial : ℝ)))
          = Real.exp (-gamma) * (gamma ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              Real.regularizedUpperGamma ((M : ℝ) / 2) (lam / 2) := by ring
        _ ≤ f (k + 1) :=
            mul_le_mul_of_nonneg_left (hmono k) (mul_nonneg (Real.exp_nonneg _) (by positivity))
    · have hw : 0 < Real.exp (-gamma) * (gamma ^ (0 + 1) / ((0 + 1).factorial : ℝ)) := by
        positivity
      calc localFalseAlarmProb M lam *
            (Real.exp (-gamma) * (gamma ^ (0 + 1) / ((0 + 1).factorial : ℝ)))
          = Real.exp (-gamma) * (gamma ^ (0 + 1) / ((0 + 1).factorial : ℝ)) *
              Real.regularizedUpperGamma ((M : ℝ) / 2) (lam / 2) := by
            rw [localFalseAlarmProb_def]; ring
        _ < f (0 + 1) :=
            mul_lt_mul_of_pos_left hstrict0 hw
  have hf0 : f 0 = Real.exp (-gamma) * localFalseAlarmProb M lam := by
    simp [f, localFalseAlarmProb_def]
  calc localFalseAlarmProb M lam
      = localFalseAlarmProb M lam *
          (Real.exp (-gamma) + ∑' k : ℕ, Real.exp (-gamma) *
            (gamma ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
        rw [← hpois_split, mul_one]
    _ = f 0 + localFalseAlarmProb M lam *
          (∑' k : ℕ, Real.exp (-gamma) * (gamma ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
        rw [hf0]; ring
    _ < f 0 + ∑' k : ℕ, f (k + 1) := add_lt_add_right htail_lt (f 0)

/-- Under the alternative hypothesis `H₁` (`r_{ji} ~ N(μ_i, 1)` independent), the energy
statistic `Y_j = ∑ i, r_{ji}^2` follows `noncentralChiSquaredMeasure M (∑ i, ‖μ_i‖₊^2)`
(`template.tex:152`). -/
theorem hasLaw_sum_sq_alt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {r : Fin M → Ω → ℝ} {mu : Fin M → ℝ} (hindep : iIndepFun r P)
    (hlaw : ∀ i, HasLaw (r i) (gaussianReal (mu i) 1) P) :
    HasLaw (fun ω ↦ ∑ i, r i ω ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure M (∑ i, ‖mu i‖₊ ^ 2)) P := by
  simpa using iIndepFun.hasLaw_sum_sq_gaussianReal_noncentral hindep hlaw

/-- Under `H₁` with `M ≥ 1` samples, SNR `γ ≥ 0` (per-sample mean `√(2γ / M)`), and threshold
`λ ≥ 0`, the tail probability `P(Y_j > λ | H₁)` equals `P_D(M, λ, γ)` (`template.tex:162`). -/
theorem alt_energy_tail_eq_localDetectionProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {r : Fin M → Ω → ℝ} {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (hindep : iIndepFun r P)
    (hlaw : ∀ i, HasLaw (r i) (gaussianReal (Real.sqrt (2 * gamma / M)) 1) P)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    P.real {ω | lam < ∑ i, r i ω ^ 2} = localDetectionProb M lam gamma := by
  have hY := hasLaw_sum_sq_alt hindep hlaw
  have hMpos : (0 : ℝ) < M := by positivity
  let ncp : ℝ≥0 := ⟨2 * gamma, by positivity⟩
  have hncp : (∑ i : Fin M, ‖Real.sqrt (2 * gamma / M)‖₊ ^ 2) = ncp := by
    ext
    change ((∑ i : Fin M, ‖Real.sqrt (2 * gamma / M)‖₊ ^ 2 : ℝ≥0) : ℝ) = 2 * gamma
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hMpos.ne']
  rw [hncp] at hY
  have hprob : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure M ncp) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hMpos.le ncp
  have hmap : P.real {ω | lam < ∑ i, r i ω ^ 2} =
      (TauCeti.Probability.noncentralChiSquaredMeasure M ncp).real (Ioi lam) := by
    rw [measureReal_def, measureReal_def, ← hY.map_eq,
      Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Ioi]
    rfl
  rw [hmap, probReal_Ioi_eq_one_sub_cdf, localDetectionProb_eq_one_sub_cdf hM hlam hgamma]

/-! ### Rayleigh Fading SNR PDF & Average Local Detection Probability (`template.tex:167, 186`) -/

/-- Rayleigh fading instantaneous SNR probability density function
`f_γ(γ) = (1 / γ̄) exp(-γ / γ̄)` for `γ ≥ 0` (`template.tex:167`). -/
@[expose] def rayleighSnrPDF (avgGamma gamma : ℝ) : ℝ :=
  exponentialPDFReal avgGamma⁻¹ gamma

/-- Unfolding lemma for `rayleighSnrPDF`. -/
theorem rayleighSnrPDF_def (avgGamma gamma : ℝ) :
    rayleighSnrPDF avgGamma gamma = exponentialPDFReal avgGamma⁻¹ gamma :=
  rfl

/-- Explicit exponential density formula for `γ ≥ 0` (`template.tex:167`). -/
theorem rayleighSnrPDF_of_nonneg (avgGamma : ℝ) {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    rayleighSnrPDF avgGamma gamma = (1 / avgGamma) * Real.exp (-(gamma / avgGamma)) := by
  unfold rayleighSnrPDF exponentialPDFReal gammaPDFReal
  rw [ite_eq_left hgamma]
  simp only [Real.Gamma_one, Real.rpow_one, sub_self, Real.rpow_zero]
  ring

/-- Local detection probability averaged over Rayleigh fading with mean SNR `γ̄`
(`template.tex:186`). -/
@[expose] def avgLocalDetectionProb (M : ℕ) (lam avgGamma : ℝ) : ℝ :=
  ∫ gamma in Ioi (0 : ℝ), localDetectionProb M lam gamma * rayleighSnrPDF avgGamma gamma

/-- Unfolding lemma for `avgLocalDetectionProb`. -/
theorem avgLocalDetectionProb_def (M : ℕ) (lam avgGamma : ℝ) :
    avgLocalDetectionProb M lam avgGamma =
      ∫ gamma in Ioi (0 : ℝ), localDetectionProb M lam gamma * rayleighSnrPDF avgGamma gamma :=
  rfl

/-- `gamma ↦ P_D(M, lam, gamma)` is measurable for every `M` and `lam`. -/
theorem measurable_localDetectionProb (M : ℕ) (lam : ℝ) :
    Measurable (fun gamma ↦ localDetectionProb M lam gamma) := by
  unfold localDetectionProb marcumQ
  exact Measurable.tsum fun k ↦ by fun_prop

/-- For `avgGamma > 0`, `rayleighSnrPDF avgGamma` integrates to `1` on `Ioi 0`. -/
theorem integral_rayleighSnrPDF_Ioi {avgGamma : ℝ} (havg : 0 < avgGamma) :
    ∫ gamma in Ioi (0 : ℝ), rayleighSnrPDF avgGamma gamma = 1 := by
  have hr : 0 < avgGamma⁻¹ := inv_pos.2 havg
  have hint_all : Integrable (rayleighSnrPDF avgGamma) :=
    TauCeti.Probability.integrable_gammaPDFReal zero_lt_one hr
  have hnonneg : ∀ gamma, 0 ≤ rayleighSnrPDF avgGamma gamma :=
    fun gamma ↦ exponentialPDFReal_nonneg hr gamma
  have hlint : ∫⁻ gamma, exponentialPDF avgGamma⁻¹ gamma = 1 :=
    lintegral_exponentialPDF_eq_one hr
  have huniv : ∫ gamma, rayleighSnrPDF avgGamma gamma = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
      (measurable_exponentialPDFReal _).aestronglyMeasurable]
    have hcongr : (∫⁻ gamma, ENNReal.ofReal (rayleighSnrPDF avgGamma gamma)) =
        ∫⁻ gamma, exponentialPDF avgGamma⁻¹ gamma := by
      refine lintegral_congr fun gamma ↦ ?_
      unfold rayleighSnrPDF exponentialPDF
      rfl
    rw [hcongr, hlint, ENNReal.toReal_one]
  have hmeas_iic : MeasurableSet (Iic (0 : ℝ)) := measurableSet_Iic
  rw [← integral_add_compl hmeas_iic hint_all, compl_Iic] at huniv
  have hiic : ∫ gamma in Iic (0 : ℝ), rayleighSnrPDF avgGamma gamma = 0 := by
    have hneg_part : ∫ gamma in Iio (0 : ℝ), rayleighSnrPDF avgGamma gamma = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iio (fun gamma (hlt : gamma < 0) ↦ by
        unfold rayleighSnrPDF exponentialPDFReal gammaPDFReal
        rw [ite_eq_right (not_le.2 hlt)]), integral_zero]
    rw [← Iio_union_right, setIntegral_union (disjoint_singleton_right.2 (lt_irrefl (0 : ℝ)))
      (measurableSet_singleton (0 : ℝ)) hint_all.integrableOn hint_all.integrableOn,
      hneg_part, integral_singleton, zero_add]
    simp [Measure.real]
  linarith

/-- For `avgGamma > 0`, `gamma ↦ P_D(M, lam, gamma) * f_γ(gamma)` is integrable on `Ioi 0`. -/
theorem integrableOn_localDetectionProb_mul_rayleigh (M : ℕ) (lam : ℝ) {avgGamma : ℝ}
    (havg : 0 < avgGamma) :
    IntegrableOn (fun gamma ↦ localDetectionProb M lam gamma * rayleighSnrPDF avgGamma gamma)
      (Ioi 0) := by
  have hr : 0 < avgGamma⁻¹ := inv_pos.2 havg
  have hint : IntegrableOn (rayleighSnrPDF avgGamma) (Ioi 0) :=
    (TauCeti.Probability.integrable_gammaPDFReal zero_lt_one hr).integrableOn
  refine hint.mono' ((measurable_localDetectionProb M lam).mul
    (measurable_exponentialPDFReal _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with gamma _
  dsimp only [localDetectionProb_def, rayleighSnrPDF_def]
  rw [Real.norm_of_nonneg (mul_nonneg (marcumQ_nonneg _ _ _) (exponentialPDFReal_nonneg hr gamma))]
  exact mul_le_of_le_one_left (exponentialPDFReal_nonneg hr gamma) (marcumQ_le_one _ _ _)

/-- `avgLocalDetectionProb M lam avgGamma` is nonnegative for `avgGamma > 0`. -/
theorem avgLocalDetectionProb_nonneg (M : ℕ) (lam : ℝ) {avgGamma : ℝ} (havg : 0 < avgGamma) :
    0 ≤ avgLocalDetectionProb M lam avgGamma := by
  rw [avgLocalDetectionProb_def]
  exact setIntegral_nonneg measurableSet_Ioi fun gamma _ ↦
    mul_nonneg (marcumQ_nonneg _ _ _) (exponentialPDFReal_nonneg (inv_pos.2 havg) gamma)

/-- For `M ≥ 1`, `lam > 0`, and `avgGamma > 0`, `P_F(M, λ) < P̄_D(M, λ, γ̄)`. -/
theorem localFalseAlarmProb_lt_avgLocalDetectionProb {M : ℕ} (hM : 1 ≤ M) {lam avgGamma : ℝ}
    (hlam : 0 < lam) (havg : 0 < avgGamma) :
    localFalseAlarmProb M lam < avgLocalDetectionProb M lam avgGamma := by
  have hr : 0 < avgGamma⁻¹ := inv_pos.2 havg
  have hint_pdf : IntegrableOn (rayleighSnrPDF avgGamma) (Ioi 0) :=
    (TauCeti.Probability.integrable_gammaPDFReal zero_lt_one hr).integrableOn
  have hint_prod := integrableOn_localDetectionProb_mul_rayleigh M lam havg
  have hdiff_pos : 0 < ∫ gamma in Ioi (0 : ℝ),
      (localDetectionProb M lam gamma - localFalseAlarmProb M lam) *
        rayleighSnrPDF avgGamma gamma := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun gamma ↦
          (localDetectionProb M lam gamma - localFalseAlarmProb M lam) *
            rayleighSnrPDF avgGamma gamma) := by
        intro gamma (hgamma : 0 < gamma)
        simp only [Function.mem_support, ne_eq, mul_eq_zero, sub_eq_zero, not_or]
        exact ⟨ne_of_gt (localFalseAlarmProb_lt_localDetectionProb hM hlam hgamma),
          ne_of_gt (exponentialPDFReal_pos hr hgamma)⟩
      calc (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by simp
        _ ≤ volume (Function.support (fun gamma ↦
              (localDetectionProb M lam gamma - localFalseAlarmProb M lam) *
                rayleighSnrPDF avgGamma gamma) ∩ Ioi 0) :=
            measure_mono (subset_inter hsub Subset.rfl)
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun gamma (hgamma : 0 < gamma) ↦
        mul_nonneg (sub_nonneg.2 (localFalseAlarmProb_lt_localDetectionProb hM hlam hgamma).le)
          (exponentialPDFReal_nonneg hr gamma)
    · exact (hint_prod.sub (hint_pdf.const_mul (localFalseAlarmProb M lam))).congr_fun
        (fun gamma _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hsplit : ∫ gamma in Ioi (0 : ℝ),
      (localDetectionProb M lam gamma - localFalseAlarmProb M lam) *
        rayleighSnrPDF avgGamma gamma =
      avgLocalDetectionProb M lam avgGamma - localFalseAlarmProb M lam := by
    simp_rw [sub_mul]
    rw [integral_sub hint_prod (hint_pdf.const_mul (localFalseAlarmProb M lam)),
      integral_const_mul, integral_rayleighSnrPDF_Ioi havg, mul_one, avgLocalDetectionProb_def]
  linarith

/-- For `M ≥ 1`, `lam > 0`, and `avgGamma > 0`, `P̄_D(M, λ, γ̄) < 1`. -/
theorem avgLocalDetectionProb_lt_one {M : ℕ} (hM : 1 ≤ M) {lam avgGamma : ℝ}
    (hlam : 0 < lam) (havg : 0 < avgGamma) :
    avgLocalDetectionProb M lam avgGamma < 1 := by
  have hr : 0 < avgGamma⁻¹ := inv_pos.2 havg
  have hint_pdf : IntegrableOn (rayleighSnrPDF avgGamma) (Ioi 0) :=
    (TauCeti.Probability.integrable_gammaPDFReal zero_lt_one hr).integrableOn
  have hint_prod := integrableOn_localDetectionProb_mul_rayleigh M lam havg
  have hlt1 : ∀ gamma : ℝ, 0 < gamma → localDetectionProb M lam gamma < 1 := by
    intro gamma hgamma
    rw [localDetectionProb_eq_one_sub_cdf hM hlam.le hgamma.le]
    have hpos := TauCeti.Probability.cdf_noncentralChiSquaredMeasure_pos
      (k := (M : ℝ)) (⟨2 * gamma, by positivity⟩ : ℝ≥0) hlam
    linarith
  have hdiff_pos : 0 < ∫ gamma in Ioi (0 : ℝ),
      (1 - localDetectionProb M lam gamma) * rayleighSnrPDF avgGamma gamma := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun gamma ↦
          (1 - localDetectionProb M lam gamma) * rayleighSnrPDF avgGamma gamma) := by
        intro gamma (hgamma : 0 < gamma)
        simp only [Function.mem_support, ne_eq, mul_eq_zero, sub_eq_zero, not_or]
        exact ⟨(hlt1 gamma hgamma).ne', (exponentialPDFReal_pos hr hgamma).ne'⟩
      calc (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by simp
        _ ≤ volume (Function.support (fun gamma ↦
              (1 - localDetectionProb M lam gamma) * rayleighSnrPDF avgGamma gamma) ∩ Ioi 0) :=
            measure_mono (subset_inter hsub Subset.rfl)
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun gamma (hgamma : 0 < gamma) ↦
        mul_nonneg (sub_nonneg.2 (hlt1 gamma hgamma).le) (exponentialPDFReal_nonneg hr gamma)
    · exact (hint_pdf.sub hint_prod).congr_fun
        (fun gamma _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hsplit : ∫ gamma in Ioi (0 : ℝ),
      (1 - localDetectionProb M lam gamma) * rayleighSnrPDF avgGamma gamma =
      1 - avgLocalDetectionProb M lam avgGamma := by
    simp_rw [sub_mul, one_mul]
    rw [integral_sub hint_pdf hint_prod, integral_rayleighSnrPDF_Ioi havg,
      avgLocalDetectionProb_def]
  linarith

/-- For `M ≥ 1` and `avgGamma > 0`, `lam ↦ P̄_D(M, lam, avgGamma)` is strictly decreasing on
`[0, ∞)`. -/
theorem strictAntiOn_avgLocalDetectionProb {M : ℕ} (hM : 1 ≤ M) {avgGamma : ℝ}
    (havg : 0 < avgGamma) :
    StrictAntiOn (fun lam ↦ avgLocalDetectionProb M lam avgGamma) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  have hr : 0 < avgGamma⁻¹ := inv_pos.2 havg
  have hint₁ := integrableOn_localDetectionProb_mul_rayleigh M lam₁ havg
  have hint₂ := integrableOn_localDetectionProb_mul_rayleigh M lam₂ havg
  have hMpos : (0 : ℝ) < M := by positivity
  have hpt : ∀ gamma : ℝ, 0 < gamma →
      localDetectionProb M lam₂ gamma < localDetectionProb M lam₁ gamma := by
    intro gamma hgamma
    rw [localDetectionProb_eq_one_sub_cdf hM hlam₁ hgamma.le,
      localDetectionProb_eq_one_sub_cdf hM hlam₂ hgamma.le]
    have hmono := TauCeti.Probability.strictMonoOn_cdf_noncentralChiSquaredMeasure hMpos.le
      (Or.inl hMpos.ne') (l := ⟨2 * gamma, by positivity⟩) hlam₁ hlam₂ hlt
    linarith
  have hdiff_pos : 0 < ∫ gamma in Ioi (0 : ℝ),
      (localDetectionProb M lam₁ gamma - localDetectionProb M lam₂ gamma) *
        rayleighSnrPDF avgGamma gamma := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun gamma ↦
          (localDetectionProb M lam₁ gamma - localDetectionProb M lam₂ gamma) *
            rayleighSnrPDF avgGamma gamma) := by
        intro gamma (hgamma : 0 < gamma)
        simp only [Function.mem_support, ne_eq, mul_eq_zero, sub_eq_zero, not_or]
        exact ⟨(hpt gamma hgamma).ne', (exponentialPDFReal_pos hr hgamma).ne'⟩
      calc (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by simp
        _ ≤ volume (Function.support (fun gamma ↦
              (localDetectionProb M lam₁ gamma - localDetectionProb M lam₂ gamma) *
                rayleighSnrPDF avgGamma gamma) ∩ Ioi 0) :=
            measure_mono (subset_inter hsub Subset.rfl)
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun gamma (hgamma : 0 < gamma) ↦
        mul_nonneg (sub_nonneg.2 (hpt gamma hgamma).le) (exponentialPDFReal_nonneg hr gamma)
    · exact (hint₁.sub hint₂).congr_fun
        (fun gamma _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hsplit : ∫ gamma in Ioi (0 : ℝ),
      (localDetectionProb M lam₁ gamma - localDetectionProb M lam₂ gamma) *
        rayleighSnrPDF avgGamma gamma =
      avgLocalDetectionProb M lam₁ avgGamma - avgLocalDetectionProb M lam₂ avgGamma := by
    simp_rw [sub_mul]
    rw [integral_sub hint₁ hint₂, avgLocalDetectionProb_def, avgLocalDetectionProb_def]
  linarith

/-- Geometric-series representation of `P̄_D(2(m + 1), λ, γ̄)` for even sample counts
`M = 2(m + 1)`. Integrating term-by-term over `γ ∈ (0, ∞)` reduces the Rayleigh integral to a
geometric mixture of integer-order upper incomplete Gamma functions. -/
theorem avgLocalDetectionProb_two_mul_succ_eq_tsum (m : ℕ) {lam avgGamma : ℝ}
    (hlam : 0 ≤ lam) (havg : 0 < avgGamma) :
    avgLocalDetectionProb (2 * (m + 1)) lam avgGamma =
      ∑' k : ℕ, (1 / (1 + avgGamma)) * (avgGamma / (1 + avgGamma)) ^ k *
        Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2) := by
  have hr : 0 < avgGamma⁻¹ := inv_pos.2 havg
  have hc : 0 < 1 + avgGamma⁻¹ := by positivity
  let term : ℕ → ℝ → ℝ := fun k gamma ↦
    if 0 < gamma then
      (Real.exp (-gamma) * (gamma ^ k / (k.factorial : ℝ)) *
        Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2)) *
          rayleighSnrPDF avgGamma gamma
    else 0
  have hkcast : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := fun k ↦ by push_cast; ring
  have hexp_mul : ∀ gamma : ℝ, Real.exp (-gamma) * Real.exp (-(gamma / avgGamma)) =
      Real.exp (-((1 + avgGamma⁻¹) * gamma)) := fun gamma ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hterm_int : ∀ k : ℕ, ∫ gamma in Ioi (0 : ℝ), term k gamma =
      (1 / (1 + avgGamma)) * (avgGamma / (1 + avgGamma)) ^ k *
        Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2) := by
    intro k
    have hcongr : EqOn (term k) (fun gamma ↦
        (avgGamma⁻¹ / (k.factorial : ℝ) *
          Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2)) *
          (gamma ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-((1 + avgGamma⁻¹) * gamma))))
        (Ioi 0) := by
      intro gamma (hgamma : 0 < gamma)
      dsimp [term]
      simp only [hgamma]
      rw [rayleighSnrPDF_of_nonneg avgGamma hgamma.le, hkcast k, Real.rpow_natCast]
      calc Real.exp (-gamma) * (gamma ^ k / (k.factorial : ℝ)) *
            Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2) *
            (1 / avgGamma * Real.exp (-(gamma / avgGamma)))
          = (avgGamma⁻¹ / (k.factorial : ℝ) *
              Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2)) *
              (gamma ^ k * (Real.exp (-gamma) * Real.exp (-(gamma / avgGamma)))) := by ring
        _ = (avgGamma⁻¹ / (k.factorial : ℝ) *
              Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2)) *
              (gamma ^ k * Real.exp (-((1 + avgGamma⁻¹) * gamma))) := by rw [hexp_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity : 0 < ((k + 1 : ℕ) : ℝ)) hc]
    have hgam : Real.Gamma (((k + 1 : ℕ) : ℝ)) = (k.factorial : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
    rw [hgam, Real.rpow_neg hc.le, Real.rpow_natCast, ← inv_pow]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have h1g : (1 + avgGamma) ≠ 0 := by positivity
    have hinv : (1 + avgGamma⁻¹)⁻¹ = avgGamma / (1 + avgGamma) := by
      field_simp [havg.ne', h1g]; ring
    rw [hinv, pow_succ]
    field_simp [havg.ne', hfac, h1g]
  have hsum_int : Summable (fun k : ℕ ↦ ∫ gamma in Ioi (0 : ℝ), term k gamma) := by
    simp_rw [hterm_int]
    have hgeom : Summable (fun k : ℕ ↦ (1 / (1 + avgGamma)) * (avgGamma / (1 + avgGamma)) ^ k) :=
      (summable_geometric_of_lt_one (by positivity)
        ((div_lt_one (by positivity)).2 (lt_one_add avgGamma))).mul_left _
    refine hgeom.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
      (Real.regularizedUpperGamma_nonneg _ _)) (fun k ↦ mul_le_of_le_one_right (by positivity)
      (Real.regularizedUpperGamma_le_one _ _))
  have hterm_nonneg : ∀ k gamma, 0 ≤ term k gamma := by
    intro k gamma
    dsimp [term]
    split_ifs with hgamma
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (div_nonneg (pow_nonneg hgamma.le _) (Nat.cast_nonneg _)))
        (Real.regularizedUpperGamma_nonneg _ _))
        (exponentialPDFReal_nonneg hr gamma)
    · exact le_rfl
  have hint_term : ∀ k : ℕ, IntegrableOn (term k) (Ioi 0) := by
    intro k
    have hmeas : Measurable (term k) := by
      dsimp [term, rayleighSnrPDF]
      refine Measurable.ite measurableSet_Ioi ?_ measurable_const
      fun_prop
    have hdom : IntegrableOn (fun gamma ↦
        (avgGamma⁻¹ / (k.factorial : ℝ)) *
          (gamma ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-((1 + avgGamma⁻¹) * gamma))))
        (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by positivity) hc le_rfl).const_mul _
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with gamma (hgamma : 0 < gamma)
    rw [Real.norm_of_nonneg (hterm_nonneg k gamma)]
    dsimp [term]
    simp only [hgamma]
    rw [rayleighSnrPDF_of_nonneg avgGamma hgamma.le, hkcast k, Real.rpow_natCast]
    calc Real.exp (-gamma) * (gamma ^ k / (k.factorial : ℝ)) *
          Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2) *
          (1 / avgGamma * Real.exp (-(gamma / avgGamma)))
        = (avgGamma⁻¹ / (k.factorial : ℝ)) *
            (gamma ^ k * (Real.exp (-gamma) * Real.exp (-(gamma / avgGamma)))) *
            Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2) := by ring
      _ ≤ (avgGamma⁻¹ / (k.factorial : ℝ)) *
            (gamma ^ k * Real.exp (-((1 + avgGamma⁻¹) * gamma))) * 1 := by
          rw [hexp_mul]
          gcongr
          exact Real.regularizedUpperGamma_le_one _ _
      _ = avgGamma⁻¹ / (k.factorial : ℝ) *
            (gamma ^ k * Real.exp (-((1 + avgGamma⁻¹) * gamma))) := by ring
  rw [avgLocalDetectionProb_def]
  have hcongr_sum : EqOn (fun gamma ↦ localDetectionProb (2 * (m + 1)) lam gamma *
      rayleighSnrPDF avgGamma gamma) (fun gamma ↦ ∑' k : ℕ, term k gamma) (Ioi 0) := by
    intro gamma (hgamma : 0 < gamma)
    dsimp only
    rw [localDetectionProb_eq_tsum (2 * (m + 1)) hlam hgamma.le, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp [term]
    simp only [hgamma, ↓reduceIte]
    have hcast : ((2 * (m + 1) : ℕ) : ℝ) / 2 + k = ((m + k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_sum,
    setIntegral_tsum_of_nonneg (s := Ioi (0 : ℝ)) (f := term) hterm_nonneg hint_term hsum_int]
  simp_rw [hterm_int]

private lemma sum_geom_mul_sum_Ico (m N : ℕ) (r x : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (1 - r) * r ^ k *
      (∑ j ∈ Finset.Ico m (m + k + 1), x ^ j / (j.factorial : ℝ)) =
      ∑ j ∈ Finset.Ico m (m + N + 1),
        (r ^ (j - m) - r ^ (N + 1)) * (x ^ j / (j.factorial : ℝ)) := by
  induction N with
  | zero =>
    have hico : Finset.Ico m (m + 0 + 1) = {m} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, hico,
      tsub_self, pow_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit : Finset.Ico m (m + (N + 1) + 1) =
        Finset.Ico m (m + N + 1) ∪ {m + N + 1} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
      omega
    have hnotmem : m + N + 1 ∉ Finset.Ico m (m + N + 1) := by simp
    rw [hsplit]
    simp only [Finset.sum_union (Finset.disjoint_singleton_right.2 hnotmem),
      Finset.sum_singleton, mul_add, ← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine congrArg₂ (fun a b : ℝ ↦ a + b) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · ring
    · have hexp : m + N + 1 - m = N + 1 := by omega
      rw [hexp]
      ring

private lemma tsum_geom_mul_sum_Ico (m : ℕ) {r x : ℝ} (hrpos : 0 < r) (hr1 : r < 1) (hx : 0 ≤ x) :
    ∑' k : ℕ, (1 - r) * r ^ k *
      (∑ j ∈ Finset.Ico m (m + k + 1), x ^ j / (j.factorial : ℝ)) =
      r⁻¹ ^ m * (Real.exp (r * x) - ∑ j ∈ Finset.range m, (r * x) ^ j / (j.factorial : ℝ)) := by
  have hgeom : HasSum (fun k : ℕ ↦ (1 - r) * r ^ k) 1 := by
    have hg := (hasSum_geometric_of_lt_one hrpos.le hr1).mul_left (1 - r)
    have h1 : (1 - r) * (1 - r)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 hr1.ne')
    rwa [h1] at hg
  have hsum_lhs : Summable (fun k : ℕ ↦ (1 - r) * r ^ k *
      (∑ j ∈ Finset.Ico m (m + k + 1), x ^ j / (j.factorial : ℝ))) := by
    have hdom : Summable (fun k : ℕ ↦ (1 - r) * r ^ k * Real.exp x) :=
      hgeom.summable.mul_right _
    refine hdom.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    gcongr
    calc ∑ j ∈ Finset.Ico m (m + k + 1), x ^ j / (j.factorial : ℝ)
        ≤ ∑ j ∈ Finset.range (m + k + 1), x ^ j / (j.factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (by rw [Finset.range_eq_Ico]; exact Finset.Ico_subset_Ico_left (Nat.zero_le m))
            (fun _ _ _ ↦ by positivity)
      _ ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx (m + k + 1)
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (1 - r) * r ^ k *
      (∑ j ∈ Finset.Ico m (m + k + 1), x ^ j / (j.factorial : ℝ))) atTop
      (𝓝 (∑' k : ℕ, (1 - r) * r ^ k *
        (∑ j ∈ Finset.Ico m (m + k + 1), x ^ j / (j.factorial : ℝ)))) :=
    hsum_lhs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hrew : ∀ N : ℕ, ∑ j ∈ Finset.Ico m (m + N + 1),
      (r ^ (j - m) - r ^ (N + 1)) * (x ^ j / (j.factorial : ℝ)) =
      r⁻¹ ^ m * (∑ j ∈ Finset.Ico m (m + N + 1), (r * x) ^ j / (j.factorial : ℝ)) -
        r ^ (N + 1) * (∑ j ∈ Finset.Ico m (m + N + 1), x ^ j / (j.factorial : ℝ)) := by
    intro N
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hmj : j = m + (j - m) := by omega
      have hcancel : r⁻¹ ^ m * r ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hrpos.ne', one_pow]
      calc r ^ (j - m) * (x ^ j / (j.factorial : ℝ))
          = (r⁻¹ ^ m * r ^ m) * r ^ (j - m) * (x ^ j / (j.factorial : ℝ)) := by
            rw [hcancel, one_mul]
        _ = r⁻¹ ^ m * (r ^ (m + (j - m)) * x ^ j / (j.factorial : ℝ)) := by
            rw [pow_add]; ring
        _ = r⁻¹ ^ m * ((r * x) ^ j / (j.factorial : ℝ)) := by
            rw [← hmj, mul_pow]
  have hlim_a : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ico m (m + N + 1),
      (r * x) ^ j / (j.factorial : ℝ)) atTop
      (𝓝 (Real.exp (r * x) - ∑ j ∈ Finset.range m, (r * x) ^ j / (j.factorial : ℝ))) := by
    have hfull : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (m + N + 1),
        (r * x) ^ j / (j.factorial : ℝ)) atTop (𝓝 (Real.exp (r * x))) := by
      have he : HasSum (fun j : ℕ ↦ (r * x) ^ j / (j.factorial : ℝ)) (Real.exp (r * x)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial (r * x)).hasSum
      exact he.tendsto_sum_nat.comp (tendsto_add_atTop_nat (m + 1) |>.congr fun N ↦ by omega)
    have hsplit_s : ∀ N : ℕ, ∑ j ∈ Finset.Ico m (m + N + 1), (r * x) ^ j / (j.factorial : ℝ) =
        (∑ j ∈ Finset.range (m + N + 1), (r * x) ^ j / (j.factorial : ℝ)) -
          ∑ j ∈ Finset.range m, (r * x) ^ j / (j.factorial : ℝ) := by
      intro N
      have hr : Finset.range (m + N + 1) = Finset.range m ∪ Finset.Ico m (m + N + 1) := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) (by omega)]
      have hd : Disjoint (Finset.range m) (Finset.Ico m (m + N + 1)) :=
        Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
          rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
      rw [hr, Finset.sum_union hd, add_sub_cancel_left]
    simp_rw [hsplit_s]
    exact hfull.sub tendsto_const_nhds
  have hlim_b : Tendsto (fun N : ℕ ↦ r ^ (N + 1) *
      (∑ j ∈ Finset.Ico m (m + N + 1), x ^ j / (j.factorial : ℝ))) atTop (𝓝 0) := by
    have hr_tend : Tendsto (fun N : ℕ ↦ r ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hrpos.le hr1).comp (tendsto_add_atTop_nat 1)
    have hx_tend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ico m (m + N + 1),
        x ^ j / (j.factorial : ℝ)) atTop
        (𝓝 (Real.exp x - ∑ j ∈ Finset.range m, x ^ j / (j.factorial : ℝ))) := by
      have hfull : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (m + N + 1),
          x ^ j / (j.factorial : ℝ)) atTop (𝓝 (Real.exp x)) := by
        have he : HasSum (fun j : ℕ ↦ x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
          exact (Real.summable_pow_div_factorial x).hasSum
        exact he.tendsto_sum_nat.comp (tendsto_add_atTop_nat (m + 1) |>.congr fun N ↦ by omega)
      have hsplit_s : ∀ N : ℕ, ∑ j ∈ Finset.Ico m (m + N + 1), x ^ j / (j.factorial : ℝ) =
          (∑ j ∈ Finset.range (m + N + 1), x ^ j / (j.factorial : ℝ)) -
            ∑ j ∈ Finset.range m, x ^ j / (j.factorial : ℝ) := by
        intro N
        have hr : Finset.range (m + N + 1) = Finset.range m ∪ Finset.Ico m (m + N + 1) := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) (by omega)]
        have hd : Disjoint (Finset.range m) (Finset.Ico m (m + N + 1)) :=
          Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
            rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
        rw [hr, Finset.sum_union hd, add_sub_cancel_left]
      simp_rw [hsplit_s]
      exact hfull.sub tendsto_const_nhds
    simpa using hr_tend.mul hx_tend
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (1 - r) * r ^ k *
      (∑ j ∈ Finset.Ico m (m + k + 1), x ^ j / (j.factorial : ℝ))) atTop
      (𝓝 (r⁻¹ ^ m * (Real.exp (r * x) -
        ∑ j ∈ Finset.range m, (r * x) ^ j / (j.factorial : ℝ)))) := by
    simp_rw [sum_geom_mul_sum_Ico m _ r x, hrew]
    simpa using (tendsto_const_nhds.mul hlim_a).sub hlim_b
  exact tendsto_nhds_unique ht1 ht2

/-- Exact closed form for `M = 2` (two real samples / one complex sample):
`P̄_D(2, λ, γ̄) = exp(-λ / (2(1 + γ̄))) = P_F(2, λ)^(1 / (1 + γ̄))`. -/
theorem avgLocalDetectionProb_two {lam avgGamma : ℝ} (hlam : 0 ≤ lam) (havg : 0 < avgGamma) :
    avgLocalDetectionProb 2 lam avgGamma = Real.exp (-(lam / (2 * (1 + avgGamma)))) := by
  have h2 : (2 : ℕ) = 2 * (0 + 1) := rfl
  rw [h2, avgLocalDetectionProb_two_mul_succ_eq_tsum 0 hlam havg]
  let r : ℝ := avgGamma / (1 + avgGamma)
  have hrpos : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).2 (lt_one_add avgGamma)
  have h1r : 1 - r = 1 / (1 + avgGamma) := by
    dsimp [r]; field_simp [show (1 + avgGamma) ≠ 0 by positivity]; ring
  have hterm : ∀ k : ℕ, (1 / (1 + avgGamma)) * (avgGamma / (1 + avgGamma)) ^ k *
      Real.regularizedUpperGamma ((0 + k + 1 : ℕ) : ℝ) (lam / 2) =
      Real.exp (-(lam / 2)) * ((1 - r) * r ^ k *
        (∑ j ∈ Finset.Ico 0 (0 + k + 1), (lam / 2) ^ j / (j.factorial : ℝ))) := by
    intro k
    rw [zero_add, Real.regularizedUpperGamma_natCast (Nat.succ_ne_zero k) (by positivity),
      ← h1r, Finset.range_eq_Ico]
    dsimp [r]
    ring
  simp_rw [hterm, tsum_mul_left]
  rw [tsum_geom_mul_sum_Ico 0 hrpos hr1 (by positivity)]
  simp only [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero, one_mul, ← Real.exp_add]
  congr 1
  dsimp [r]
  field_simp [show (1 + avgGamma) ≠ 0 by positivity]
  ring

/-- Relation between `P̄_D(2, λ, γ̄)` and `P_F(2, λ)` for `M = 2`. -/
theorem avgLocalDetectionProb_two_eq_rpow {lam avgGamma : ℝ} (hlam : 0 ≤ lam)
    (havg : 0 < avgGamma) :
    avgLocalDetectionProb 2 lam avgGamma =
      (localFalseAlarmProb 2 lam) ^ (1 / (1 + avgGamma)) := by
  rw [avgLocalDetectionProb_two hlam havg, localFalseAlarmProb_def]
  have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h2, Real.regularizedUpperGamma_one_left (by positivity), ← Real.exp_mul]
  congr 1
  field_simp [show (1 + avgGamma) ≠ 0 by positivity]

/-- Exact closed form for even sample count `M = 2(m + 1)` with `m ≥ 1` (`m` complex samples):
`P̄_D(2(m + 1), λ, γ̄) = Q(m, λ / 2) +`
`(1 + 1 / γ̄)^m exp(-λ / (2(1 + γ̄))) P(m, λ γ̄ / (2(1 + γ̄)))`. -/
theorem avgLocalDetectionProb_two_mul_succ {m : ℕ} (hm : 1 ≤ m) {lam avgGamma : ℝ}
    (hlam : 0 ≤ lam) (havg : 0 < avgGamma) :
    avgLocalDetectionProb (2 * (m + 1)) lam avgGamma =
      Real.regularizedUpperGamma (m : ℝ) (lam / 2) +
        (1 + 1 / avgGamma) ^ m * Real.exp (-(lam / (2 * (1 + avgGamma)))) *
          TauCeti.regularizedGamma (m : ℝ) (lam * avgGamma / (2 * (1 + avgGamma))) := by
  rw [avgLocalDetectionProb_two_mul_succ_eq_tsum m hlam havg]
  let r : ℝ := avgGamma / (1 + avgGamma)
  have hrpos : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).2 (lt_one_add avgGamma)
  have h1r : 1 - r = 1 / (1 + avgGamma) := by
    dsimp [r]; field_simp [show (1 + avgGamma) ≠ 0 by positivity]; ring
  have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.1 hm
  have hsplit_term : ∀ k : ℕ, (1 / (1 + avgGamma)) * (avgGamma / (1 + avgGamma)) ^ k *
      Real.regularizedUpperGamma ((m + k + 1 : ℕ) : ℝ) (lam / 2) =
      ((1 - r) * r ^ k) * Real.regularizedUpperGamma (m : ℝ) (lam / 2) +
        Real.exp (-(lam / 2)) * ((1 - r) * r ^ k *
          (∑ j ∈ Finset.Ico m (m + k + 1), (lam / 2) ^ j / (j.factorial : ℝ))) := by
    intro k
    have hrange : Finset.range (m + k + 1) = Finset.range m ∪ Finset.Ico m (m + k + 1) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) (by omega)]
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m (m + k + 1)) :=
      Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    rw [Real.regularizedUpperGamma_natCast (Nat.succ_ne_zero (m + k)) (by positivity), hrange,
      Finset.sum_union hdisj, mul_add, mul_add,
      ← Real.regularizedUpperGamma_natCast hm_ne (by positivity), ← h1r]
    dsimp [r]
    ring
  simp_rw [hsplit_term]
  have hgeom : HasSum (fun k : ℕ ↦ (1 - r) * r ^ k) 1 := by
    have hg := (hasSum_geometric_of_lt_one hrpos.le hr1).mul_left (1 - r)
    have h1 : (1 - r) * (1 - r)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 hr1.ne')
    rwa [h1] at hg
  have hs1 : Summable (fun k : ℕ ↦ ((1 - r) * r ^ k) *
      Real.regularizedUpperGamma (m : ℝ) (lam / 2)) :=
    hgeom.summable.mul_right _
  have hs2 : Summable (fun k : ℕ ↦ Real.exp (-(lam / 2)) * ((1 - r) * r ^ k *
      (∑ j ∈ Finset.Ico m (m + k + 1), (lam / 2) ^ j / (j.factorial : ℝ)))) := by
    have hdom : Summable (fun k : ℕ ↦ Real.exp (-(lam / 2)) * ((1 - r) * r ^ k *
        Real.exp (lam / 2))) :=
      (hgeom.summable.mul_right _).mul_left _
    refine hdom.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    gcongr
    calc ∑ j ∈ Finset.Ico m (m + k + 1), (lam / 2) ^ j / (j.factorial : ℝ)
        ≤ ∑ j ∈ Finset.range (m + k + 1), (lam / 2) ^ j / (j.factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (by rw [Finset.range_eq_Ico]; exact Finset.Ico_subset_Ico_left (Nat.zero_le m))
            (fun _ _ _ ↦ by positivity)
      _ ≤ Real.exp (lam / 2) := Real.sum_le_exp_of_nonneg (by positivity) (m + k + 1)
  rw [hs1.tsum_add hs2, hgeom.summable.tsum_mul_right _, hgeom.tsum_eq, one_mul, tsum_mul_left,
    tsum_geom_mul_sum_Ico m hrpos hr1 (by positivity), TauCeti.regularizedGamma_natCast hm_ne
      (by positivity)]
  have hrinv : r⁻¹ = 1 + 1 / avgGamma := by
    dsimp [r]; field_simp [havg.ne']; ring
  have hrx : r * (lam / 2) = lam * avgGamma / (2 * (1 + avgGamma)) := by
    dsimp [r]; field_simp [show (1 + avgGamma) ≠ 0 by positivity]
  rw [hrinv, hrx]
  have hexp_main : Real.exp (-(lam / 2)) * Real.exp (lam * avgGamma / (2 * (1 + avgGamma))) =
      Real.exp (-(lam / (2 * (1 + avgGamma)))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [show (1 + avgGamma) ≠ 0 by positivity]; ring
  calc Real.regularizedUpperGamma (m : ℝ) (lam / 2) +
        Real.exp (-(lam / 2)) * ((1 + 1 / avgGamma) ^ m *
          (Real.exp (lam * avgGamma / (2 * (1 + avgGamma))) -
            ∑ j ∈ Finset.range m, (lam * avgGamma / (2 * (1 + avgGamma))) ^ j / (j.factorial : ℝ)))
      = Real.regularizedUpperGamma (m : ℝ) (lam / 2) +
          (1 + 1 / avgGamma) ^ m *
            (Real.exp (-(lam / 2)) * Real.exp (lam * avgGamma / (2 * (1 + avgGamma)))) -
          (1 + 1 / avgGamma) ^ m * Real.exp (-(lam / 2)) *
            ∑ j ∈ Finset.range m, (lam * avgGamma / (2 * (1 + avgGamma))) ^ j /
              (j.factorial : ℝ) := by ring
    _ = Real.regularizedUpperGamma (m : ℝ) (lam / 2) +
          (1 + 1 / avgGamma) ^ m * Real.exp (-(lam / (2 * (1 + avgGamma)))) *
            (1 - Real.exp (-(lam * avgGamma / (2 * (1 + avgGamma)))) *
              ∑ j ∈ Finset.range m, (lam * avgGamma / (2 * (1 + avgGamma))) ^ j /
                (j.factorial : ℝ)) := by
        rw [hexp_main]
        have hexp_split : Real.exp (-(lam / (2 * (1 + avgGamma)))) *
            Real.exp (-(lam * avgGamma / (2 * (1 + avgGamma)))) = Real.exp (-(lam / 2)) := by
          rw [← Real.exp_add]
          congr 1
          field_simp [show (1 + avgGamma) ≠ 0 by positivity]
          ring
        calc Real.regularizedUpperGamma (m : ℝ) (lam / 2) +
              (1 + 1 / avgGamma) ^ m * Real.exp (-(lam / (2 * (1 + avgGamma)))) -
              (1 + 1 / avgGamma) ^ m * Real.exp (-(lam / 2)) *
                ∑ j ∈ Finset.range m, (lam * avgGamma / (2 * (1 + avgGamma))) ^ j /
                  (j.factorial : ℝ)
            = Real.regularizedUpperGamma (m : ℝ) (lam / 2) +
                (1 + 1 / avgGamma) ^ m * Real.exp (-(lam / (2 * (1 + avgGamma)))) -
                (1 + 1 / avgGamma) ^ m * (Real.exp (-(lam / (2 * (1 + avgGamma)))) *
                  Real.exp (-(lam * avgGamma / (2 * (1 + avgGamma))))) *
                  ∑ j ∈ Finset.range m, (lam * avgGamma / (2 * (1 + avgGamma))) ^ j /
                    (j.factorial : ℝ) := by rw [hexp_split]
          _ = _ := by ring

end Papers.arxiv_1402_6243
