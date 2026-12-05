module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henryk Zähle, "A definition of qualitative
   robustness for general point estimators, and examples", arXiv:1406.7711,
   https://arxiv.org/abs/1406.7711. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_7711.Parametric
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Nat
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Classical Parametric Examples (Bernoulli, Poisson, Exponential, Gaussian)

This module formalizes Examples 3.14 and 3.17 of Subsection 3.2 of Henryk Zähle, *"A definition of
qualitative robustness for general point estimators, and examples"* (`arXiv:1406.7711v1`), verifying
finite-sample, asymptotic, and qualitative `(dist, prohorovDist)`-robustness as well as exact
Fisher information, exponential-family structure, and Cramér–Rao efficiency for the four
classical i.i.d. models:

1. Bernoulli (`bernoulliPathModel`, `Θ₀ = Ioo 0 1`),
2. Poisson (`poissonPathModel`, `Θ₀ = Ioi 0`),
3. Exponential in mean/scale and rate parameterizations (`expScalePathModel`,
   `expRatePathModel`, `Θ₀ = Ioi 0`),
4. Gaussian location with fixed variance `v ≠ 0` (`gaussianLocationModel`, `Θ₀ = Set.univ`).

## Source correspondence

From `main.tex` (`arXiv:1406.7711v1`, Subsection 3.2):
- Example 3.14 (L738–745): `finiteSampleRobust_bernoulli_mle`, `finiteSampleRobust_poisson_mle`,
  `finiteSampleRobust_expScale_mle`, `finiteSampleRobust_expRate_sampleMean`,
  `finiteSampleRobust_gaussian_mle`.
- Example 3.17 (L798–801): `fisherInfoParam_bernoulli`, `isExponentialModel_bernoulli`,
  `isCramerRaoEfficient_bernoulli`, `asymptoticallyRobust_bernoulli_mle`,
  `qualitativelyRobust_bernoulli_mle`, and the corresponding Poisson, Exponential (scale and rate),
  and Gaussian location theorems.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

/-! ### Section 1: Shared i.i.d. sample-mean score, Cramér–Rao, and robustness helpers -/

private lemma deriv_log_mul_self_ex {f : ℝ → ℝ} {θ : ℝ} (hpos : 0 < f θ)
    (hdiff : DifferentiableAt ℝ f θ) :
    deriv (fun t ↦ Real.log (f t)) θ * f θ = deriv f θ := by
  rw [(hdiff.hasDerivAt.log hpos.ne').deriv, div_mul_cancel₀ _ hpos.ne']

private lemma measurable_deriv_density_ex {α : Type*} [MeasurableSpace α] {L : α → ℝ → ℝ}
    {Θ : Set ℝ} {θ : ℝ} (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ)
    (hL_meas : ∀ t ∈ Θ, Measurable (fun x ↦ L x t))
    (hL_diff : ∀ x, DifferentiableAt ℝ (L x) θ) :
    Measurable (fun x ↦ deriv (L x) θ) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΘ_open θ hθ
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / r)
  let step : ℕ → ℝ := fun k ↦ ((k : ℝ) + (K : ℝ) + 1)⁻¹
  have hstep_pos : ∀ k, 0 < step k := fun k ↦ by positivity
  have hstep_mem : ∀ k, θ + step k ∈ Θ := fun k ↦ hball <| by
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (hstep_pos k).le]
    exact inv_lt_of_inv_lt₀ hr (by rw [← one_div]; linarith)
  have hstep_tend : Tendsto step atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (K : ℝ) + 1)))).congr fun k ↦ by simp [step, add_assoc])
      (.of_forall fun k ↦ (hstep_pos k).ne')
  refine measurable_of_tendsto_metrizable
    (f := fun k x ↦ (step k)⁻¹ * (L x (θ + step k) - L x θ))
    (fun k ↦ ((hL_meas _ (hstep_mem k)).sub (hL_meas θ hθ)).const_mul _) ?_
  rw [tendsto_pi_nhds]
  exact fun x ↦ ((hasDerivAt_iff_tendsto_slope_zero.mp (hL_diff x).hasDerivAt).comp
    hstep_tend).congr fun k ↦ by simp [smul_eq_mul]

private lemma integrable_mul_of_integrable_sq_ex {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ν) (hg2 : Integrable (fun x ↦ g x ^ 2) ν) :
    Integrable (fun x ↦ f x * g x) ν := by
  refine ((hf2.add hg2).div_const 2).mono (hf.mul hg) (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]; rw [abs_mul]
  linarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x),
    le_abs_self ((f x ^ 2 + g x ^ 2) / 2)]

private lemma integrable_pi_prod {E : Type*} [MeasurableSpace E] {μ₁ : Measure E} [SigmaFinite μ₁]
    {n : ℕ} (f : Fin n → E → ℝ) (hf_int : ∀ i, Integrable (f i) μ₁) :
    Integrable (fun x : Fin n → E ↦ ∏ i : Fin n, f i (x i)) (Measure.pi fun _ : Fin n ↦ μ₁) := by
  refine ⟨Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
    (hf_int i).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ μ₁) i), ?_⟩
  have hnorm : ∀ x : Fin n → E, ‖∏ i : Fin n, f i (x i)‖ₑ = ∏ i : Fin n, ‖f i (x i)‖ₑ := fun x ↦ by
    simp_rw [Real.eNorm_eq_ofReal_abs, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ abs_nonneg _]
  rw [HasFiniteIntegral]; simp_rw [hnorm]
  rw [TauCeti.lintegral_fintype_prod_eq_prod₀ (fun _ : Fin n ↦ μ₁)
    (fun i ↦ (hf_int i).aestronglyMeasurable.aemeasurable.eNorm)]
  exact ENNReal.prod_lt_top fun i _ ↦ (hf_int i).2

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℝ → ℝ) {θ : ℝ} (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) θ) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, u i t)
      (∑ i ∈ s, deriv (u i) θ * ∏ j ∈ s.erase i, u j θ) θ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const θ (1 : ℝ)
  | insert a s ha ih =>
    have hmul : HasDerivAt (fun t ↦ ∏ i ∈ insert a s, u i t)
        (deriv (u a) θ * ∏ i ∈ s, u i θ +
          u a θ * ∑ i ∈ s, deriv (u i) θ * ∏ j ∈ s.erase i, u j θ) θ :=
      ((hu a (Finset.mem_insert_self a s)).hasDerivAt.mul
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))).congr_of_eventuallyEq
        (.of_forall fun t ↦ Finset.prod_insert ha)
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      Finset.prod_insert fun hmem ↦ ha (Finset.erase_subset _ _ hmem)]; ring

private lemma deriv_fintype_prod {n : ℕ} (u : Fin n → ℝ → ℝ) {θ : ℝ}
    (hu : ∀ i, DifferentiableAt ℝ (u i) θ) :
    deriv (fun t ↦ ∏ i : Fin n, u i t) θ =
      ∑ i : Fin n, ∏ j : Fin n, (if j = i then deriv (u j) θ else u j θ) := by
  rw [(hasDerivAt_finset_prod Finset.univ u fun i _ ↦ hu i).deriv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp only [↓reduceIte]
  exact congrArg (deriv (u i) θ * ·)
    (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])

private lemma pi_withDensity_prod_eq {E : Type*} [MeasurableSpace E] {μ₁ : Measure E}
    [SigmaFinite μ₁] {L₁ : E → ℝ → ℝ} {t : ℝ} (hmeas : Measurable (fun y ↦ L₁ y t))
    (hnn : ∀ y, 0 ≤ L₁ y t) (hsf : SigmaFinite (μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y t))))
    (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y t))) =
      (Measure.pi fun _ : Fin n ↦ μ₁).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i : Fin n, L₁ (x i) t)) := by
  rw [@TauCeti.pi_withDensity (Fin n) _ (fun _ ↦ E) (fun _ ↦ inferInstance) (fun _ ↦ μ₁)
    (fun _ ↦ inferInstance) (fun _ y ↦ ENNReal.ofReal (L₁ y t)) (fun _ ↦ hmeas.ennreal_ofReal)
    (fun _ ↦ hsf)]
  exact withDensity_congr_ae (.of_forall fun x ↦
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn (x i)).symm)

private lemma score_meas_and_memLp {E : Type*} [MeasurableSpace E] {μ₁ : Measure E}
    {L₁ : E → ℝ → ℝ} {Θ : Set ℝ} {θ : ℝ} (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ)
    (hL₁_meas : ∀ t ∈ Θ, Measurable (fun y ↦ L₁ y t))
    (hL₁_pos : ∀ y, ∀ t ∈ Θ, 0 < L₁ y t) (hL₁_diff : ∀ y, DifferentiableAt ℝ (L₁ y) θ)
    (hI₁_int : Integrable (fun y ↦ (deriv (fun t ↦ Real.log (L₁ y t)) θ) ^ 2 * L₁ y θ) μ₁) :
    let S₁ : E → ℝ := fun y ↦ deriv (fun t ↦ Real.log (L₁ y t)) θ
    Measurable S₁ ∧ MemLp S₁ 2 (μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y θ))) := by
  intro S₁
  have hS₁_meas : Measurable S₁ := by
    rw [show S₁ = fun y ↦ deriv (L₁ y) θ / L₁ y θ from
      funext fun y ↦ ((hL₁_diff y).hasDerivAt.log (hL₁_pos y θ hθ).ne').deriv]
    exact (measurable_deriv_density_ex hΘ_open hθ hL₁_meas hL₁_diff).div (hL₁_meas θ hθ)
  refine ⟨hS₁_meas, ?_⟩
  rw [memLp_two_iff_integrable_sq hS₁_meas.aestronglyMeasurable,
    TauCeti.Probability.integrable_withDensity_ofReal_iff (hL₁_meas θ hθ).aemeasurable
      (.of_forall fun y ↦ (hL₁_pos y θ hθ).le)]
  simpa [S₁, smul_eq_mul, mul_comm] using hI₁_int

private lemma integrable_logDeriv_sq_prod {E : Type*} [MeasurableSpace E] {μ₁ : Measure E}
    [SigmaFinite μ₁] {P₁ : ProbabilityMeasure E} {L₁ : E → ℝ → ℝ} {Θ : Set ℝ} {θ : ℝ}
    (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ) (hL₁_meas : ∀ t ∈ Θ, Measurable (fun y ↦ L₁ y t))
    (hL₁_pos : ∀ y, ∀ t ∈ Θ, 0 < L₁ y t) (hL₁_diff : ∀ y, DifferentiableAt ℝ (L₁ y) θ)
    (hdom₁ : (P₁ : Measure E) = μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y θ)))
    (hI₁_int : Integrable (fun y ↦ (deriv (fun t ↦ Real.log (L₁ y t)) θ) ^ 2 * L₁ y θ) μ₁)
    (n : ℕ) :
    Integrable (fun x : Fin n → E ↦
      (deriv (fun t ↦ Real.log (∏ i : Fin n, L₁ (x i) t)) θ) ^ 2 *
        ∏ i : Fin n, L₁ (x i) θ) (Measure.pi fun _ : Fin n ↦ μ₁) := by
  let μn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ₁
  let L_n : (Fin n → E) → ℝ → ℝ := fun x t ↦ ∏ i : Fin n, L₁ (x i) t
  let S₁ : E → ℝ := fun y ↦ deriv (fun t ↦ Real.log (L₁ y t)) θ
  have hS₁_mem : MemLp S₁ 2 (P₁ : Measure E) := by
    rw [hdom₁]; exact (score_meas_and_memLp hΘ_open hθ hL₁_meas hL₁_pos hL₁_diff hI₁_int).2
  let Pn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ (P₁ : Measure E)
  have hPn_eq : Pn = μn.withDensity (fun x ↦ ENNReal.ofReal (L_n x θ)) := by
    have hsf : SigmaFinite (μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y θ))) :=
      hdom₁ ▸ (inferInstance : SigmaFinite (P₁ : Measure E))
    dsimp only [Pn, μn, L_n]; rw [hdom₁]
    exact pi_withDensity_prod_eq (hL₁_meas θ hθ) (fun y ↦ (hL₁_pos y θ hθ).le) hsf n
  have hsum_mem : MemLp (fun x : Fin n → E ↦ ∑ i : Fin n, S₁ (x i)) 2 Pn :=
    memLp_finsetSum Finset.univ fun i _ ↦ hS₁_mem.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ (P₁ : Measure E)) i)
  have hsum_sq := (memLp_two_iff_integrable_sq hsum_mem.aestronglyMeasurable).mp hsum_mem
  have hlog_deriv : ∀ x : Fin n → E,
      deriv (fun t ↦ Real.log (L_n x t)) θ = ∑ i : Fin n, S₁ (x i) := fun x ↦ by
    have hfin_eq : (fun t ↦ Real.log (L_n x t)) =ᶠ[𝓝 θ]
        ∑ i : Fin n, fun t ↦ Real.log (L₁ (x i) t) := by
      filter_upwards [hΘ_open.mem_nhds hθ] with t ht
      rw [Finset.sum_fn]; exact Real.log_prod fun i _ ↦ (hL₁_pos (x i) t ht).ne'
    rw [hfin_eq.deriv_eq, deriv_sum]
    exact fun i _ ↦ ((hL₁_diff (x i)).hasDerivAt.log (hL₁_pos (x i) θ hθ).ne').differentiableAt
  have hLn_meas : Measurable (fun x : Fin n → E ↦ L_n x θ) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hL₁_meas θ hθ).comp (measurable_pi_apply i)
  rw [hPn_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff hLn_meas.aemeasurable
    (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ (hL₁_pos (x i) θ hθ).le)] at hsum_sq
  rw [show (fun x : Fin n → E ↦ deriv (fun t ↦ Real.log (L_n x t)) θ ^ 2 * L_n x θ) =
      fun x ↦ L_n x θ • (∑ i : Fin n, S₁ (x i)) ^ 2 from
    funext fun x ↦ by rw [hlog_deriv x, smul_eq_mul, mul_comm]]
  exact hsum_sq

private lemma iid_sampleMean_marginal_eq {E : Type*} [MeasurableSpace E] {μ₁ : Measure E}
    [SigmaFinite μ₁] {P₁ : ℝ → ProbabilityMeasure E} {P : ℝ → ProbabilityMeasure (ℕ → E)}
    {L₁ : E → ℝ → ℝ} {Θ : Set ℝ} {t : ℝ} (ht : t ∈ Θ)
    (hP : ∀ s ∈ Θ, (P s : Measure (ℕ → E)) = Measure.infinitePi fun _ : ℕ ↦ (P₁ s : Measure E))
    (hL₁_meas : Measurable (fun y ↦ L₁ y t)) (hL₁_nn : ∀ y, 0 ≤ L₁ y t)
    (hdom₁ : (P₁ t : Measure E) = μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y t))) (n : ℕ) :
    (P t : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i) =
      (Measure.pi fun _ : Fin n ↦ μ₁).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i : Fin n, L₁ (x i) t)) := by
  rw [hP t ht, TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (P₁ t) n]
  have heq := pi_withDensity_prod_eq hL₁_meas hL₁_nn
    (hdom₁ ▸ (inferInstance : SigmaFinite (P₁ t : Measure E))) n
  rwa [← hdom₁] at heq

private lemma mul_prod_univ_eq {n : ℕ} (a : ℝ) (f : Fin n → ℝ) (i : Fin n) :
    a * ∏ j : Fin n, f j = ∏ j : Fin n, (if j = i then a * f j else f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
  simp only [↓reduceIte]
  exact congrArg (a * f i * ·)
    (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])

private lemma iid_sampleMean_hii_and_hvi {E : Type*} [MeasurableSpace E]
    {μ₁ : Measure E} [SigmaFinite μ₁] {L₁ : E → ℝ → ℝ} {val : E → ℝ} {T : ℝ → ℝ}
    {Θ : Set ℝ} {θ : ℝ} {n : ℕ} (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ) (hn : 1 ≤ n)
    (hL₁_meas : ∀ t ∈ Θ, Measurable (fun y ↦ L₁ y t))
    (hL₁_pos : ∀ y, ∀ t ∈ Θ, 0 < L₁ y t) (hL₁_diff : ∀ y, DifferentiableAt ℝ (L₁ y) θ)
    (hdom₁ : ∀ t ∈ Θ, IsProbabilityMeasure (μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y t))))
    (hii₁ : ∫ y, deriv (L₁ y) θ ∂μ₁ = deriv (fun t ↦ ∫ y, L₁ y t ∂μ₁) θ)
    (hI₁_int : Integrable (fun y ↦ (deriv (fun t ↦ Real.log (L₁ y t)) θ) ^ 2 * L₁ y θ) μ₁)
    (hval_meas : Measurable val)
    (hval_mem : ∀ t ∈ Θ, MemLp val 2 (μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y t))))
    (hval_mean : ∀ t ∈ Θ, ∫ y, val y * L₁ y t ∂μ₁ = T t)
    (hval_deriv : ∫ y, val y * deriv (L₁ y) θ ∂μ₁ = deriv T θ) :
    let μn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ₁
    let L_n : (Fin n → E) → ℝ → ℝ := fun x t ↦ ∏ i : Fin n, L₁ (x i) t
    let t_hat : (Fin n → E) → ℝ := fun x ↦ (∑ i : Fin n, val (x i)) / (n : ℝ)
    (∫ x, deriv (L_n x) θ ∂μn = deriv (fun t ↦ ∫ x, L_n x t ∂μn) θ) ∧
      ((∀ t ∈ Θ, ∫ x, t_hat x * L_n x t ∂μn = T t) ∧
        ∫ x, t_hat x * deriv (L_n x) θ ∂μn = deriv (fun t ↦ ∫ x, t_hat x * L_n x t ∂μn) θ) := by
  intro μn L_n t_hat
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL₁_int : ∀ t ∈ Θ, Integrable (fun y ↦ L₁ y t) μ₁ := fun t ht ↦ let _ := hdom₁ t ht
    TauCeti.Probability.integrable_of_eq_withDensity rfl (hL₁_meas t ht).aemeasurable
      (.of_forall fun y ↦ (hL₁_pos y t ht).le)
  have hL₁_one : ∀ t ∈ Θ, ∫ y, L₁ y t ∂μ₁ = 1 := fun t ht ↦
    integral_density_eq_one (P₁ := ⟨_, hdom₁ t ht⟩) (hL₁_meas t ht).aemeasurable
      (fun y ↦ (hL₁_pos y t ht).le) rfl
  let P₁ : Measure E := μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y θ))
  have hP₁ : IsProbabilityMeasure P₁ := hdom₁ θ hθ
  let S₁ : E → ℝ := fun y ↦ deriv (fun t ↦ Real.log (L₁ y t)) θ
  obtain ⟨hS₁_meas, hS₁_mem⟩ := score_meas_and_memLp hΘ_open hθ hL₁_meas hL₁_pos hL₁_diff hI₁_int
  have hS₁_sq := (memLp_two_iff_integrable_sq hS₁_meas.aestronglyMeasurable).mp hS₁_mem
  have hderiv_int : Integrable (fun y ↦ deriv (L₁ y) θ) μ₁ := by
    rw [show (fun y ↦ deriv (L₁ y) θ) = fun y ↦ L₁ y θ • S₁ y from funext fun y ↦ by
        rw [smul_eq_mul, mul_comm, deriv_log_mul_self_ex (hL₁_pos y θ hθ) (hL₁_diff y)],
      ← TauCeti.Probability.integrable_withDensity_ofReal_iff (hL₁_meas θ hθ).aemeasurable
        (.of_forall fun y ↦ (hL₁_pos y θ hθ).le)]
    exact hS₁_mem.integrable one_le_two
  have hderiv_zero : ∫ y, deriv (L₁ y) θ ∂μ₁ = 0 := by
    rw [hii₁, (Filter.eventuallyEq_of_mem (hΘ_open.mem_nhds hθ) hL₁_one).deriv_eq, deriv_const]
  have hval_L_int : ∀ t ∈ Θ, Integrable (fun y ↦ val y * L₁ y t) μ₁ := fun t ht ↦ by
    rw [show (fun y ↦ val y * L₁ y t) = fun y ↦ L₁ y t • val y from
        funext fun y ↦ by rw [smul_eq_mul, mul_comm],
      ← TauCeti.Probability.integrable_withDensity_ofReal_iff (hL₁_meas t ht).aemeasurable
        (.of_forall fun y ↦ (hL₁_pos y t ht).le)]
    let _ := hdom₁ t ht; exact (hval_mem t ht).integrable one_le_two
  have hval_deriv_int : Integrable (fun y ↦ val y * deriv (L₁ y) θ) μ₁ := by
    have hmul_P₁ := integrable_mul_of_integrable_sq_ex hval_meas.aestronglyMeasurable
      hS₁_meas.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq hval_meas.aestronglyMeasurable).mp (hval_mem θ hθ)) hS₁_sq
    rw [show (fun y ↦ val y * deriv (L₁ y) θ) = fun y ↦ L₁ y θ • (val y * S₁ y) from
        funext fun y ↦ by
          rw [smul_eq_mul, ← deriv_log_mul_self_ex (hL₁_pos y θ hθ) (hL₁_diff y)]; ring,
      ← TauCeti.Probability.integrable_withDensity_ofReal_iff (hL₁_meas θ hθ).aemeasurable
        (.of_forall fun y ↦ (hL₁_pos y θ hθ).le)]
    exact hmul_P₁
  have hLn_one : ∀ t ∈ Θ, ∫ x, L_n x t ∂μn = 1 := fun t ht ↦ by
    rw [MeasureTheory.integral_fintype_prod_eq_prod (fun _ : Fin n ↦ fun y ↦ L₁ y t)]
    exact Finset.prod_eq_one fun i _ ↦ hL₁_one t ht
  have htLn_mean : ∀ t ∈ Θ, ∫ x, t_hat x * L_n x t ∂μn = T t := fun t ht ↦ by
    let term : Fin n → Fin n → E → ℝ := fun i j y ↦ if j = i then val y * L₁ y t else L₁ y t
    have hterm_eq : ∀ x, t_hat x * L_n x t =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j : Fin n, term i j (x j) := fun x ↦ by
      dsimp only [t_hat, L_n]; rw [div_eq_inv_mul, mul_assoc, Finset.sum_mul]
      refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [mul_prod_univ_eq (val (x i)) (fun j ↦ L₁ (x j) t) i]
      exact Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [term, hj]
    have hterm_int (i : Fin n) : Integrable (fun x : Fin n → E ↦ ∏ j, term i j (x j)) μn :=
      integrable_pi_prod (term i) fun j ↦ by
        dsimp only [term]; split_ifs; exacts [hval_L_int t ht, hL₁_int t ht]
    have hterm_val (i : Fin n) : ∫ x : Fin n → E, (∏ j, term i j (x j)) ∂μn = T t := by
      rw [MeasureTheory.integral_fintype_prod_eq_prod (term i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Finset.prod_eq_one fun j hj ↦ by
          simp only [term, Finset.ne_of_mem_erase hj, ↓reduceIte]; exact hL₁_one t ht, mul_one]
      simp only [term, ↓reduceIte]; exact hval_mean t ht
    simp_rw [hterm_eq, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i,
      hterm_val, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_ne]
  refine ⟨?_, htLn_mean, ?_⟩
  · have hderiv_eq : ∀ x, deriv (L_n x) θ = ∑ i : Fin n, ∏ j : Fin n,
        (if j = i then deriv (L₁ (x j)) θ else L₁ (x j) θ) :=
      fun x ↦ deriv_fintype_prod (fun i t ↦ L₁ (x i) t) fun i ↦ hL₁_diff (x i)
    have hterm_int (i : Fin n) : Integrable (fun x : Fin n → E ↦
        ∏ j : Fin n, (if j = i then deriv (L₁ (x j)) θ else L₁ (x j) θ)) μn :=
      integrable_pi_prod (fun j y ↦ if j = i then deriv (L₁ y) θ else L₁ y θ) fun j ↦ by
        split_ifs; exacts [hderiv_int, hL₁_int θ hθ]
    simp_rw [hderiv_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i, Finset.sum_eq_zero fun i _ ↦ by
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (fun j y ↦ if j = i then deriv (L₁ y) θ else L₁ y θ)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hderiv_zero]),
      (Filter.eventuallyEq_of_mem (hΘ_open.mem_nhds hθ) hLn_one).deriv_eq, deriv_const]
  · let term : Fin n → Fin n → Fin n → E → ℝ := fun i k j y ↦
      if j = k then (if i = k then val y * deriv (L₁ y) θ else deriv (L₁ y) θ)
      else if j = i then val y * L₁ y θ else L₁ y θ
    have hderiv_eq : ∀ x, t_hat x * deriv (L_n x) θ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin n, ∏ j : Fin n, term i k j (x j) := fun x ↦ by
      dsimp only [t_hat]
      rw [div_eq_inv_mul, mul_assoc, deriv_fintype_prod (fun k t ↦ L₁ (x k) t)
        fun k ↦ hL₁_diff (x k), Finset.sum_mul]
      refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_prod_univ_eq (val (x i)) _ i]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i <;> by_cases hjk : j = k
      · subst hji hjk; simp [term]
      · subst hji; simp [term, hjk]
      · subst hjk; simp [term, hji, Ne.symm hji]
      · simp [term, hji, hjk]
    have hterm_int (i k : Fin n) :
        Integrable (fun x : Fin n → E ↦ ∏ j : Fin n, term i k j (x j)) μn :=
      integrable_pi_prod (term i k) fun j ↦ by
        dsimp only [term]; split_ifs
        exacts [hval_deriv_int, hderiv_int, hval_L_int θ hθ, hL₁_int θ hθ]
    have hsum_val : ∫ x : Fin n → E,
        (∑ i : Fin n, ∑ k : Fin n, ∏ j : Fin n, term i k j (x j)) ∂μn = (n : ℝ) * deriv T θ := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hterm_int i k]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
      rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int i k, Finset.sum_eq_single i
        (fun k _ hki ↦ by
          rw [MeasureTheory.integral_fintype_prod_eq_prod (term i k)]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [term, hki.symm, hderiv_zero]))
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        MeasureTheory.integral_fintype_prod_eq_prod (term i i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Finset.prod_eq_one fun j hj ↦ by
          simp only [term, Finset.ne_of_mem_erase hj, ↓reduceIte]; exact hL₁_one θ hθ, mul_one]
      simp only [term, ↓reduceIte]; exact hval_deriv
    simp_rw [hderiv_eq, integral_const_mul, hsum_val,
      (Filter.eventuallyEq_of_mem (hΘ_open.mem_nhds hθ) htLn_mean).deriv_eq]
    field_simp [hn_ne]

private lemma iid_sampleMean_isExponentialModel {E : Type*} [MeasurableSpace E]
    {L₁ : E → ℝ → ℝ} {val : E → ℝ} {Θ : Set ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hexp₁ : IsExponentialModel L₁ val Θ) :
    IsExponentialModel (fun (x : Fin n → E) t ↦ ∏ i : Fin n, L₁ (x i) t)
      (fun x ↦ (∑ i : Fin n, val (x i)) / (n : ℝ)) Θ := by
  obtain ⟨h₁, c₁, q₁, hh₁, hq₁, hL₁⟩ := isExponentialModel_iff.mp hexp₁
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isExponentialModel_iff]
  refine ⟨fun x ↦ ∏ i : Fin n, h₁ (x i), fun t ↦ (c₁ t) ^ n, fun t ↦ (n : ℝ) * q₁ t,
    Finset.measurable_prod Finset.univ fun i _ ↦ hh₁.comp (measurable_pi_apply i),
    hq₁.const_mul (n : ℝ), fun x θ hθ ↦ ?_⟩
  rw [Finset.prod_congr rfl fun i _ ↦ hL₁ (x i) θ hθ, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  congr 1; congr 1; simp_rw [← Finset.mul_sum]; field_simp [hn_ne]

private lemma integrable_quadratic {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf1 : Integrable f ν)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ν) (a b c : ℝ) :
    Integrable (fun x ↦ a * f x ^ 2 + b * f x + c) ν :=
  ((hf2.const_mul a).add (hf1.const_mul b)).add (integrable_const c)

private lemma integral_quadratic {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf1 : Integrable f ν)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ν) (a b c : ℝ) :
    ∫ x, (a * f x ^ 2 + b * f x + c) ∂ν = a * (∫ x, f x ^ 2 ∂ν) + b * (∫ x, f x ∂ν) + c := by
  rw [integral_add (f := fun x ↦ a * f x ^ 2 + b * f x) (g := fun _ ↦ c)
      ((hf2.const_mul a).add (hf1.const_mul b)) (integrable_const c),
    integral_add (f := fun x ↦ a * f x ^ 2) (g := fun x ↦ b * f x)
      (hf2.const_mul a) (hf1.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma iid_sampleMean_bundle {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ₁ : Measure E} [SigmaFinite μ₁]
    {P₁ : ℝ → ProbabilityMeasure E} {P : ℝ → ProbabilityMeasure (ℕ → E)}
    {L₁ : E → ℝ → ℝ} {val : E → ℝ} {T : ℝ → ℝ} {T_hat : ℕ → (ℕ → E) → ℝ} {Θ : Set ℝ}
    {c₁ c₀ m₁ m₂ I₁ : ℝ → ℝ} (hΘ_open : IsOpen Θ) (hΘ_ord : Θ.OrdConnected)
    (hP : ∀ t ∈ Θ, (P t : Measure (ℕ → E)) = Measure.infinitePi fun _ : ℕ ↦ (P₁ t : Measure E))
    (hL₁_meas : ∀ t ∈ Θ, Measurable (fun y ↦ L₁ y t))
    (hL₁_pos : ∀ y, ∀ t ∈ Θ, 0 < L₁ y t) (hL₁_contDiff : ∀ y, ContDiffOn ℝ 1 (L₁ y) Θ)
    (hdom₁ : ∀ t ∈ Θ, (P₁ t : Measure E) = μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y t)))
    (hT_contDiff : ContDiffOn ℝ 1 T Θ) (hT_deriv_ne : ∀ θ ∈ Θ, deriv T θ ≠ 0)
    (hval_meas : Measurable val) (hval_cont : Continuous val)
    (hval_mem : ∀ t ∈ Θ, MemLp val 2 (P₁ t : Measure E))
    (hm1 : ∀ t ∈ Θ, ∫ y, val y ∂(P₁ t : Measure E) = m₁ t)
    (hm2 : ∀ t ∈ Θ, ∫ y, val y ^ 2 ∂(P₁ t : Measure E) = m₂ t) (hm1_T : ∀ t ∈ Θ, m₁ t = T t)
    (hscore : ∀ θ ∈ Θ, ∀ y, deriv (fun t ↦ Real.log (L₁ y t)) θ = c₁ θ * val y + c₀ θ)
    (hzero : ∀ θ ∈ Θ, c₁ θ * m₁ θ + c₀ θ = 0)
    (hdT : ∀ θ ∈ Θ, c₁ θ * m₂ θ + c₀ θ * m₁ θ = deriv T θ)
    (hI_eq : ∀ θ ∈ Θ, c₁ θ ^ 2 * m₂ θ + 2 * c₁ θ * c₀ θ * m₁ θ + c₀ θ ^ 2 = I₁ θ)
    (hI₁_pos : ∀ θ ∈ Θ, 0 < I₁ θ)
    (hT_hat_eq : ∀ n, 1 ≤ n → ∀ x, T_hat n x = (∑ i : Fin n, val (x i)) / (n : ℝ))
    (hexp₁ : IsExponentialModel L₁ val Θ) :
    (∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ μ₁)
        (fun x t ↦ ∏ i : Fin n, L₁ (x i) t)
        ((P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i))
        T (fun x ↦ (∑ i : Fin n, val (x i)) / (n : ℝ)) θ) ∧
      IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist P T_hat Θ ∧
      IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist P T_hat Θ ∧
      (∀ θ ∈ Θ, fisherInfoParam μ₁ L₁ θ = I₁ θ ∧
        ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ μ₁)
          (fun x t ↦ ∏ i : Fin n, L₁ (x i) t) θ = (n : ℝ) * I₁ θ) := by
  have hL₁_diff : ∀ y, ∀ θ ∈ Θ, DifferentiableAt ℝ (L₁ y) θ := fun y θ hθ ↦
    ((hL₁_contDiff y).differentiableOn one_ne_zero θ hθ).differentiableAt (hΘ_open.mem_nhds hθ)
  have h1d : ∀ θ ∈ Θ,
      Integrable (fun y ↦ (deriv (fun t ↦ Real.log (L₁ y t)) θ) ^ 2 * L₁ y θ) μ₁ ∧
        fisherInfoParam μ₁ L₁ θ = I₁ θ ∧
        (∫ y, deriv (L₁ y) θ ∂μ₁ = deriv (fun t ↦ ∫ y, L₁ y t ∂μ₁) θ) ∧
        (∀ t ∈ Θ, ∫ y, val y * L₁ y t ∂μ₁ = T t) ∧
        ∫ y, val y * deriv (L₁ y) θ ∂μ₁ = deriv T θ := fun θ hθ ↦ by
    have hval_int := (hval_mem θ hθ).integrable one_le_two
    have hval_sq := (memLp_two_iff_integrable_sq hval_meas.aestronglyMeasurable).mp (hval_mem θ hθ)
    have hsq_eq : (fun y ↦ (deriv (fun t ↦ Real.log (L₁ y t)) θ) ^ 2 * L₁ y θ) =
        fun y ↦ L₁ y θ • (c₁ θ ^ 2 * val y ^ 2 + (2 * c₁ θ * c₀ θ) * val y + c₀ θ ^ 2) :=
      funext fun y ↦ by rw [hscore θ hθ y, smul_eq_mul]; ring
    have hder_eq : (fun y ↦ deriv (L₁ y) θ) =
        fun y ↦ L₁ y θ • (0 * val y ^ 2 + c₁ θ * val y + c₀ θ) := funext fun y ↦ by
      rw [← deriv_log_mul_self_ex (hL₁_pos y θ hθ) (hL₁_diff y θ hθ), hscore θ hθ y, smul_eq_mul]
      ring
    have hvder_eq : (fun y ↦ val y * deriv (L₁ y) θ) =
        fun y ↦ L₁ y θ • (c₁ θ * val y ^ 2 + c₀ θ * val y + 0) := funext fun y ↦ by
      rw [← deriv_log_mul_self_ex (hL₁_pos y θ hθ) (hL₁_diff y θ hθ), hscore θ hθ y, smul_eq_mul]
      ring
    have hmeas : AEMeasurable (fun y ↦ L₁ y θ) μ₁ := (hL₁_meas θ hθ).aemeasurable
    have hnn : ∀ᵐ y ∂μ₁, 0 ≤ L₁ y θ := .of_forall fun y ↦ (hL₁_pos y θ hθ).le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsq_eq, ← TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn, ← hdom₁ θ hθ]
      exact integrable_quadratic hval_int hval_sq _ _ _
    · rw [fisherInfoParam_def, hsq_eq, ← TauCeti.Probability.integral_withDensity_ofReal hmeas hnn,
        ← hdom₁ θ hθ, integral_quadratic hval_int hval_sq, hm2 θ hθ, hm1 θ hθ, ← hI_eq θ hθ]
    · rw [hder_eq, ← TauCeti.Probability.integral_withDensity_ofReal hmeas hnn, ← hdom₁ θ hθ,
        integral_quadratic hval_int hval_sq, hm1 θ hθ, zero_mul, zero_add, hzero θ hθ]
      have hone : ∀ t ∈ Θ, ∫ y, L₁ y t ∂μ₁ = 1 := fun t ht ↦ integral_density_eq_one
        (P₁ := P₁ t) (hL₁_meas t ht).aemeasurable (fun y ↦ (hL₁_pos y t ht).le) (hdom₁ t ht)
      rw [(Filter.eventuallyEq_of_mem (hΘ_open.mem_nhds hθ) hone).deriv_eq, deriv_const]
    · intro t ht; simp_rw [fun y ↦ mul_comm (val y) (L₁ y t), ← smul_eq_mul]
      rw [← TauCeti.Probability.integral_withDensity_ofReal (hL₁_meas t ht).aemeasurable
          (.of_forall fun y ↦ (hL₁_pos y t ht).le), ← hdom₁ t ht, hm1 t ht, hm1_T t ht]
    · rw [hvder_eq, ← TauCeti.Probability.integral_withDensity_ofReal hmeas hnn, ← hdom₁ θ hθ,
        integral_quadratic hval_int hval_sq, hm2 θ hθ, hm1 θ hθ, add_zero, hdT θ hθ]
  have hdom_p : ∀ t ∈ Θ, IsProbabilityMeasure (μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y t))) :=
    fun t ht ↦ by rw [← hdom₁ t ht]; infer_instance
  let μn : ∀ n : ℕ, Measure (Fin n → E) := fun n ↦ Measure.pi fun _ : Fin n ↦ μ₁
  let L_n : ∀ n, (Fin n → E) → ℝ → ℝ := fun n x t ↦ ∏ i : Fin n, L₁ (x i) t
  let t_hat : ∀ n, (Fin n → E) → ℝ := fun n x ↦ (∑ i : Fin n, val (x i)) / (n : ℝ)
  have hproj_meas (n : ℕ) : Measurable (fun (x : ℕ → E) (i : Fin n) ↦ x i) := by fun_prop
  have ht_meas (n : ℕ) : Measurable (t_hat n) := by dsimp only [t_hat]; fun_prop
  have hii_hvi (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (hθ : θ ∈ Θ) :=
    iid_sampleMean_hii_and_hvi hΘ_open hθ hn hL₁_meas hL₁_pos
      (fun y ↦ hL₁_diff y θ hθ) hdom_p (h1d θ hθ).2.2.1 (h1d θ hθ).1 hval_meas
      (fun t ht ↦ by rw [← hdom₁ t ht]; exact hval_mem t ht)
      (h1d θ hθ).2.2.2.1 (h1d θ hθ).2.2.2.2
  have hLn_meas : ∀ n, 1 ≤ n → ∀ t ∈ Θ, Measurable (fun x ↦ L_n n x t) := fun n _ t ht ↦
    Finset.measurable_prod Finset.univ fun i _ ↦ (hL₁_meas t ht).comp (measurable_pi_apply i)
  have hLn_pos : ∀ n, 1 ≤ n → ∀ x, ∀ t ∈ Θ, 0 < L_n n x t :=
    fun n _ x t ht ↦ Finset.prod_pos fun i _ ↦ hL₁_pos (x i) t ht
  have hdom_n : ∀ n, 1 ≤ n → ∀ t ∈ Θ, (P t : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i) =
      (μn n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x t)) := fun n _ t ht ↦
    iid_sampleMean_marginal_eq ht hP (hL₁_meas t ht) (fun y ↦ (hL₁_pos y t ht).le) (hdom₁ t ht) n
  have hI_int_n : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L_n n x t)) θ) ^ 2 * L_n n x θ) (μn n) :=
    fun n _ θ hθ ↦ integrable_logDeriv_sq_prod hΘ_open hθ hL₁_meas hL₁_pos
      (fun y ↦ hL₁_diff y θ hθ) (hdom₁ θ hθ) (h1d θ hθ).1 n
  have hfish_pi : ∀ θ ∈ Θ, ∀ n : ℕ, fisherInfoParam (μn n) (L_n n) θ = (n : ℝ) * I₁ θ :=
    fun θ hθ n ↦ by
      rw [fisherInfoParam_pi_eq_mul hΘ_open hθ hL₁_meas hL₁_pos (fun y ↦ hL₁_diff y θ hθ)
        hdom_p (h1d θ hθ).2.2.1 (h1d θ hθ).1 n, (h1d θ hθ).2.1]
  have hI_pos_n : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, 0 < fisherInfoParam (μn n) (L_n n) θ := fun n hn θ hθ ↦ by
    rw [hfish_pi θ hθ n]; exact mul_pos (Nat.cast_pos.mpr hn) (hI₁_pos θ hθ)
  have heff_n : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, IsCramerRaoEfficient (μn n) (L_n n)
      ((P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i)) T (t_hat n) θ := fun n hn θ hθ ↦ by
    have hdom_prob : ∀ t ∈ Θ,
        IsProbabilityMeasure ((μn n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x t))) :=
      fun t ht ↦ hdom_n n hn t ht ▸
        (Measure.isProbabilityMeasure_map_iff (hproj_meas n).aemeasurable).mpr inferInstance
    have hPn : IsProbabilityMeasure ((P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i)) :=
      (Measure.isProbabilityMeasure_map_iff (hproj_meas n).aemeasurable).mpr inferInstance
    exact isCramerRaoEfficient_of_isExponentialModel hΘ_open hθ (hLn_meas n hn) (hLn_pos n hn)
      (fun x ↦ (hasDerivAt_finset_prod Finset.univ (fun i t ↦ L₁ (x i) t) fun i _ ↦
        hL₁_diff (x i) θ hθ).differentiableAt)
      hdom_prob (hdom_n n hn θ hθ) (hii_hvi n hn θ hθ).1 (hI_int_n n hn θ hθ)
      (hI_pos_n n hn θ hθ) (ht_meas n)
      (Filter.Eventually.mono (hΘ_open.mem_nhds hθ) (hii_hvi n hn θ hθ).2.1)
      (hii_hvi n hn θ hθ).2.2 (iid_sampleMean_isExponentialModel hn hexp₁)
  have hT_hat_meas : ∀ n, 1 ≤ n → Measurable (T_hat n) := fun n hn ↦
    (show T_hat n = fun x : ℕ → E ↦ t_hat n (fun i : Fin n ↦ x i) from
      funext (hT_hat_eq n hn)) ▸ (ht_meas n).comp (hproj_meas n)
  have hunb_n : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, ∫ x, T_hat n x ∂(P θ : Measure (ℕ → E)) = T θ :=
    fun n hn θ hθ ↦ by
      simp_rw [hT_hat_eq n hn]
      rw [← integral_map (f := t_hat n) (hproj_meas n).aemeasurable
          (ht_meas n).aestronglyMeasurable, hdom_n n hn θ hθ,
        TauCeti.Probability.integral_withDensity_ofReal (hLn_meas n hn θ hθ).aemeasurable
          (.of_forall fun x ↦ (hLn_pos n hn x θ hθ).le)]
      simp_rw [smul_eq_mul, fun x ↦ mul_comm (L_n n x θ)]; exact (hii_hvi n hn θ hθ).2.1 θ hθ
  exact ⟨heff_n,
    parametric_cramerRao_qualitative_robust hΘ_open hΘ_ord le_rfl hLn_meas hLn_pos
      (fun n _ x ↦ contDiffOn_prod fun i _ ↦ hL₁_contDiff (x i)) hdom_n
      (fun n hn θ hθ ↦ (hii_hvi n hn θ hθ).1) hI_int_n hI_pos_n hT_contDiff hT_deriv_ne
      hT_hat_meas hT_hat_eq hunb_n (fun n hn θ hθ ↦ (hii_hvi n hn θ hθ).2.2) heff_n,
    parametric_iid_finiteSample_robust (t_hat := t_hat) hP
      (fun t ht ↦ (hL₁_meas t ht).aemeasurable) (fun y t ht ↦ (hL₁_pos y t ht).le) hdom₁
      hT_hat_eq (fun _ _ ↦ by fun_prop)
      (l1_continuous_of_continuousOn_density (fun t ht ↦ (hL₁_meas t ht).aemeasurable)
        (fun y t ht ↦ (hL₁_pos y t ht).le) hdom₁ fun y ↦ (hL₁_contDiff y).continuousOn),
    fun θ hθ ↦ ⟨(h1d θ hθ).2.1, hfish_pi θ hθ⟩⟩

private lemma count_withDensity_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (x : α) :
    (Measure.count.withDensity fun y ↦ ENNReal.ofReal (f y)) {x} = ENNReal.ofReal (f x) := by
  have hcount : (Measure.count : Measure α).restrict {x} = Measure.dirac x := by
    ext s _; by_cases hx : x ∈ s <;> simp [hx]
  rw [withDensity_apply _ (measurableSet_singleton x), hcount, lintegral_dirac]

/-! ### Section 2: Example 1 — Bernoulli model `B(1, θ)` on `Θ₀ = (0, 1)` -/

/-- One-observation probability measure of the Bernoulli model `B(1, θ)` supported on `{0, 1}`. -/
def bernoulliSupportProb (θ : ℝ) : ProbabilityMeasure {x : ℝ // x = 0 ∨ x = 1} :=
  ⟨ProbabilityTheory.bernoulliMeasure ⟨1, Or.inr rfl⟩ ⟨0, Or.inl rfl⟩
    (Set.projIcc 0 1 zero_le_one θ), inferInstance⟩

/-- Definitional expansion of `bernoulliSupportProb`. -/
lemma bernoulliSupportProb_def : bernoulliSupportProb = fun θ : ℝ ↦
    (⟨ProbabilityTheory.bernoulliMeasure ⟨1, Or.inr rfl⟩ ⟨0, Or.inl rfl⟩
      (Set.projIcc 0 1 zero_le_one θ), inferInstance⟩ :
      ProbabilityMeasure {x : ℝ // x = 0 ∨ x = 1}) := by rfl

/-- Underlying measure of `bernoulliSupportProb θ`. -/
@[simp, grind =] lemma bernoulliSupportProb_toMeasure (θ : ℝ) :
    (bernoulliSupportProb θ : Measure {x : ℝ // x = 0 ∨ x = 1}) =
      ProbabilityTheory.bernoulliMeasure ⟨1, Or.inr rfl⟩ ⟨0, Or.inl rfl⟩
        (Set.projIcc 0 1 zero_le_one θ) := by rfl

/-- Pushforward of `bernoulliSupportProb θ` along `Subtype.val` equals the real Bernoulli law. -/
theorem bernoulliSupportProb_map_val (θ : ℝ) :
    (bernoulliSupportProb θ : Measure {x : ℝ // x = 0 ∨ x = 1}).map Subtype.val =
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) (Set.projIcc 0 1 zero_le_one θ) := by
  rw [bernoulliSupportProb_toMeasure]
  exact ProbabilityTheory.map_bernoulliMeasure' _ _ measurable_subtype_coe _

/-- Infinite-product path law `B(1, θ)^{⊗ ℕ}` on `ℕ → {x : ℝ // x = 0 ∨ x = 1}`. -/
def bernoulliPathModel (θ : ℝ) : ProbabilityMeasure (ℕ → {x : ℝ // x = 0 ∨ x = 1}) :=
  ⟨Measure.infinitePi fun _ : ℕ ↦ (bernoulliSupportProb θ : Measure _), inferInstance⟩

/-- Definitional expansion of `bernoulliPathModel`. -/
lemma bernoulliPathModel_def : bernoulliPathModel = fun θ : ℝ ↦
    (⟨Measure.infinitePi fun _ : ℕ ↦ (bernoulliSupportProb θ : Measure _), inferInstance⟩ :
      ProbabilityMeasure (ℕ → {x : ℝ // x = 0 ∨ x = 1})) := by rfl

/-- Underlying measure of `bernoulliPathModel θ`. -/
@[simp, grind =] lemma bernoulliPathModel_toMeasure (θ : ℝ) :
    (bernoulliPathModel θ : Measure (ℕ → {x : ℝ // x = 0 ∨ x = 1})) =
      Measure.infinitePi fun _ : ℕ ↦
        (bernoulliSupportProb θ : Measure {x : ℝ // x = 0 ∨ x = 1}) := by rfl

/-- One-observation counting-measure density `L₁(x; θ)` of the Bernoulli model on `{0, 1}`. -/
def bernoulliDensity (x : {x : ℝ // x = 0 ∨ x = 1}) (θ : ℝ) : ℝ := if x.1 = 1 then θ else 1 - θ

/-- Definitional expansion of `bernoulliDensity`. -/
lemma bernoulliDensity_def : bernoulliDensity = fun (x : {x : ℝ // x = 0 ∨ x = 1}) (θ : ℝ) ↦
    if x.1 = 1 then θ else 1 - θ := by rfl

/-- Evaluation of `bernoulliDensity`. -/
@[simp, grind =] lemma bernoulliDensity_apply (x : {x : ℝ // x = 0 ∨ x = 1}) (θ : ℝ) :
    bernoulliDensity x θ = if x.1 = 1 then θ else 1 - θ := by rfl

/-- Finite-sample Bernoulli MLE (sample mean of the first `n` observations). -/
def bernoulliSampleMeanFin (n : ℕ) (x : Fin n → {x : ℝ // x = 0 ∨ x = 1}) : ℝ :=
  (∑ i : Fin n, (x i).1) / (n : ℝ)

/-- Definitional expansion of `bernoulliSampleMeanFin`. -/
lemma bernoulliSampleMeanFin_def :
    bernoulliSampleMeanFin = fun (n : ℕ) (x : Fin n → {x : ℝ // x = 0 ∨ x = 1}) ↦
      (∑ i : Fin n, (x i).1) / (n : ℝ) := by rfl

/-- Evaluation of `bernoulliSampleMeanFin`. -/
@[simp, grind =] lemma bernoulliSampleMeanFin_apply (n : ℕ)
    (x : Fin n → {x : ℝ // x = 0 ∨ x = 1}) :
    bernoulliSampleMeanFin n x = (∑ i : Fin n, (x i).1) / (n : ℝ) := by rfl

/-- Sequence-space Bernoulli MLE (sample mean of the first `n` coordinates). -/
def bernoulliSampleMean (n : ℕ) (x : ℕ → {x : ℝ // x = 0 ∨ x = 1}) : ℝ :=
  bernoulliSampleMeanFin n fun i ↦ x i

/-- Definitional expansion of `bernoulliSampleMean`. -/
lemma bernoulliSampleMean_def : bernoulliSampleMean = fun (n : ℕ)
    (x : ℕ → {x : ℝ // x = 0 ∨ x = 1}) ↦ bernoulliSampleMeanFin n fun i ↦ x i := by rfl

/-- Evaluation of `bernoulliSampleMean`. -/
@[simp, grind =] lemma bernoulliSampleMean_apply (n : ℕ) (x : ℕ → {x : ℝ // x = 0 ∨ x = 1}) :
    bernoulliSampleMean n x = (∑ i : Fin n, (x i).1) / (n : ℝ) := by rfl

private def bernoulliSupportEquivBool : {x : ℝ // x = 0 ∨ x = 1} ≃ Bool where
  toFun x := @decide (x.1 = 1) (Classical.propDecidable _)
  invFun b := if b then ⟨1, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩
  left_inv := by rintro ⟨x, rfl | rfl⟩ <;> simp
  right_inv := by rintro (_ | _) <;> simp

private lemma integral_bernoulliSupport_count (f : {x : ℝ // x = 0 ∨ x = 1} → ℝ) :
    ∫ x, f x ∂Measure.count = f ⟨1, Or.inr rfl⟩ + f ⟨0, Or.inl rfl⟩ := by
  let _ : Fintype {x : ℝ // x = 0 ∨ x = 1} := Fintype.ofEquiv Bool bernoulliSupportEquivBool.symm
  rw [MeasureTheory.integral_count, Fintype.sum_equiv bernoulliSupportEquivBool f
    (fun b ↦ f (bernoulliSupportEquivBool.symm b)) fun x ↦ by simp]
  simp [bernoulliSupportEquivBool]

private lemma bernoulliSupportProb_eq_withDensity {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (bernoulliSupportProb θ : Measure {x : ℝ // x = 0 ∨ x = 1}) =
      Measure.count.withDensity (fun x ↦ ENNReal.ofReal (bernoulliDensity x θ)) := by
  let _ : Countable {x : ℝ // x = 0 ∨ x = 1} :=
    Function.Injective.countable bernoulliSupportEquivBool.injective
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [count_withDensity_singleton, bernoulliSupportProb_toMeasure]
  have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one θ : ℝ) = θ :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hθ))
  have h10 : (⟨1, Or.inr rfl⟩ : {x : ℝ // x = 0 ∨ x = 1}) ≠ ⟨0, Or.inl rfl⟩ :=
    ne_of_apply_ne Subtype.val one_ne_zero
  rcases x with ⟨xv, rfl | rfl⟩
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (mem_singleton_iff.not.mpr h10) rfl, bernoulliDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h zero_ne_one,
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hproj]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      rfl (mem_singleton_iff.not.mpr h10.symm), bernoulliDensity_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, hproj]

private lemma bernoulliDensity_pos {x : {x : ℝ // x = 0 ∨ x = 1}} {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : 0 < bernoulliDensity x θ := by
  rcases x with ⟨_, rfl | rfl⟩ <;> simp [bernoulliDensity_apply, hθ.1, sub_pos.mpr hθ.2]

private lemma bernoulliDensity_measurable (θ : ℝ) :
    Measurable (fun x : {x : ℝ // x = 0 ∨ x = 1} ↦ bernoulliDensity x θ) := by
  rw [bernoulliDensity_def]
  exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const measurable_const

private lemma bernoulliDensity_hasDerivAt (x : {x : ℝ // x = 0 ∨ x = 1}) (θ : ℝ) :
    HasDerivAt (bernoulliDensity x) (if x.1 = 1 then 1 else -1) θ := by
  rcases x with ⟨_, rfl | rfl⟩
  · rw [show bernoulliDensity ⟨0, Or.inl rfl⟩ = fun t : ℝ ↦ 1 - t from funext fun _ ↦ by simp]
    simpa only [zero_ne_one, ↓reduceIte] using
      ((hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id' θ)).congr_deriv (by ring)
  · rw [show bernoulliDensity ⟨1, Or.inr rfl⟩ = fun t : ℝ ↦ t from funext fun _ ↦ by simp]
    simpa only [↓reduceIte] using hasDerivAt_id' θ

/-- One-observation Bernoulli model forms an exponential family on `(0, 1)` for `x ↦ x.1`. -/
theorem isExponentialModel_bernoulli_one :
    IsExponentialModel bernoulliDensity (fun x : {x : ℝ // x = 0 ∨ x = 1} ↦ x.1)
      (Ioo (0 : ℝ) 1) := by
  rw [isExponentialModel_iff]
  refine ⟨fun _ ↦ 1, fun θ ↦ 1 - θ, fun θ ↦ Real.log (θ / (1 - θ)), measurable_const,
    DifferentiableOn.log (differentiableOn_id.div ((differentiableOn_const 1).sub
      differentiableOn_id) fun θ hθ ↦ (sub_pos.mpr hθ.2).ne')
      fun θ hθ ↦ (div_pos hθ.1 (sub_pos.mpr hθ.2)).ne', fun x θ hθ ↦ ?_⟩
  rcases x with ⟨_, rfl | rfl⟩
  · simp [bernoulliDensity_apply]
  · simp only [bernoulliDensity_apply, ↓reduceIte, one_mul, mul_one]
    rw [Real.exp_log (div_pos hθ.1 (sub_pos.mpr hθ.2))]
    have h1t : 1 - θ ≠ 0 := (sub_pos.mpr hθ.2).ne'; field_simp [h1t]

/-- The `n`-sample Bernoulli model (`1 ≤ n`) is an exponential statistical model for the sample
mean `bernoulliSampleMeanFin n`. -/
theorem isExponentialModel_bernoulli {n : ℕ} (hn : 1 ≤ n) :
    IsExponentialModel (fun (x : Fin n → {x : ℝ // x = 0 ∨ x = 1}) t ↦
      ∏ i : Fin n, bernoulliDensity (x i) t) (bernoulliSampleMeanFin n) (Ioo (0 : ℝ) 1) := by
  simpa only [bernoulliSampleMeanFin_def] using
    iid_sampleMean_isExponentialModel hn isExponentialModel_bernoulli_one

private lemma bernoulli_bundle :
    (∀ n, 1 ≤ n → ∀ θ ∈ Ioo (0 : ℝ) 1,
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ Measure.count)
        (fun x t ↦ ∏ i : Fin n, bernoulliDensity (x i) t)
        ((bernoulliPathModel θ : Measure (ℕ → {x : ℝ // x = 0 ∨ x = 1})).map
          (fun x (i : Fin n) ↦ x i))
        id (fun x ↦ (∑ i : Fin n, (x i).1) / (n : ℝ)) θ) ∧
      IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist bernoulliPathModel
        bernoulliSampleMean (Ioo (0 : ℝ) 1) ∧
      IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist bernoulliPathModel
        bernoulliSampleMean (Ioo (0 : ℝ) 1) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, fisherInfoParam Measure.count bernoulliDensity θ = 1 / (θ * (1 - θ)) ∧
        ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ Measure.count)
          (fun x t ↦ ∏ i : Fin n, bernoulliDensity (x i) t) θ =
          (n : ℝ) * (1 / (θ * (1 - θ)))) := by
  let _ : Finite {x : ℝ // x = 0 ∨ x = 1} := Finite.of_equiv Bool bernoulliSupportEquivBool.symm
  have hm : ∀ (p : ℕ), ∀ t ∈ Ioo (0 : ℝ) 1, 1 ≤ p →
      ∫ y : {x : ℝ // x = 0 ∨ x = 1}, y.1 ^ p ∂(bernoulliSupportProb t : Measure _) = t :=
    fun p t ht hp ↦ by
      rw [bernoulliSupportProb_eq_withDensity ht, TauCeti.Probability.integral_withDensity_ofReal
        (bernoulliDensity_measurable t).aemeasurable
        (.of_forall fun _ ↦ (bernoulliDensity_pos ht).le)]
      simp_rw [smul_eq_mul, integral_bernoulliSupport_count, bernoulliDensity_apply]
      simp [Nat.ne_zero_of_lt hp]
  refine iid_sampleMean_bundle (P₁ := bernoulliSupportProb) (P := bernoulliPathModel)
    (L₁ := bernoulliDensity) (val := fun y ↦ y.1) (T := id)
    (c₁ := fun t ↦ (t * (1 - t))⁻¹) (c₀ := fun t ↦ -(1 - t)⁻¹) (m₁ := id) (m₂ := id)
    (I₁ := fun t ↦ 1 / (t * (1 - t))) isOpen_Ioo ordConnected_Ioo (fun _ _ ↦ rfl)
    (fun t _ ↦ bernoulliDensity_measurable t) (fun _ _ ht ↦ bernoulliDensity_pos ht)
    (fun y ↦ by
      rw [bernoulliDensity_def]; dsimp only; split_ifs
      exacts [contDiff_id.contDiffOn, (contDiff_const.sub contDiff_id).contDiffOn])
    (fun _ ht ↦ bernoulliSupportProb_eq_withDensity ht) contDiff_id.contDiffOn
    (fun _ _ ↦ by rw [deriv_id]; exact one_ne_zero) measurable_subtype_coe continuous_subtype_val
    (fun _ _ ↦ MemLp.of_bound measurable_subtype_coe.aestronglyMeasurable 1
      (.of_forall fun y ↦ by rcases y with ⟨_, rfl | rfl⟩ <;> norm_num))
    (fun t ht ↦ by simpa using hm 1 t ht le_rfl) (fun t ht ↦ hm 2 t ht (by norm_num))
    (fun _ _ ↦ rfl) (fun θ hθ y ↦ by
      rw [((bernoulliDensity_hasDerivAt y θ).log (bernoulliDensity_pos hθ).ne').deriv]
      rcases y with ⟨_, rfl | rfl⟩ <;> simp [bernoulliDensity_apply] <;>
        field_simp [hθ.1.ne', (sub_pos.mpr hθ.2).ne']; ring)
    (fun θ hθ ↦ by simp only [id_eq]; field_simp [hθ.1.ne', (sub_pos.mpr hθ.2).ne']; ring)
    (fun θ hθ ↦ by simp only [id_eq, deriv_id]; field_simp [hθ.1.ne', (sub_pos.mpr hθ.2).ne']; ring)
    (fun θ hθ ↦ by simp only [id_eq]; field_simp [hθ.1.ne', (sub_pos.mpr hθ.2).ne']; ring)
    (fun θ hθ ↦ div_pos one_pos (mul_pos hθ.1 (sub_pos.mpr hθ.2))) (fun _ _ _ ↦ rfl)
    isExponentialModel_bernoulli_one

/-- Exact Fisher information formulas for the i.i.d. Bernoulli model `B(1, θ)`. -/
theorem fisherInfoParam_bernoulli {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    fisherInfoParam Measure.count bernoulliDensity θ = 1 / (θ * (1 - θ)) ∧
      ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ Measure.count)
        (fun x t ↦ ∏ i : Fin n, bernoulliDensity (x i) t) θ = (n : ℝ) / (θ * (1 - θ)) :=
  ⟨(bernoulli_bundle.2.2.2 θ hθ).1, fun n ↦ by rw [(bernoulli_bundle.2.2.2 θ hθ).2 n, mul_one_div]⟩

/-- The Bernoulli MLE (sample mean) is Cramér–Rao efficient for `T = id` on `(0, 1)`. -/
theorem isCramerRaoEfficient_bernoulli :
    ∀ n, 1 ≤ n → ∀ θ ∈ Ioo (0 : ℝ) 1,
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ Measure.count)
        (fun x t ↦ ∏ i : Fin n, bernoulliDensity (x i) t)
        ((bernoulliPathModel θ : Measure (ℕ → {x : ℝ // x = 0 ∨ x = 1})).map
          (fun x (i : Fin n) ↦ x i)) id (bernoulliSampleMeanFin n) θ := by
  simpa only [bernoulliSampleMeanFin_def] using bernoulli_bundle.1

/-- Finite-sample `(dist, prohorovDist)`-robustness of the Bernoulli MLE on `(0, 1)`
(Example 3.14). -/
theorem finiteSampleRobust_bernoulli_mle :
    IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist bernoulliPathModel
      bernoulliSampleMean (Ioo (0 : ℝ) 1) := bernoulli_bundle.2.2.1

/-- Qualitative `(dist, prohorovDist)`-robustness of the Bernoulli MLE on `(0, 1)`
(Example 3.17). -/
theorem qualitativelyRobust_bernoulli_mle :
    IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist bernoulliPathModel
      bernoulliSampleMean (Ioo (0 : ℝ) 1) := bernoulli_bundle.2.1

/-- Asymptotic `(dist, prohorovDist)`-robustness of the Bernoulli MLE on `(0, 1)` (Example 3.17). -/
theorem asymptoticallyRobust_bernoulli_mle :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ) prohorovDist bernoulliPathModel
      bernoulliSampleMean (Ioo (0 : ℝ) 1) :=
  (isQualitativelyRobust_iff_asymptotic_and_finiteSample.mp bernoulli_bundle.2.1).1

/-! ### Section 3: Example 2 — Poisson model `Po(θ)` on `Θ₀ = (0, ∞)` -/

/-- One-observation probability measure of the Poisson model `Po(θ)` on `ℕ`. -/
def poissonProb (θ : ℝ) : ProbabilityMeasure ℕ :=
  ⟨ProbabilityTheory.poissonMeasure θ.toNNReal, inferInstance⟩

/-- Definitional expansion of `poissonProb`. -/
lemma poissonProb_def : poissonProb = fun θ : ℝ ↦
    (⟨ProbabilityTheory.poissonMeasure θ.toNNReal, inferInstance⟩ : ProbabilityMeasure ℕ) := by rfl

/-- Underlying measure of `poissonProb θ`. -/
@[simp, grind =] lemma poissonProb_toMeasure (θ : ℝ) :
    (poissonProb θ : Measure ℕ) = ProbabilityTheory.poissonMeasure θ.toNNReal := by rfl

/-- Infinite-product path law `Po(θ)^{⊗ ℕ}` on `ℕ → ℕ`. -/
def poissonPathModel (θ : ℝ) : ProbabilityMeasure (ℕ → ℕ) :=
  ⟨Measure.infinitePi fun _ : ℕ ↦ (poissonProb θ : Measure ℕ), inferInstance⟩

/-- Definitional expansion of `poissonPathModel`. -/
lemma poissonPathModel_def : poissonPathModel = fun θ : ℝ ↦
    (⟨Measure.infinitePi fun _ : ℕ ↦ (poissonProb θ : Measure ℕ), inferInstance⟩ :
      ProbabilityMeasure _) := by rfl

/-- Underlying measure of `poissonPathModel θ`. -/
@[simp, grind =] lemma poissonPathModel_toMeasure (θ : ℝ) :
    (poissonPathModel θ : Measure (ℕ → ℕ)) =
      Measure.infinitePi fun _ : ℕ ↦ (poissonProb θ : Measure ℕ) := by rfl

/-- One-observation counting-measure density `L₁(x; θ) = exp (-θ) * θ ^ x / x!` of `Po(θ)`. -/
def poissonDensity (x : ℕ) (θ : ℝ) : ℝ := Real.exp (-θ) * θ ^ x / (x.factorial : ℝ)

/-- Definitional expansion of `poissonDensity`. -/
lemma poissonDensity_def :
    poissonDensity = fun (x : ℕ) (θ : ℝ) ↦ Real.exp (-θ) * θ ^ x / (x.factorial : ℝ) := by rfl

/-- Evaluation of `poissonDensity`. -/
@[simp, grind =] lemma poissonDensity_apply (x : ℕ) (θ : ℝ) :
    poissonDensity x θ = Real.exp (-θ) * θ ^ x / (x.factorial : ℝ) := by rfl

/-- Finite-sample Poisson MLE (sample mean of the first `n` observations). -/
def poissonSampleMeanFin (n : ℕ) (x : Fin n → ℕ) : ℝ := (∑ i : Fin n, (x i : ℝ)) / (n : ℝ)

/-- Definitional expansion of `poissonSampleMeanFin`. -/
lemma poissonSampleMeanFin_def : poissonSampleMeanFin =
    fun (n : ℕ) (x : Fin n → ℕ) ↦ (∑ i : Fin n, (x i : ℝ)) / (n : ℝ) := by rfl

/-- Evaluation of `poissonSampleMeanFin`. -/
@[simp, grind =] lemma poissonSampleMeanFin_apply (n : ℕ) (x : Fin n → ℕ) :
    poissonSampleMeanFin n x = (∑ i : Fin n, (x i : ℝ)) / (n : ℝ) := by rfl

/-- Sequence-space Poisson MLE (sample mean of the first `n` coordinates). -/
def poissonSampleMean (n : ℕ) (x : ℕ → ℕ) : ℝ := poissonSampleMeanFin n fun i ↦ x i

/-- Definitional expansion of `poissonSampleMean`. -/
lemma poissonSampleMean_def :
    poissonSampleMean = fun (n : ℕ) (x : ℕ → ℕ) ↦ poissonSampleMeanFin n fun i ↦ x i := by rfl

/-- Evaluation of `poissonSampleMean`. -/
@[simp, grind =] lemma poissonSampleMean_apply (n : ℕ) (x : ℕ → ℕ) :
    poissonSampleMean n x = (∑ i : Fin n, (x i : ℝ)) / (n : ℝ) := by rfl

private lemma poissonProb_eq_withDensity {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    (poissonProb θ : Measure ℕ) =
      Measure.count.withDensity (fun x ↦ ENNReal.ofReal (poissonDensity x θ)) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [count_withDensity_singleton, poissonProb_toMeasure,
    ProbabilityTheory.poissonMeasure_singleton, poissonDensity_apply, Real.coe_toNNReal θ hθ.le]

private lemma poissonDensity_pos {x : ℕ} {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    0 < poissonDensity x θ := by
  rw [poissonDensity_apply]; exact div_pos (mul_pos (Real.exp_pos _) (pow_pos hθ x)) (by positivity)

private lemma poissonDensity_hasDerivAt (x : ℕ) {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    HasDerivAt (poissonDensity x) (((x : ℝ) / θ - 1) * poissonDensity x θ) θ := by
  rw [poissonDensity_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-θ)) θ :=
    ((hasDerivAt_id' θ).neg.exp).congr_deriv (by simp)
  refine ((h1.mul (hasDerivAt_pow x θ)).div_const (x.factorial : ℝ)).congr_deriv ?_
  cases x with
  | zero => simp
  | succ k =>
    have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [hfac, hθ.ne']; ring

/-- One-observation Poisson model forms an exponential family on `(0, ∞)` for `x ↦ (x : ℝ)`. -/
theorem isExponentialModel_poisson_one :
    IsExponentialModel poissonDensity (fun x : ℕ ↦ (x : ℝ)) (Ioi (0 : ℝ)) := by
  rw [isExponentialModel_iff]
  refine ⟨fun x ↦ (x.factorial : ℝ)⁻¹, fun θ ↦ Real.exp (-θ), Real.log, Measurable.of_discrete,
    differentiableOn_id.log fun _ hθ ↦ hθ.ne', fun x θ hθ ↦ ?_⟩
  rw [poissonDensity_apply, Real.exp_mul, Real.exp_log hθ, Real.rpow_natCast, div_eq_mul_inv]; ring

/-- The `n`-sample Poisson model (`1 ≤ n`) is an exponential statistical model for the sample mean
`poissonSampleMeanFin n`. -/
theorem isExponentialModel_poisson {n : ℕ} (hn : 1 ≤ n) :
    IsExponentialModel (fun (x : Fin n → ℕ) t ↦ ∏ i : Fin n, poissonDensity (x i) t)
      (poissonSampleMeanFin n) (Ioi (0 : ℝ)) := by
  simpa only [poissonSampleMeanFin_def] using
    iid_sampleMean_isExponentialModel hn isExponentialModel_poisson_one

private lemma poisson_bundle :
    (∀ n, 1 ≤ n → ∀ θ ∈ Ioi (0 : ℝ),
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ Measure.count)
        (fun x t ↦ ∏ i : Fin n, poissonDensity (x i) t)
        ((poissonPathModel θ : Measure (ℕ → ℕ)).map (fun x (i : Fin n) ↦ x i))
        id (fun x ↦ (∑ i : Fin n, (x i : ℝ)) / (n : ℝ)) θ) ∧
      IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist poissonPathModel
        poissonSampleMean (Ioi (0 : ℝ)) ∧
      IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist poissonPathModel
        poissonSampleMean (Ioi (0 : ℝ)) ∧
      (∀ θ ∈ Ioi (0 : ℝ), fisherInfoParam Measure.count poissonDensity θ = 1 / θ ∧
        ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ Measure.count)
          (fun x t ↦ ∏ i : Fin n, poissonDensity (x i) t) θ = (n : ℝ) * (1 / θ)) :=
  iid_sampleMean_bundle (P₁ := poissonProb) (P := poissonPathModel)
    (L₁ := poissonDensity) (val := fun y : ℕ ↦ (y : ℝ)) (T := id)
    (c₁ := Inv.inv) (c₀ := fun _ ↦ -1) (m₁ := id) (m₂ := fun t ↦ t ^ 2 + t) (I₁ := fun t ↦ 1 / t)
    isOpen_Ioi ordConnected_Ioi (fun _ _ ↦ rfl) (fun _ _ ↦ Measurable.of_discrete)
    (fun _ _ ht ↦ poissonDensity_pos ht)
    (fun x ↦ by rw [poissonDensity_def]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffOn)
    (fun _ ht ↦ poissonProb_eq_withDensity ht) contDiff_id.contDiffOn
    (fun _ _ ↦ by rw [deriv_id]; exact one_ne_zero) Measurable.of_discrete
    continuous_of_discreteTopology (fun t _ ↦
      (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
        ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (p := 2) t.toNNReal
          (by norm_num)).congr (.of_forall fun _ ↦ by norm_cast)))
    (fun t ht ↦ by
      rw [poissonProb_toMeasure, TauCeti.Probability.integral_natCast_poissonMeasure,
        Real.coe_toNNReal t ht.le]; rfl)
    (fun t ht ↦ by
      have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure t.toNNReal
      rw [integral_map (by fun_prop) (by fun_prop), Real.coe_toNNReal t ht.le] at h; exact h)
    (fun _ _ ↦ rfl) (fun θ hθ x ↦ by
      rw [((poissonDensity_hasDerivAt x hθ).log (poissonDensity_pos hθ).ne').deriv,
        mul_div_cancel_right₀ _ (poissonDensity_pos hθ).ne']; ring)
    (fun θ hθ ↦ by simp only [id_eq]; rw [inv_mul_cancel₀ hθ.ne', add_neg_cancel])
    (fun θ hθ ↦ by simp only [id_eq, deriv_id]; field_simp [hθ.ne']; ring)
    (fun θ hθ ↦ by simp only [id_eq]; field_simp [hθ.ne']; ring)
    (fun _ hθ ↦ div_pos one_pos hθ) (fun _ _ _ ↦ rfl) isExponentialModel_poisson_one

/-- Exact Fisher information formulas for the i.i.d. Poisson model `Po(θ)`. -/
theorem fisherInfoParam_poisson {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    fisherInfoParam Measure.count poissonDensity θ = 1 / θ ∧
      ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ Measure.count)
        (fun x t ↦ ∏ i : Fin n, poissonDensity (x i) t) θ = (n : ℝ) / θ :=
  ⟨(poisson_bundle.2.2.2 θ hθ).1, fun n ↦ by rw [(poisson_bundle.2.2.2 θ hθ).2 n, mul_one_div]⟩

/-- The Poisson MLE (sample mean) is Cramér–Rao efficient for `T = id` on `(0, ∞)`. -/
theorem isCramerRaoEfficient_poisson :
    ∀ n, 1 ≤ n → ∀ θ ∈ Ioi (0 : ℝ),
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ Measure.count)
        (fun x t ↦ ∏ i : Fin n, poissonDensity (x i) t)
        ((poissonPathModel θ : Measure (ℕ → ℕ)).map (fun x (i : Fin n) ↦ x i))
        id (poissonSampleMeanFin n) θ := by
  simpa only [poissonSampleMeanFin_def] using poisson_bundle.1

/-- Finite-sample `(dist, prohorovDist)`-robustness of the Poisson MLE on `(0, ∞)`
(Example 3.14). -/
theorem finiteSampleRobust_poisson_mle :
    IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist poissonPathModel
      poissonSampleMean (Ioi (0 : ℝ)) := poisson_bundle.2.2.1

/-- Qualitative `(dist, prohorovDist)`-robustness of the Poisson MLE on `(0, ∞)` (Example 3.17). -/
theorem qualitativelyRobust_poisson_mle :
    IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist poissonPathModel
      poissonSampleMean (Ioi (0 : ℝ)) := poisson_bundle.2.1

/-- Asymptotic `(dist, prohorovDist)`-robustness of the Poisson MLE on `(0, ∞)` (Example 3.17). -/
theorem asymptoticallyRobust_poisson_mle :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ) prohorovDist poissonPathModel
      poissonSampleMean (Ioi (0 : ℝ)) :=
  (isQualitativelyRobust_iff_asymptotic_and_finiteSample.mp poisson_bundle.2.1).1

/-! ### Section 4: Example 3 — Exponential model (rate and scale) on `(0, ∞)` -/

/-- Finite-sample sample mean of the first `n` positive exponential observations. -/
def expSampleMeanFin (n : ℕ) (x : Fin n → Ioi (0 : ℝ)) : ℝ := (∑ i : Fin n, (x i).1) / (n : ℝ)

/-- Definitional expansion of `expSampleMeanFin`. -/
lemma expSampleMeanFin_def : expSampleMeanFin =
    fun (n : ℕ) (x : Fin n → Ioi (0 : ℝ)) ↦ (∑ i : Fin n, (x i).1) / (n : ℝ) := by rfl

/-- Evaluation of `expSampleMeanFin`. -/
@[simp, grind =] lemma expSampleMeanFin_apply (n : ℕ) (x : Fin n → Ioi (0 : ℝ)) :
    expSampleMeanFin n x = (∑ i : Fin n, (x i).1) / (n : ℝ) := by rfl

/-- Sequence-space sample mean of the first `n` positive exponential observations. -/
def expSampleMean (n : ℕ) (x : ℕ → Ioi (0 : ℝ)) : ℝ := expSampleMeanFin n fun i ↦ x i

/-- Definitional expansion of `expSampleMean`. -/
lemma expSampleMean_def :
    expSampleMean = fun (n : ℕ) (x : ℕ → Ioi (0 : ℝ)) ↦ expSampleMeanFin n fun i ↦ x i := by rfl

/-- Evaluation of `expSampleMean`. -/
@[simp, grind =] lemma expSampleMean_apply (n : ℕ) (x : ℕ → Ioi (0 : ℝ)) :
    expSampleMean n x = (∑ i : Fin n, (x i).1) / (n : ℝ) := by rfl

/-- One-observation probability measure of the rate-`r` exponential model on `(0, ∞)`. -/
def expRateProb (r : ℝ) : ProbabilityMeasure (Ioi (0 : ℝ)) :=
  ⟨(expMeasure (if 0 < r then r else 1)).comap Subtype.val, by
    have hExp := isProbabilityMeasure_expMeasure (by split_ifs <;> positivity :
      0 < if 0 < r then r else 1)
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).isProbabilityMeasure_comap
      ((TauCeti.Probability.ae_pos_expMeasure _).mono fun _ h ↦ Subtype.range_coe.symm ▸ h)⟩

/-- Definitional expansion of `expRateProb`. -/
lemma expRateProb_def : expRateProb = fun r : ℝ ↦
    (⟨(expMeasure (if 0 < r then r else 1)).comap Subtype.val, by
      have hExp := isProbabilityMeasure_expMeasure (by split_ifs <;> positivity :
        0 < if 0 < r then r else 1)
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).isProbabilityMeasure_comap
        ((TauCeti.Probability.ae_pos_expMeasure _).mono fun _ h ↦
          Subtype.range_coe.symm ▸ h)⟩ : ProbabilityMeasure (Ioi (0 : ℝ))) := by rfl

/-- Underlying measure of `expRateProb r`. -/
@[simp, grind =] lemma expRateProb_toMeasure (r : ℝ) :
    (expRateProb r : Measure (Ioi (0 : ℝ))) =
      (expMeasure (if 0 < r then r else 1)).comap Subtype.val := by rfl

/-- Pushforward of `expRateProb r` along `Subtype.val` equals `expMeasure r` for `r > 0`. -/
theorem expRateProb_map_val {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    (expRateProb r : Measure (Ioi (0 : ℝ))).map Subtype.val = expMeasure r := by
  rw [expRateProb_toMeasure, ite_eq_left_iff.mpr fun h ↦ absurd (show 0 < r from hr) h,
    map_comap_subtype_coe measurableSet_Ioi]
  exact Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_pos_expMeasure r)

/-- Infinite-product path law of the rate-`r` exponential model on `ℕ → (0, ∞)`. -/
def expRatePathModel (r : ℝ) : ProbabilityMeasure (ℕ → Ioi (0 : ℝ)) :=
  ⟨Measure.infinitePi fun _ : ℕ ↦ (expRateProb r : Measure _), inferInstance⟩

/-- Definitional expansion of `expRatePathModel`. -/
lemma expRatePathModel_def : expRatePathModel = fun r : ℝ ↦
    (⟨Measure.infinitePi fun _ : ℕ ↦ (expRateProb r : Measure _), inferInstance⟩ :
      ProbabilityMeasure _) := by rfl

/-- Underlying measure of `expRatePathModel r`. -/
@[simp, grind =] lemma expRatePathModel_toMeasure (r : ℝ) :
    (expRatePathModel r : Measure (ℕ → Ioi (0 : ℝ))) =
      Measure.infinitePi fun _ : ℕ ↦ (expRateProb r : Measure (Ioi (0 : ℝ))) := by rfl

/-- One-observation rate-parameterized exponential density `L₁(x; r) = r * exp (-(r * x))`. -/
def expRateDensity (x : Ioi (0 : ℝ)) (r : ℝ) : ℝ := r * Real.exp (-(r * x.1))

/-- Definitional expansion of `expRateDensity`. -/
lemma expRateDensity_def : expRateDensity = fun (x : Ioi (0 : ℝ)) (r : ℝ) ↦
    r * Real.exp (-(r * x.1)) := by rfl

/-- Evaluation of `expRateDensity`. -/
@[simp, grind =] lemma expRateDensity_apply (x : Ioi (0 : ℝ)) (r : ℝ) :
    expRateDensity x r = r * Real.exp (-(r * x.1)) := by rfl

/-- One-observation probability measure of the scale/mean-`θ` exponential model on `(0, ∞)`. -/
def expScaleProb (θ : ℝ) : ProbabilityMeasure (Ioi (0 : ℝ)) := expRateProb θ⁻¹

/-- Definitional expansion of `expScaleProb`. -/
lemma expScaleProb_def : expScaleProb = fun θ : ℝ ↦ expRateProb θ⁻¹ := by rfl

/-- Underlying measure of `expScaleProb θ`. -/
@[simp, grind =] lemma expScaleProb_toMeasure (θ : ℝ) :
    (expScaleProb θ : Measure (Ioi (0 : ℝ))) =
      (expMeasure (if 0 < θ⁻¹ then θ⁻¹ else 1)).comap Subtype.val := by rfl

/-- Pushforward of `expScaleProb θ` along `Subtype.val` equals `expMeasure θ⁻¹` for `θ > 0`. -/
theorem expScaleProb_map_val {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    (expScaleProb θ : Measure (Ioi (0 : ℝ))).map Subtype.val = expMeasure θ⁻¹ :=
  expRateProb_map_val (inv_pos.mpr hθ)

/-- Infinite-product path law of the scale/mean-`θ` exponential model on `ℕ → (0, ∞)`. -/
def expScalePathModel (θ : ℝ) : ProbabilityMeasure (ℕ → Ioi (0 : ℝ)) :=
  ⟨Measure.infinitePi fun _ : ℕ ↦ (expScaleProb θ : Measure (Ioi (0 : ℝ))), inferInstance⟩

/-- Definitional expansion of `expScalePathModel`. -/
lemma expScalePathModel_def : expScalePathModel = fun θ : ℝ ↦
    (⟨Measure.infinitePi fun _ : ℕ ↦ (expScaleProb θ : Measure (Ioi (0 : ℝ))), inferInstance⟩ :
      ProbabilityMeasure (ℕ → Ioi (0 : ℝ))) := by rfl

/-- Underlying measure of `expScalePathModel θ`. -/
@[simp, grind =] lemma expScalePathModel_toMeasure (θ : ℝ) :
    (expScalePathModel θ : Measure (ℕ → Ioi (0 : ℝ))) =
      Measure.infinitePi fun _ : ℕ ↦ (expScaleProb θ : Measure (Ioi (0 : ℝ))) := by rfl

/-- One-observation scale-parameterized exponential density `L₁(x; θ) = θ⁻¹ * exp (-x / θ)`. -/
def expScaleDensity (x : Ioi (0 : ℝ)) (θ : ℝ) : ℝ := θ⁻¹ * Real.exp (-(x.1 / θ))

/-- Definitional expansion of `expScaleDensity`. -/
lemma expScaleDensity_def : expScaleDensity = fun (x : Ioi (0 : ℝ)) (θ : ℝ) ↦
    θ⁻¹ * Real.exp (-(x.1 / θ)) := by rfl

/-- Evaluation of `expScaleDensity`. -/
@[simp, grind =] lemma expScaleDensity_apply (x : Ioi (0 : ℝ)) (θ : ℝ) :
    expScaleDensity x θ = θ⁻¹ * Real.exp (-(x.1 / θ)) := by rfl

private lemma sigmaFinite_volume_comap_Ioi :
    SigmaFinite ((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
  refine Measure.sigmaFinite_of_countable
    (S := Set.range fun n : ℕ ↦ (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Metric.closedBall 0 n)
    (Set.countable_range _) ?_ (Set.sUnion_eq_univ_iff.mpr fun x ↦ ?_)
  · rintro _ ⟨n, rfl⟩
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ measurableSet_Ioi.subtype_image hs)
      _ (measurableSet_closedBall.preimage measurable_subtype_coe)]
    exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt
      (isCompact_closedBall (0 : ℝ) n).measure_lt_top
  · obtain ⟨n, hn⟩ := exists_nat_ge x.1
    exact ⟨_, ⟨n, rfl⟩, by simpa [abs_of_pos x.2] using hn⟩

private lemma expRateDensity_measurable (r : ℝ) :
    Measurable (fun x : Ioi (0 : ℝ) ↦ expRateDensity x r) :=
  measurable_const.mul ((measurable_const.mul measurable_subtype_coe).neg.exp)

private lemma expRateDensity_pos {x : Ioi (0 : ℝ)} {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    0 < expRateDensity x r := mul_pos hr (Real.exp_pos _)

private lemma expRateProb_eq_withDensity {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    (expRateProb r : Measure (Ioi (0 : ℝ))) =
      ((volume : Measure ℝ).comap Subtype.val).withDensity
        (fun x ↦ ENNReal.ofReal (expRateDensity x r)) := by
  refine (MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_injective ?_
  rw [expRateProb_map_val hr, TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi r]
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    withDensity_apply _ (hs.preimage measurable_subtype_coe), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage measurable_subtype_coe), ← lintegral_indicator hs]
  have hind : (fun x : Ioi (0 : ℝ) ↦
      (Subtype.val ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (expRateDensity y r)) x) =
      (s.indicator (exponentialPDF r)) ∘ Subtype.val := by
    ext x; by_cases hx : x.1 ∈ s <;>
      simp [hx, ProbabilityTheory.exponentialPDF_of_nonneg x.2.le, expRateDensity_apply]
  have hmeas_pdf : Measurable (s.indicator (exponentialPDF r)) :=
    ((measurable_exponentialPDFReal r).ennreal_ofReal).indicator hs
  rw [hind, ← map_comap_subtype_coe measurableSet_Ioi (volume : Measure ℝ),
    lintegral_map hmeas_pdf measurable_subtype_coe]; rfl

private lemma expRateProb_memLp_val {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    MemLp (fun x : Ioi (0 : ℝ) ↦ x.1) 2 (expRateProb r : Measure (Ioi (0 : ℝ))) :=
  ((expRateProb_map_val hr).symm ▸ TauCeti.Probability.memLp_id_expMeasure hr).comp_of_map
    measurable_subtype_coe.aemeasurable

private lemma expRate_moment1 {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    ∫ x : Ioi (0 : ℝ), x.1 ∂(expRateProb r : Measure (Ioi (0 : ℝ))) = r⁻¹ := by
  change ∫ x : Ioi (0 : ℝ), id (Subtype.val x) ∂(expRateProb r : Measure (Ioi (0 : ℝ))) = r⁻¹
  rw [← integral_map measurable_subtype_coe.aemeasurable continuous_id.aestronglyMeasurable,
    expRateProb_map_val hr]
  exact TauCeti.Probability.integral_id_expMeasure hr

private lemma expRate_moment2 {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    ∫ x : Ioi (0 : ℝ), x.1 ^ 2 ∂(expRateProb r : Measure (Ioi (0 : ℝ))) = 2 / r ^ 2 := by
  rw [← integral_map (f := fun y : ℝ ↦ y ^ 2) measurable_subtype_coe.aemeasurable
    (continuous_pow 2).aestronglyMeasurable, expRateProb_map_val hr,
    TauCeti.Probability.integral_sq_expMeasure hr]

private lemma expRate_density_hasDerivAt (x : Ioi (0 : ℝ)) {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    HasDerivAt (expRateDensity x) ((1 / r - x.1) * expRateDensity x r) r := by
  rw [expRateDensity_def]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * x.1))) (-x.1 * Real.exp (-(r * x.1))) r :=
    (((hasDerivAt_id' r).mul_const x.1).neg.exp).congr_deriv (by simp; ring)
  refine ((hasDerivAt_id' r).mul hexp).congr_deriv ?_; field_simp [hr.ne']; ring

private lemma expScale_density_hasDerivAt (x : Ioi (0 : ℝ)) {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    HasDerivAt (expScaleDensity x) ((x.1 / θ ^ 2 - θ⁻¹) * expScaleDensity x θ) θ := by
  rw [expScaleDensity_def]
  have hinv := hasDerivAt_inv hθ.ne'
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(x.1 / t)))
      (x.1 / θ ^ 2 * Real.exp (-(x.1 / θ))) θ :=
    ((hinv.const_mul (-x.1)).congr_of_eventuallyEq (.of_forall fun t ↦ by
      dsimp; rw [div_eq_mul_inv]; ring)).exp.congr_deriv (by field_simp [hθ.ne'])
  exact (hinv.mul hexp).congr_deriv (by field_simp [hθ.ne']; ring)

/-- One-observation scale exponential model forms an exponential family on `(0, ∞)`. -/
theorem isExponentialModel_expScale_one :
    IsExponentialModel expScaleDensity (fun x : Ioi (0 : ℝ) ↦ x.1) (Ioi (0 : ℝ)) := by
  rw [isExponentialModel_iff]
  refine ⟨fun _ ↦ 1, fun θ ↦ θ⁻¹, fun θ ↦ -θ⁻¹, measurable_const,
    (differentiableOn_id.inv fun _ (h : _ ∈ Ioi (0 : ℝ)) ↦ h.ne').neg, fun x θ _ ↦ ?_⟩
  rw [expScaleDensity_apply, one_mul, div_eq_inv_mul, neg_mul]

/-- The `n`-sample scale exponential model (`1 ≤ n`) is an exponential model for
`expSampleMeanFin n`. -/
theorem isExponentialModel_expScale {n : ℕ} (hn : 1 ≤ n) :
    IsExponentialModel (fun (x : Fin n → Ioi (0 : ℝ)) t ↦ ∏ i : Fin n, expScaleDensity (x i) t)
      (expSampleMeanFin n) (Ioi (0 : ℝ)) := by
  simpa only [expSampleMeanFin_def] using
    iid_sampleMean_isExponentialModel hn isExponentialModel_expScale_one

/-- One-observation rate exponential model forms an exponential family on `(0, ∞)`. -/
theorem isExponentialModel_expRate_one :
    IsExponentialModel expRateDensity (fun x : Ioi (0 : ℝ) ↦ x.1) (Ioi (0 : ℝ)) := by
  rw [isExponentialModel_iff]
  refine ⟨fun _ ↦ 1, id, fun r ↦ -r, measurable_const, differentiableOn_id.neg, fun x r _ ↦ ?_⟩
  rw [expRateDensity_apply, one_mul, id_eq, neg_mul, mul_comm r x.1]

/-- The `n`-sample rate exponential model (`1 ≤ n`) is an exponential model for
`expSampleMeanFin n`. -/
theorem isExponentialModel_expRate {n : ℕ} (hn : 1 ≤ n) :
    IsExponentialModel (fun (x : Fin n → Ioi (0 : ℝ)) t ↦ ∏ i : Fin n, expRateDensity (x i) t)
      (expSampleMeanFin n) (Ioi (0 : ℝ)) := by
  simpa only [expSampleMeanFin_def] using
    iid_sampleMean_isExponentialModel hn isExponentialModel_expRate_one

private lemma expScale_bundle :
    (∀ n, 1 ≤ n → ∀ θ ∈ Ioi (0 : ℝ),
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).comap Subtype.val)
        (fun x t ↦ ∏ i : Fin n, expScaleDensity (x i) t)
        ((expScalePathModel θ : Measure (ℕ → Ioi (0 : ℝ))).map (fun x (i : Fin n) ↦ x i))
        id (fun x ↦ (∑ i : Fin n, (x i).1) / (n : ℝ)) θ) ∧
      IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist expScalePathModel
        expSampleMean (Ioi (0 : ℝ)) ∧
      IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist expScalePathModel
        expSampleMean (Ioi (0 : ℝ)) ∧
      (∀ θ ∈ Ioi (0 : ℝ), fisherInfoParam ((volume : Measure ℝ).comap Subtype.val)
          expScaleDensity θ = 1 / θ ^ 2 ∧
        ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).comap Subtype.val)
          (fun x t ↦ ∏ i : Fin n, expScaleDensity (x i) t) θ = (n : ℝ) * (1 / θ ^ 2)) := by
  let _ := sigmaFinite_volume_comap_Ioi
  refine iid_sampleMean_bundle (P₁ := expScaleProb) (P := expScalePathModel)
    (L₁ := expScaleDensity) (val := fun y ↦ y.1) (T := id)
    (c₁ := fun t ↦ (t ^ 2)⁻¹) (c₀ := fun t ↦ -t⁻¹) (m₁ := id) (m₂ := fun t ↦ 2 * t ^ 2)
    (I₁ := fun t ↦ 1 / t ^ 2) isOpen_Ioi ordConnected_Ioi (fun _ _ ↦ rfl)
    (fun t _ ↦ by
      simp_rw [expScaleDensity_apply]
      exact measurable_const.mul ((measurable_subtype_coe.div_const t).neg.exp))
    (fun _ t ht ↦ by rw [expScaleDensity_apply]; exact mul_pos (inv_pos.mpr ht) (Real.exp_pos _))
    (fun x ↦ by
      rw [expScaleDensity_def]; simp_rw [div_eq_mul_inv]
      have hinv : ContDiffOn ℝ 1 Inv.inv (Ioi (0 : ℝ)) :=
        (contDiffOn_inv ℝ).mono fun _ (h : _ ∈ Ioi (0 : ℝ)) ↦ h.ne'
      exact hinv.mul (contDiffOn_const.mul hinv).neg.exp)
    (fun t ht ↦ by
      change (expRateProb t⁻¹ : Measure (Ioi (0 : ℝ))) = _
      rw [expRateProb_eq_withDensity (inv_pos.mpr ht)]
      exact withDensity_congr_ae (.of_forall fun x ↦ by
        simp only [expRateDensity_apply, expScaleDensity_apply, div_eq_inv_mul]))
    contDiff_id.contDiffOn (fun _ _ ↦ by rw [deriv_id]; exact one_ne_zero)
    measurable_subtype_coe continuous_subtype_val
    (fun _ ht ↦ expRateProb_memLp_val (inv_pos.mpr ht))
    (fun t ht ↦ (expRate_moment1 (inv_pos.mpr ht)).trans (inv_inv t))
    (fun t ht ↦ (expRate_moment2 (inv_pos.mpr ht)).trans (by rw [inv_pow, div_inv_eq_mul]))
    (fun _ _ ↦ rfl) (fun θ hθ x ↦ by
      have hpos : 0 < expScaleDensity x θ := mul_pos (inv_pos.mpr hθ) (Real.exp_pos _)
      rw [((expScale_density_hasDerivAt x hθ).log hpos.ne').deriv, mul_div_cancel_right₀ _ hpos.ne']
      field_simp [hθ.ne']; ring)
    (fun θ hθ ↦ by simp only [id_eq]; field_simp [hθ.ne']; ring)
    (fun θ hθ ↦ by simp only [id_eq, deriv_id]; field_simp [hθ.ne']; ring)
    (fun θ hθ ↦ by simp only [id_eq]; field_simp [hθ.ne']; ring)
    (fun _ hθ ↦ div_pos one_pos (sq_pos_of_pos hθ)) (fun _ _ _ ↦ rfl)
    isExponentialModel_expScale_one

private lemma expRate_bundle :
    (∀ n, 1 ≤ n → ∀ r ∈ Ioi (0 : ℝ),
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).comap Subtype.val)
        (fun x t ↦ ∏ i : Fin n, expRateDensity (x i) t)
        ((expRatePathModel r : Measure (ℕ → Ioi (0 : ℝ))).map (fun x (i : Fin n) ↦ x i))
        (fun t : ℝ ↦ t⁻¹) (fun x ↦ (∑ i : Fin n, (x i).1) / (n : ℝ)) r) ∧
      IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist expRatePathModel
        expSampleMean (Ioi (0 : ℝ)) ∧
      IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist expRatePathModel
        expSampleMean (Ioi (0 : ℝ)) ∧
      (∀ r ∈ Ioi (0 : ℝ), fisherInfoParam ((volume : Measure ℝ).comap Subtype.val)
          expRateDensity r = 1 / r ^ 2 ∧
        ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).comap Subtype.val)
          (fun x t ↦ ∏ i : Fin n, expRateDensity (x i) t) r = (n : ℝ) * (1 / r ^ 2)) := by
  let _ := sigmaFinite_volume_comap_Ioi
  refine iid_sampleMean_bundle (P₁ := expRateProb) (P := expRatePathModel)
    (L₁ := expRateDensity) (val := fun y ↦ y.1) (T := fun t : ℝ ↦ t⁻¹)
    (c₁ := fun _ ↦ -1) (c₀ := Inv.inv) (m₁ := Inv.inv) (m₂ := fun r ↦ 2 / r ^ 2)
    (I₁ := fun r ↦ 1 / r ^ 2) isOpen_Ioi ordConnected_Ioi (fun _ _ ↦ rfl)
    (fun t _ ↦ expRateDensity_measurable t) (fun _ _ ht ↦ expRateDensity_pos ht)
    (fun x ↦ by rw [expRateDensity_def]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffOn)
    (fun _ ht ↦ expRateProb_eq_withDensity ht) ((contDiffOn_inv ℝ).mono fun _ h ↦ h.ne')
    (fun r hr ↦ by rw [(hasDerivAt_inv hr.ne').deriv]; simp [hr.ne'])
    measurable_subtype_coe continuous_subtype_val (fun _ ht ↦ expRateProb_memLp_val ht)
    (fun _ hr ↦ expRate_moment1 hr) (fun _ hr ↦ expRate_moment2 hr) (fun _ _ ↦ rfl)
    (fun r hr x ↦ by
      rw [((expRate_density_hasDerivAt x hr).log (expRateDensity_pos hr).ne').deriv,
        mul_div_cancel_right₀ _ (expRateDensity_pos hr).ne', one_div]; ring)
    (fun _ _ ↦ by ring)
    (fun r hr ↦ by rw [(hasDerivAt_inv hr.ne').deriv]; field_simp [hr.ne']; ring)
    (fun r hr ↦ by field_simp [hr.ne']; ring) (fun _ hr ↦ div_pos one_pos (sq_pos_of_pos hr))
    (fun _ _ _ ↦ rfl) isExponentialModel_expRate_one

/-- Exact Fisher information formulas for the i.i.d. scale exponential model on `(0, ∞)`. -/
theorem fisherInfoParam_expScale {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    fisherInfoParam ((volume : Measure ℝ).comap Subtype.val) expScaleDensity θ = 1 / θ ^ 2 ∧
      ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).comap Subtype.val)
        (fun x t ↦ ∏ i : Fin n, expScaleDensity (x i) t) θ = (n : ℝ) / θ ^ 2 :=
  ⟨(expScale_bundle.2.2.2 θ hθ).1,
    fun n ↦ by rw [(expScale_bundle.2.2.2 θ hθ).2 n, mul_one_div]⟩

/-- The scale-exponential MLE (sample mean) is Cramér–Rao efficient for `T = id` on `(0, ∞)`. -/
theorem isCramerRaoEfficient_expScale :
    ∀ n, 1 ≤ n → ∀ θ ∈ Ioi (0 : ℝ),
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).comap Subtype.val)
        (fun x t ↦ ∏ i : Fin n, expScaleDensity (x i) t)
        ((expScalePathModel θ : Measure (ℕ → Ioi (0 : ℝ))).map (fun x (i : Fin n) ↦ x i))
        id (expSampleMeanFin n) θ := by
  simpa only [expSampleMeanFin_def] using expScale_bundle.1

/-- Finite-sample `(dist, prohorovDist)`-robustness of the scale exponential MLE (Example 3.14). -/
theorem finiteSampleRobust_expScale_mle :
    IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist expScalePathModel
      expSampleMean (Ioi (0 : ℝ)) := expScale_bundle.2.2.1

/-- Qualitative `(dist, prohorovDist)`-robustness of the scale exponential MLE (Example 3.17). -/
theorem qualitativelyRobust_expScale_mle :
    IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist expScalePathModel
      expSampleMean (Ioi (0 : ℝ)) := expScale_bundle.2.1

/-- Asymptotic `(dist, prohorovDist)`-robustness of the scale exponential MLE (Example 3.17). -/
theorem asymptoticallyRobust_expScale_mle :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ) prohorovDist expScalePathModel
      expSampleMean (Ioi (0 : ℝ)) :=
  (isQualitativelyRobust_iff_asymptotic_and_finiteSample.mp expScale_bundle.2.1).1

/-- Exact Fisher information formulas for the i.i.d. rate exponential model on `(0, ∞)`. -/
theorem fisherInfoParam_expRate {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    fisherInfoParam ((volume : Measure ℝ).comap Subtype.val) expRateDensity r = 1 / r ^ 2 ∧
      ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).comap Subtype.val)
        (fun x t ↦ ∏ i : Fin n, expRateDensity (x i) t) r = (n : ℝ) / r ^ 2 :=
  ⟨(expRate_bundle.2.2.2 r hr).1, fun n ↦ by rw [(expRate_bundle.2.2.2 r hr).2 n, mul_one_div]⟩

/-- The sample mean is Cramér–Rao efficient for `T(r) = r⁻¹` in the rate exponential model. -/
theorem isCramerRaoEfficient_expRate_inv :
    ∀ n, 1 ≤ n → ∀ r ∈ Ioi (0 : ℝ),
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).comap Subtype.val)
        (fun x t ↦ ∏ i : Fin n, expRateDensity (x i) t)
        ((expRatePathModel r : Measure (ℕ → Ioi (0 : ℝ))).map (fun x (i : Fin n) ↦ x i))
        (fun t : ℝ ↦ t⁻¹) (expSampleMeanFin n) r := by
  simpa only [expSampleMeanFin_def] using expRate_bundle.1

/-- Finite-sample `(dist, prohorovDist)`-robustness of the sample mean in the rate exponential
model. -/
theorem finiteSampleRobust_expRate_sampleMean :
    IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist expRatePathModel
      expSampleMean (Ioi (0 : ℝ)) := expRate_bundle.2.2.1

/-- Qualitative `(dist, prohorovDist)`-robustness of the sample mean in the rate exponential
model. -/
theorem qualitativelyRobust_expRate_sampleMean :
    IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist expRatePathModel
      expSampleMean (Ioi (0 : ℝ)) := expRate_bundle.2.1

/-- Asymptotic `(dist, prohorovDist)`-robustness of the sample mean in the rate exponential
model. -/
theorem asymptoticallyRobust_expRate_sampleMean :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ) prohorovDist expRatePathModel
      expSampleMean (Ioi (0 : ℝ)) :=
  (isQualitativelyRobust_iff_asymptotic_and_finiteSample.mp expRate_bundle.2.1).1

/-! ### Section 5: Example 4 — Gaussian location model `N(θ, v)` on `Θ₀ = ℝ` -/

/-- One-observation probability measure `N(θ, v)` on `ℝ`. -/
def gaussianLocationProb (v : ℝ≥0) (θ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨ProbabilityTheory.gaussianReal θ v, inferInstance⟩

/-- Definitional expansion of `gaussianLocationProb`. -/
lemma gaussianLocationProb_def : gaussianLocationProb = fun (v : ℝ≥0) (θ : ℝ) ↦
    (⟨ProbabilityTheory.gaussianReal θ v, inferInstance⟩ : ProbabilityMeasure ℝ) := by rfl

/-- Underlying measure of `gaussianLocationProb v θ`. -/
@[simp, grind =] lemma gaussianLocationProb_toMeasure (v : ℝ≥0) (θ : ℝ) :
    (gaussianLocationProb v θ : Measure ℝ) = ProbabilityTheory.gaussianReal θ v := by rfl

/-- Infinite-product path law `N(θ, v)^{⊗ ℕ}` on `ℕ → ℝ`. -/
def gaussianLocationModel (v : ℝ≥0) (θ : ℝ) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨Measure.infinitePi fun _ : ℕ ↦ (gaussianLocationProb v θ : Measure ℝ), inferInstance⟩

/-- Definitional expansion of `gaussianLocationModel`. -/
lemma gaussianLocationModel_def : gaussianLocationModel = fun (v : ℝ≥0) (θ : ℝ) ↦
    (⟨Measure.infinitePi fun _ : ℕ ↦ (gaussianLocationProb v θ : Measure ℝ), inferInstance⟩ :
      ProbabilityMeasure _) := by rfl

/-- Underlying measure of `gaussianLocationModel v θ`. -/
@[simp, grind =] lemma gaussianLocationModel_toMeasure (v : ℝ≥0) (θ : ℝ) :
    (gaussianLocationModel v θ : Measure (ℕ → ℝ)) =
      Measure.infinitePi fun _ : ℕ ↦ (gaussianLocationProb v θ : Measure ℝ) := by rfl

/-- At unit variance `v = 1`, `gaussianLocationModel 1` coincides with
`ProbabilityTheory.gaussianLocationPathModel`. -/
theorem gaussianLocationModel_one_eq :
    gaussianLocationModel 1 = ProbabilityTheory.gaussianLocationPathModel := by
  funext θ; ext1
  rw [gaussianLocationModel_toMeasure, ProbabilityTheory.gaussianLocationPathModel_toMeasure]; rfl

/-- One-observation Lebesgue density `L₁(x; θ) = gaussianPDFReal θ v x` of `N(θ, v)`. -/
def gaussianDensity (v : ℝ≥0) (x θ : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal θ v x

/-- Definitional expansion of `gaussianDensity`. -/
lemma gaussianDensity_def :
    gaussianDensity = fun (v : ℝ≥0) (x θ : ℝ) ↦ ProbabilityTheory.gaussianPDFReal θ v x := by rfl

/-- Evaluation of `gaussianDensity`. -/
@[simp, grind =] lemma gaussianDensity_apply (v : ℝ≥0) (x θ : ℝ) :
    gaussianDensity v x θ = ProbabilityTheory.gaussianPDFReal θ v x := by rfl

/-- Finite-sample Gaussian MLE (sample mean of the first `n` observations). -/
def gaussianSampleMeanFin (n : ℕ) (x : Fin n → ℝ) : ℝ := (∑ i : Fin n, x i) / (n : ℝ)

/-- Definitional expansion of `gaussianSampleMeanFin`. -/
lemma gaussianSampleMeanFin_def :
    gaussianSampleMeanFin = fun (n : ℕ) (x : Fin n → ℝ) ↦ (∑ i : Fin n, x i) / (n : ℝ) := by rfl

/-- Evaluation of `gaussianSampleMeanFin`. -/
@[simp, grind =] lemma gaussianSampleMeanFin_apply (n : ℕ) (x : Fin n → ℝ) :
    gaussianSampleMeanFin n x = (∑ i : Fin n, x i) / (n : ℝ) := by rfl

/-- One-observation Gaussian location model `N(θ, v)` forms an exponential family on `ℝ`. -/
theorem isExponentialModel_gaussian_one {v : ℝ≥0} (hv : v ≠ 0) :
    IsExponentialModel (gaussianDensity v) id Set.univ := by
  rw [isExponentialModel_iff]
  refine ⟨fun x ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ))),
    fun θ ↦ Real.exp (-θ ^ 2 / (2 * (v : ℝ))), fun θ ↦ θ / (v : ℝ),
    by fun_prop, differentiableOn_id.div_const _, fun x θ _ ↦ ?_⟩
  rw [gaussianDensity_apply, ProbabilityTheory.gaussianPDFReal]
  simp_rw [mul_assoc, ← Real.exp_add]
  congr 2; simp only [id_eq]; field_simp [NNReal.coe_ne_zero.mpr hv]; ring

/-- The `n`-sample Gaussian location model (`1 ≤ n`) is an exponential model for
`gaussianSampleMeanFin n`. -/
theorem isExponentialModel_gaussian {v : ℝ≥0} (hv : v ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    IsExponentialModel (fun (x : Fin n → ℝ) t ↦ ∏ i : Fin n, gaussianDensity v (x i) t)
      (gaussianSampleMeanFin n) Set.univ := by
  simpa only [gaussianSampleMeanFin_def, id_eq] using
    iid_sampleMean_isExponentialModel hn (isExponentialModel_gaussian_one hv)

private lemma gaussian_bundle {v : ℝ≥0} (hv : v ≠ 0) :
    (∀ n, 1 ≤ n → ∀ θ ∈ (Set.univ : Set ℝ),
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ volume)
        (fun x t ↦ ∏ i : Fin n, gaussianDensity v (x i) t)
        ((gaussianLocationModel v θ : Measure (ℕ → ℝ)).map (fun x (i : Fin n) ↦ x i))
        id (fun x ↦ (∑ i : Fin n, x i) / (n : ℝ)) θ) ∧
      IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist (gaussianLocationModel v)
        ProbabilityTheory.realPathSampleMean Set.univ ∧
      IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist (gaussianLocationModel v)
        ProbabilityTheory.realPathSampleMean Set.univ ∧
      (∀ θ ∈ (Set.univ : Set ℝ), fisherInfoParam volume (gaussianDensity v) θ = 1 / (v : ℝ) ∧
        ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ volume)
          (fun x t ↦ ∏ i : Fin n, gaussianDensity v (x i) t) θ = (n : ℝ) * (1 / (v : ℝ))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hv' : (v : ℝ) ≠ 0 := hvpos.ne'
  exact iid_sampleMean_bundle (P₁ := gaussianLocationProb v) (P := gaussianLocationModel v)
    (L₁ := gaussianDensity v) (val := id) (T := id)
    (c₁ := fun _ ↦ (v : ℝ)⁻¹) (c₀ := fun θ ↦ -θ / (v : ℝ)) (m₁ := id)
    (m₂ := fun θ ↦ (v : ℝ) + θ ^ 2) (I₁ := fun _ ↦ 1 / (v : ℝ))
    isOpen_univ ordConnected_univ (fun _ _ ↦ rfl)
    (fun t _ ↦ ProbabilityTheory.measurable_gaussianPDFReal t v)
    (fun x t _ ↦ ProbabilityTheory.gaussianPDFReal_pos t v x hv)
    (fun x ↦ by
      rw [gaussianDensity_def]; simp_rw [ProbabilityTheory.gaussianPDFReal_def]
      exact (by fun_prop : ContDiff ℝ 1 _).contDiffOn)
    (fun t _ ↦ by
      rw [gaussianLocationProb_toMeasure, ProbabilityTheory.gaussianReal_of_var_ne_zero t hv]; rfl)
    contDiff_id.contDiffOn (fun _ _ ↦ by rw [deriv_id]; exact one_ne_zero)
    measurable_id continuous_id (fun _ _ ↦ ProbabilityTheory.memLp_id_gaussianReal 2)
    (fun t _ ↦ ProbabilityTheory.integral_id_gaussianReal)
    (fun t _ ↦ TauCeti.Probability.integral_sq_gaussianReal t v) (fun _ _ ↦ rfl)
    (fun θ _ x ↦ by
      have hd := TauCeti.Probability.hasDerivAt_gaussianPDFRealEReal v (x : EReal) θ
      simp only [TauCeti.Probability.gaussianPDFRealEReal_coe, EReal.toReal_coe] at hd
      have hpos := ProbabilityTheory.gaussianPDFReal_pos θ v x hv
      simp_rw [gaussianDensity_apply]
      rw [(hd.log hpos.ne').deriv]; simp only [id_eq]; field_simp [hv', hpos.ne']; ring)
    (fun θ _ ↦ by simp only [id_eq]; field_simp [hv']; ring)
    (fun θ _ ↦ by simp only [id_eq, deriv_id]; field_simp [hv']; ring)
    (fun θ _ ↦ by simp only [id_eq]; field_simp [hv']; ring)
    (fun _ _ ↦ div_pos one_pos hvpos) (fun n _ x ↦ ProbabilityTheory.realPathSampleMean_apply n x)
    (isExponentialModel_gaussian_one hv)

/-- Exact Fisher information formulas for the i.i.d. Gaussian location model `N(θ, v)`:
`I₁(θ) = 1 / v` and `I_n(θ) = n / v`. -/
theorem fisherInfoParam_gaussian {v : ℝ≥0} (hv : v ≠ 0) (θ : ℝ) :
    fisherInfoParam volume (gaussianDensity v) θ = 1 / (v : ℝ) ∧
      ∀ n : ℕ, fisherInfoParam (Measure.pi fun _ : Fin n ↦ volume)
        (fun x t ↦ ∏ i : Fin n, gaussianDensity v (x i) t) θ = (n : ℝ) / (v : ℝ) :=
  ⟨((gaussian_bundle hv).2.2.2 θ (mem_univ θ)).1,
    fun n ↦ by rw [((gaussian_bundle hv).2.2.2 θ (mem_univ θ)).2 n, mul_one_div]⟩

/-- The Gaussian MLE (sample mean) is Cramér–Rao efficient for `T = id` on `ℝ`. -/
theorem isCramerRaoEfficient_gaussian {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ n, 1 ≤ n → ∀ θ : ℝ,
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ volume)
        (fun x t ↦ ∏ i : Fin n, gaussianDensity v (x i) t)
        ((gaussianLocationModel v θ : Measure (ℕ → ℝ)).map (fun x (i : Fin n) ↦ x i))
        id (gaussianSampleMeanFin n) θ := fun n hn θ ↦ by
  simpa only [gaussianSampleMeanFin_def, id_eq] using (gaussian_bundle hv).1 n hn θ (mem_univ θ)

/-- Finite-sample `(dist, prohorovDist)`-robustness of the Gaussian location MLE (Example 3.14). -/
theorem finiteSampleRobust_gaussian_mle {v : ℝ≥0} (hv : v ≠ 0) :
    IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist (gaussianLocationModel v)
      ProbabilityTheory.realPathSampleMean Set.univ := (gaussian_bundle hv).2.2.1

/-- Qualitative `(dist, prohorovDist)`-robustness of the Gaussian location MLE (Example 3.17). -/
theorem qualitativelyRobust_gaussian_mle {v : ℝ≥0} (hv : v ≠ 0) :
    IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist (gaussianLocationModel v)
      ProbabilityTheory.realPathSampleMean Set.univ := (gaussian_bundle hv).2.1

/-- Asymptotic `(dist, prohorovDist)`-robustness of the Gaussian location MLE (Example 3.17). -/
theorem asymptoticallyRobust_gaussian_mle {v : ℝ≥0} (hv : v ≠ 0) :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ) prohorovDist (gaussianLocationModel v)
      ProbabilityTheory.realPathSampleMean Set.univ :=
  (isQualitativelyRobust_iff_asymptotic_and_finiteSample.mp (gaussian_bundle hv).2.1).1

end Papers.arxiv_1406_7711
