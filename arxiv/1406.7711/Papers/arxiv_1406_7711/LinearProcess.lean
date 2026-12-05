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

public import Papers.arxiv_1406_7711.Criteria
public import PaperLib.MeasureTheory.Measure.PsiWeak
public import PaperLib.MeasureTheory.Measure.PsiWeakCompactness
public import PaperLib.Topology.MetricSpace.Equivalence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Measure.ProductKernel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Semiparametric Linear Process Model, Stationary AR(1) Representation, and Moments

This module formalizes the model setup, estimator definitions, stationary AR(1) recursion and
uniqueness remark, and second-order autocovariance identities of Subsection 3.3
(`main.tex` L812–848) of Henryk Zähle, *"A definition of qualitative robustness for general point
estimators, and examples"* (`arXiv:1406.7711v1`).

## Main declarations

- `meanZeroSecondMomentProbSet`, `yuleWalkerParamSet`, `yuleWalkerTarget`, `yuleWalkerNoiseSet`,
  `yuleWalkerDist`, `metrizesTopology_yuleWalkerDist`.
- `noiseSpaceProj`, `noiseMeasure`, `linearProcessCoord`, `linearProcessPath`, `linearProcessLaw`.
- `yuleWalkerEstFin`, `yuleWalkerEst`, `measurable_yuleWalkerEstFin`, `measurable_yuleWalkerEst`,
  `continuousOn_yuleWalkerEstFin_ne_zero`.
- `linearProcessLaw_shift_eq`, `ae_summable_linearProcessCoord`, `ae_linearProcessCoord_succ_eq`,
  `ae_eq_linearProcessCoord_of_arOne_recursion`.
- `memLp_two_coord_linearProcessLaw`, `integral_coord_linearProcessLaw_eq_zero`,
  `integral_mul_coord_linearProcessLaw`, `integral_sq_coord_linearProcessLaw_pos`,
  `autocov_ratio_linearProcessLaw`.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v1`, Subsection 3.3):
- Eq. (24) and Remark 3.18 (L815–837): `linearProcessCoord`, `linearProcessPath`,
  `linearProcessLaw`, `ae_linearProcessCoord_succ_eq`,
  `ae_eq_linearProcessCoord_of_arOne_recursion`, `autocov_ratio_linearProcessLaw`.
- Eq. (25) and model setup (L823–848): `meanZeroSecondMomentProbSet`,
  `yuleWalkerParamSet`, `yuleWalkerDist`, `yuleWalkerEstFin`, `yuleWalkerEst`.

## Formalization Notes

- Codomain of `\widehat T_n` (L843): `yuleWalkerEstFin` and `yuleWalkerEst` take values in `ℝ`
  rather than `(-1, 1)` because sample realizations can exceed `1` in magnitude (e.g.
  `yuleWalkerEstFin 3 ![1, 3 / 2, 1] = 18 / 17 > 1`; see `Errata.lean`).
- At `n = 1` (Eq. (25), L824–830): the `(n - 1)⁻¹` factor in the lag-1 sum evaluates to `0` on `ℝ`,
  making `yuleWalkerEstFin 1` identically `0` and continuous everywhere.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

/-! ### 1. Semiparametric Model, Linear Process, and Yule–Walker Estimator -/

/-- The set `ℳ₁^{0,2}(ℝ)` of Borel probability measures on `ℝ` with finite, strictly positive
second moment and zero mean. -/
def meanZeroSecondMomentProbSet : Set (ProbabilityMeasure ℝ) :=
  {μ : ProbabilityMeasure ℝ | Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) ∧
    ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ 0 < ∫ x, x ^ 2 ∂(μ : Measure ℝ)}

/-- Definitional expansion of `meanZeroSecondMomentProbSet`. -/
lemma meanZeroSecondMomentProbSet_def :
    meanZeroSecondMomentProbSet =
      {μ : ProbabilityMeasure ℝ | Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) ∧
        ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ 0 < ∫ x, x ^ 2 ∂(μ : Measure ℝ)} := by
  rfl

/-- Membership characterization for `meanZeroSecondMomentProbSet`. -/
@[simp, grind =]
theorem mem_meanZeroSecondMomentProbSet_iff {μ : ProbabilityMeasure ℝ} :
    μ ∈ meanZeroSecondMomentProbSet ↔
      Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) ∧
        ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ 0 < ∫ x, x ^ 2 ∂(μ : Measure ℝ) := by
  rfl

/-- Explicit formula `psiPow 1 x = 1 + |x|` on `ℝ`. -/
lemma psiPow_one_eq (x : ℝ) : psiPow 1 x = 1 + |x| := by
  simp [psiPow_apply, Real.norm_eq_abs]

/-- Explicit formula `psiPow 2 x = (1 + |x|) ^ 2` on `ℝ`. -/
lemma psiPow_two_eq (x : ℝ) : psiPow 2 x = (1 + |x|) ^ 2 := by
  rw [psiPow_apply, Real.norm_eq_abs, Real.rpow_two]

/-- Pointwise bound `x ^ 2 ≤ psiPow 2 x` on `ℝ`. -/
lemma sq_le_psiPow_two (x : ℝ) : x ^ 2 ≤ psiPow 2 x := by
  rw [psiPow_two_eq]
  nlinarith [abs_nonneg x, sq_abs x]

/-- Pointwise bound `|x| ≤ psiPow 1 x` on `ℝ`. -/
lemma abs_le_psiPow_one (x : ℝ) : |x| ≤ psiPow 1 x := by
  rw [psiPow_one_eq]
  linarith [abs_nonneg x]

/-- Pointwise bound `psiPow 2 x ≤ 2 + 2 * x ^ 2` on `ℝ`. -/
lemma psiPow_two_le_two_add_two_sq (x : ℝ) : psiPow 2 x ≤ 2 + 2 * x ^ 2 := by
  rw [psiPow_two_eq]
  have h : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg (|x| - 1)
  nlinarith [sq_abs x]

/-- Finite second moment of a probability measure on `ℝ` implies finite first absolute moment. -/
lemma integrable_abs_of_integrable_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) : Integrable (fun x : ℝ ↦ |x|) μ := by
  refine ((integrable_const (1 : ℝ)).add h2).mono'
    continuous_abs.measurable.aestronglyMeasurable ?_
  exact .of_forall fun x ↦ by
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) : Integrable (fun x : ℝ ↦ x) μ :=
  (integrable_abs_of_integrable_sq h2).mono' measurable_id.aestronglyMeasurable
    (.of_forall fun x ↦ by simp [Real.norm_eq_abs])

/-- Every measure in `meanZeroSecondMomentProbSet` integrates the quadratic gauge `psiPow 2`. -/
theorem meanZeroSecondMomentProbSet_subset_psiProbSet_two :
    meanZeroSecondMomentProbSet ⊆ psiProbSet (psiPow 2) := by
  intro μ hμ
  rw [mem_psiProbSet_iff]
  refine ((integrable_const (2 : ℝ)).add (hμ.1.const_mul 2)).mono'
    (continuous_psiPow 2).measurable.aestronglyMeasurable ?_
  exact .of_forall fun x ↦ by
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_pos (psiPow_pos 2 x)]
    exact psiPow_two_le_two_add_two_sq x

/-- Every measure in `meanZeroSecondMomentProbSet` integrates the linear gauge `psiPow 1`. -/
theorem meanZeroSecondMomentProbSet_subset_psiProbSet_one :
    meanZeroSecondMomentProbSet ⊆ psiProbSet (psiPow 1) :=
  meanZeroSecondMomentProbSet_subset_psiProbSet_two.trans <|
    psiProbSet_mono (continuous_psiPow 1).measurable
      (fun x ↦ (psiPow_pos 1 x).le) (psiPow_mono_exponent one_le_two)

/-- The semiparametric parameter set `Θ = (-1, 1) × ℳ₁^{0,2}(ℝ)`. -/
def yuleWalkerParamSet : Set (ℝ × ProbabilityMeasure ℝ) :=
  Set.Ioo (-1 : ℝ) 1 ×ˢ meanZeroSecondMomentProbSet

/-- Definitional expansion of `yuleWalkerParamSet`. -/
lemma yuleWalkerParamSet_def :
    yuleWalkerParamSet = Set.Ioo (-1 : ℝ) 1 ×ˢ meanZeroSecondMomentProbSet := by
  rfl

/-- Membership characterization for `yuleWalkerParamSet`. -/
@[simp, grind =]
theorem mem_yuleWalkerParamSet_iff {p : ℝ × ProbabilityMeasure ℝ} :
    p ∈ yuleWalkerParamSet ↔
      p.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.2 ∈ meanZeroSecondMomentProbSet := by
  rfl

/-- Every parameter `p ∈ yuleWalkerParamSet` satisfies `|p.1| < 1`. -/
lemma abs_fst_lt_one_of_mem_yuleWalkerParamSet {p : ℝ × ProbabilityMeasure ℝ}
    (hp : p ∈ yuleWalkerParamSet) : |p.1| < 1 :=
  abs_lt.mpr hp.1

/-- Target functional `T(a, μ) = a` for the linear process model. -/
def yuleWalkerTarget (p : ℝ × ProbabilityMeasure ℝ) : ℝ := p.1

/-- Definitional expansion of `yuleWalkerTarget`. -/
lemma yuleWalkerTarget_def : yuleWalkerTarget = Prod.fst := by
  rfl

@[simp]
lemma yuleWalkerTarget_apply (p : ℝ × ProbabilityMeasure ℝ) : yuleWalkerTarget p = p.1 := by
  rfl

/-- Marginal noise set `ℳ₀ = {μ | ∃ a, (a, μ) ∈ Θ₀}` associated with `Θ₀`. -/
def yuleWalkerNoiseSet (Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)) : Set (ProbabilityMeasure ℝ) :=
  Prod.snd '' Θ₀

/-- Definitional expansion of `yuleWalkerNoiseSet`. -/
lemma yuleWalkerNoiseSet_def (Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)) :
    yuleWalkerNoiseSet Θ₀ = Prod.snd '' Θ₀ := by
  rfl

/-- Membership characterization for `yuleWalkerNoiseSet`. -/
@[simp, grind =]
theorem mem_yuleWalkerNoiseSet_iff {Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)}
    {μ : ProbabilityMeasure ℝ} :
    μ ∈ yuleWalkerNoiseSet Θ₀ ↔ ∃ a : ℝ, (a, μ) ∈ Θ₀ := by
  simp [yuleWalkerNoiseSet_def]

/-- Product sup-metric `d_Θ((a₁, μ₁), (a₂, μ₂)) = max |a₁ - a₂| (d_{0,2}(μ₁, μ₂))` on the
linear process parameter space. -/
def yuleWalkerDist (d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ)
    (p₁ p₂ : ℝ × ProbabilityMeasure ℝ) : ℝ :=
  max |p₁.1 - p₂.1| (d02 p₁.2 p₂.2)

/-- Definitional expansion of `yuleWalkerDist`. -/
lemma yuleWalkerDist_def (d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ) :
    yuleWalkerDist d02 = fun p₁ p₂ ↦ max |p₁.1 - p₂.1| (d02 p₁.2 p₂.2) := by
  rfl

@[simp]
lemma yuleWalkerDist_apply (d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ)
    (p₁ p₂ : ℝ × ProbabilityMeasure ℝ) :
    yuleWalkerDist d02 p₁ p₂ = max |p₁.1 - p₂.1| (d02 p₁.2 p₂.2) := by
  rfl

/-- Whenever `d02` metrizes the subspace weak topology on `meanZeroSecondMomentProbSet`,
`yuleWalkerDist d02` metrizes the subspace product topology on `yuleWalkerParamSet`. -/
theorem metrizesTopology_yuleWalkerDist {d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hd02 : Topology.MetrizesTopology (fun μ ν : meanZeroSecondMomentProbSet ↦ d02 μ.1 ν.1)) :
    Topology.MetrizesTopology (fun p q : yuleWalkerParamSet ↦ yuleWalkerDist d02 p.1 q.1) := by
  refine Topology.metrizesTopology_iff.mpr ⟨?_, fun p s ↦ ?_⟩
  · refine Metric.isMetricFun_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun x y ↦ le_max_of_le_left (abs_nonneg _)
    · intro x
      have h0 : d02 x.1.2 x.1.2 = 0 := hd02.isMetricFun.self ⟨x.1.2, x.2.2⟩
      simp [yuleWalkerDist_apply, h0]
    · intro x y hxy
      have hnonneg₁ : 0 ≤ |x.1.1 - y.1.1| := abs_nonneg _
      have hnonneg₂ : 0 ≤ d02 x.1.2 y.1.2 :=
        hd02.isMetricFun.nonneg ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩
      have ha : x.1.1 = y.1.1 := sub_eq_zero.mp <| abs_eq_zero.mp <|
        le_antisymm ((le_max_left _ _).trans hxy.le) hnonneg₁
      have hm : (⟨x.1.2, x.2.2⟩ : meanZeroSecondMomentProbSet) = ⟨y.1.2, y.2.2⟩ :=
        hd02.isMetricFun.eq_of_eq_zero <|
          le_antisymm ((le_max_right _ _).trans hxy.le) hnonneg₂
      exact Subtype.ext (Prod.ext ha (congrArg Subtype.val hm))
    · intro x y
      have hc := hd02.isMetricFun.comm ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩
      simp only [yuleWalkerDist_apply, abs_sub_comm]
      rw [hc]
    · intro x y z
      have ht₁ := abs_sub_le x.1.1 y.1.1 z.1.1
      have ht₂ := hd02.isMetricFun.triangle ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩ ⟨z.1.2, z.2.2⟩
      simp only [yuleWalkerDist_apply]
      exact max_le (ht₁.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        (ht₂.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  · rw [mem_nhds_subtype]
    constructor
    · rintro ⟨t, ht, hts⟩
      rw [nhds_prod_eq, Filter.mem_prod_iff] at ht
      obtain ⟨u, hu, v, hv, huv⟩ := ht
      obtain ⟨ε₁, hε₁, huε⟩ := Metric.mem_nhds_iff.mp hu
      have hv' : Subtype.val ⁻¹' v ∈ 𝓝 (⟨p.1.2, p.2.2⟩ : meanZeroSecondMomentProbSet) :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds hv
      obtain ⟨ε₂, hε₂, hvε⟩ := hd02.mem_nhds_iff.mp hv'
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq ↦ hts (huv ⟨?_, ?_⟩)⟩
      · apply huε
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
        exact (le_max_left _ _).trans_lt (hq.trans_le (min_le_left _ _))
      · exact hvε ⟨q.1.2, q.2.2⟩ ((le_max_right _ _).trans_lt (hq.trans_le (min_le_right _ _)))
    · rintro ⟨ε, hε, hs⟩
      have hball : {q : meanZeroSecondMomentProbSet | d02 p.1.2 q.1 < ε} ∈
          𝓝 (⟨p.1.2, p.2.2⟩ : meanZeroSecondMomentProbSet) :=
        hd02.mem_nhds_iff.mpr ⟨ε, hε, fun _ hq ↦ hq⟩
      obtain ⟨v, hv, hv_ball⟩ := (mem_nhds_subtype _ _ _).mp hball
      refine ⟨Metric.ball p.1.1 ε ×ˢ v,
        prod_mem_nhds (Metric.ball_mem_nhds _ hε) hv, fun q hq ↦ hs q ?_⟩
      simp only [yuleWalkerDist_apply, max_lt_iff]
      refine ⟨?_, @hv_ball ⟨q.1.2, q.2.2⟩ hq.2⟩
      have h1 : dist q.1.1 p.1.1 < ε := hq.1
      rwa [Real.dist_eq, abs_sub_comm] at h1

/-- Two-sided noise coordinate projection `Z_k(z) = z k` on `ℤ → ℝ`. -/
def noiseSpaceProj (k : ℤ) (z : ℤ → ℝ) : ℝ := z k

/-- Definitional expansion of `noiseSpaceProj`. -/
lemma noiseSpaceProj_def (k : ℤ) : noiseSpaceProj k = fun z : ℤ → ℝ ↦ z k := by
  rfl

@[simp]
lemma noiseSpaceProj_apply (k : ℤ) (z : ℤ → ℝ) : noiseSpaceProj k z = z k := by
  rfl

/-- Two-sided i.i.d. product noise law `μ^{⊗ ℤ}` on `ℤ → ℝ`. -/
def noiseMeasure (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure (ℤ → ℝ) :=
  ⟨Measure.infinitePi (fun _ : ℤ ↦ (μ : Measure ℝ)), inferInstance⟩

/-- Definitional expansion of `noiseMeasure`. -/
lemma noiseMeasure_def (μ : ProbabilityMeasure ℝ) :
    noiseMeasure μ = ⟨Measure.infinitePi (fun _ : ℤ ↦ (μ : Measure ℝ)), inferInstance⟩ := by
  rfl

@[simp]
lemma noiseMeasure_toMeasure (μ : ProbabilityMeasure ℝ) :
    (noiseMeasure μ : Measure (ℤ → ℝ)) = Measure.infinitePi (fun _ : ℤ ↦ (μ : Measure ℝ)) := by
  rfl

/-- Coordinate `X_n(z) = ∑'_{k : ℕ} a^k * z(n - k)` of the causal linear process on `ℤ → ℝ`. -/
def linearProcessCoord (a : ℝ) (n : ℕ) (z : ℤ → ℝ) : ℝ :=
  ∑' k : ℕ, a ^ k * z ((n : ℤ) - (k : ℤ))

/-- Definitional expansion of `linearProcessCoord`. -/
lemma linearProcessCoord_def (a : ℝ) (n : ℕ) :
    linearProcessCoord a n = fun z : ℤ → ℝ ↦ ∑' k : ℕ, a ^ k * z ((n : ℤ) - (k : ℤ)) := by
  rfl

@[simp]
lemma linearProcessCoord_apply (a : ℝ) (n : ℕ) (z : ℤ → ℝ) :
    linearProcessCoord a n z = ∑' k : ℕ, a ^ k * z ((n : ℤ) - (k : ℤ)) := by
  rfl

/-- Sample path `z ↦ (X_n(z))_{n : ℕ}` of the linear process in `ℕ → ℝ`. -/
def linearProcessPath (a : ℝ) (z : ℤ → ℝ) : ℕ → ℝ :=
  fun n ↦ linearProcessCoord a n z

/-- Definitional expansion of `linearProcessPath`. -/
lemma linearProcessPath_def (a : ℝ) :
    linearProcessPath a = fun (z : ℤ → ℝ) (n : ℕ) ↦ linearProcessCoord a n z := by
  rfl

@[simp]
lemma linearProcessPath_apply (a : ℝ) (z : ℤ → ℝ) (n : ℕ) :
    linearProcessPath a z n = linearProcessCoord a n z := by
  rfl

private lemma measurable_real_tsum {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ k, Measurable (f k)) : Measurable (fun ω ↦ ∑' k : ℕ, f k ω) := by
  let S : Set Ω := ⋃ B : ℕ, ⋂ N : ℕ, {ω | ∑ k ∈ Finset.range N, ‖f k ω‖ ≤ (B : ℝ)}
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun B ↦ MeasurableSet.iInter fun N ↦
    measurableSet_le (Finset.measurable_sum _ fun k _ ↦ (hf k).norm) measurable_const
  have hS_mem : ∀ ω, ω ∈ S ↔ Summable (fun k ↦ f k ω) := fun ω ↦ by
    rw [← summable_norm_iff]
    simp only [S, mem_iUnion, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨B, hB⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hB, fun hs ↦ ?_⟩
    obtain ⟨B, hB⟩ := exists_nat_ge (∑' k, ‖f k ω‖)
    exact ⟨B, fun N ↦ (hs.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans hB⟩
  let F : ℕ → Ω → ℝ := fun N ω ↦ S.indicator (fun ω' ↦ ∑ k ∈ Finset.range N, f k ω') ω
  have hF_meas : ∀ N, Measurable (F N) := fun N ↦
    (Finset.measurable_sum _ fun k _ ↦ hf k).indicator hS_meas
  refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ S
  · simp only [F, indicator_of_mem hω]
    exact ((hS_mem ω).mp hω).hasSum.tendsto_sum_nat
  · simp only [F, indicator_of_notMem hω, tsum_eq_zero_of_not_summable ((hS_mem ω).not.mp hω),
      tendsto_const_nhds]

/-- Each coordinate `linearProcessCoord a n` is measurable on `ℤ → ℝ`. -/
theorem measurable_linearProcessCoord (a : ℝ) (n : ℕ) :
    Measurable (linearProcessCoord a n) :=
  measurable_real_tsum fun k ↦ measurable_const.mul (measurable_pi_apply ((n : ℤ) - (k : ℤ)))

/-- The full sample-path map `linearProcessPath a` is measurable from `ℤ → ℝ` to `ℕ → ℝ`. -/
theorem measurable_linearProcessPath (a : ℝ) : Measurable (linearProcessPath a) :=
  measurable_pi_iff.mpr (measurable_linearProcessCoord a)

/-- Law `ℙ^{(a, μ)}` on `ℕ → ℝ` of the linear process driven by i.i.d. noise with law `μ`. -/
def linearProcessLaw (a : ℝ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure (ℕ → ℝ) :=
  (noiseMeasure μ).map (linearProcessPath a)

/-- Definitional expansion of `linearProcessLaw`. -/
lemma linearProcessLaw_def (a : ℝ) (μ : ProbabilityMeasure ℝ) :
    linearProcessLaw a μ = (noiseMeasure μ).map (linearProcessPath a) := by
  rfl

@[simp]
lemma linearProcessLaw_toMeasure (a : ℝ) (μ : ProbabilityMeasure ℝ) :
    (linearProcessLaw a μ : Measure (ℕ → ℝ)) =
      (noiseMeasure μ : Measure (ℤ → ℝ)).map (linearProcessPath a) := by
  rfl

/-- Finite-dimensional Yule–Walker estimator `\widehat t_n : (Fin n → ℝ) → ℝ` defined by
`((n - 1)⁻¹ ∑_{i=0}^{n-2} x_i x_{i+1}) / (n⁻¹ ∑_{i=0}^{n-1} x_i^2)` when `∑ x_i^2 > 0`
and `0` otherwise. -/
def yuleWalkerEstFin (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if 0 < ∑ i : Fin n, (x i) ^ 2 then
    (((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1), x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩) /
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2)
  else 0

/-- Definitional expansion of `yuleWalkerEstFin`. -/
lemma yuleWalkerEstFin_def (n : ℕ) (x : Fin n → ℝ) :
    yuleWalkerEstFin n x =
      if 0 < ∑ i : Fin n, (x i) ^ 2 then
        (((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1), x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩) /
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2)
      else 0 := by
  rfl

/-- Evaluation of `yuleWalkerEstFin` when `0 < ∑ x_i ^ 2`. -/
lemma yuleWalkerEstFin_of_pos {n : ℕ} {x : Fin n → ℝ} (h : 0 < ∑ i : Fin n, (x i) ^ 2) :
    yuleWalkerEstFin n x =
      (((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1), x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩) /
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2) := by
  rw [yuleWalkerEstFin_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- Evaluation of `yuleWalkerEstFin` when `¬ 0 < ∑ x_i ^ 2`. -/
lemma yuleWalkerEstFin_of_not_pos {n : ℕ} {x : Fin n → ℝ} (h : ¬ (0 < ∑ i : Fin n, (x i) ^ 2)) :
    yuleWalkerEstFin n x = 0 := by
  rw [yuleWalkerEstFin_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

@[simp]
lemma yuleWalkerEstFin_one (x : Fin 1 → ℝ) : yuleWalkerEstFin 1 x = 0 := by
  simp [yuleWalkerEstFin_def]

/-- Yule–Walker estimator `\widehat T_n : (ℕ → ℝ) → ℝ` based on the first `n` observations. -/
def yuleWalkerEst (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  yuleWalkerEstFin n (prefixProj n x)

/-- Definitional expansion of `yuleWalkerEst`. -/
lemma yuleWalkerEst_def (n : ℕ) :
    yuleWalkerEst n =
      fun x : ℕ → ℝ ↦ yuleWalkerEstFin n (prefixProj n x) := by
  rfl

@[simp]
lemma yuleWalkerEst_apply (n : ℕ) (x : ℕ → ℝ) :
    yuleWalkerEst n x = yuleWalkerEstFin n (prefixProj n x) := by
  rfl

/-- Positivity of the finite sum of squares `∑ i, (x i) ^ 2` iff `x ≠ 0`. -/
lemma sum_sq_pos_iff_ne_zero {n : ℕ} {x : Fin n → ℝ} :
    (0 < ∑ i : Fin n, (x i) ^ 2) ↔ x ≠ 0 := by
  constructor
  · rintro hpos rfl
    simp at hpos
  · intro hx
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀))

/-- `yuleWalkerEstFin n` is measurable on `Fin n → ℝ`. -/
theorem measurable_yuleWalkerEstFin (n : ℕ) : Measurable (yuleWalkerEstFin n) := by
  have hsq : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, (x i) ^ 2) := by fun_prop
  have hnum : Measurable (fun x : Fin n → ℝ ↦
      ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1), x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩) := by
    fun_prop
  have hden : Measurable (fun x : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2) := by
    fun_prop
  unfold yuleWalkerEstFin
  exact Measurable.ite (measurableSet_lt measurable_const hsq) (hnum.div hden) measurable_const

/-- `yuleWalkerEst n` is measurable on `ℕ → ℝ`. -/
theorem measurable_yuleWalkerEst (n : ℕ) : Measurable (yuleWalkerEst n) :=
  (measurable_yuleWalkerEstFin n).comp (measurable_prefixProj n)

/-- `yuleWalkerEstFin n` is continuous on `{x : Fin n → ℝ | x ≠ 0}`. -/
theorem continuousOn_yuleWalkerEstFin_ne_zero (n : ℕ) :
    ContinuousOn (yuleWalkerEstFin n) {x : Fin n → ℝ | x ≠ 0} := by
  let num : (Fin n → ℝ) → ℝ := fun x ↦
    ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1), x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩
  let den : (Fin n → ℝ) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2
  have hnum : Continuous num := by fun_prop
  have hden : Continuous den := by fun_prop
  have hquot : ContinuousOn (fun x ↦ num x / den x) {x : Fin n → ℝ | x ≠ 0} := by
    refine hnum.continuousOn.div hden.continuousOn fun x hx ↦ ?_
    have hpos : 0 < ∑ i : Fin n, (x i) ^ 2 := sum_sq_pos_iff_ne_zero.mpr hx
    have hn : 0 < n := by
      obtain ⟨i, _⟩ := Function.ne_iff.mp hx
      exact Nat.pos_of_ne_zero (by have := i.2; omega)
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')) hpos.ne'
  refine hquot.congr fun x hx ↦ ?_
  exact yuleWalkerEstFin_of_pos (sum_sq_pos_iff_ne_zero.mpr hx)

/-! ### 2. Stationary AR(1) Representation and Second-Order Moments -/

/-- Shift invariance of the two-sided i.i.d. noise law `noiseMeasure μ`. -/
lemma map_shiftInt_noiseMeasure (μ : ProbabilityMeasure ℝ) (d : ℤ) :
    (noiseMeasure μ : Measure (ℤ → ℝ)).map (fun (z : ℤ → ℝ) (k : ℤ) ↦ z (k + d)) =
      (noiseMeasure μ : Measure (ℤ → ℝ)) := by
  simpa [noiseMeasure_toMeasure] using
    (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ ↦ (μ : Measure ℝ)) (add_left_injective d))

/-- Integrability of a single noise coordinate `z ↦ g (z k)` under `noiseMeasure μ`. -/
lemma integrable_noise_coord {μ : ProbabilityMeasure ℝ} {g : ℝ → ℝ}
    (hg : Integrable g (μ : Measure ℝ)) (k : ℤ) :
    Integrable (fun z : ℤ → ℝ ↦ g (z k)) (noiseMeasure μ) := by
  have heval : (noiseMeasure μ : Measure (ℤ → ℝ)).map (fun z : ℤ → ℝ ↦ z k) = (μ : Measure ℝ) := by
    simpa [noiseMeasure_toMeasure] using
      (Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ (μ : Measure ℝ)) k)
  have hg' : Integrable g ((noiseMeasure μ : Measure (ℤ → ℝ)).map (fun z : ℤ → ℝ ↦ z k)) :=
    heval ▸ hg
  exact (integrable_map_measure hg'.aestronglyMeasurable
    (measurable_pi_apply k).aemeasurable).mp hg'

/-- Integral of a single noise coordinate `z ↦ g (z k)` under `noiseMeasure μ`. -/
lemma integral_noise_coord {μ : ProbabilityMeasure ℝ} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (μ : Measure ℝ)) (k : ℤ) :
    ∫ z, g (z k) ∂(noiseMeasure μ : Measure (ℤ → ℝ)) = ∫ x, g x ∂(μ : Measure ℝ) := by
  have heval : (noiseMeasure μ : Measure (ℤ → ℝ)).map (fun z : ℤ → ℝ ↦ z k) = (μ : Measure ℝ) := by
    simpa [noiseMeasure_toMeasure] using
      (Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ (μ : Measure ℝ)) k)
  calc ∫ z, g (z k) ∂(noiseMeasure μ : Measure (ℤ → ℝ))
      = ∫ x, g x ∂((noiseMeasure μ : Measure (ℤ → ℝ)).map (fun z : ℤ → ℝ ↦ z k)) :=
        (integral_map (measurable_pi_apply k).aemeasurable (heval ▸ hg)).symm
    _ = ∫ x, g x ∂(μ : Measure ℝ) := by rw [heval]

/-- Strict stationarity of the linear process `(X_n)_{n : ℕ}` under `linearProcessLaw a μ`. -/
theorem linearProcessLaw_shift_eq (a : ℝ) (μ : ProbabilityMeasure ℝ) (d : ℕ) :
    (linearProcessLaw a μ).map (fun (x : ℕ → ℝ) (n : ℕ) ↦ x (n + d)) = linearProcessLaw a μ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hsh_meas : Measurable (fun (x : ℕ → ℝ) (n : ℕ) ↦ x (n + d)) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + d)
  have hshZ_meas : Measurable (fun (z : ℤ → ℝ) (k : ℤ) ↦ z (k + (d : ℤ))) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + (d : ℤ))
  rw [ProbabilityMeasure.toMeasure_map, linearProcessLaw_toMeasure,
    Measure.map_map hsh_meas (measurable_linearProcessPath a)]
  have hcomp : ((fun (x : ℕ → ℝ) (n : ℕ) ↦ x (n + d)) ∘ linearProcessPath a) =
      linearProcessPath a ∘ (fun (z : ℤ → ℝ) (k : ℤ) ↦ z (k + (d : ℤ))) := by
    ext z n
    simp only [Function.comp_apply, linearProcessPath_apply, linearProcessCoord_apply,
      Nat.cast_add]
    refine tsum_congr fun k ↦ ?_
    rw [show (n : ℤ) + (d : ℤ) - (k : ℤ) = (n : ℤ) - (k : ℤ) + (d : ℤ) by ring]
  rw [hcomp, ← Measure.map_map (measurable_linearProcessPath a) hshZ_meas,
    map_shiftInt_noiseMeasure μ (d : ℤ)]

private lemma integrable_and_ae_summable_of_summable_integral_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf_int : ∀ k, Integrable (f k) P) (hsum : Summable (fun k ↦ ∫ ω, ‖f k ω‖ ∂P)) :
    (∀ᵐ ω ∂P, Summable (fun k ↦ ‖f k ω‖)) ∧ Integrable (fun ω ↦ ∑' k, f k ω) P ∧
      (∀ k, 0 ≤ ∫ ω, ‖f k ω‖ ∂P) ∧
      ∫ ω, ‖∑' k, f k ω‖ ∂P ≤ ∑' k, ∫ ω, ‖f k ω‖ ∂P ∧
      ∫ ω, (∑' k, f k ω) ∂P = ∑' k, ∫ ω, f k ω ∂P := by
  have hnn : ∀ k, 0 ≤ ∫ ω, ‖f k ω‖ ∂P := fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hl_eq : ∀ k, ∫⁻ ω, ‖f k ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, ‖f k ω‖ ∂P) := fun k ↦
    (ofReal_integral_norm_eq_lintegral_eNorm (hf_int k)).symm
  have htsum_lt : ∫⁻ ω, ∑' k, ‖f k ω‖ₑ ∂P < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hf_meas k).eNorm.aemeasurable]
    simp_rw [hl_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ ω ∂P, Summable (fun k ↦ ‖f k ω‖) := by
    filter_upwards [ae_lt_top (Measurable.tsum fun k ↦ (hf_meas k).eNorm) htsum_lt.ne]
      with ω hω
    simp_rw [eNorm_eq_nnNorm] at hω
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)
  have hint : Integrable (fun ω ↦ ∑' k, f k ω) P :=
    ⟨(measurable_real_tsum hf_meas).aestronglyMeasurable,
      (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_lt htsum_lt⟩
  have hnorm_le : ∫ ω, ‖∑' k, f k ω‖ ∂P ≤ ∑' k, ∫ ω, ‖f k ω‖ ∂P := by
    have hint_sum : Integrable (fun ω ↦ ∑' k, ‖f k ω‖) P := by
      refine ⟨(measurable_real_tsum fun k ↦ (hf_meas k).norm).aestronglyMeasurable, ?_⟩
      refine (lintegral_mono fun ω ↦ ?_).trans_lt htsum_lt
      rw [Real.eNorm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hs : Summable (fun k ↦ ‖f k ω‖)
      · rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
        exact tsum_le_tsum fun k ↦ by
          rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
      · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
        exact bot_le
    calc ∫ ω, ‖∑' k, f k ω‖ ∂P
        ≤ ∫ ω, (∑' k, ‖f k ω‖) ∂P := by
          refine integral_mono_ae hint.norm hint_sum ?_
          filter_upwards [hae] with ω hω using norm_tsum_le_tsum_norm hω
      _ = ∑' k, ∫ ω, ‖f k ω‖ ∂P :=
          (integral_tsum_of_summable_integral_norm (fun k ↦ (hf_int k).norm)
            (by simpa using hsum)).symm
  exact ⟨hae, hint, hnn, hnorm_le, (integral_tsum_of_summable_integral_norm hf_int hsum).symm⟩

private lemma linearProcess_term_integrable_and_norm {a : ℝ} (ha : |a| < 1)
    {μ : ProbabilityMeasure ℝ} (hμ1 : Integrable (fun x : ℝ ↦ |x|) (μ : Measure ℝ)) (t : ℤ) :
    (∀ k : ℕ, Integrable (fun z : ℤ → ℝ ↦ a ^ k * z (t - (k : ℤ))) (noiseMeasure μ)) ∧
      Summable (fun k : ℕ ↦
        ∫ z, ‖a ^ k * z (t - (k : ℤ))‖ ∂(noiseMeasure μ : Measure (ℤ → ℝ))) := by
  have hid : Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) :=
    hμ1.mono' measurable_id.aestronglyMeasurable (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have hint : ∀ k : ℕ, Integrable (fun z : ℤ → ℝ ↦ a ^ k * z (t - (k : ℤ))) (noiseMeasure μ) :=
    fun k ↦ (integrable_noise_coord hid (t - (k : ℤ))).const_mul (a ^ k)
  have hnorm_eq : ∀ k : ℕ, ∫ z, ‖a ^ k * z (t - (k : ℤ))‖ ∂(noiseMeasure μ : Measure (ℤ → ℝ)) =
      |a| ^ k * ∫ x, |x| ∂(μ : Measure ℝ) := fun k ↦ by
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, integral_const_mul]
    rw [integral_noise_coord hμ1.aestronglyMeasurable (t - (k : ℤ))]
  refine ⟨hint, ?_⟩
  simp_rw [hnorm_eq]
  exact (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_right _

/-- When `|a| < 1` and `μ` has finite first moment, the series defining `linearProcessCoord a n`
converges absolutely almost surely under `noiseMeasure μ`. -/
theorem ae_summable_linearProcessCoord {a : ℝ} (ha : |a| < 1) {μ : ProbabilityMeasure ℝ}
    (hμ1 : Integrable (fun x : ℝ ↦ |x|) (μ : Measure ℝ)) (n : ℕ) :
    ∀ᵐ z ∂(noiseMeasure μ : Measure (ℤ → ℝ)),
      Summable (fun k : ℕ ↦ |a ^ k * z ((n : ℤ) - (k : ℤ))|) := by
  obtain ⟨hint, hsum⟩ := linearProcess_term_integrable_and_norm ha hμ1 (n : ℤ)
  have hf_meas : ∀ k : ℕ, Measurable (fun z : ℤ → ℝ ↦ a ^ k * z ((n : ℤ) - (k : ℤ))) :=
    fun k ↦ measurable_const.mul (measurable_pi_apply ((n : ℤ) - (k : ℤ)))
  have h := (integrable_and_ae_summable_of_summable_integral_norm hf_meas hint hsum).1
  filter_upwards [h] with z hz
  simpa only [Real.norm_eq_abs] using hz

/-- **AR(1) representation**: for `|a| < 1` and `μ` with finite first moment, the linear process
satisfies the recursion `X_{n + 1} = a * X_n + Z_{n + 1}` almost surely under `noiseMeasure μ`. -/
theorem ae_linearProcessCoord_succ_eq {a : ℝ} (ha : |a| < 1) {μ : ProbabilityMeasure ℝ}
    (hμ1 : Integrable (fun x : ℝ ↦ |x|) (μ : Measure ℝ)) (n : ℕ) :
    ∀ᵐ z ∂(noiseMeasure μ : Measure (ℤ → ℝ)),
      linearProcessCoord a (n + 1) z = a * linearProcessCoord a n z + z ((n : ℤ) + 1) := by
  filter_upwards [ae_summable_linearProcessCoord ha hμ1 n] with z hz
  have hz' : Summable (fun k : ℕ ↦ a ^ k * z ((n : ℤ) - (k : ℤ))) :=
    summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using hz)
  let g : ℕ → ℝ := fun k ↦ a ^ k * z (((n + 1 : ℕ) : ℤ) - (k : ℤ))
  have hg_succ : (fun k : ℕ ↦ g (k + 1)) =
      fun k : ℕ ↦ a * (a ^ k * z ((n : ℤ) - (k : ℤ))) := by
    ext k
    simp only [g, Nat.cast_add, Nat.cast_one, pow_succ']
    rw [show (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - (k : ℤ) by ring, mul_assoc]
  have hg_sum : Summable g := (summable_nat_add_iff 1).mp (hg_succ ▸ hz'.mul_left a)
  change ∑' k : ℕ, g k = a * linearProcessCoord a n z + z ((n : ℤ) + 1)
  rw [hg_sum.tsum_eq_zero_add, hg_succ, tsum_mul_left]
  simp only [g, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, pow_zero, one_mul,
    linearProcessCoord_apply]
  ring

/-- **AR(1) uniqueness**: any `L¹`-bounded two-sided process `Y : ℤ → (ℤ → ℝ) → ℝ` satisfying
`Y t = a * Y (t - 1) + Z_t` almost surely for all `t : ℤ` agrees almost surely with
`linearProcessCoord a n` at every `n : ℕ`. -/
theorem ae_eq_linearProcessCoord_of_arOne_recursion {a : ℝ} (ha : |a| < 1)
    {μ : ProbabilityMeasure ℝ} (hμ1 : Integrable (fun x : ℝ ↦ |x|) (μ : Measure ℝ))
    {Y : ℤ → (ℤ → ℝ) → ℝ} (hY_int : ∀ t : ℤ, Integrable (Y t) (noiseMeasure μ))
    {M : ℝ} (hM : ∀ t : ℤ, ∫ z, |Y t z| ∂(noiseMeasure μ : Measure (ℤ → ℝ)) ≤ M)
    (hrec : ∀ t : ℤ, ∀ᵐ z ∂(noiseMeasure μ : Measure (ℤ → ℝ)),
      Y t z = a * Y (t - 1) z + z t) (n : ℕ) :
    ∀ᵐ z ∂(noiseMeasure μ : Measure (ℤ → ℝ)), Y (n : ℤ) z = linearProcessCoord a n z := by
  let P : Measure (ℤ → ℝ) := noiseMeasure μ
  obtain ⟨hint_f, hsum_f⟩ := linearProcess_term_integrable_and_norm ha hμ1 (n : ℤ)
  have hf_meas : ∀ k : ℕ, Measurable (fun z : ℤ → ℝ ↦ a ^ k * z ((n : ℤ) - (k : ℤ))) :=
    fun k ↦ measurable_const.mul (measurable_pi_apply ((n : ℤ) - (k : ℤ)))
  have hX_int : Integrable (linearProcessCoord a n) P :=
    (integrable_and_ae_summable_of_summable_integral_norm hf_meas hint_f hsum_f).2.1
  have hiter : ∀ N : ℕ, ∀ᵐ z ∂P,
      Y (n : ℤ) z - ∑ k ∈ Finset.range N, a ^ k * z ((n : ℤ) - (k : ℤ)) =
        a ^ N * Y ((n : ℤ) - (N : ℤ)) z := by
    intro N
    induction N with
    | zero => exact .of_forall fun z ↦ by simp
    | succ N ih =>
      filter_upwards [ih, hrec ((n : ℤ) - (N : ℤ))] with z hz1 hz2
      rw [Finset.sum_range_succ, show Y (n : ℤ) z -
          ((∑ k ∈ Finset.range N, a ^ k * z ((n : ℤ) - (k : ℤ))) + a ^ N * z ((n : ℤ) - (N : ℤ))) =
          (Y (n : ℤ) z - ∑ k ∈ Finset.range N, a ^ k * z ((n : ℤ) - (k : ℤ))) -
            a ^ N * z ((n : ℤ) - (N : ℤ)) by ring, hz1, hz2]
      rw [show (n : ℤ) - ((N + 1 : ℕ) : ℤ) = (n : ℤ) - (N : ℤ) - 1 by push_cast; ring, pow_succ]
      ring
  have hdiff_int : Integrable (fun z ↦ |Y (n : ℤ) z - linearProcessCoord a n z|) P :=
    ((hY_int (n : ℤ)).sub hX_int).abs
  have hzero : ∫ z, |Y (n : ℤ) z - linearProcessCoord a n z| ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
    have htail_bound : ∀ N : ℕ,
        ∫ z, |Y (n : ℤ) z - linearProcessCoord a n z| ∂P ≤
          |a| ^ N * M + (∫ x, |x| ∂(μ : Measure ℝ)) * (|a| ^ N / (1 - |a|)) := by
      intro N
      let g : ℕ → (ℤ → ℝ) → ℝ :=
        fun j z ↦ |a ^ (N + j) * z ((n : ℤ) - ((N + j : ℕ) : ℤ))|
      have hrem : ∀ᵐ z ∂P, |Y (n : ℤ) z - linearProcessCoord a n z| ≤
          |a| ^ N * |Y ((n : ℤ) - (N : ℤ)) z| + ∑' j : ℕ, g j z := by
        filter_upwards [hiter N, ae_summable_linearProcessCoord ha hμ1 n] with z hz1 hz_sum
        have hz_s : Summable (fun k : ℕ ↦ a ^ k * z ((n : ℤ) - (k : ℤ))) :=
          summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using hz_sum)
        have hsplit := (hz_s.sum_add_tsum_nat_add N).symm
        have hsub : Y (n : ℤ) z - linearProcessCoord a n z =
            a ^ N * Y ((n : ℤ) - (N : ℤ)) z -
              ∑' j : ℕ, a ^ (j + N) * z ((n : ℤ) - ((j + N : ℕ) : ℤ)) := by
          rw [linearProcessCoord_apply, hsplit]
          linarith [hz1]
        rw [hsub]
        have hsh : Summable (fun j : ℕ ↦ ‖a ^ (j + N) * z ((n : ℤ) - ((j + N : ℕ) : ℤ))‖) := by
          simpa only [Real.norm_eq_abs] using (summable_nat_add_iff N).mpr hz_sum
        have hnorm_le : |∑' j : ℕ, a ^ (j + N) * z ((n : ℤ) - ((j + N : ℕ) : ℤ))| ≤
            ∑' j : ℕ, g j z := by
          simpa only [g, Real.norm_eq_abs, add_comm] using norm_tsum_le_tsum_norm hsh
        calc |a ^ N * Y ((n : ℤ) - (N : ℤ)) z -
              ∑' j : ℕ, a ^ (j + N) * z ((n : ℤ) - ((j + N : ℕ) : ℤ))|
            ≤ |a ^ N * Y ((n : ℤ) - (N : ℤ)) z| +
                |∑' j : ℕ, a ^ (j + N) * z ((n : ℤ) - ((j + N : ℕ) : ℤ))| := abs_sub _ _
          _ ≤ |a| ^ N * |Y ((n : ℤ) - (N : ℤ)) z| + ∑' j : ℕ, g j z := by
                rw [abs_mul, abs_pow]
                linarith [hnorm_le]
      have hg_meas : ∀ j, Measurable (g j) := fun j ↦
        continuous_abs.measurable.comp (measurable_const.mul (measurable_pi_apply _))
      have hg_int : ∀ j, Integrable (g j) P := fun j ↦ (hint_f (N + j)).abs
      have hg_norm : ∀ j, ∫ z, ‖g j z‖ ∂P = |a| ^ (N + j) * ∫ x, |x| ∂(μ : Measure ℝ) := by
        intro j
        simp only [g, Real.norm_eq_abs, abs_abs, abs_mul, abs_pow, integral_const_mul]
        rw [integral_noise_coord hμ1.aestronglyMeasurable ((n : ℤ) - ((N + j : ℕ) : ℤ))]
      have hg_sum : Summable (fun j ↦ ∫ z, ‖g j z‖ ∂P) := by
        simp_rw [hg_norm, pow_add, mul_assoc]
        exact ((summable_geometric_of_lt_one (abs_nonneg a) ha).mul_right _).mul_left _
      have hg_pack := integrable_and_ae_summable_of_summable_integral_norm hg_meas hg_int hg_sum
      have hrhs_int : Integrable
          (fun z ↦ |a| ^ N * |Y ((n : ℤ) - (N : ℤ)) z| + ∑' j, g j z) P :=
        ((hY_int _).abs.const_mul _).add hg_pack.2.1
      calc ∫ z, |Y (n : ℤ) z - linearProcessCoord a n z| ∂P
          ≤ ∫ z, (|a| ^ N * |Y ((n : ℤ) - (N : ℤ)) z| + ∑' j, g j z) ∂P :=
            integral_mono_ae hdiff_int hrhs_int hrem
        _ = |a| ^ N * ∫ z, |Y ((n : ℤ) - (N : ℤ)) z| ∂P + ∑' j, ∫ z, g j z ∂P := by
            rw [integral_add ((hY_int _).abs.const_mul _) hg_pack.2.1, integral_const_mul,
              hg_pack.2.2.2.2]
        _ ≤ |a| ^ N * M + (∫ x, |x| ∂(μ : Measure ℝ)) * (|a| ^ N / (1 - |a|)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (hM _) (pow_nonneg (abs_nonneg a) N)) ?_
            have heq_j : ∀ j, ∫ z, g j z ∂P = ∫ z, ‖g j z‖ ∂P := fun j ↦
              integral_congr_ae (.of_forall fun z ↦ by simp [g])
            simp_rw [heq_j, hg_norm, pow_add]
            have hts : ∑' j : ℕ, |a| ^ N * |a| ^ j * ∫ x, |x| ∂(μ : Measure ℝ) =
                (∫ x, |x| ∂(μ : Measure ℝ)) * (|a| ^ N * ∑' j : ℕ, |a| ^ j) := by
              simp_rw [show ∀ j : ℕ, |a| ^ N * |a| ^ j * ∫ x, |x| ∂(μ : Measure ℝ) =
                (∫ x, |x| ∂(μ : Measure ℝ)) * (|a| ^ N * |a| ^ j) by intro j; ring]
              rw [tsum_mul_left, tsum_mul_left]
            rw [hts, tsum_geometric_of_lt_one (abs_nonneg a) ha, div_eq_mul_inv]
    have hlim : Tendsto
        (fun N : ℕ ↦ |a| ^ N * M + (∫ x, |x| ∂(μ : Measure ℝ)) * (|a| ^ N / (1 - |a|)))
        atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha
      simpa using (hp.mul_const M).add ((hp.div_const (1 - |a|)).const_mul _)
    exact ge_of_tendsto hlim (.of_forall htail_bound)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hdiff_int).mp hzero
  filter_upwards [hae0] with z hz using sub_eq_zero.mp (abs_eq_zero.mp hz)

/-- Integrability and `L¹`-norm bound for products `z j₁ * z j₂` under `noiseMeasure μ`. -/
lemma noise_mul_integrable_and_norm {μ : ProbabilityMeasure ℝ}
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ)) (j₁ j₂ : ℤ) :
    Integrable (fun z : ℤ → ℝ ↦ z j₁ * z j₂) (noiseMeasure μ) ∧
      ∫ z, ‖z j₁ * z j₂‖ ∂(noiseMeasure μ : Measure (ℤ → ℝ)) ≤ ∫ x, x ^ 2 ∂(μ : Measure ℝ) := by
  have hj₁ : Integrable (fun z : ℤ → ℝ ↦ (z j₁) ^ 2) (noiseMeasure μ) :=
    integrable_noise_coord h2 j₁
  have hj₂ : Integrable (fun z : ℤ → ℝ ↦ (z j₂) ^ 2) (noiseMeasure μ) :=
    integrable_noise_coord h2 j₂
  have hdom : ∀ z : ℤ → ℝ, ‖z j₁ * z j₂‖ ≤ ((z j₁) ^ 2 + (z j₂) ^ 2) / 2 := fun z ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|z j₁| - |z j₂|), sq_abs (z j₁), sq_abs (z j₂)]
  have hint : Integrable (fun z : ℤ → ℝ ↦ z j₁ * z j₂) (noiseMeasure μ) :=
    ((hj₁.add hj₂).div_const 2).mono'
      ((measurable_pi_apply j₁).mul (measurable_pi_apply j₂)).aestronglyMeasurable
      (.of_forall hdom)
  refine ⟨hint, ?_⟩
  calc ∫ z, ‖z j₁ * z j₂‖ ∂(noiseMeasure μ : Measure (ℤ → ℝ))
      ≤ ∫ z, ((z j₁) ^ 2 + (z j₂) ^ 2) / 2 ∂(noiseMeasure μ : Measure (ℤ → ℝ)) :=
        integral_mono hint.norm ((hj₁.add hj₂).div_const 2) hdom
    _ = ∫ x, x ^ 2 ∂(μ : Measure ℝ) := by
        rw [integral_div, integral_add hj₁ hj₂,
          integral_noise_coord h2.aestronglyMeasurable j₁,
          integral_noise_coord h2.aestronglyMeasurable j₂]
        ring

private lemma integral_noise_mul_eq {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ meanZeroSecondMomentProbSet) (j₁ j₂ : ℤ) :
    ∫ z, z j₁ * z j₂ ∂(noiseMeasure μ : Measure (ℤ → ℝ)) =
      if j₁ = j₂ then ∫ x, x ^ 2 ∂(μ : Measure ℝ) else 0 := by
  obtain ⟨h2, hmean, _⟩ := hμ
  have hid := integrable_id_of_integrable_sq h2
  split_ifs with h
  · subst h
    simpa [sq] using integral_noise_coord h2.aestronglyMeasurable j₁
  · have hind : IndepFun (fun z : ℤ → ℝ ↦ z j₁) (fun z : ℤ → ℝ ↦ z j₂) (noiseMeasure μ) :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ (μ : Measure ℝ))).indepFun h
    have hi₁ : Integrable (fun z : ℤ → ℝ ↦ z j₁) (noiseMeasure μ) :=
      integrable_noise_coord hid j₁
    have hi₂ : Integrable (fun z : ℤ → ℝ ↦ z j₂) (noiseMeasure μ) :=
      integrable_noise_coord hid j₂
    have hm := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
      hi₁.aestronglyMeasurable hi₂.aestronglyMeasurable
    have he₁ : ∫ z, z j₁ ∂(noiseMeasure μ : Measure (ℤ → ℝ)) = 0 :=
      (integral_noise_coord hid.aestronglyMeasurable j₁).trans hmean
    rw [hm, he₁, zero_mul]

/-- Integrability and double-series expansion of `𝔼[X_n X_{n + ℓ}]` under `noiseMeasure μ`. -/
lemma linearProcess_prod_integrable_and_tsum {a : ℝ} (ha : |a| < 1)
    {μ : ProbabilityMeasure ℝ} (h2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ)) (n ℓ : ℕ) :
    Integrable (fun z : ℤ → ℝ ↦ linearProcessCoord a n z * linearProcessCoord a (n + ℓ) z)
        (noiseMeasure μ) ∧
      ∫ z, linearProcessCoord a n z * linearProcessCoord a (n + ℓ) z
          ∂(noiseMeasure μ : Measure (ℤ → ℝ)) =
        ∑' k : ℕ, ∑' m : ℕ, a ^ (k + m) *
          ∫ z, z ((n : ℤ) - (k : ℤ)) * z (((n + ℓ : ℕ) : ℤ) - (m : ℤ))
            ∂(noiseMeasure μ : Measure (ℤ → ℝ)) := by
  let P : Measure (ℤ → ℝ) := noiseMeasure μ
  let σ2 : ℝ := ∫ x, x ^ 2 ∂(μ : Measure ℝ)
  let g : ℕ → ℕ → (ℤ → ℝ) → ℝ := fun k m z ↦
    a ^ (k + m) * (z ((n : ℤ) - (k : ℤ)) * z (((n + ℓ : ℕ) : ℤ) - (m : ℤ)))
  have hpt : ∀ z : ℤ → ℝ,
      linearProcessCoord a n z * linearProcessCoord a (n + ℓ) z = ∑' k, ∑' m, g k m z := by
    intro z
    rw [linearProcessCoord_apply, linearProcessCoord_apply, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [g, pow_add]
    ring
  have hg_meas : ∀ k m, Measurable (g k m) := fun k m ↦
    measurable_const.mul ((measurable_pi_apply _).mul (measurable_pi_apply _))
  have hg_int : ∀ k m, Integrable (g k m) P := fun k m ↦
    (noise_mul_integrable_and_norm h2 _ _).1.const_mul _
  have hg_norm : ∀ k m, ∫ z, ‖g k m z‖ ∂P ≤ |a| ^ k * |a| ^ m * σ2 := fun k m ↦ by
    have hb := (noise_mul_integrable_and_norm h2 ((n : ℤ) - (k : ℤ))
      (((n + ℓ : ℕ) : ℤ) - (m : ℤ))).2
    calc ∫ z, ‖g k m z‖ ∂P
        = |a| ^ (k + m) * ∫ z, ‖z ((n : ℤ) - (k : ℤ)) * z (((n + ℓ : ℕ) : ℤ) - (m : ℤ))‖ ∂P := by
          simp only [g, norm_mul, Real.norm_eq_abs, abs_pow, integral_const_mul]
      _ ≤ |a| ^ (k + m) * σ2 := mul_le_mul_of_nonneg_left hb (pow_nonneg (abs_nonneg a) _)
      _ = |a| ^ k * |a| ^ m * σ2 := by rw [pow_add]
  have hg_sum_m : ∀ k, Summable (fun m ↦ ∫ z, ‖g k m z‖ ∂P) := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (hg_norm k) <| by
      simp_rw [mul_assoc]
      exact ((summable_geometric_of_lt_one (abs_nonneg a) ha).mul_right σ2).mul_left (|a| ^ k)
  let G : ℕ → (ℤ → ℝ) → ℝ := fun k z ↦ ∑' m, g k m z
  have hG_pack : ∀ k, Integrable (G k) P ∧
      ∫ z, ‖G k z‖ ∂P ≤ |a| ^ k * (σ2 / (1 - |a|)) ∧
      ∫ z, G k z ∂P = ∑' m, ∫ z, g k m z ∂P := fun k ↦ by
    have hp := integrable_and_ae_summable_of_summable_integral_norm (hg_meas k) (hg_int k)
      (hg_sum_m k)
    refine ⟨hp.2.1, hp.2.2.2.1.trans ?_, hp.2.2.2.2⟩
    calc ∑' m, ∫ z, ‖g k m z‖ ∂P
        ≤ ∑' m : ℕ, |a| ^ k * |a| ^ m * σ2 := by
          refine (hg_sum_m k).tsum_le_tsum (hg_norm k) ?_
          simp_rw [mul_assoc]
          exact ((summable_geometric_of_lt_one (abs_nonneg a) ha).mul_right σ2).mul_left _
      _ = |a| ^ k * (σ2 / (1 - |a|)) := by
          simp_rw [show ∀ m : ℕ, |a| ^ k * |a| ^ m * σ2 = |a| ^ k * (σ2 * |a| ^ m) by
            intro m; ring]
          rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg a) ha,
            div_eq_mul_inv]
  have hG_sum : Summable (fun k ↦ ∫ z, ‖G k z‖ ∂P) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ (hG_pack k).2.1)
      ((summable_geometric_of_lt_one (abs_nonneg a) ha).mul_right _)
  have htot := integrable_and_ae_summable_of_summable_integral_norm
    (fun k ↦ measurable_real_tsum (hg_meas k)) (fun k ↦ (hG_pack k).1) hG_sum
  simp_rw [← hpt] at htot
  refine ⟨htot.2.1, htot.2.2.2.2.trans ?_⟩
  refine tsum_congr fun k ↦ ((hG_pack k).2.2).trans ?_
  refine tsum_congr fun m ↦ ?_
  dsimp only [g, P]
  exact integral_const_mul _ _

/-- When `|a| < 1` and `μ` has finite second moment, every coordinate `x ↦ x n` belongs to `L²`
under `linearProcessLaw a μ`. -/
theorem memLp_two_coord_linearProcessLaw {a : ℝ} (ha : |a| < 1) {μ : ProbabilityMeasure ℝ}
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ)) (n : ℕ) :
    MemLp (fun x : ℕ → ℝ ↦ x n) 2 (linearProcessLaw a μ) := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply n).aestronglyMeasurable]
  have hint := (linearProcess_prod_integrable_and_tsum ha h2 n 0).1
  rw [linearProcessLaw_toMeasure,
    integrable_map_measure ((measurable_pi_apply n).pow_const 2).aestronglyMeasurable
      (measurable_linearProcessPath a).aemeasurable]
  simpa [sq, Function.comp_def] using hint

/-- For `(a, μ) ∈ yuleWalkerParamSet`, every coordinate of the linear process has zero mean. -/
theorem integral_coord_linearProcessLaw_eq_zero {a : ℝ} {μ : ProbabilityMeasure ℝ}
    (hp : (a, μ) ∈ yuleWalkerParamSet) (n : ℕ) :
    ∫ x, x n ∂(linearProcessLaw a μ : Measure (ℕ → ℝ)) = 0 := by
  have ha : |a| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet hp
  have hμ : μ ∈ meanZeroSecondMomentProbSet := hp.2
  obtain ⟨h2, hmean, _⟩ := hμ
  have h1 := integrable_abs_of_integrable_sq h2
  have hid := integrable_id_of_integrable_sq h2
  obtain ⟨hint, hsum⟩ := linearProcess_term_integrable_and_norm ha h1 (n : ℤ)
  have hf_meas : ∀ k : ℕ, Measurable (fun z : ℤ → ℝ ↦ a ^ k * z ((n : ℤ) - (k : ℤ))) :=
    fun k ↦ measurable_const.mul (measurable_pi_apply ((n : ℤ) - (k : ℤ)))
  have hpack := integrable_and_ae_summable_of_summable_integral_norm hf_meas hint hsum
  rw [linearProcessLaw_toMeasure,
    integral_map (measurable_linearProcessPath a).aemeasurable
      (measurable_pi_apply n).aestronglyMeasurable]
  change ∫ z, linearProcessCoord a n z ∂(noiseMeasure μ : Measure (ℤ → ℝ)) = 0
  rw [show (fun z ↦ linearProcessCoord a n z) = fun z ↦ ∑' k : ℕ, a ^ k * z ((n : ℤ) - (k : ℤ))
    from funext (linearProcessCoord_apply a n), hpack.2.2.2.2]
  have hterm : ∀ k : ℕ,
      ∫ z, a ^ k * z ((n : ℤ) - (k : ℤ)) ∂(noiseMeasure μ : Measure (ℤ → ℝ)) = 0 := fun k ↦ by
    rw [integral_const_mul,
      (integral_noise_coord hid.aestronglyMeasurable ((n : ℤ) - (k : ℤ))).trans hmean,
      mul_zero]
  simp_rw [hterm]
  exact tsum_zero

/-- **Autocovariance formula**: for `(a, μ) ∈ yuleWalkerParamSet`, `n, ℓ : ℕ`,
`𝔼^{(a, μ)}[X_n X_{n + ℓ}] = a^ℓ * (∫ x^2 dμ) / (1 - a^2)`. -/
theorem integral_mul_coord_linearProcessLaw {a : ℝ} {μ : ProbabilityMeasure ℝ}
    (hp : (a, μ) ∈ yuleWalkerParamSet) (n ℓ : ℕ) :
    ∫ x, x n * x (n + ℓ) ∂(linearProcessLaw a μ : Measure (ℕ → ℝ)) =
      a ^ ℓ * (∫ x, x ^ 2 ∂(μ : Measure ℝ)) / (1 - a ^ 2) := by
  have ha : |a| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet hp
  have hμ : μ ∈ meanZeroSecondMomentProbSet := hp.2
  have ha2 : a ^ 2 < 1 := by
    have h1 : |a| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ha (abs_nonneg a) two_ne_zero
    simpa [sq_abs] using h1
  have hmeas_prod : AEStronglyMeasurable (fun x : ℕ → ℝ ↦ x n * x (n + ℓ))
      ((noiseMeasure μ : Measure (ℤ → ℝ)).map (linearProcessPath a)) :=
    ((measurable_pi_apply n).mul (measurable_pi_apply (n + ℓ))).aestronglyMeasurable
  rw [linearProcessLaw_toMeasure,
    integral_map (measurable_linearProcessPath a).aemeasurable hmeas_prod]
  change ∫ z, linearProcessCoord a n z * linearProcessCoord a (n + ℓ) z
      ∂(noiseMeasure μ : Measure (ℤ → ℝ)) = _
  rw [(linearProcess_prod_integrable_and_tsum ha hμ.1 n ℓ).2]
  simp_rw [fun k m ↦ integral_noise_mul_eq hμ ((n : ℤ) - (k : ℤ))
    (((n + ℓ : ℕ) : ℤ) - (m : ℤ))]
  have hinter : ∀ k : ℕ,
      (∑' m : ℕ, a ^ (k + m) *
        (if (n : ℤ) - (k : ℤ) = ((n + ℓ : ℕ) : ℤ) - (m : ℤ) then
          ∫ x, x ^ 2 ∂(μ : Measure ℝ) else 0)) =
        a ^ ℓ * (∫ x, x ^ 2 ∂(μ : Measure ℝ)) * (a ^ 2) ^ k := by
    intro k
    rw [tsum_eq_single (k + ℓ)]
    · have heq : (n : ℤ) - (k : ℤ) = ((n + ℓ : ℕ) : ℤ) - ((k + ℓ : ℕ) : ℤ) := by omega
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd heq hc,
        show k + (k + ℓ) = ℓ + 2 * k by omega, pow_add, pow_mul]
      ring
    · intro m hm
      have hne : (n : ℤ) - (k : ℤ) ≠ ((n + ℓ : ℕ) : ℤ) - (m : ℤ) := by omega
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, mul_zero]
  simp_rw [hinter]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg a) ha2, div_eq_mul_inv]

/-- For `(a, μ) ∈ yuleWalkerParamSet`, the stationary variance `𝔼^{(a, μ)}[X_n^2]` equals
`(∫ x^2 dμ) / (1 - a^2)` and is strictly positive (for all `a ∈ (-1, 1)`, including `a = 0`). -/
theorem integral_sq_coord_linearProcessLaw_pos {a : ℝ} {μ : ProbabilityMeasure ℝ}
    (hp : (a, μ) ∈ yuleWalkerParamSet) (n : ℕ) :
    ∫ x, (x n) ^ 2 ∂(linearProcessLaw a μ : Measure (ℕ → ℝ)) =
      (∫ x, x ^ 2 ∂(μ : Measure ℝ)) / (1 - a ^ 2) ∧
      0 < ∫ x, (x n) ^ 2 ∂(linearProcessLaw a μ : Measure (ℕ → ℝ)) := by
  have ha : |a| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet hp
  have hμ : μ ∈ meanZeroSecondMomentProbSet := hp.2
  have ha2 : a ^ 2 < 1 := by
    have h1 : |a| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ha (abs_nonneg a) two_ne_zero
    simpa [sq_abs] using h1
  have heq : ∫ x, (x n) ^ 2 ∂(linearProcessLaw a μ : Measure (ℕ → ℝ)) =
      (∫ x, x ^ 2 ∂(μ : Measure ℝ)) / (1 - a ^ 2) := by
    simpa [sq] using integral_mul_coord_linearProcessLaw hp n 0
  exact ⟨heq, heq ▸ div_pos hμ.2.2 (sub_pos.mpr ha2)⟩

/-- **Yule–Walker population identity**: for all `(a, μ) ∈ yuleWalkerParamSet` (including `a = 0`),
`𝔼^{(a, μ)}[X_0 X_1] / 𝔼^{(a, μ)}[X_0^2] = a`. -/
theorem autocov_ratio_linearProcessLaw {a : ℝ} {μ : ProbabilityMeasure ℝ}
    (hp : (a, μ) ∈ yuleWalkerParamSet) :
    (∫ x, x 0 * x 1 ∂(linearProcessLaw a μ : Measure (ℕ → ℝ))) /
      (∫ x, (x 0) ^ 2 ∂(linearProcessLaw a μ : Measure (ℕ → ℝ))) = a := by
  obtain ⟨h0_eq, h0_pos⟩ := integral_sq_coord_linearProcessLaw_pos hp 0
  have h1_eq := integral_mul_coord_linearProcessLaw hp 0 1
  simp only [zero_add, pow_one] at h1_eq
  rw [h1_eq, mul_div_assoc, ← h0_eq]
  exact mul_div_cancel_right₀ a h0_pos.ne'

end Papers.arxiv_1406_7711
