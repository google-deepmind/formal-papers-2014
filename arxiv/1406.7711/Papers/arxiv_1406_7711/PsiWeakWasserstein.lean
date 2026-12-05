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

public import Papers.arxiv_1406_7711.PsiRobustness
public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Quantile

/-!
# $\psi_1$-Weak Topology, $L^1$-Wasserstein Metrization, and AVaR Setup

This module establishes the shared definitions and metrization bridge for the Average Value at
Risk collective premium example of Subsection 3.1.3 (Example 3.9 and Lemma 3.10,
`main.tex` L608–650) of Henryk Zähle, *"A definition of qualitative robustness for general point
estimators, and examples"* (`arXiv:1406.7711v1`):

1. **Definitions and basic identities**:
   `avarFunctional`, `mem_psiProbSet_psiPow_one_iff`,
   `mem_psiProbSet_psiPow_one_iff_hasFiniteMoment`, `convPowerProba`, `avarCollectiveFunctional`,
   `avarCollectiveEst`, and `wassersteinOneDist`.
2. **Choquet CDF representation of Average Value at Risk**:
   `avarFunctional_eq_cdf_integral`.
3. **$L^1$-Wasserstein metrization of the $\psi_1$-weak topology**:
   `wassersteinEDist_one_ne_top_of_mem`, `isMetricFun_wassersteinOneDist`, and
   `metrizes_psiWeakTopology_wassersteinOneDist`.

## Main declarations

- `avarFunctional`, `mem_psiProbSet_psiPow_one_iff`,
  `mem_psiProbSet_psiPow_one_iff_hasFiniteMoment`.
- `convPowerProba`, `avarCollectiveFunctional`, `avarCollectiveEst`, `wassersteinOneDist`,
  `wassersteinEDist_one_ne_top_of_mem`.
- `avarFunctional_eq_cdf_integral`, `isMetricFun_wassersteinOneDist`,
  `metrizes_psiWeakTopology_wassersteinOneDist`.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v1`):
- Example 3.9 and Eq. (19) (L614–632): `avarFunctional`,
  `convPowerProba`, `avarCollectiveFunctional`, `avarCollectiveEst`,
  `avarFunctional_eq_cdf_integral`.
- Lemma 3.10 proof (`main.tex` L641): `wassersteinOneDist`,
  `isMetricFun_wassersteinOneDist`, `metrizes_psiWeakTopology_wassersteinOneDist`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

section PsiWeakWassersteinSetup

/-- Average Value at Risk (Expected Shortfall) functional `ℛ_α(μ)` on `ProbabilityMeasure ℝ`. -/
def avarFunctional (α : ℝ) (μ : ProbabilityMeasure ℝ) : ℝ :=
  ProbabilityTheory.expectedShortfall (μ : Measure ℝ) (1 - α)

/-- Definitional expansion of `avarFunctional`. -/
lemma avarFunctional_def (α : ℝ) :
    avarFunctional α =
      fun μ : ProbabilityMeasure ℝ ↦ ProbabilityTheory.expectedShortfall (μ : Measure ℝ) (1 - α) :=
  by rfl

/-- Evaluation of `avarFunctional`. -/
@[simp, grind =]
lemma avarFunctional_apply (α : ℝ) (μ : ProbabilityMeasure ℝ) :
    avarFunctional α μ = ProbabilityTheory.expectedShortfall (μ : Measure ℝ) (1 - α) := by
  rfl

/-- Membership in `psiProbSet (psiPow 1)` on `ℝ` is equivalent to `Integrable id (μ : Measure ℝ)`.
-/
theorem mem_psiProbSet_psiPow_one_iff (μ : ProbabilityMeasure ℝ) :
    μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)) ↔
      Integrable (id : ℝ → ℝ) (μ : Measure ℝ) := by
  rw [MeasureTheory.mem_psiProbSet_iff]
  have hpsi : (MeasureTheory.psiPow (1 : ℝ) : ℝ → ℝ) = fun x : ℝ ↦ 1 + |x| := by
    ext x; simp [MeasureTheory.psiPow_apply, Real.norm_eq_abs]
  rw [hpsi]
  refine ⟨fun hint ↦ hint.mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_), fun hint ↦ (integrable_const (1 : ℝ)).add hint.abs⟩
  rw [id_eq, Real.norm_eq_abs]; linarith [abs_nonneg x]

/-- Membership in `psiProbSet (psiPow 1)` on `ℝ` is equivalent to `HasFiniteMoment 1`. -/
theorem mem_psiProbSet_psiPow_one_iff_hasFiniteMoment (μ : ProbabilityMeasure ℝ) :
    μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)) ↔
      TauCeti.HasFiniteMoment 1 (μ : Measure ℝ) := by
  rw [mem_psiProbSet_psiPow_one_iff]
  refine ⟨fun hint ↦ ?_, fun hmom ↦ by simpa [id_eq] using hmom.memLp_id.integrable le_rfl⟩
  refine (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
    (continuous_const.edist continuous_id).measurable.aestronglyMeasurable).mpr ?_
  have hnorm : (fun y : ℝ ↦ edist (0 : ℝ) y) = fun y : ℝ ↦ ‖(y : ℝ)‖ₑ := by
    ext y; simp [edist_dist, dist_zero_left, Real.eNorm_eq_ofReal_abs]
  rw [hnorm]; exact (memLp_one_iff_integrable.mpr hint).eNorm

/-- The `n`-fold additive convolution power of a probability measure on `ℝ`. -/
def convPowerProba (n : ℕ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(μ : Measure ℝ).convolutionPower n, inferInstance⟩

/-- Definitional expansion of `convPowerProba`. -/
lemma convPowerProba_def (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    convPowerProba n μ = ⟨(μ : Measure ℝ).convolutionPower n, inferInstance⟩ := by
  rfl

/-- Underlying measure of `convPowerProba`. -/
@[simp, grind =]
lemma convPowerProba_toMeasure (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    (convPowerProba n μ : Measure ℝ) = (μ : Measure ℝ).convolutionPower n := by
  rfl

/-- Zeroth convolution power is `diracProba 0`. -/
lemma convPowerProba_zero (μ : ProbabilityMeasure ℝ) :
    convPowerProba 0 μ = MeasureTheory.diracProba (0 : ℝ) :=
  ProbabilityMeasure.toMeasure_injective <| by
    simp [convPowerProba_toMeasure, Measure.convolutionPower_zero]; rfl

/-- First convolution power is `μ`. -/
lemma convPowerProba_one (μ : ProbabilityMeasure ℝ) : convPowerProba 1 μ = μ :=
  ProbabilityMeasure.toMeasure_injective <| by
    rw [convPowerProba_toMeasure, Measure.convolutionPower_one]

/-- Successor convolution power satisfies `convPowerProba (n + 1) μ = μ^{*n} ∗ μ`. -/
lemma convPowerProba_succ_toMeasure (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    (convPowerProba (n + 1) μ : Measure ℝ) = (convPowerProba n μ : Measure ℝ) ∗ (μ : Measure ℝ) :=
  by rw [convPowerProba_toMeasure, convPowerProba_toMeasure, Measure.convolutionPower_succ]

/-- Convolution power of a Dirac measure on `ℝ`. -/
lemma convPowerProba_dirac (n : ℕ) (c : ℝ) :
    convPowerProba n (MeasureTheory.diracProba c) = MeasureTheory.diracProba ((n : ℝ) * c) :=
  ProbabilityMeasure.toMeasure_injective <| by
    rw [convPowerProba_toMeasure]
    change ((Measure.dirac c).convolutionPower n) = Measure.dirac ((n : ℝ) * c)
    rw [Measure.convolutionPower_dirac, nsmul_eq_mul]

/-- Collective-premium statistical functional `T_n(μ) = ℛ_α(μ^{*n}) / n` (`1 ≤ n`, `0` at `n = 0`).
-/
def avarCollectiveFunctional (α : ℝ) (n : ℕ) (μ : ProbabilityMeasure ℝ) : ℝ :=
  if 1 ≤ n then avarFunctional α (convPowerProba n μ) / (n : ℝ) else 0

/-- Definitional expansion of `avarCollectiveFunctional`. -/
lemma avarCollectiveFunctional_def (α : ℝ) :
    avarCollectiveFunctional α = fun n μ ↦
      if 1 ≤ n then avarFunctional α (convPowerProba n μ) / (n : ℝ) else 0 := by
  rfl

/-- Evaluation of `avarCollectiveFunctional`. -/
@[simp, grind =]
lemma avarCollectiveFunctional_apply (α : ℝ) (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    avarCollectiveFunctional α n μ =
      if 1 ≤ n then avarFunctional α (convPowerProba n μ) / (n : ℝ) else 0 := by
  rfl

/-- Plug-in estimator `T̂_n(x) = ℛ_α(m̂_n(x)^{*n}) / n` for the AVaR collective premium. -/
def avarCollectiveEst (α : ℝ) : ℕ → (ℕ → ℝ) → ℝ :=
  plugInEst (avarCollectiveFunctional α)

/-- Definitional expansion of `avarCollectiveEst`. -/
lemma avarCollectiveEst_def (α : ℝ) :
    avarCollectiveEst α = plugInEst (avarCollectiveFunctional α) := by
  rfl

/-- Evaluation of `avarCollectiveEst`. -/
@[simp, grind =]
lemma avarCollectiveEst_apply (α : ℝ) (n : ℕ) (x : ℕ → ℝ) :
    avarCollectiveEst α n x = avarCollectiveFunctional α n (empProbMeasure n x) := by
  rw [avarCollectiveEst_def, plugInEst_apply]

/-- Real-valued `L^1`-Wasserstein distance `W_1(μ, ν)` between probability measures on `ℝ`. -/
def wassersteinOneDist (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 1 (μ : Measure ℝ) (ν : Measure ℝ)).toReal

/-- Definitional expansion of `wassersteinOneDist`. -/
lemma wassersteinOneDist_def :
    wassersteinOneDist = fun μ ν : ProbabilityMeasure ℝ ↦
      (TauCeti.wassersteinEDist 1 (μ : Measure ℝ) (ν : Measure ℝ)).toReal := by
  rfl

/-- Evaluation of `wassersteinOneDist`. -/
@[simp, grind =]
lemma wassersteinOneDist_apply (μ ν : ProbabilityMeasure ℝ) :
    wassersteinOneDist μ ν = (TauCeti.wassersteinEDist 1 (μ : Measure ℝ) (ν : Measure ℝ)).toReal :=
  by rfl

/-- Finiteness of `wassersteinEDist 1 μ ν` for measures in `psiProbSet (psiPow 1)`. -/
theorem wassersteinEDist_one_ne_top_of_mem {μ ν : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)))
    (hν : ν ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) :
    TauCeti.wassersteinEDist 1 (μ : Measure ℝ) (ν : Measure ℝ) ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    ((mem_psiProbSet_psiPow_one_iff_hasFiniteMoment μ).mp hμ)).mp
    ((mem_psiProbSet_psiPow_one_iff_hasFiniteMoment ν).mp hν)

private lemma integrable_cdf_sub_cdf_of_mem {μ ν : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)))
    (hν : ν ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) :
    Integrable (fun s : ℝ ↦ ProbabilityTheory.cdf (μ : Measure ℝ) s -
      ProbabilityTheory.cdf (ν : Measure ℝ) s) := by
  have hfin := wassersteinEDist_one_ne_top_of_mem hμ hν
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub] at hfin
  exact ⟨((ProbabilityTheory.monotone_cdf (μ : Measure ℝ)).measurable.sub
    (ProbabilityTheory.monotone_cdf (ν : Measure ℝ)).measurable).aestronglyMeasurable,
    lt_top_iff_ne_top.mpr hfin⟩

private lemma setLIntegral_quantile_pos_eq {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ProbabilityMeasure ℝ) :
    ∫⁻ u in Ioo (1 - α) 1, ENNReal.ofReal (max ((μ : Measure ℝ).quantile u) 0) =
      ∫⁻ x in Ici (0 : ℝ),
        ENNReal.ofReal (1 - max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < (μ : Measure ℝ).quantile z.1}
  let ind : ℝ × ℝ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hS_meas : Measurable ind :=
    measurable_one.indicator <| measurableSet_lt measurable_snd
      ((Measure.measurable_quantile (μ : Measure ℝ)).comp measurable_fst)
  have h_lhs : ∫⁻ u in Ioo (1 - α) 1, ENNReal.ofReal (max ((μ : Measure ℝ).quantile u) 0) =
      ∫⁻ u in Ioo (1 - α) 1, ∫⁻ x in Ici (0 : ℝ), ind (u, x) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have h_eq : ∀ x ∈ Ici (0 : ℝ), ind (u, x) =
        (Set.Ico 0 ((μ : Measure ℝ).quantile u)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
      fun x (hx : 0 ≤ x) ↦ by
        dsimp only [ind]
        by_cases h : x < (μ : Measure ℝ).quantile u
        · rw [Set.indicator_of_mem (show (u, x) ∈ S from h),
            Set.indicator_of_mem (show x ∈ Ico 0 ((μ : Measure ℝ).quantile u) from ⟨hx, h⟩)]
        · rw [Set.indicator_of_notMem (show (u, x) ∉ S from h),
            Set.indicator_of_notMem (fun (h' : x ∈ Ico 0 ((μ : Measure ℝ).quantile u)) ↦ h h'.2)]
    rw [setLIntegral_congr_fun measurableSet_Ici h_eq, lintegral_indicator measurableSet_Ico,
      setLIntegral_one, Measure.restrict_apply measurableSet_Ico]
    rcases le_or_gt 0 ((μ : Measure ℝ).quantile u) with hq0 | hq0
    · rw [inter_eq_left.mpr fun _ (hx : _ ∈ Ico _ _) ↦ hx.1, Real.volume_Ico, sub_zero,
        max_eq_left hq0]
    · rw [Ico_eq_empty (not_lt.mpr hq0.le), empty_inter, measure_empty, max_eq_right hq0.le,
        ENNReal.ofReal_zero]
  have h_rhs : ∫⁻ x in Ici (0 : ℝ),
        ENNReal.ofReal (1 - max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) =
      ∫⁻ x in Ici (0 : ℝ), ∫⁻ u in Ioo (1 - α) 1, ind (u, x) := by
    refine setLIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
    have hslice : ∀ u ∈ Ioo (1 - α) 1, ind (u, x) =
        (Ioo (max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) 1).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) u := fun u hu ↦ by
      have hu0 : 0 < u := (sub_nonneg.mpr hα.2.le).trans_lt hu.1
      have hq_iff := Measure.lt_quantile_iff (μ : Measure ℝ) (x := x) hu0 hu.2
      dsimp only [ind]
      by_cases h1 : x < (μ : Measure ℝ).quantile u
      · have hu_mem : u ∈ Ioo (max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) 1 :=
          ⟨max_lt (hq_iff.mp h1) hu.1, hu.2⟩
        rw [Set.indicator_of_mem (show (u, x) ∈ S from h1), Set.indicator_of_mem hu_mem]
      · have hc : u ≤ ProbabilityTheory.cdf (μ : Measure ℝ) x :=
          not_lt.mp (fun hc ↦ h1 (hq_iff.mpr hc))
        have hu_nmem : u ∉ Ioo (max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) 1 :=
          fun h ↦ not_lt.mpr hc ((le_max_left _ _).trans_lt h.1)
        rw [Set.indicator_of_notMem (show (u, x) ∉ S from h1), Set.indicator_of_notMem hu_nmem]
    have hsub_oo : Ioo (max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) 1 ⊆
        Ioo (1 - α) 1 := fun u hu ↦ ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩
    rw [setLIntegral_congr_fun measurableSet_Ioo hslice, lintegral_indicator measurableSet_Ioo,
      setLIntegral_one, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_oo,
      Real.volume_Ioo]
  rw [h_lhs, h_rhs]; exact lintegral_lintegral_swap hS_meas.aemeasurable

private lemma setLIntegral_quantile_neg_eq {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ProbabilityMeasure ℝ) :
    ∫⁻ u in Ioo (1 - α) 1, ENNReal.ofReal (max (-((μ : Measure ℝ).quantile u)) 0) =
      ∫⁻ x in Iio (0 : ℝ),
        ENNReal.ofReal (max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | (μ : Measure ℝ).quantile z.1 ≤ z.2}
  let ind : ℝ × ℝ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hS_meas : Measurable ind :=
    measurable_one.indicator <| measurableSet_le
      ((Measure.measurable_quantile (μ : Measure ℝ)).comp measurable_fst) measurable_snd
  have h_lhs : ∫⁻ u in Ioo (1 - α) 1, ENNReal.ofReal (max (-((μ : Measure ℝ).quantile u)) 0) =
      ∫⁻ u in Ioo (1 - α) 1, ∫⁻ x in Iio (0 : ℝ), ind (u, x) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have h_eq : ∀ x ∈ Iio (0 : ℝ), ind (u, x) =
        (Set.Ici ((μ : Measure ℝ).quantile u)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x _ ↦ by
      dsimp only [ind]
      by_cases h : (μ : Measure ℝ).quantile u ≤ x
      · rw [Set.indicator_of_mem (show (u, x) ∈ S from h),
          Set.indicator_of_mem (show x ∈ Ici ((μ : Measure ℝ).quantile u) from h)]
      · rw [Set.indicator_of_notMem (show (u, x) ∉ S from h), Set.indicator_of_notMem h]
    rw [setLIntegral_congr_fun measurableSet_Iio h_eq, lintegral_indicator measurableSet_Ici,
      setLIntegral_one, Measure.restrict_apply measurableSet_Ici]
    rcases le_or_gt ((μ : Measure ℝ).quantile u) 0 with hq0 | hq0
    · rw [show Ici ((μ : Measure ℝ).quantile u) ∩ Iio 0 = Ico ((μ : Measure ℝ).quantile u) 0
          from rfl, Real.volume_Ico, zero_sub, max_eq_left (neg_nonneg.mpr hq0)]
    · have hinter : Ici ((μ : Measure ℝ).quantile u) ∩ Iio 0 = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ hx.2.not_ge (hq0.le.trans hx.1)
      rw [hinter, measure_empty, max_eq_right (neg_nonpos.mpr hq0.le), ENNReal.ofReal_zero]
  have h_rhs : ∫⁻ x in Iio (0 : ℝ),
        ENNReal.ofReal (max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) =
      ∫⁻ x in Iio (0 : ℝ), ∫⁻ u in Ioo (1 - α) 1, ind (u, x) := by
    refine setLIntegral_congr_fun measurableSet_Iio fun x _ ↦ ?_
    have hslice : ∀ u ∈ Ioo (1 - α) 1, ind (u, x) =
        (Ioc (1 - α) (ProbabilityTheory.cdf (μ : Measure ℝ) x)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) u := fun u hu ↦ by
      have hu0 : 0 < u := (sub_nonneg.mpr hα.2.le).trans_lt hu.1
      have hq_iff := Measure.quantile_le_iff (μ : Measure ℝ) (x := x) hu0 hu.2
      dsimp only [ind]
      by_cases h1 : (μ : Measure ℝ).quantile u ≤ x
      · have hu_mem : u ∈ Ioc (1 - α) (ProbabilityTheory.cdf (μ : Measure ℝ) x) :=
          ⟨hu.1, hq_iff.mp h1⟩
        rw [Set.indicator_of_mem (show (u, x) ∈ S from h1), Set.indicator_of_mem hu_mem]
      · have hc : ProbabilityTheory.cdf (μ : Measure ℝ) x < u :=
          not_le.mp (fun hc ↦ h1 (hq_iff.mpr hc))
        have hu_nmem : u ∉ Ioc (1 - α) (ProbabilityTheory.cdf (μ : Measure ℝ) x) :=
          fun h ↦ not_le.mpr hc h.2
        rw [Set.indicator_of_notMem (show (u, x) ∉ S from h1), Set.indicator_of_notMem hu_nmem]
    rw [setLIntegral_congr_fun measurableSet_Ioo hslice, lintegral_indicator measurableSet_Ioc,
      setLIntegral_one, Measure.restrict_apply measurableSet_Ioc]
    rcases le_or_gt (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α) with hc | hc
    · rw [Ioc_eq_empty (not_lt.mpr hc), empty_inter, measure_empty,
        max_eq_right (sub_nonpos.mpr hc), ENNReal.ofReal_zero]
    · have hsub1 : Ioo (1 - α) (ProbabilityTheory.cdf (μ : Measure ℝ) x) ⊆
          Ioc (1 - α) (ProbabilityTheory.cdf (μ : Measure ℝ) x) ∩ Ioo (1 - α) 1 :=
        fun u ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h1, h2.trans_le (ProbabilityTheory.cdf_le_one _ _)⟩
      have hvol : volume (Ioc (1 - α) (ProbabilityTheory.cdf (μ : Measure ℝ) x) ∩
          Ioo (1 - α) 1) = ENNReal.ofReal (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) :=
        le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_Ioc)
          (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
      rw [hvol, max_eq_left (sub_pos.mpr hc).le]
  rw [h_lhs, h_rhs]; exact lintegral_lintegral_swap hS_meas.aemeasurable

private lemma integrableOn_one_sub_cdf_Ici {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) :
    IntegrableOn (fun x : ℝ ↦ 1 - ProbabilityTheory.cdf (μ : Measure ℝ) x) (Ici 0) := by
  have hcdf := integrable_cdf_sub_cdf_of_mem hμ (MeasureTheory.diracProba_mem_psiProbSet
    (MeasureTheory.continuous_psiPow 1).measurable 0)
  have heq : EqOn (fun x : ℝ ↦ -(ProbabilityTheory.cdf (μ : Measure ℝ) x -
      ProbabilityTheory.cdf (MeasureTheory.diracProba (0 : ℝ) : Measure ℝ) x))
      (fun x : ℝ ↦ 1 - ProbabilityTheory.cdf (μ : Measure ℝ) x) (Ici 0) :=
    fun x (hx : 0 ≤ x) ↦ by
      change -(ProbabilityTheory.cdf (μ : Measure ℝ) x -
        ProbabilityTheory.cdf (Measure.dirac (0 : ℝ)) x) = _
      rw [TauCeti.Probability.cdf_dirac 0 x, ite_eq_left_of_eq_true _ _ (eq_true hx)]; ring
  exact hcdf.neg.integrableOn.congr_fun heq measurableSet_Ici

private lemma integrableOn_cdf_Iio {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) :
    IntegrableOn (fun x : ℝ ↦ ProbabilityTheory.cdf (μ : Measure ℝ) x) (Iio 0) := by
  have hcdf := integrable_cdf_sub_cdf_of_mem hμ (MeasureTheory.diracProba_mem_psiProbSet
    (MeasureTheory.continuous_psiPow 1).measurable 0)
  have heq : EqOn (fun x : ℝ ↦ ProbabilityTheory.cdf (μ : Measure ℝ) x -
      ProbabilityTheory.cdf (MeasureTheory.diracProba (0 : ℝ) : Measure ℝ) x)
      (fun x : ℝ ↦ ProbabilityTheory.cdf (μ : Measure ℝ) x) (Iio 0) :=
    fun x (hx : x < 0) ↦ by
      change ProbabilityTheory.cdf (μ : Measure ℝ) x -
        ProbabilityTheory.cdf (Measure.dirac (0 : ℝ)) x = _
      rw [TauCeti.Probability.cdf_dirac 0 x,
        ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hx)), sub_zero]
  exact hcdf.integrableOn.congr_fun heq measurableSet_Iio

private lemma integrableOn_avar_pos_cdf {α : ℝ} (hα : α ∈ Ioo 0 1) {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) :
    IntegrableOn (fun x : ℝ ↦
      1 - α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) (Ici 0) := by
  have hm : Measurable (fun x : ℝ ↦
      1 - α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) :=
    measurable_const.sub (measurable_const.mul
      (((ProbabilityTheory.monotone_cdf _).measurable.sub measurable_const).max measurable_const))
  refine ((integrableOn_one_sub_cdf_Ici hμ).const_mul α⁻¹).mono'
    hm.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x _
  have hc1 := ProbabilityTheory.cdf_le_one (μ : Measure ℝ) x
  have hval0 : 0 ≤ 1 - α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0 := by
    have hmul : α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (max_le (by linarith) hα.1.le)
        (inv_nonneg.mpr hα.1.le)).trans_eq (inv_mul_cancel₀ hα.1.ne')
    linarith
  have hle' : α - max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0 ≤
      1 - ProbabilityTheory.cdf (μ : Measure ℝ) x := by
    linarith [le_max_left (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0]
  have hα_mul : α⁻¹ * (α - max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) =
      1 - α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0 := by
    rw [mul_sub, inv_mul_cancel₀ hα.1.ne']
  rw [Real.norm_eq_abs, abs_of_nonneg hval0]
  exact hα_mul.symm.trans_le (mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hα.1.le))

private lemma integrableOn_avar_neg_cdf {α : ℝ} (hα : α ∈ Ioo 0 1) {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) :
    IntegrableOn (fun x : ℝ ↦
      α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) (Iio 0) := by
  have hm : Measurable (fun x : ℝ ↦
      α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) :=
    measurable_const.mul
      (((ProbabilityTheory.monotone_cdf _).measurable.sub measurable_const).max measurable_const)
  refine ((integrableOn_cdf_Iio hμ).const_mul α⁻¹).mono' hm.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x _
  have hmax := max_le (by linarith [hα.2] : ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α) ≤
    ProbabilityTheory.cdf (μ : Measure ℝ) x) (ProbabilityTheory.cdf_nonneg _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hα.1.le) (le_max_right _ _))]
  exact mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr hα.1.le)

/-- Choquet CDF representation of Average Value at Risk: for `α ∈ Ioo 0 1` and `μ ∈ M_1^{ψ_1}(ℝ)`,
`ℛ_α(μ) = -∫_{(-∞, 0)} g_α(F_μ(x)) dx + ∫_{[0, ∞)} (1 - g_α(F_μ(x))) dx` where
`g_α(s) = α⁻¹ * max (s - (1 - α)) 0`. -/
theorem avarFunctional_eq_cdf_integral {α : ℝ} (hα : α ∈ Ioo 0 1) {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) :
    avarFunctional α μ =
      -(∫ x in Iio (0 : ℝ), α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) +
        ∫ x in Ici (0 : ℝ),
          (1 - α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) := by
  have hq_int : IntegrableOn (μ : Measure ℝ).quantile (Ioo (1 - α) 1) :=
    ((Measure.integrableOn_quantile_iff (μ : Measure ℝ)).mpr
      ((mem_psiProbSet_psiPow_one_iff μ).mp hμ)).mono_set
      (Ioo_subset_Ioo (sub_nonneg.mpr hα.2.le) le_rfl)
  have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioo (1 - α) 1) := integrableOn_const (by simp)
  have hq_pos_int : IntegrableOn (fun u ↦ max ((μ : Measure ℝ).quantile u) 0) (Ioo (1 - α) 1) :=
    hq_int.sup hzero
  have hq_neg_int : IntegrableOn (fun u ↦ max (-((μ : Measure ℝ).quantile u)) 0)
      (Ioo (1 - α) 1) := hq_int.neg.sup hzero
  have h_pos_eq : ∫ u in Ioo (1 - α) 1, max ((μ : Measure ℝ).quantile u) 0 =
      ∫ x in Ici (0 : ℝ), (1 - max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) := by
    have hR_int : IntegrableOn (fun x : ℝ ↦
        1 - max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) (Ici 0) := by
      have heq : (fun x : ℝ ↦ 1 - max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) =
          fun x ↦ α * (1 - α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) := by
        ext x; rcases le_or_gt (1 - α) (ProbabilityTheory.cdf (μ : Measure ℝ) x) with h | h
        · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; field_simp [hα.1.ne']; ring
        · rw [max_eq_right h.le, max_eq_right (sub_nonpos.mpr h.le)]; field_simp [hα.1.ne']; ring
      rw [heq]; exact (integrableOn_avar_pos_cdf hα hμ).const_mul α
    have hL : ENNReal.ofReal (∫ u in Ioo (1 - α) 1, max ((μ : Measure ℝ).quantile u) 0) =
        ∫⁻ u in Ioo (1 - α) 1, ENNReal.ofReal (max ((μ : Measure ℝ).quantile u) 0) :=
      ofReal_integral_eq_lintegral_ofReal hq_pos_int
        (Eventually.of_forall fun u ↦ le_max_right ((μ : Measure ℝ).quantile u) 0)
    have hR : ENNReal.ofReal (∫ x in Ici (0 : ℝ),
          1 - max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) =
        ∫⁻ x in Ici (0 : ℝ),
          ENNReal.ofReal (1 - max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) :=
      ofReal_integral_eq_lintegral_ofReal hR_int (Eventually.of_forall fun x ↦
        sub_nonneg.mpr (max_le (ProbabilityTheory.cdf_le_one _ _) (sub_le_self 1 hα.1.le)))
    have hto := congrArg ENNReal.toReal
      (hL.trans ((setLIntegral_quantile_pos_eq hα μ).trans hR.symm))
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_right _ (0 : ℝ)),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ sub_nonneg.mpr
        (max_le (ProbabilityTheory.cdf_le_one _ _) (sub_le_self 1 hα.1.le)))] at hto
  have h_neg_eq : ∫ u in Ioo (1 - α) 1, max (-((μ : Measure ℝ).quantile u)) 0 =
      ∫ x in Iio (0 : ℝ), max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0 := by
    have hR_int : IntegrableOn (fun x : ℝ ↦
        max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) (Iio 0) := by
      have heq : (fun x : ℝ ↦ max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) =
          fun x ↦ α * (α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) := by
        ext x; rw [← mul_assoc, mul_inv_cancel₀ hα.1.ne', one_mul]
      rw [heq]; exact (integrableOn_avar_neg_cdf hα hμ).const_mul α
    have hL : ENNReal.ofReal (∫ u in Ioo (1 - α) 1, max (-((μ : Measure ℝ).quantile u)) 0) =
        ∫⁻ u in Ioo (1 - α) 1, ENNReal.ofReal (max (-((μ : Measure ℝ).quantile u)) 0) :=
      ofReal_integral_eq_lintegral_ofReal hq_neg_int
        (Eventually.of_forall fun u ↦ le_max_right (-((μ : Measure ℝ).quantile u)) 0)
    have hR : ENNReal.ofReal (∫ x in Iio (0 : ℝ),
          max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) =
        ∫⁻ x in Iio (0 : ℝ),
          ENNReal.ofReal (max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) :=
      ofReal_integral_eq_lintegral_ofReal hR_int (Eventually.of_forall fun _ ↦ le_max_right _ 0)
    have hto := congrArg ENNReal.toReal
      (hL.trans ((setLIntegral_quantile_neg_eq hα μ).trans hR.symm))
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_right _ (0 : ℝ)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_right _ (0 : ℝ))] at hto
  have hq_split : ∫ u in Ioo (1 - α) 1, (μ : Measure ℝ).quantile u =
      (∫ u in Ioo (1 - α) 1, max ((μ : Measure ℝ).quantile u) 0) -
        ∫ u in Ioo (1 - α) 1, max (-((μ : Measure ℝ).quantile u)) 0 := by
    have hcongr : ∫ u in Ioo (1 - α) 1,
        (max ((μ : Measure ℝ).quantile u) 0 - max (-((μ : Measure ℝ).quantile u)) 0) =
        ∫ u in Ioo (1 - α) 1, (μ : Measure ℝ).quantile u :=
      setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
        rcases le_or_gt ((μ : Measure ℝ).quantile u) 0 with hq | hq
        · rw [max_eq_right hq, max_eq_left (neg_nonneg.mpr hq)]; ring
        · rw [max_eq_left hq.le, max_eq_right (neg_nonpos.mpr hq.le)]; ring
    exact hcongr.symm.trans (integral_sub hq_pos_int hq_neg_int)
  have h_pos_simpl :
      α⁻¹ * ∫ x in Ici (0 : ℝ), (1 - max (ProbabilityTheory.cdf (μ : Measure ℝ) x) (1 - α)) =
        ∫ x in Ici (0 : ℝ),
          (1 - α⁻¹ * max (ProbabilityTheory.cdf (μ : Measure ℝ) x - (1 - α)) 0) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
    rcases le_or_gt (1 - α) (ProbabilityTheory.cdf (μ : Measure ℝ) x) with h | h
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; field_simp [hα.1.ne']; ring
    · rw [max_eq_right h.le, max_eq_right (sub_nonpos.mpr h.le)]; field_simp [hα.1.ne']; ring
  rw [avarFunctional_apply, ProbabilityTheory.expectedShortfall_apply,
    show 1 - (1 - α) = α by ring, hq_split, h_pos_eq, h_neg_eq, mul_sub, h_pos_simpl,
    ← integral_const_mul]
  ring

/-- `wassersteinOneDist` satisfies the metric axioms on `psiProbSet (psiPow 1)`. -/
theorem isMetricFun_wassersteinOneDist :
    Metric.IsMetricFun
      (fun μ ν : MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)) ↦
        wassersteinOneDist μ.1 ν.1) := by
  refine Metric.isMetricFun_iff.2 ⟨fun _ _ ↦ ENNReal.toReal_nonneg,
    fun μ ↦ by simp [wassersteinOneDist_apply],
    fun μ ν h ↦ Subtype.ext (ProbabilityMeasure.toMeasure_injective ?_),
    fun μ ν ↦ by
      rw [wassersteinOneDist_apply, wassersteinOneDist_apply,
        TauCeti.wassersteinEDist_comm measurable_edist],
    fun μ ν κ ↦ ?_⟩
  · have hfin := wassersteinEDist_one_ne_top_of_mem μ.2 ν.2
    rw [wassersteinOneDist_apply] at h
    exact (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top _ _).mp
      ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right hfin)
  · have htri := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
      (μ.1 : Measure ℝ) (ν.1 : Measure ℝ) (κ.1 : Measure ℝ)
    have h1 := wassersteinEDist_one_ne_top_of_mem μ.2 ν.2
    have h2 := wassersteinEDist_one_ne_top_of_mem ν.2 κ.2
    simpa only [wassersteinOneDist_apply, ENNReal.toReal_add h1 h2] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) htri

/-- `wassersteinOneDist` metrizes `psiWeakTopology (psiPow 1)` on `psiProbSet (psiPow 1)`. -/
theorem metrizes_psiWeakTopology_wassersteinOneDist :
    @Topology.MetrizesTopology (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1))
      (MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) 1))
      (fun μ ν ↦ wassersteinOneDist μ.1 ν.1) := by
  let _ : TopologicalSpace (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1)) :=
    MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) 1)
  have hd_psi := MeasureTheory.metrizesTopology_psiWeakDist
    (metrizesTopology_prohorovDist (Γ := ℝ)) (MeasureTheory.continuous_psiPow 1)
    (MeasureTheory.psiPow_ge_one zero_le_one)
  have _ : FirstCountableTopology (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1)) :=
    hd_psi.firstCountableTopology
  let dW : MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1) →
      MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1) → ℝ :=
    fun a b ↦ wassersteinOneDist a.1 b.1
  have hW_edist_eq : ∀ ν : MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1),
      ∫⁻ y : ℝ, edist (0 : ℝ) y ^ (1 : ℝ≥0∞).toReal ∂(ν.1 : Measure ℝ) =
        ENNReal.ofReal (∫ x : ℝ, MeasureTheory.psiPow (1 : ℝ) x ∂(ν.1 : Measure ℝ) - 1) := by
    intro ν
    have hint_abs : Integrable (fun x : ℝ ↦ |x|) (ν.1 : Measure ℝ) :=
      ((mem_psiProbSet_psiPow_one_iff ν.1).mp ν.2).abs
    have hpsi : (fun x : ℝ ↦ MeasureTheory.psiPow (1 : ℝ) x) = fun x : ℝ ↦ (1 : ℝ) + |x| := by
      ext x; simp [MeasureTheory.psiPow_apply, Real.norm_eq_abs]
    have hsub : ∫ x : ℝ, MeasureTheory.psiPow (1 : ℝ) x ∂(ν.1 : Measure ℝ) - 1 =
        ∫ x : ℝ, |x| ∂(ν.1 : Measure ℝ) := by
      rw [hpsi, integral_add (integrable_const _) hint_abs]; simp
    rw [hsub, ENNReal.toReal_one, ofReal_integral_eq_lintegral_ofReal hint_abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun y ↦ by
      rw [ENNReal.rpow_one, edist_dist, dist_zero_left, Real.norm_eq_abs]
  have heqv : Metric.AreEquivalentMetrics
      (fun a b : MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1) ↦
        MeasureTheory.psiWeakDist prohorovDist (MeasureTheory.psiPow (E := ℝ) 1) a.1 b.1) dW := by
    rw [Metric.areEquivalentMetrics_iff]
    refine fun μ₀ ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · have hcont_seq : ∀ μs : ℕ → MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1),
          Tendsto μs atTop (𝓝 μ₀) →
          Tendsto (fun n ↦ TauCeti.wassersteinEDist 1 ((μs n).1 : Measure ℝ) (μ₀.1 : Measure ℝ))
            atTop (𝓝 0) := fun μs hμs ↦ by
        obtain ⟨hw, hint⟩ :=
          (MeasureTheory.tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi
            (MeasureTheory.continuous_psiPow 1) (MeasureTheory.psiPow_ge_one zero_le_one)).mp hμs
        have hmom : Tendsto (fun n ↦
            ∫⁻ y : ℝ, edist (0 : ℝ) y ^ (1 : ℝ≥0∞).toReal ∂((μs n).1 : Measure ℝ)) atTop
            (𝓝 (∫⁻ y : ℝ, edist (0 : ℝ) y ^ (1 : ℝ≥0∞).toReal ∂(μ₀.1 : Measure ℝ))) := by
          simp_rw [hW_edist_eq]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hint.sub tendsto_const_nhds)
        exact TauCeti.tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
          one_ne_zero ENNReal.one_ne_top hw 0 (by rw [hW_edist_eq]; exact ENNReal.ofReal_ne_top)
          hmom
      by_contra hnot; push Not at hnot
      choose μs hμs_lt hμs_ge using fun n : ℕ ↦ hnot ((n : ℝ) + 1)⁻¹ (by positivity)
      have hlim : Tendsto μs atTop (𝓝 μ₀) := hd_psi.tendsto_iff.mpr fun η hη ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
        have hN' : ((N : ℝ) + 1)⁻¹ < η := by simpa only [one_div] using hN
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ (hμs_lt n).trans ?_⟩
        exact lt_of_le_of_lt (inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)
          (by exact_mod_cast Nat.add_le_add_right hn 1)) hN'
      have hreal : Tendsto (fun n ↦ dW μ₀ (μs n)) atTop (𝓝 0) := by
        have hcomm : (fun n ↦ dW μ₀ (μs n)) = fun n ↦
            (TauCeti.wassersteinEDist 1 ((μs n).1 : Measure ℝ) (μ₀.1 : Measure ℝ)).toReal := by
          ext n; simp [dW, wassersteinOneDist_apply, TauCeti.wassersteinEDist_comm measurable_edist]
        rw [hcomm, ← ENNReal.toReal_zero]
        exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hcont_seq μs hlim)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hreal ε hε)
      have hbad := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (isMetricFun_wassersteinOneDist.nonneg μ₀ (μs N))]
        at hbad
      exact (hμs_ge N).not_gt hbad
    · have hcont_seq : ∀ μs : ℕ → MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1),
          Tendsto (fun n ↦ dW μ₀ (μs n)) atTop (𝓝 0) → Tendsto μs atTop (𝓝 μ₀) := fun μs hμs ↦ by
        let νs : ℕ → TauCeti.WassersteinSpace 1 ℝ := fun n ↦ TauCeti.WassersteinSpace.mk (μs n).1
          ((mem_psiProbSet_psiPow_one_iff_hasFiniteMoment _).mp (μs n).2)
        let ν₀ : TauCeti.WassersteinSpace 1 ℝ := TauCeti.WassersteinSpace.mk μ₀.1
          ((mem_psiProbSet_psiPow_one_iff_hasFiniteMoment _).mp μ₀.2)
        have hν_lim : Tendsto νs atTop (𝓝 ν₀) := by
          rw [tendsto_iff_dist_tendsto_zero]
          have heq_dist : (fun n ↦ dist (νs n) ν₀) = fun n ↦ dW μ₀ (μs n) := by
            ext n; simp [νs, ν₀, dW, TauCeti.WassersteinSpace.dist_def, wassersteinOneDist_apply,
              TauCeti.wassersteinEDist_comm measurable_edist]
          rwa [heq_dist]
        obtain ⟨hw, hmom⟩ :=
          (TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
            ENNReal.one_ne_top (0 : ℝ)).mp hν_lim
        simp only [νs, ν₀, TauCeti.WassersteinSpace.coe_mk] at hw hmom
        have h_toReal : ∀ ν : MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1),
            ∫ x : ℝ, MeasureTheory.psiPow (1 : ℝ) x ∂(ν.1 : Measure ℝ) =
              1 + (∫⁻ y : ℝ, edist (0 : ℝ) y ^ (1 : ℝ≥0∞).toReal ∂(ν.1 : Measure ℝ)).toReal :=
          fun ν ↦ by
            rw [hW_edist_eq, ENNReal.toReal_ofReal]
            · ring
            · have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂(ν.1 : Measure ℝ) := by simp
              linarith [integral_mono (integrable_const 1)
                (MeasureTheory.mem_psiProbSet_iff.mp ν.2) (MeasureTheory.psiPow_ge_one zero_le_one)]
        refine (MeasureTheory.tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi
          (MeasureTheory.continuous_psiPow 1)
          (MeasureTheory.psiPow_ge_one zero_le_one)).mpr ⟨hw, ?_⟩
        simp_rw [h_toReal]
        exact tendsto_const_nhds.add ((ENNReal.continuousAt_toReal
          (by rw [hW_edist_eq]; exact ENNReal.ofReal_ne_top)).tendsto.comp hmom)
      by_contra hnot; push Not at hnot
      choose μs hμs_lt hμs_ge using fun n : ℕ ↦ hnot ((n : ℝ) + 1)⁻¹ (by positivity)
      have hdW_lim : Tendsto (fun n ↦ dW μ₀ (μs n)) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ isMetricFun_wassersteinOneDist.nonneg μ₀ (μs n))
          (fun n ↦ (hμs_lt n).le) (tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hd_psi.tendsto_iff.mp (hcont_seq μs hdW_lim) ε hε)
      exact (hμs_ge N).not_gt (hN N le_rfl)
  exact hd_psi.of_areEquivalentMetrics isMetricFun_wassersteinOneDist heqv

end PsiWeakWassersteinSetup

end Papers.arxiv_1406_7711
