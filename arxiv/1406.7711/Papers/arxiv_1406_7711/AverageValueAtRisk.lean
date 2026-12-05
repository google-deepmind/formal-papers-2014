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

public import Papers.arxiv_1406_7711.PsiWeakWasserstein
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Dirac

/-!
# Average Value at Risk Collective Premium Example (Example 3.9 and Lemma 3.10)

This module formalizes Subsection 3.1.3 (Example 3.9 and Lemma 3.10, `main.tex` L608–650) of
Henryk Zähle, *"A definition of qualitative robustness for general point estimators, and examples"*
(`arXiv:1406.7711v1`) under standard Lean axioms:

1. **Convolution stability and $L^1$-Wasserstein subadditivity**:
   `convPowerProba_mem_psiProbSet_psiPow_one`, `wassersteinEDist_one_conv_le`,
   `wassersteinEDist_one_convolutionPower_le`, and `wassersteinOneDist_convPowerProba_le`.
2. **Lipschitz bound, equicontinuity, and $\psi_1$-robustness**:
   `abs_avarFunctional_sub_le_wassersteinOneDist`, `abs_avarCollectiveFunctional_sub_le`,
   `equicontinuous_avarCollectiveFunctional`, `empiricalProbSet_subset_compactSupportProbSet`,
   `isPsiRobust_avarCollectiveEst_of_subset`, and `isPsiRobust_avarCollectiveEst`.
3. **Weak consistency on compactly supported laws and refutation of $\psi_q$-robustness
   ($q \in [0, 1)$)**:
   `continuous_plugInEstFin_avarCollective`, `measurable_avarCollectiveEst`,
   `avarFunctional_dirac`, `avarCollectiveFunctional_dirac`,
   `wassersteinOneDist_le_sqrt_integral_sq_sub`, `integral_convPowerProba_id`,
   `integral_sq_sub_convPowerProba`, `tendsto_inProbability_avarCollectiveEst`,
   `not_isPsiRobust_avarCollectiveEst_compactSupport`,
   `not_isPsiRobust_avarCollectiveEst_of_superset`, and `lemma_example_avar`.

## Main declarations

- `convPowerProba_mem_psiProbSet_psiPow_one`, `wassersteinEDist_one_conv_le`,
  `wassersteinOneDist_convPowerProba_le`.
- `abs_avarFunctional_sub_le_wassersteinOneDist`, `abs_avarCollectiveFunctional_sub_le`,
  `equicontinuous_avarCollectiveFunctional`, `isPsiRobust_avarCollectiveEst_of_subset`,
  `isPsiRobust_avarCollectiveEst`.
- `measurable_avarCollectiveEst`, `avarCollectiveFunctional_dirac`,
  `wassersteinOneDist_le_sqrt_integral_sq_sub`, `tendsto_inProbability_avarCollectiveEst`,
  `not_isPsiRobust_avarCollectiveEst_compactSupport`,
  `not_isPsiRobust_avarCollectiveEst_of_superset`, `lemma_example_avar`.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v1`):
- Example 3.9 (L614–632): `isPsiRobust_avarCollectiveEst_of_subset`.
- Lemma 3.10 (L636–650): `convPowerProba_mem_psiProbSet_psiPow_one`,
  `wassersteinEDist_one_conv_le`, `wassersteinOneDist_convPowerProba_le`,
  `abs_avarFunctional_sub_le_wassersteinOneDist`, `abs_avarCollectiveFunctional_sub_le`,
  `equicontinuous_avarCollectiveFunctional`, `isPsiRobust_avarCollectiveEst`,
  `tendsto_inProbability_avarCollectiveEst`, `not_isPsiRobust_avarCollectiveEst_compactSupport`,
  `not_isPsiRobust_avarCollectiveEst_of_superset`, `lemma_example_avar`.
- The weak consistency step (`main.tex` L649, proved in the source via Lauer & Zähle 2015) is
  proved directly here for every compactly supported probability law via variance additivity on
  convolution powers, `L^1`-to-`L^2` transport to the sample mean Dirac mass, and Chebyshev's
  inequality.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

/-! ### 1. Convolution Stability and $L^1$-Wasserstein Subadditivity -/

section ConvolutionWasserstein

private lemma integrable_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν) :
    Integrable (id : ℝ → ℝ) (μ ∗ ν) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ.prod ν) :=
    (TauCeti.isCoupling_prod μ ν).integrable_add_split hμ hν
  rw [Measure.conv]
  exact (integrable_map_measure aestronglyMeasurable_id measurable_add.aemeasurable).mpr hprod

/-- Convolution powers preserve `psiProbSet (psiPow 1)` on `ℝ`. -/
theorem convPowerProba_mem_psiProbSet_psiPow_one {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) (n : ℕ) :
    convPowerProba n μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)) := by
  rw [mem_psiProbSet_psiPow_one_iff] at hμ ⊢
  induction n with
  | zero =>
    rw [convPowerProba_zero]
    exact (mem_psiProbSet_psiPow_one_iff _).mp
      (MeasureTheory.diracProba_mem_psiProbSet (MeasureTheory.continuous_psiPow 1).measurable 0)
  | succ n ih =>
    rw [convPowerProba_succ_toMeasure]
    exact integrable_id_conv ih hμ

/-- Extended `L^1`-Wasserstein distance is subadditive under convolution on `ℝ` when the left
marginals are probability measures. -/
theorem wassersteinEDist_one_conv_le (μ₁ μ₂ ν₁ ν₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] :
    TauCeti.wassersteinEDist 1 (μ₁ ∗ ν₁) (μ₂ ∗ ν₂) ≤
      TauCeti.wassersteinEDist 1 μ₁ μ₂ + TauCeti.wassersteinEDist 1 ν₁ ν₂ := by
  by_cases hsum : TauCeti.wassersteinEDist 1 μ₁ μ₂ + TauCeti.wassersteinEDist 1 ν₁ ν₂ = ⊤
  · rw [hsum]; exact le_top
  have h1_top : TauCeti.wassersteinEDist 1 μ₁ μ₂ ≠ ⊤ := fun h ↦ hsum (by simp [h])
  have h2_top : TauCeti.wassersteinEDist 1 ν₁ ν₂ ≠ ⊤ := fun h ↦ hsum (by simp [h])
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hε.ne')
  obtain ⟨π₁, hπ₁, he₁⟩ := TauCeti.wassersteinEDist_lt_iff.mp
    (ENNReal.lt_add_right h1_top hε2.ne')
  obtain ⟨π₂, hπ₂, he₂⟩ := TauCeti.wassersteinEDist_lt_iff.mp
    (ENNReal.lt_add_right h2_top hε2.ne')
  have _ : IsProbabilityMeasure π₁ := hπ₁.isProbabilityMeasure
  have _ : IsProbabilityMeasure π₂ := hπ₂.isProbabilityMeasure
  let addMap : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun w ↦ (w.1.1 + w.2.1, w.1.2 + w.2.2)
  have hadd_meas : Measurable addMap :=
    (measurable_fst.fst.add measurable_snd.fst).prodMk
      (measurable_fst.snd.add measurable_snd.snd)
  let π : Measure (ℝ × ℝ) := (π₁.prod π₂).map addMap
  have hcoup : TauCeti.IsCoupling π (μ₁ ∗ ν₁) (μ₂ ∗ ν₂) := by
    have hcomp := (hπ₁.prodProdProdComm hπ₂).map measurable_add measurable_add
    have heq : (Prod.map (fun p : ℝ × ℝ ↦ p.1 + p.2) (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))) = addMap := rfl
    rwa [Measure.map_map (measurable_add.prodMap measurable_add) (by fun_prop), heq] at hcomp
  have hed_meas : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 := measurable_edist
  have hle : TauCeti.wassersteinEDist 1 (μ₁ ∗ ν₁) (μ₂ ∗ ν₂) ≤
      eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π := TauCeti.wassersteinEDist_le hcoup 1
  have h1 : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π =
      ∫⁻ w : (ℝ × ℝ) × (ℝ × ℝ), edist (w.1.1 + w.2.1) (w.1.2 + w.2.2) ∂(π₁.prod π₂) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hed_meas.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
    exact lintegral_map hed_meas hadd_meas
  have hpt : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      edist (w.1.1 + w.2.1) (w.1.2 + w.2.2) ≤ edist w.1.1 w.1.2 + edist w.2.1 w.2.2 := fun w ↦ by
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
    have halg : (w.1.1 + w.2.1) - (w.1.2 + w.2.2) = (w.1.1 - w.1.2) + (w.2.1 - w.2.2) := by ring
    rw [halg]
    exact eNorm_add_le _ _
  have hprod : TauCeti.IsCoupling (π₁.prod π₂) π₁ π₂ := TauCeti.isCoupling_prod π₁ π₂
  have hbound : TauCeti.wassersteinEDist 1 (μ₁ ∗ ν₁) (μ₂ ∗ ν₂) ≤
      eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π₁ +
        eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π₂ := by
    calc TauCeti.wassersteinEDist 1 (μ₁ ∗ ν₁) (μ₂ ∗ ν₂)
        ≤ eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π := hle
      _ = ∫⁻ w, edist (w.1.1 + w.2.1) (w.1.2 + w.2.2) ∂(π₁.prod π₂) := h1
      _ ≤ ∫⁻ w, (edist w.1.1 w.1.2 + edist w.2.1 w.2.2) ∂(π₁.prod π₂) := lintegral_mono hpt
      _ = (∫⁻ w, edist w.1.1 w.1.2 ∂(π₁.prod π₂)) +
            ∫⁻ w, edist w.2.1 w.2.2 ∂(π₁.prod π₂) :=
          lintegral_add_left (hed_meas.comp measurable_fst) _
      _ = (∫⁻ z, edist z.1 z.2 ∂π₁) + ∫⁻ z, edist z.1 z.2 ∂π₂ := by
          rw [hprod.lintegral_comp_fst hed_meas.aemeasurable,
            hprod.lintegral_comp_snd hed_meas.aemeasurable]
      _ = eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π₁ +
            eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π₂ := by
          rw [eLpNorm_one_eq_lintegral_eNorm hed_meas.aestronglyMeasurable,
            eLpNorm_one_eq_lintegral_eNorm hed_meas.aestronglyMeasurable]
          simp_rw [eNorm_eq_self]
  calc TauCeti.wassersteinEDist 1 (μ₁ ∗ ν₁) (μ₂ ∗ ν₂)
      ≤ eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π₁ +
          eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π₂ := hbound
    _ ≤ (TauCeti.wassersteinEDist 1 μ₁ μ₂ + (ε : ℝ≥0∞) / 2) +
          (TauCeti.wassersteinEDist 1 ν₁ ν₂ + (ε : ℝ≥0∞) / 2) :=
        add_le_add he₁.le he₂.le
    _ = TauCeti.wassersteinEDist 1 μ₁ μ₂ + TauCeti.wassersteinEDist 1 ν₁ ν₂ + (ε : ℝ≥0∞) := by
        rw [add_add_add_comm, ENNReal.add_halves]

/-- Subadditivity of `wassersteinEDist 1` under `n`-fold convolution powers on `ℝ` when the first
marginal is a probability measure. -/
theorem wassersteinEDist_one_convolutionPower_le (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] (n : ℕ) :
    TauCeti.wassersteinEDist 1 (μ₁.convolutionPower n) (μ₂.convolutionPower n) ≤
      (n : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ₁ μ₂ := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ, Nat.cast_succ, add_mul,
      one_mul]
    exact (wassersteinEDist_one_conv_le _ _ _ _).trans (add_le_add ih le_rfl)

/-- For `μ₁, μ₂ ∈ psiProbSet (psiPow 1)` and `n : ℕ`,
`W_1(μ₁^{*n}, μ₂^{*n}) ≤ n * W_1(μ₁, μ₂)`. -/
theorem wassersteinOneDist_convPowerProba_le {μ₁ μ₂ : ProbabilityMeasure ℝ}
    (hμ₁ : μ₁ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)))
    (hμ₂ : μ₂ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) (n : ℕ) :
    wassersteinOneDist (convPowerProba n μ₁) (convPowerProba n μ₂) ≤
      (n : ℝ) * wassersteinOneDist μ₁ μ₂ := by
  have hfin := wassersteinEDist_one_ne_top_of_mem hμ₁ hμ₂
  have hmul_fin : (n : ℝ≥0∞) * TauCeti.wassersteinEDist 1 (μ₁ : Measure ℝ) (μ₂ : Measure ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin
  have hle := wassersteinEDist_one_convolutionPower_le (μ₁ : Measure ℝ) (μ₂ : Measure ℝ) n
  have hreal := ENNReal.toReal_mono hmul_fin hle
  rw [wassersteinOneDist_apply, wassersteinOneDist_apply]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← convPowerProba_toMeasure n μ₁,
    ← convPowerProba_toMeasure n μ₂] at hreal

end ConvolutionWasserstein

/-! ### 2. Lipschitz Bound, Equicontinuity, and $\psi_1$-Robustness of AVaR Premiums -/

section AvarPsiOneRobustness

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

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb.le, zero_sub, abs_neg, abs_of_pos hb,
      abs_of_neg (by linarith)]
    linarith
  · rw [max_eq_left ha.le, max_eq_right hb, sub_zero, abs_of_pos ha, abs_of_pos (by linarith)]
    linarith
  · rw [max_eq_left ha.le, max_eq_left hb.le]

/-- Lipschitz bound for Average Value at Risk with respect to `W_1`:
`|ℛ_α(μ₁) - ℛ_α(μ₂)| ≤ α⁻¹ * W_1(μ₁, μ₂)` for `α ∈ (0, 1)` and `μ₁, μ₂ ∈ M_1^{ψ_1}(ℝ)`. -/
theorem abs_avarFunctional_sub_le_wassersteinOneDist {α : ℝ} (hα : α ∈ Ioo 0 1)
    {μ₁ μ₂ : ProbabilityMeasure ℝ}
    (hμ₁ : μ₁ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)))
    (hμ₂ : μ₂ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) :
    |avarFunctional α μ₁ - avarFunctional α μ₂| ≤ α⁻¹ * wassersteinOneDist μ₁ μ₂ := by
  let F₁ : ℝ → ℝ := ProbabilityTheory.cdf (μ₁ : Measure ℝ)
  let F₂ : ℝ → ℝ := ProbabilityTheory.cdf (μ₂ : Measure ℝ)
  let g : ℝ → ℝ := fun s ↦ α⁻¹ * max (s - (1 - α)) 0
  have hg_lip : ∀ s t : ℝ, |g s - g t| ≤ α⁻¹ * |s - t| := fun s t ↦ by
    simp only [g, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hα.1.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hα.1.le)
    simpa only [sub_sub_sub_cancel_right] using abs_max_zero_sub_le (s - (1 - α)) (t - (1 - α))
  have hcdf_int : Integrable (fun x : ℝ ↦ F₁ x - F₂ x) := integrable_cdf_sub_cdf_of_mem hμ₁ hμ₂
  have hdiff_int : Integrable (fun x : ℝ ↦ g (F₂ x) - g (F₁ x)) := by
    have hm : Measurable (fun x : ℝ ↦ g (F₂ x) - g (F₁ x)) :=
      (measurable_const.mul (((ProbabilityTheory.monotone_cdf _).measurable.sub
        measurable_const).max measurable_const)).sub
        (measurable_const.mul (((ProbabilityTheory.monotone_cdf _).measurable.sub
          measurable_const).max measurable_const))
    refine (hcdf_int.abs.const_mul α⁻¹).mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_comm (F₁ x) (F₂ x)]
    exact hg_lip (F₂ x) (F₁ x)
  have hneg : -(∫ x in Iio (0 : ℝ), g (F₁ x)) - -(∫ x in Iio (0 : ℝ), g (F₂ x)) =
      ∫ x in Iio (0 : ℝ), (g (F₂ x) - g (F₁ x)) := by
    rw [neg_sub_neg, ← integral_sub (integrableOn_avar_neg_cdf hα hμ₂)
      (integrableOn_avar_neg_cdf hα hμ₁)]
  have hpos : (∫ x in Ici (0 : ℝ), (1 - g (F₁ x))) - (∫ x in Ici (0 : ℝ), (1 - g (F₂ x))) =
      ∫ x in Ici (0 : ℝ), (g (F₂ x) - g (F₁ x)) := by
    rw [← integral_sub (integrableOn_avar_pos_cdf hα hμ₁) (integrableOn_avar_pos_cdf hα hμ₂)]
    refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by ring
  have hunion : (∫ x in Iio (0 : ℝ), (g (F₂ x) - g (F₁ x))) +
      (∫ x in Ici (0 : ℝ), (g (F₂ x) - g (F₁ x))) = ∫ x, (g (F₂ x) - g (F₁ x)) := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun x (h1 : x < 0) (h2 : 0 ≤ x) ↦ h1.not_ge h2)
      measurableSet_Ici hdiff_int.integrableOn hdiff_int.integrableOn, Iio_union_Ici,
      setIntegral_univ]
  have hsub_eq : avarFunctional α μ₁ - avarFunctional α μ₂ = ∫ x, (g (F₂ x) - g (F₁ x)) := by
    rw [avarFunctional_eq_cdf_integral hα hμ₁, avarFunctional_eq_cdf_integral hα hμ₂]
    calc (-(∫ x in Iio (0 : ℝ), g (F₁ x)) + ∫ x in Ici (0 : ℝ), (1 - g (F₁ x))) -
          (-(∫ x in Iio (0 : ℝ), g (F₂ x)) + ∫ x in Ici (0 : ℝ), (1 - g (F₂ x)))
        = (-(∫ x in Iio (0 : ℝ), g (F₁ x)) - -(∫ x in Iio (0 : ℝ), g (F₂ x))) +
            ((∫ x in Ici (0 : ℝ), (1 - g (F₁ x))) - (∫ x in Ici (0 : ℝ), (1 - g (F₂ x)))) := by
          ring
      _ = ∫ x, (g (F₂ x) - g (F₁ x)) := by rw [hneg, hpos, hunion]
  have hW : ∫ x, |F₁ x - F₂ x| = wassersteinOneDist μ₁ μ₂ := by
    have hof : ENNReal.ofReal (∫ x, |F₁ x - F₂ x|) =
        TauCeti.wassersteinEDist 1 (μ₁ : Measure ℝ) (μ₂ : Measure ℝ) := by
      rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
        ofReal_integral_eq_lintegral_ofReal hcdf_int.abs (.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal_abs _).symm
    have hto := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
      ← wassersteinOneDist_apply] at hto
  calc |avarFunctional α μ₁ - avarFunctional α μ₂|
      = |∫ x, (g (F₂ x) - g (F₁ x))| := by rw [hsub_eq]
    _ ≤ ∫ x, |g (F₂ x) - g (F₁ x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x, α⁻¹ * |F₁ x - F₂ x| :=
        integral_mono hdiff_int.abs (hcdf_int.abs.const_mul α⁻¹) fun x ↦ by
          rw [abs_sub_comm (F₁ x) (F₂ x)]; exact hg_lip (F₂ x) (F₁ x)
    _ = α⁻¹ * wassersteinOneDist μ₁ μ₂ := by rw [integral_const_mul, hW]

/-- Uniform Lipschitz bound for the collective premium functionals `T_n`:
`|T_n(μ₁) - T_n(μ₂)| ≤ α⁻¹ * W_1(μ₁, μ₂)` for `α ∈ (0, 1)`, `μ₁, μ₂ ∈ psiProbSet (psiPow 1)`,
and every `n : ℕ`. -/
theorem abs_avarCollectiveFunctional_sub_le {α : ℝ} (hα : α ∈ Ioo 0 1) (n : ℕ)
    {μ₁ μ₂ : ProbabilityMeasure ℝ}
    (hμ₁ : μ₁ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)))
    (hμ₂ : μ₂ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) :
    |avarCollectiveFunctional α n μ₁ - avarCollectiveFunctional α n μ₂| ≤
      α⁻¹ * wassersteinOneDist μ₁ μ₂ := by
  by_cases hn : 1 ≤ n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [avarCollectiveFunctional_apply, hn, ↓reduceIte, ← sub_div, abs_div,
      abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    have h1 := abs_avarFunctional_sub_le_wassersteinOneDist hα
      (convPowerProba_mem_psiProbSet_psiPow_one hμ₁ n)
      (convPowerProba_mem_psiProbSet_psiPow_one hμ₂ n)
    have h2 := wassersteinOneDist_convPowerProba_le hμ₁ hμ₂ n
    calc |avarFunctional α (convPowerProba n μ₁) - avarFunctional α (convPowerProba n μ₂)|
        ≤ α⁻¹ * wassersteinOneDist (convPowerProba n μ₁) (convPowerProba n μ₂) := h1
      _ ≤ α⁻¹ * ((n : ℝ) * wassersteinOneDist μ₁ μ₂) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hα.1.le)
      _ = α⁻¹ * wassersteinOneDist μ₁ μ₂ * (n : ℝ) := by ring
  · simp only [avarCollectiveFunctional_apply, hn, ↓reduceIte, sub_self, abs_zero,
      wassersteinOneDist_apply]
    exact mul_nonneg (inv_nonneg.mpr hα.1.le) ENNReal.toReal_nonneg

private lemma equicontinuous_avarCollectiveFunctional_on {α : ℝ} (hα : α ∈ Ioo 0 1)
    {Θ : Set (ProbabilityMeasure ℝ)}
    (hΘ : Θ ⊆ MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1)) :
    @Equicontinuous {k : ℕ // 1 ≤ k} Θ ℝ
      (MeasureTheory.psiWeakOnSetTopology (MeasureTheory.psiPow (E := ℝ) 1) Θ) inferInstance
      (fun n (μ : Θ) ↦ avarCollectiveFunctional α n.1 μ.1) := by
  have hdW : @Topology.MetrizesTopology Θ
      (MeasureTheory.psiWeakOnSetTopology (MeasureTheory.psiPow (E := ℝ) 1) Θ)
      (fun μ ν : Θ ↦ wassersteinOneDist μ.1 ν.1) :=
    metrizesTopology_psiWeakOnSet_of_metrizes hΘ metrizes_psiWeakTopology_wassersteinOneDist
  refine (equicontinuous_psiWeakOnSet_iff_metric hdW (avarCollectiveFunctional α)).mpr ?_
  intro μ₁ ε hε
  refine ⟨α * ε, mul_pos hα.1 hε, fun μ₂ hle n _ ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_avarCollectiveFunctional_sub_le hα n (hΘ μ₁.2) (hΘ μ₂.2)).trans ?_
  calc α⁻¹ * wassersteinOneDist μ₁.1 μ₂.1
      ≤ α⁻¹ * (α * ε) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.1.le)
    _ = ε := inv_mul_cancel_left₀ hα.1.ne' ε

/-- Equicontinuity of `{T_n : 1 ≤ n}` on `psiProbSet (psiPow 1)` with respect to
`psiWeakTopology (psiPow 1)` for `α ∈ (0, 1)`. -/
theorem equicontinuous_avarCollectiveFunctional {α : ℝ} (hα : α ∈ Ioo 0 1) :
    @Equicontinuous {k : ℕ // 1 ≤ k}
      (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1)) ℝ
      (MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) 1)) inferInstance
      (fun n μ ↦ avarCollectiveFunctional α n.1 μ.1) := by
  let _ : TopologicalSpace (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1)) :=
    MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) 1)
  intro μ₁
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  rw [Filter.eventually_iff, metrizes_psiWeakTopology_wassersteinOneDist.mem_nhds_iff]
  refine ⟨α * ε, mul_pos hα.1 hε, fun μ₂ hlt n ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_avarCollectiveFunctional_sub_le hα n.1 μ₁.2 μ₂.2).trans_lt ?_
  calc α⁻¹ * wassersteinOneDist μ₁.1 μ₂.1
      < α⁻¹ * (α * ε) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hα.1)
    _ = ε := inv_mul_cancel_left₀ hα.1.ne' ε

/-- Every empirical probability measure on `ℝ` is compactly supported. -/
theorem empiricalProbSet_subset_compactSupportProbSet (n : ℕ) :
    empiricalProbSet ℝ n ⊆ MeasureTheory.compactSupportProbSet ℝ := by
  intro μ hμ
  rw [mem_empiricalProbSet_iff] at hμ
  rcases hμ with ⟨x, rfl⟩
  by_cases hn : 1 ≤ n
  · rw [empProbMeasure_of_one_le hn, MeasureTheory.mem_compactSupportProbSet_iff]
    let S : Finset ℝ := Finset.univ.image (prefixProj n x)
    refine ⟨(S : Set ℝ), S.finite_toSet.isCompact, ?_⟩
    rw [empProbMeasureFin_apply hn _ S.finite_toSet.isClosed.measurableSet.compl]
    suffices hsum : ∑ i : Fin n, ((S : Set ℝ)ᶜ).indicator (1 : ℝ → ℝ≥0∞) (prefixProj n x i) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))) _
  · have hn0 : n = 0 := by omega
    subst hn0; rw [empProbMeasure_zero]
    exact MeasureTheory.diracProba_mem_compactSupportProbSet (x 0)

/-- For `α ∈ (0, 1)`, the AVaR collective premium estimator `(avarCollectiveEst α n)` is
`ψ_1`-robust on every model `Θ` satisfying `compactSupportProbSet ℝ ⊆ Θ ⊆ psiProbSet (psiPow 1)`
with a weak-metrizing metric `dΘ`. -/
theorem isPsiRobust_avarCollectiveEst_of_subset {α : ℝ} (hα : α ∈ Ioo 0 1)
    {Θ : Set (ProbabilityMeasure ℝ)}
    (hsub : MeasureTheory.compactSupportProbSet ℝ ⊆ Θ)
    (hΘ : Θ ⊆ MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1))
    {dΘ : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1)) :
    IsPsiRobust (MeasureTheory.psiPow (E := ℝ) 1) dΘ infinitePiProba
      (avarCollectiveFunctional α) Θ :=
  isPsiRobust_of_equicontinuous_psiWeak (MeasureTheory.continuous_psiPow 1)
    (MeasureTheory.psiPow_ge_one zero_le_one) hΘ
    (fun n _ ↦ (empiricalProbSet_subset_compactSupportProbSet n).trans hsub)
    hdΘ (equicontinuous_avarCollectiveFunctional_on hα hΘ)

/-- For `α ∈ (0, 1)`, the AVaR collective premium estimator `(avarCollectiveEst α n)` is
`ψ_1`-robust on `psiProbSet (psiPow 1)` with respect to any weak-metrizing metric `dΘ`. -/
theorem isPsiRobust_avarCollectiveEst {α : ℝ} (hα : α ∈ Ioo 0 1)
    {dΘ : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hdΘ : Topology.MetrizesTopology
      (fun μ ν : MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1) ↦ dΘ μ.1 ν.1)) :
    IsPsiRobust (MeasureTheory.psiPow (E := ℝ) 1) dΘ infinitePiProba
      (avarCollectiveFunctional α) (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1)) :=
  isPsiRobust_avarCollectiveEst_of_subset hα
    (MeasureTheory.compactSupportProbSet_subset_psiProbSet (MeasureTheory.continuous_psiPow 1))
    Subset.rfl hdΘ

end AvarPsiOneRobustness

/-! ### 3. Weak Consistency on Compactly Supported Laws and Non-$\psi_q$-Robustness -/

section ConsistencyAndRefutation

/-- For `1 ≤ n` and `α ∈ (0, 1)`, the finite-coordinate AVaR plug-in map `t̂_n : (Fin n → ℝ) → ℝ`
is continuous. -/
theorem continuous_plugInEstFin_avarCollective {α : ℝ} (hα : α ∈ Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Continuous (plugInEstFin (avarCollectiveFunctional α) hn) := by
  let _ : TopologicalSpace (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1)) :=
    MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) 1)
  let g : (Fin n → ℝ) → MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1) :=
    fun x ↦ ⟨empProbMeasureFin hn x,
      empProbMeasureFin_mem_psiProbSet (MeasureTheory.continuous_psiPow 1).measurable hn x⟩
  have hg : Continuous g :=
    continuous_empProbMeasureFin_psiWeak (MeasureTheory.continuous_psiPow 1) hn
  have hcomp : plugInEstFin (avarCollectiveFunctional α) hn =
      (fun μ ↦ avarCollectiveFunctional α n μ.1) ∘ g := by
    ext x; simp [g]
  rw [hcomp]
  exact ((equicontinuous_avarCollectiveFunctional hα).continuous ⟨n, hn⟩).comp hg

/-- For `1 ≤ n` and `α ∈ (0, 1)`, `avarCollectiveEst α n : (ℕ → ℝ) → ℝ` is measurable. -/
theorem measurable_avarCollectiveEst {α : ℝ} (hα : α ∈ Ioo 0 1) (n : ℕ) (hn : 1 ≤ n) :
    Measurable (avarCollectiveEst α n) := by
  have heq : avarCollectiveEst α n =
      plugInEstFin (avarCollectiveFunctional α) hn ∘ prefixProj n :=
    funext fun x ↦ by
      rw [avarCollectiveEst_def, plugInEst_eq_plugInEstFin (avarCollectiveFunctional α) hn x]
      rfl
  rw [heq]
  exact (continuous_plugInEstFin_avarCollective hα hn).measurable.comp (measurable_prefixProj n)

/-- Average Value at Risk of a Dirac measure `δ_c` equals `c`. -/
theorem avarFunctional_dirac {α : ℝ} (hα : α ∈ Ioo 0 1) (c : ℝ) :
    avarFunctional α (MeasureTheory.diracProba c) = c := by
  have hβ : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hmap : (Measure.dirac ()).map (fun _ : Unit ↦ c) =
      (MeasureTheory.diracProba c : Measure ℝ) :=
    (Measure.map_dirac' (a := ()) measurable_const)
  rw [avarFunctional_apply, ← hmap, ← ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.rvExpectedShortfall_const hβ c

/-- Evaluation of the collective AVaR functional at a Dirac measure `δ_c`: `T_n(δ_c) = c`. -/
theorem avarCollectiveFunctional_dirac {α : ℝ} (hα : α ∈ Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    avarCollectiveFunctional α n (MeasureTheory.diracProba c) = c := by
  simp only [avarCollectiveFunctional_apply, hn, ↓reduceIte, convPowerProba_dirac,
    avarFunctional_dirac hα]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn0]

/-- `L^1`-to-`L^2` transport bound to a Dirac mass: `W_1(μ, δ_c) ≤ √(∫ (z - c)^2 dμ)`. -/
theorem wassersteinOneDist_le_sqrt_integral_sq_sub {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)))
    (hμ2 : Integrable (fun z : ℝ ↦ z ^ 2) (μ : Measure ℝ)) (c : ℝ) :
    wassersteinOneDist μ (MeasureTheory.diracProba c) ≤
      Real.sqrt (∫ z, (z - c) ^ 2 ∂(μ : Measure ℝ)) := by
  have hid : Integrable (id : ℝ → ℝ) (μ : Measure ℝ) :=
    (mem_psiProbSet_psiPow_one_iff μ).mp hμ
  have hsub_int : Integrable (fun z : ℝ ↦ z - c) (μ : Measure ℝ) := hid.sub (integrable_const c)
  have habs_int : Integrable (fun z : ℝ ↦ |z - c|) (μ : Measure ℝ) := hsub_int.abs
  have hsq_int : Integrable (fun z : ℝ ↦ (z - c) ^ 2) (μ : Measure ℝ) := by
    have heq : (fun z : ℝ ↦ (z - c) ^ 2) = fun z ↦ z ^ 2 - (2 * c * z - c ^ 2) := by
      ext z; ring
    rw [heq]
    exact hμ2.sub ((hid.const_mul (2 * c)).sub (integrable_const (c ^ 2)))
  have hdir : (MeasureTheory.diracProba c : Measure ℝ) = Measure.dirac c := rfl
  have hW_ed : TauCeti.wassersteinEDist 1 (μ : Measure ℝ) (Measure.dirac c) =
      ENNReal.ofReal (∫ z, |z - c| ∂(μ : Measure ℝ)) := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_left.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal habs_int (.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    simp [eNorm_eq_self, edist_dist, Real.dist_eq]
  have hW : wassersteinOneDist μ (MeasureTheory.diracProba c) =
      ∫ z, |z - c| ∂(μ : Measure ℝ) := by
    rw [wassersteinOneDist_apply, hdir, hW_ed,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [hW]
  let I : ℝ := ∫ z, |z - c| ∂(μ : Measure ℝ)
  have hnn : 0 ≤ ∫ z, (|z - c| - I) ^ 2 ∂(μ : Measure ℝ) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hlin1 : Integrable (fun z : ℝ ↦ (z - c) ^ 2 - 2 * I * |z - c|) (μ : Measure ℝ) :=
    hsq_int.sub (habs_int.const_mul (2 * I))
  have hexp : ∫ z, (|z - c| - I) ^ 2 ∂(μ : Measure ℝ) =
      (∫ z, (z - c) ^ 2 ∂(μ : Measure ℝ)) - I ^ 2 := by
    have heq : (fun z : ℝ ↦ (|z - c| - I) ^ 2) =
        fun z ↦ ((z - c) ^ 2 - 2 * I * |z - c|) + I ^ 2 := by
      ext z; rw [sub_sq, sq_abs]; ring
    rw [heq, integral_add hlin1 (integrable_const (I ^ 2)),
      integral_sub hsq_int (habs_int.const_mul (2 * I)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change (∫ z, (z - c) ^ 2 ∂(μ : Measure ℝ)) - 2 * I * I + I ^ 2 = _
    ring
  rw [hexp, sub_nonneg] at hnn
  exact Real.le_sqrt_of_sq_le hnn

private lemma integrable_id_and_sq_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ1 : Integrable (id : ℝ → ℝ) μ)
    (hμ2 : Integrable (fun z : ℝ ↦ z ^ 2) μ) (hν1 : Integrable (id : ℝ → ℝ) ν)
    (hν2 : Integrable (fun z : ℝ ↦ z ^ 2) ν) :
    Integrable (id : ℝ → ℝ) (μ ∗ ν) ∧ Integrable (fun z : ℝ ↦ z ^ 2) (μ ∗ ν) := by
  refine ⟨integrable_id_conv hμ1 hν1, ?_⟩
  rw [Measure.conv]
  refine (integrable_map_measure (by fun_prop) measurable_add.aemeasurable).mpr ?_
  have hdom : Integrable (fun p : ℝ × ℝ ↦ 2 * p.1 ^ 2 + 2 * p.2 ^ 2) (μ.prod ν) :=
    (TauCeti.isCoupling_prod μ ν).integrable_add_split (hμ2.const_mul 2) (hν2.const_mul 2)
  refine hdom.mono' (by fun_prop) (.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (p.1 + p.2))]
  nlinarith [sq_nonneg (p.1 - p.2)]

private lemma integrable_id_and_sq_convPowerProba {μ : ProbabilityMeasure ℝ}
    (hμ1 : Integrable (id : ℝ → ℝ) (μ : Measure ℝ))
    (hμ2 : Integrable (fun z : ℝ ↦ z ^ 2) (μ : Measure ℝ)) (k : ℕ) :
    Integrable (id : ℝ → ℝ) (convPowerProba k μ : Measure ℝ) ∧
      Integrable (fun z : ℝ ↦ z ^ 2) (convPowerProba k μ : Measure ℝ) := by
  induction k with
  | zero =>
    rw [convPowerProba_zero]
    change Integrable (id : ℝ → ℝ) (Measure.dirac 0) ∧
      Integrable (fun z : ℝ ↦ z ^ 2) (Measure.dirac 0)
    exact ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩
  | succ k ih =>
    rw [convPowerProba_succ_toMeasure]
    exact integrable_id_and_sq_conv ih.1 ih.2 hμ1 hμ2

/-- Mean additivity on convolution powers: `∫ z d(μ^{*k}) = k * ∫ z dμ`. -/
theorem integral_convPowerProba_id {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ))) (k : ℕ) :
    ∫ z, z ∂(convPowerProba k μ : Measure ℝ) = (k : ℝ) * ∫ z, z ∂(μ : Measure ℝ) := by
  have hμ1 : Integrable (fun z : ℝ ↦ z) (μ : Measure ℝ) := (mem_psiProbSet_psiPow_one_iff μ).mp hμ
  induction k with
  | zero =>
    rw [convPowerProba_zero, Nat.cast_zero, zero_mul]
    change ∫ z : ℝ, z ∂Measure.dirac 0 = 0
    simp
  | succ k ih =>
    have hik : Integrable (fun z : ℝ ↦ z) (convPowerProba k μ : Measure ℝ) :=
      (mem_psiProbSet_psiPow_one_iff _).mp (convPowerProba_mem_psiProbSet_psiPow_one hμ k)
    have his : Integrable (fun z : ℝ ↦ z) (convPowerProba (k + 1) μ : Measure ℝ) :=
      (mem_psiProbSet_psiPow_one_iff _).mp (convPowerProba_mem_psiProbSet_psiPow_one hμ (k + 1))
    rw [convPowerProba_succ_toMeasure] at his ⊢
    rw [MeasureTheory.integral_conv his]
    have hinner : ∀ x : ℝ, ∫ y, (x + y) ∂(μ : Measure ℝ) = x + ∫ y, y ∂(μ : Measure ℝ) :=
      fun x ↦ by
        rw [integral_add (integrable_const x) hμ1, integral_const]
        simp
    simp_rw [hinner]
    rw [integral_add hik (integrable_const _), integral_const, ih]
    simp only [probReal_univ, one_smul, Nat.cast_succ]
    ring

/-- Variance additivity on convolution powers:
`∫ (z - k * E[μ])^2 d(μ^{*k}) = k * ∫ (z - E[μ])^2 dμ`. -/
theorem integral_sq_sub_convPowerProba {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)))
    (hμ2 : Integrable (fun z : ℝ ↦ z ^ 2) (μ : Measure ℝ)) (k : ℕ) :
    ∫ z, (z - (k : ℝ) * ∫ y, y ∂(μ : Measure ℝ)) ^ 2 ∂(convPowerProba k μ : Measure ℝ) =
      (k : ℝ) * ∫ z, (z - ∫ y, y ∂(μ : Measure ℝ)) ^ 2 ∂(μ : Measure ℝ) := by
  have hμ1 : Integrable (fun z : ℝ ↦ z) (μ : Measure ℝ) := (mem_psiProbSet_psiPow_one_iff μ).mp hμ
  let m := ∫ y, y ∂(μ : Measure ℝ)
  let V := ∫ z, (z - m) ^ 2 ∂(μ : Measure ℝ)
  change ∫ z, (z - (k : ℝ) * m) ^ 2 ∂(convPowerProba k μ : Measure ℝ) = (k : ℝ) * V
  have hsq_int : ∀ (j : ℕ) (c : ℝ),
      Integrable (fun z : ℝ ↦ (z - c) ^ 2) (convPowerProba j μ : Measure ℝ) := fun j c ↦ by
    obtain ⟨hj1, hj2⟩ := integrable_id_and_sq_convPowerProba hμ1 hμ2 j
    have heq : (fun z : ℝ ↦ (z - c) ^ 2) = fun z ↦ z ^ 2 - (2 * c * z - c ^ 2) := by
      ext z; ring
    rw [heq]
    exact hj2.sub ((hj1.const_mul (2 * c)).sub (integrable_const (c ^ 2)))
  induction k with
  | zero =>
    rw [convPowerProba_zero, Nat.cast_zero, zero_mul, zero_mul]
    change ∫ z : ℝ, (z - 0) ^ 2 ∂Measure.dirac 0 = 0
    simp
  | succ k ih =>
    have hsucc_int := hsq_int (k + 1) (((k + 1 : ℕ) : ℝ) * m)
    have hk_int := hsq_int k ((k : ℝ) * m)
    rw [convPowerProba_succ_toMeasure] at hsucc_int ⊢
    rw [MeasureTheory.integral_conv hsucc_int]
    have hμm_int : Integrable (fun y : ℝ ↦ (y - m) ^ 2) (μ : Measure ℝ) := by
      simpa only [convPowerProba_one] using hsq_int 1 m
    have hy0 : ∫ y, (y - m) ∂(μ : Measure ℝ) = 0 := by
      rw [integral_sub hμ1 (integrable_const m), integral_const]
      simp [m]
    have hinner : ∀ x : ℝ,
        ∫ y, (x + y - ((k + 1 : ℕ) : ℝ) * m) ^ 2 ∂(μ : Measure ℝ) =
          (x - (k : ℝ) * m) ^ 2 + V := fun x ↦ by
      have heq : (fun y : ℝ ↦ (x + y - ((k + 1 : ℕ) : ℝ) * m) ^ 2) =
          fun y ↦ ((x - (k : ℝ) * m) ^ 2 + 2 * (x - (k : ℝ) * m) * (y - m)) + (y - m) ^ 2 := by
        ext y; simp only [Nat.cast_succ]; ring
      rw [heq, integral_add (f := fun y ↦ (x - (k : ℝ) * m) ^ 2 + 2 * (x - (k : ℝ) * m) * (y - m))
        (g := fun y ↦ (y - m) ^ 2)
        ((integrable_const _).add ((hμ1.sub (integrable_const m)).const_mul _)) hμm_int,
        integral_add (f := fun _ ↦ (x - (k : ℝ) * m) ^ 2)
          (g := fun y ↦ 2 * (x - (k : ℝ) * m) * (y - m))
          (integrable_const _) ((hμ1.sub (integrable_const m)).const_mul _),
        integral_const_mul, hy0, mul_zero, add_zero, integral_const]
      simp [V]
    simp_rw [hinner]
    rw [integral_add hk_int (integrable_const V), integral_const, ih]
    simp only [probReal_univ, one_smul, Nat.cast_succ]
    ring

private lemma abs_avarCollectiveEst_sub_sampleMean_le {α M : ℝ} (hα : α ∈ Ioo 0 1) (hM : 0 ≤ M)
    {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : ∀ i : Fin n, |x i| ≤ M) :
    |avarCollectiveEst α n x - (n : ℝ)⁻¹ * ∑ i : Fin n, x i| ≤ α⁻¹ * M / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let m : ProbabilityMeasure ℝ := empProbMeasure n x
  have hm_psi : m ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (1 : ℝ)) :=
    empProbMeasure_mem_psiProbSet (MeasureTheory.continuous_psiPow 1).measurable n x
  have hm1 : Integrable (fun z : ℝ ↦ z) (m : Measure ℝ) :=
    (mem_psiProbSet_psiPow_one_iff m).mp hm_psi
  have hm2 : Integrable (fun z : ℝ ↦ z ^ 2) (m : Measure ℝ) := by
    let S : Finset ℝ := Finset.univ.image (prefixProj n x)
    have hle : ∀ z ∈ (S : Set ℝ), z ^ 2 ≤ M ^ 2 := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hx i) 2
    refine (integrable_const (M ^ 2)).mono' (continuous_pow 2).measurable.aestronglyMeasurable ?_
    have hnull : (m : Measure ℝ) (S : Set ℝ)ᶜ = 0 := by
      dsimp only [m]
      rw [empProbMeasure_of_one_le hn,
        empProbMeasureFin_apply hn _ S.finite_toSet.isClosed.measurableSet.compl]
      suffices hsum :
          ∑ i : Fin n, ((S : Set ℝ)ᶜ).indicator (1 : ℝ → ℝ≥0∞) (prefixProj n x i) = 0 by
        rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))) _
    filter_upwards [ae_iff.mpr hnull] with z hz
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z)]
    exact hle z hz
  let vbar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
  have hm_mean : ∫ z, z ∂(m : Measure ℝ) = vbar := by
    simpa [m, vbar] using integral_empProbMeasure hn x stronglyMeasurable_id
  have hm_var : ∫ z, (z - vbar) ^ 2 ∂(m : Measure ℝ) ≤ M ^ 2 := by
    have heq : (fun z : ℝ ↦ (z - vbar) ^ 2) = fun z ↦ (z ^ 2 - 2 * vbar * z) + vbar ^ 2 := by
      ext z; ring
    rw [heq, integral_add (f := fun z ↦ z ^ 2 - 2 * vbar * z) (g := fun _ ↦ vbar ^ 2)
        (hm2.sub (hm1.const_mul (2 * vbar))) (integrable_const (vbar ^ 2)),
      integral_sub hm2 (hm1.const_mul (2 * vbar)), integral_const_mul, integral_const, hm_mean]
    have hsq_le : ∫ z, z ^ 2 ∂(m : Measure ℝ) ≤ M ^ 2 := by
      rw [show (m : Measure ℝ) = (empProbMeasure n x : Measure ℝ) from rfl,
        integral_empProbMeasure hn x (continuous_pow 2).measurable.stronglyMeasurable]
      have hsum : ∑ i : Fin n, (x i) ^ 2 ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * M ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = M ^ 2 := inv_mul_cancel_left₀ hn_pos.ne' (M ^ 2)
    simp only [probReal_univ, one_smul]
    nlinarith [sq_nonneg vbar]
  have hconv_var :
      ∫ z, (z - (n : ℝ) * vbar) ^ 2 ∂(convPowerProba n m : Measure ℝ) ≤ (n : ℝ) * M ^ 2 := by
    rw [← hm_mean, integral_sq_sub_convPowerProba hm_psi hm2 n, hm_mean]
    exact mul_le_mul_of_nonneg_left hm_var hn_pos.le
  have hconv_sq : Integrable (fun z : ℝ ↦ z ^ 2) (convPowerProba n m : Measure ℝ) :=
    (integrable_id_and_sq_convPowerProba hm1 hm2 n).2
  have hW_le : wassersteinOneDist (convPowerProba n m) (MeasureTheory.diracProba ((n : ℝ) * vbar)) ≤
      Real.sqrt n * M := by
    refine (wassersteinOneDist_le_sqrt_integral_sq_sub
      (convPowerProba_mem_psiProbSet_psiPow_one hm_psi n) hconv_sq _).trans ?_
    refine (Real.sqrt_le_sqrt hconv_var).trans_eq ?_
    rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hM]
  have hdiff_le : |avarFunctional α (convPowerProba n m) - (n : ℝ) * vbar| ≤
      α⁻¹ * (Real.sqrt n * M) := by
    rw [← avarFunctional_dirac hα ((n : ℝ) * vbar)]
    refine (abs_avarFunctional_sub_le_wassersteinOneDist hα
      (convPowerProba_mem_psiProbSet_psiPow_one hm_psi n)
      (MeasureTheory.diracProba_mem_psiProbSet (MeasureTheory.continuous_psiPow 1).measurable
        _)).trans ?_
    exact mul_le_mul_of_nonneg_left hW_le (inv_nonneg.mpr hα.1.le)
  have hest : avarCollectiveEst α n x - vbar =
      (avarFunctional α (convPowerProba n m) - (n : ℝ) * vbar) / (n : ℝ) := by
    simp only [avarCollectiveEst_apply, avarCollectiveFunctional_apply, hn, ↓reduceIte]
    change avarFunctional α (convPowerProba n m) / (n : ℝ) - vbar = _
    field_simp [hn_pos.ne']
  rw [hest, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  calc |avarFunctional α (convPowerProba n m) - (n : ℝ) * vbar|
      ≤ α⁻¹ * (Real.sqrt n * M) := hdiff_le
    _ = (α⁻¹ * M / Real.sqrt n) * (n : ℝ) := by
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hsq_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        calc α⁻¹ * (Real.sqrt n * M)
            = (α⁻¹ * M / Real.sqrt n) * (Real.sqrt n * Real.sqrt n) := by
                field_simp [hsq_ne]
          _ = (α⁻¹ * M / Real.sqrt n) * (n : ℝ) := by rw [hsq]

private lemma chebyshev_trunc_sampleMean_le (μ : ProbabilityMeasure ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) {M : ℝ} (hfM : ∀ y, |f y| ≤ M) {n : ℕ} (hn : 1 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) :
    (infinitePiProba μ : Measure (ℕ → ℝ))
      {x : ℕ → ℝ | τ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂(μ : Measure ℝ)|} ≤
      ENNReal.ofReal (M ^ 2 / ((n : ℝ) * τ ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Y : Fin n → (ℕ → ℝ) → ℝ := fun i x ↦ f (x i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hf.comp (measurable_pi_apply (i : ℕ))
  have hY_mem : ∀ i, MemLp (Y i) 2 (infinitePiProba μ : Measure (ℕ → ℝ)) := fun i ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable M (.of_forall fun x ↦ by
      simpa [Y, Real.norm_eq_abs] using hfM (x i))
  have hY_mean : ∀ i, ∫ x, Y i x ∂(infinitePiProba μ : Measure (ℕ → ℝ)) =
      ∫ y, f y ∂(μ : Measure ℝ) := fun i ↦ by
    have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (μ : Measure ℝ)) (i : ℕ)
    calc ∫ x, Y i x ∂(infinitePiProba μ : Measure (ℕ → ℝ))
        = ∫ y, f y ∂((Measure.infinitePi fun _ : ℕ ↦ (μ : Measure ℝ)).map fun x ↦ x (i : ℕ)) := by
          rw [infinitePiProba_toMeasure]
          exact (integral_map (measurable_pi_apply (i : ℕ)).aemeasurable
            (hmap.symm ▸ hf.aestronglyMeasurable)).symm
      _ = ∫ y, f y ∂(μ : Measure ℝ) := by rw [hmap]
  have hY_var : ∀ i, Var[Y i; (infinitePiProba μ : Measure (ℕ → ℝ))] ≤ M ^ 2 := fun i ↦ by
    refine (ProbabilityTheory.variance_le_expectation_sq (hY_meas i).aestronglyMeasurable).trans ?_
    have hsq : ∀ x : ℕ → ℝ, (Y i x) ^ 2 ≤ M ^ 2 := fun x ↦ by
      rw [← sq_abs (Y i x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfM (x i)) 2
    calc ∫ x, (Y i x) ^ 2 ∂(infinitePiProba μ : Measure (ℕ → ℝ))
        ≤ ∫ _x, M ^ 2 ∂(infinitePiProba μ : Measure (ℕ → ℝ)) :=
          integral_mono (hY_mem i).integrable_sq (integrable_const _) hsq
      _ = M ^ 2 := by simp
  have hindep : Pairwise fun i j : Fin n ↦
      ProbabilityTheory.IndepFun (Y i) (Y j) (infinitePiProba μ : Measure (ℕ → ℝ)) := by
    intro i j hij
    rw [infinitePiProba_toMeasure]
    exact (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ y ↦ f y)
      (P := fun _ : ℕ ↦ (μ : Measure ℝ)) (fun _ ↦ hf)).indepFun (Fin.val_ne_of_ne hij)
  let Z : (ℕ → ℝ) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i x
  have hZ_mem : MemLp Z 2 (infinitePiProba μ : Measure (ℕ → ℝ)) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hY_mem i).const_mul (n : ℝ)⁻¹
  have hZ_mean : ∫ x, Z x ∂(infinitePiProba μ : Measure (ℕ → ℝ)) =
      ∫ y, f y ∂(μ : Measure ℝ) := by
    simp only [Z]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ (hY_mem i).integrable one_le_two]
    simp_rw [hY_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn_pos.ne' _
  have hZ_var : Var[Z; (infinitePiProba μ : Measure (ℕ → ℝ))] ≤ M ^ 2 / (n : ℝ) := by
    have hZ_smul : Z = (n : ℝ)⁻¹ • ∑ i ∈ (Finset.univ : Finset (Fin n)), Y i := by
      ext x; simp [Z]
    rw [hZ_smul, ProbabilityTheory.variance_smul,
      ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hY_mem i) (fun i _ j _ hij ↦ hindep hij)]
    have hsum_var : ∑ i : Fin n, Var[Y i; (infinitePiProba μ : Measure (ℕ → ℝ))] ≤
        (n : ℝ) * M ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hY_var i).trans_eq (by simp [nsmul_eq_mul])
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, Var[Y i; (infinitePiProba μ : Measure (ℕ → ℝ))]
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_var (sq_nonneg _)
      _ = M ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hZ_mem hτ
  simp only [Z, Y] at hZ_mean hcheb
  rw [hZ_mean] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc Var[fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i); (infinitePiProba μ : Measure (ℕ → ℝ))] /
        τ ^ 2
      ≤ (M ^ 2 / (n : ℝ)) / τ ^ 2 := div_le_div_of_nonneg_right hZ_var (sq_nonneg τ)
    _ = M ^ 2 / ((n : ℝ) * τ ^ 2) := div_div _ _ _

/-- Weak consistency of `(avarCollectiveEst α n)` on compactly supported probability measures:
`T̂_n → ∫ y dμ` in `μ^{⊗ ℕ}`-probability for every `μ ∈ compactSupportProbSet ℝ` and
`α ∈ (0, 1)`. -/
theorem tendsto_inProbability_avarCollectiveEst {α : ℝ} (hα : α ∈ Ioo 0 1)
    {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ MeasureTheory.compactSupportProbSet ℝ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (infinitePiProba μ : Measure (ℕ → ℝ))
        {x : ℕ → ℝ | η ≤ dist (avarCollectiveEst α n x) (∫ y, y ∂(μ : Measure ℝ))})
      atTop (𝓝 0) := by
  have hα0 : 0 < α := hα.1
  obtain ⟨K, hK_comp, hK_null⟩ := (MeasureTheory.mem_compactSupportProbSet_iff).mp hμ
  obtain ⟨r, hr⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max r 0
  have hM : 0 ≤ M := le_max_right r 0
  have hsupp : (μ : Measure ℝ) {y : ℝ | M < |y|} = 0 := by
    refine measure_mono_null (fun y hy ↦ fun hyK ↦ ?_) hK_null
    have hyr := Metric.mem_closedBall.mp (hr hyK)
    rw [Real.dist_eq, sub_zero] at hyr
    exact not_lt.mpr (hyr.trans (le_max_left r 0)) hy
  let f : ℝ → ℝ := fun y ↦ max (-M) (min M y)
  have hf_meas : Measurable f :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hf_bdd : ∀ y, |f y| ≤ M := fun y ↦
    abs_le.mpr ⟨le_max_left (-M) _, max_le (by linarith) (min_le_left M y)⟩
  have hf_eq : ∀ y, |y| ≤ M → f y = y := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp hy
    simp [f, min_eq_right h2, max_eq_right h1]
  have hf_ae : f =ᵐ[(μ : Measure ℝ)] id := by
    have hsupp' : (μ : Measure ℝ) {y : ℝ | ¬ |y| ≤ M} = 0 := by simpa only [not_le] using hsupp
    filter_upwards [ae_iff.mpr hsupp'] with y hy
    exact hf_eq y hy
  have hf_int : ∫ y, f y ∂(μ : Measure ℝ) = ∫ y, y ∂(μ : Measure ℝ) :=
    integral_congr_ae hf_ae
  have hcoord_null : ∀ (n : ℕ) (i : Fin n),
      (infinitePiProba μ : Measure (ℕ → ℝ)) {x : ℕ → ℝ | M < |x i|} = 0 := fun n i ↦ by
    have hmap := infinitePiProba_map_eval μ (i : ℕ)
    have hs_m : MeasurableSet {y : ℝ | M < |y|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have hpre : {x : ℕ → ℝ | M < |x i|} = (fun x : ℕ → ℝ ↦ x (i : ℕ)) ⁻¹' {y : ℝ | M < |y|} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (i : ℕ)) hs_m,
      ← ProbabilityMeasure.toMeasure_map, hmap, hsupp]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (α⁻¹ * M) / η) ^ 2)
  let N : ℕ := max N₀ 1
  have hle_event : ∀ n ≥ N,
      (infinitePiProba μ : Measure (ℕ → ℝ))
        {x : ℕ → ℝ | η ≤ dist (avarCollectiveEst α n x) (∫ y, y ∂(μ : Measure ℝ))} ≤
        ENNReal.ofReal (M ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hN₀_lt : (2 * (α⁻¹ * M) / η) ^ 2 < (n : ℝ) :=
      hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn))
    have hsqrt_lt : α⁻¹ * M / Real.sqrt n < η / 2 := by
      have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hsqrt_gt : 2 * (α⁻¹ * M) / η < Real.sqrt n := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (α⁻¹ * M) / η)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hN₀_lt
      rw [div_lt_div_iff₀ hsq_pos (by norm_num : (0 : ℝ) < 2)]
      have hη_mul := (div_lt_iff₀ hη).mp hsqrt_gt
      linarith
    have hsub : {x : ℕ → ℝ | η ≤ dist (avarCollectiveEst α n x) (∫ y, y ∂(μ : Measure ℝ))} ⊆
        (⋃ i : Fin n, {x : ℕ → ℝ | M < |x i|}) ∪
          {x : ℕ → ℝ | η / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) -
            ∫ y, f y ∂(μ : Measure ℝ)|} := fun x hx ↦ by
      by_cases hall : ∀ i : Fin n, |x i| ≤ M
      · refine Or.inr ?_
        have hsum_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) = (n : ℝ)⁻¹ * ∑ i : Fin n, x i := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hf_eq (x i) (hall i)
        change η / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂(μ : Measure ℝ)|
        rw [hsum_eq, hf_int]
        have h1 := abs_avarCollectiveEst_sub_sampleMean_le hα hM hn1 hall
        have htri : dist (avarCollectiveEst α n x) (∫ y, y ∂(μ : Measure ℝ)) ≤
            |avarCollectiveEst α n x - (n : ℝ)⁻¹ * ∑ i : Fin n, x i| +
              |(n : ℝ)⁻¹ * ∑ i : Fin n, x i - ∫ y, y ∂(μ : Measure ℝ)| := by
          rw [Real.dist_eq]
          exact abs_sub_le _ _ _
        change η ≤ dist (avarCollectiveEst α n x) (∫ y, y ∂(μ : Measure ℝ)) at hx
        linarith
      · push Not at hall
        exact Or.inl (mem_iUnion.mpr hall)
    have hnull_union : (infinitePiProba μ : Measure (ℕ → ℝ))
        (⋃ i : Fin n, {x : ℕ → ℝ | M < |x i|}) = 0 :=
      measure_iUnion_null (hcoord_null n)
    calc (infinitePiProba μ : Measure (ℕ → ℝ))
          {x : ℕ → ℝ | η ≤ dist (avarCollectiveEst α n x) (∫ y, y ∂(μ : Measure ℝ))}
        ≤ (infinitePiProba μ : Measure (ℕ → ℝ))
            ((⋃ i : Fin n, {x : ℕ → ℝ | M < |x i|}) ∪
              {x : ℕ → ℝ | η / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) -
                ∫ y, f y ∂(μ : Measure ℝ)|}) := measure_mono hsub
      _ ≤ (infinitePiProba μ : Measure (ℕ → ℝ)) (⋃ i : Fin n, {x : ℕ → ℝ | M < |x i|}) +
            (infinitePiProba μ : Measure (ℕ → ℝ))
              {x : ℕ → ℝ | η / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) -
                ∫ y, f y ∂(μ : Measure ℝ)|} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (M ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) := by
          rw [hnull_union, zero_add]
          exact chebyshev_trunc_sampleMean_le μ f hf_meas hf_bdd hn1 (half_pos hη)
  have hlim_real : Tendsto (fun n : ℕ ↦ M ^ 2 / ((n : ℝ) * (η / 2) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos (half_pos hη)))
  have hlim_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (M ^ 2 / ((n : ℝ) * (η / 2) ^ 2)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨N, hle_event⟩)

/-- For `α ∈ (0, 1)` and `q ∈ [0, 1)`, `(avarCollectiveEst α n)` is not `ψ_q`-robust on
`compactSupportProbSet ℝ` with respect to any weak-metrizing metric `dΘ`. -/
theorem not_isPsiRobust_avarCollectiveEst_compactSupport {α q : ℝ} (hα : α ∈ Ioo 0 1)
    (hq : q ∈ Ico 0 1) {dΘ : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hdΘ : Topology.MetrizesTopology
      (fun μ ν : MeasureTheory.compactSupportProbSet ℝ ↦ dΘ μ.1 ν.1)) :
    ¬ IsPsiRobust (MeasureTheory.psiPow q) dΘ infinitePiProba (avarCollectiveFunctional α)
      (MeasureTheory.compactSupportProbSet ℝ) := by
  intro hrob
  let T₀ : MeasureTheory.compactSupportProbSet ℝ → ℝ :=
    fun μ ↦ ∫ y, y ∂(μ.1 : Measure ℝ)
  have hmeas_plug : ∀ n, 1 ≤ n → Measurable (plugInEst (avarCollectiveFunctional α) n) := by
    intro n hn
    simpa only [avarCollectiveEst_def] using measurable_avarCollectiveEst hα n hn
  have hconv : ∀ μ : MeasureTheory.compactSupportProbSet ℝ, ∀ η > 0,
      Tendsto (fun n ↦ (infinitePiProba μ.1 : Measure (ℕ → ℝ))
          {x | η ≤ dist (plugInEst (avarCollectiveFunctional α) n x) (T₀ μ)})
        atTop (𝓝 0) := by
    intro μ η hη
    simpa only [avarCollectiveEst_def] using
      tendsto_inProbability_avarCollectiveEst hα μ.2 hη
  have hcont : @Continuous (MeasureTheory.compactSupportProbSet ℝ) ℝ
      (MeasureTheory.psiWeakOnSetTopology (MeasureTheory.psiPow q)
        (MeasureTheory.compactSupportProbSet ℝ)) inferInstance T₀ :=
    continuous_psiWeak_of_isPsiRobust (MeasureTheory.continuous_psiPow q)
      (MeasureTheory.psiPow_ge_one hq.1)
      (MeasureTheory.compactSupportProbSet_subset_psiProbSet (MeasureTheory.continuous_psiPow q))
      hdΘ hmeas_plug hrob hconv
  let _ : TopologicalSpace (MeasureTheory.compactSupportProbSet ℝ) :=
    MeasureTheory.psiWeakOnSetTopology (MeasureTheory.psiPow q)
      (MeasureTheory.compactSupportProbSet ℝ)
  have hlim_seq := hcont.continuousAt.tendsto.comp
    (tendsto_tailSpikeProbSeq_psiWeakOnSet zero_lt_one hq.1 hq.2)
  have hval_seq : (fun n : ℕ ↦
      T₀ ⟨MeasureTheory.tailSpikeProbSeq 1 n,
        MeasureTheory.tailSpikeSet_subset_compactSupportProbSet 1 (by simp)⟩) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    change ∫ x : ℝ, id x ∂(MeasureTheory.tailSpikeProbSeq 1 n : Measure ℝ) = 1
    rw [MeasureTheory.tailSpikeProbSeq_apply,
      MeasureTheory.integral_twoDiracProba 0 _ (p := ((n : ℝ) + 1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        stronglyMeasurable_id]
    have hpow : ((n : ℝ) + 1) ^ (1 / (1 : ℝ)) = (n : ℝ) + 1 := by simp
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [id_eq, hpow, mul_zero, zero_add]
    exact inv_mul_cancel₀ hne
  have hval_lim : T₀ ⟨MeasureTheory.diracProba 0,
      MeasureTheory.diracProba_mem_compactSupportProbSet 0⟩ = 0 := by
    change ∫ x : ℝ, x ∂(MeasureTheory.diracProba (0 : ℝ) : Measure ℝ) = 0
    have hdir : (MeasureTheory.diracProba (0 : ℝ) : Measure ℝ) = Measure.dirac (0 : ℝ) := rfl
    rw [hdir]; simp
  change Tendsto (T₀ ∘ fun n : ℕ ↦ ⟨MeasureTheory.tailSpikeProbSeq 1 n, _⟩) atTop
    (𝓝 (T₀ ⟨MeasureTheory.diracProba 0, _⟩)) at hlim_seq
  rw [Function.comp_def, hval_seq, hval_lim, tendsto_const_nhds_iff] at hlim_seq
  norm_num at hlim_seq

/-- Failure of `ψ_q`-robustness (`q ∈ [0, 1)`) for `α ∈ (0, 1)` extends to every superset `Θ`
containing `compactSupportProbSet ℝ` with a weak-metrizing metric `dΘ`. -/
theorem not_isPsiRobust_avarCollectiveEst_of_superset {α q : ℝ} (hα : α ∈ Ioo 0 1)
    (hq : q ∈ Ico 0 1) {Θ : Set (ProbabilityMeasure ℝ)}
    (hsub : MeasureTheory.compactSupportProbSet ℝ ⊆ Θ)
    {dΘ : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1)) :
    ¬ IsPsiRobust (MeasureTheory.psiPow q) dΘ infinitePiProba (avarCollectiveFunctional α) Θ :=
  fun hrob ↦ not_isPsiRobust_avarCollectiveEst_compactSupport hα hq
    (metrizes_subset_of_metrizes hdΘ hsub) (hrob.mono_set hsub)

/-- For any `α ∈ (0, 1)` and any `Θ` nested between `compactSupportProbSet ℝ` and
`psiProbSet (psiPow 1)` with a weak-metrizing metric `dΘ`, `(avarCollectiveEst α n)` is
`ψ_1`-robust on `Θ` but not `ψ_q`-robust on `Θ` for any `q ∈ [0, 1)`. -/
theorem lemma_example_avar {α : ℝ} (hα : α ∈ Ioo 0 1)
    {Θ : Set (ProbabilityMeasure ℝ)}
    (hsub : MeasureTheory.compactSupportProbSet ℝ ⊆ Θ)
    (hΘ : Θ ⊆ MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) 1))
    {dΘ : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1)) :
    IsPsiRobust (MeasureTheory.psiPow (E := ℝ) 1) dΘ infinitePiProba
        (avarCollectiveFunctional α) Θ ∧
      ∀ q ∈ Ico (0 : ℝ) 1, ¬ IsPsiRobust (MeasureTheory.psiPow q) dΘ infinitePiProba
        (avarCollectiveFunctional α) Θ :=
  ⟨isPsiRobust_avarCollectiveEst_of_subset hα hsub hΘ hdΘ,
    fun _ hq ↦ not_isPsiRobust_avarCollectiveEst_of_superset hα hq hsub hdΘ⟩

end ConsistencyAndRefutation

end Papers.arxiv_1406_7711
