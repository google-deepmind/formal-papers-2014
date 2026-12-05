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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Index of Robustness and the Sample $p$-th Absolute Moment

This module formalizes Subsection 3.1.4 (`main.tex` L657–689)
of Henryk Zähle, *"A definition of qualitative robustness for general point estimators, and
examples"* (`arXiv:1406.7711v1`):

1. **Index of robustness**: `indexOfRobustness` (`{\rm ior}_\Theta(T_n)`), together with its
   boundary conventions (`1 / ∞ = 0`, `1 / 0 = ∞`), threshold characterization, and subset
   monotonicity.
2. **Sample $p$-th absolute moment**: `absMomentFunctional` (`T^{(p)}(\mu) = \int |x|^p\,d\mu`)
   and `absMomentEst` (`\widehat T_n^{(p)}`), with its sample-mean formula and measurability.
3. **Continuity and discontinuity of $T^{(p)}$** (Lemma 3.11):
   `isPsiBounded_abs_rpow`, `absMomentFunctional_continuous_psiWeak`,
   `integral_abs_rpow_tailSpikeProbSeq`, and `not_absMomentFunctional_continuous_psiWeak_of_lt`.
4. **Robustness threshold and continuum range** (Corollary 3.12):
   `tendsto_inProbability_absMomentEst`, `isPsiRobust_absMomentEst`,
   `not_isPsiRobust_absMomentEst_of_lt`, `indexOfRobustness_absMomentEst`, and
   `range_indexOfRobustness_contains_Ioi`.

## Main declarations

- `indexOfRobustness`, `indexOfRobustness_def`, `indexOfRobustness_eq_zero_of_empty`,
  `indexOfRobustness_eq_top_of_psiZero`, `indexOfRobustness_eq_inv_of_threshold`.
- `absMomentFunctional`, `absMomentEst`, `absMomentEst_eq_mean`, `measurable_absMomentEst`.
- `isPsiBounded_abs_rpow`, `absMomentFunctional_continuous_psiWeak`,
  `integral_abs_rpow_tailSpikeProbSeq`, `not_absMomentFunctional_continuous_psiWeak_of_lt`.
- `tendsto_inProbability_absMomentEst`, `isPsiRobust_absMomentEst`,
  `not_isPsiRobust_absMomentEst_of_lt`, `indexOfRobustness_absMomentEst`,
  `range_indexOfRobustness_contains_Ioi`.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v1`):
- Subsection 3.1.4 (L657–673): `indexOfRobustness`,
  `absMomentFunctional`, `absMomentEst`, `absMomentEst_eq_mean`.
- Lemma 3.11 (L675–681): `isPsiBounded_abs_rpow`,
  `absMomentFunctional_continuous_psiWeak`, `integral_abs_rpow_tailSpikeProbSeq`,
  `not_absMomentFunctional_continuous_psiWeak_of_lt`.
- Corollary 3.12 (L683–689):
  `tendsto_inProbability_absMomentEst`, `isPsiRobust_absMomentEst`,
  `not_isPsiRobust_absMomentEst_of_lt`, `indexOfRobustness_absMomentEst`,
  `range_indexOfRobustness_contains_Ioi`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

/-! ### 1. Index of Robustness -/

section IndexOfRobustnessDef

/-- The index of robustness of `(plugInEst T n)` on `Θ` with respect to the polynomial gauges
`psiPow p` (`x ↦ (1 + ‖x‖)^p`), taking values in `ℝ≥0∞` with `⊤⁻¹ = 0` and `0⁻¹ = ⊤`. -/
def indexOfRobustness {E Γ : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    (dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ)
    (P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E))
    (T : ℕ → ProbabilityMeasure E → Γ) (Θ : Set (ProbabilityMeasure E)) : ℝ≥0∞ :=
  (sInf {q : ℝ≥0∞ | ∃ p : ℝ≥0, (p : ℝ≥0∞) = q ∧
    IsPsiRobust (MeasureTheory.psiPow (E := E) (p : ℝ)) dΘ P T Θ})⁻¹

/-- Definitional expansion of `indexOfRobustness`. -/
lemma indexOfRobustness_def {E Γ : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    (dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ)
    (P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E))
    (T : ℕ → ProbabilityMeasure E → Γ) (Θ : Set (ProbabilityMeasure E)) :
    indexOfRobustness dΘ P T Θ =
      (sInf {q : ℝ≥0∞ | ∃ p : ℝ≥0, (p : ℝ≥0∞) = q ∧
        IsPsiRobust (MeasureTheory.psiPow (E := E) (p : ℝ)) dΘ P T Θ})⁻¹ := by
  rfl

/-- If `(plugInEst T n)` is not `psiPow p`-robust on `Θ` for any `p : ℝ≥0`, then its index of
robustness is `0` (`1 / ∞ = 0`). -/
theorem indexOfRobustness_eq_zero_of_empty {E Γ : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ : Set (ProbabilityMeasure E)}
    (h : ∀ p : ℝ≥0, ¬ IsPsiRobust (MeasureTheory.psiPow (E := E) (p : ℝ)) dΘ P T Θ) :
    indexOfRobustness dΘ P T Θ = 0 := by
  have hempty : {q : ℝ≥0∞ | ∃ p : ℝ≥0, (p : ℝ≥0∞) = q ∧
      IsPsiRobust (MeasureTheory.psiPow (E := E) (p : ℝ)) dΘ P T Θ} = ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p _ hp
    exact h p hp
  rw [indexOfRobustness_def, hempty, sInf_empty, ENNReal.inv_top]

/-- The order-0 polynomial gauge `psiPow 0` equals the constant function `1`. -/
lemma psiPow_zero_eq_const_one {E : Type*} [SeminormedAddCommGroup E] :
    MeasureTheory.psiPow (E := E) 0 = fun _ : E ↦ (1 : ℝ) := by
  ext x
  simp

/-- If `(plugInEst T n)` is `psiPow 0`-robust on `Θ`, then its index of robustness is `⊤`
(`1 / 0 = ∞`). -/
theorem indexOfRobustness_eq_top_of_psiZero {E Γ : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ : Set (ProbabilityMeasure E)}
    (h : IsPsiRobust (MeasureTheory.psiPow (E := E) 0) dΘ P T Θ) :
    indexOfRobustness dΘ P T Θ = ⊤ := by
  have hmem : (0 : ℝ≥0∞) ∈ {q : ℝ≥0∞ | ∃ p : ℝ≥0, (p : ℝ≥0∞) = q ∧
      IsPsiRobust (MeasureTheory.psiPow (E := E) (p : ℝ)) dΘ P T Θ} :=
    ⟨0, rfl, h⟩
  have hinf : sInf {q : ℝ≥0∞ | ∃ p : ℝ≥0, (p : ℝ≥0∞) = q ∧
      IsPsiRobust (MeasureTheory.psiPow (E := E) (p : ℝ)) dΘ P T Θ} = 0 :=
    le_antisymm (sInf_le hmem) bot_le
  rw [indexOfRobustness_def, hinf, ENNReal.inv_zero]

/-- If `(plugInEst T n)` is classically qualitatively robust on `Θ`, then its index of robustness
is `⊤`. -/
theorem indexOfRobustness_eq_top_of_qualitativelyRobust {E Γ : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ : Set (ProbabilityMeasure E)}
    (h : ProbabilityTheory.IsQualitativelyRobust dΘ prohorovDist P (plugInEst T) Θ) :
    indexOfRobustness dΘ P T Θ = ⊤ :=
  indexOfRobustness_eq_top_of_psiZero <| by
    rw [psiPow_zero_eq_const_one]
    exact isPsiRobust_const_one_iff.mpr h

/-- If `(plugInEst T n)` is `psiPow p`-robust on `Θ` and fails `psiPow q`-robustness for every
`q ∈ [0, p)`, then its index of robustness equals `(p : ℝ≥0∞)⁻¹`. -/
theorem indexOfRobustness_eq_inv_of_threshold {E Γ : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ : Set (ProbabilityMeasure E)} {p : ℝ≥0}
    (hp : IsPsiRobust (MeasureTheory.psiPow (E := E) (p : ℝ)) dΘ P T Θ)
    (hnot : ∀ q ∈ Set.Ico (0 : ℝ) (p : ℝ),
      ¬ IsPsiRobust (MeasureTheory.psiPow (E := E) q) dΘ P T Θ) :
    indexOfRobustness dΘ P T Θ = (p : ℝ≥0∞)⁻¹ := by
  let S : Set ℝ≥0∞ := {q : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = q ∧
    IsPsiRobust (MeasureTheory.psiPow (E := E) (r : ℝ)) dΘ P T Θ}
  have hle : sInf S ≤ (p : ℝ≥0∞) := sInf_le ⟨p, rfl, hp⟩
  have hge : (p : ℝ≥0∞) ≤ sInf S := by
    refine le_sInf fun q ⟨r, hrq, hr⟩ ↦ ?_
    rw [← hrq]
    refine ENNReal.coe_le_coe.mpr (le_of_not_gt fun hlt ↦ ?_)
    exact hnot (r : ℝ) ⟨r.2, NNReal.coe_lt_coe.mpr hlt⟩ hr
  rw [indexOfRobustness_def]
  change (sInf S)⁻¹ = (p : ℝ≥0∞)⁻¹
  rw [le_antisymm hle hge]

/-- Larger model sets `Θ₂ ⊇ Θ₁` have smaller or equal index of robustness. -/
theorem indexOfRobustness_mono_set {E Γ : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ₁ Θ₂ : Set (ProbabilityMeasure E)}
    (hsub : Θ₁ ⊆ Θ₂) :
    indexOfRobustness dΘ P T Θ₂ ≤ indexOfRobustness dΘ P T Θ₁ := by
  rw [indexOfRobustness_def, indexOfRobustness_def, ENNReal.inv_le_inv]
  refine sInf_le_sInf fun q ⟨r, hrq, hr⟩ ↦ ⟨r, hrq, hr.mono_set hsub⟩

end IndexOfRobustnessDef

/-! ### 2. Sample `p`-th Absolute Moment Functional and Estimator -/

section AbsMomentFunctional

/-- The `p`-th absolute moment functional `T^{(p)}(\mu) = \int |x|^p\,d\mu` on Borel
probability measures on `ℝ`. -/
def absMomentFunctional (p : ℝ) (μ : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, |x| ^ p ∂(μ : Measure ℝ)

/-- Definitional expansion of `absMomentFunctional`. -/
lemma absMomentFunctional_def (p : ℝ) :
    absMomentFunctional p = fun μ : ProbabilityMeasure ℝ ↦ ∫ x : ℝ, |x| ^ p ∂(μ : Measure ℝ) := by
  rfl

/-- Evaluation of `absMomentFunctional`. -/
@[simp, grind =]
lemma absMomentFunctional_apply (p : ℝ) (μ : ProbabilityMeasure ℝ) :
    absMomentFunctional p μ = ∫ x : ℝ, |x| ^ p ∂(μ : Measure ℝ) := by
  rfl

/-- The empirical plug-in estimator `\widehat T_n^{(p)} = T^{(p)}(\widehat m_n)` for the
`p`-th absolute moment. -/
def absMomentEst (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ :=
  plugInEst (fun _ ↦ absMomentFunctional p)

/-- Definitional expansion of `absMomentEst`. -/
lemma absMomentEst_def (p : ℝ) :
    absMomentEst p = plugInEst (fun _ ↦ absMomentFunctional p) := by
  rfl

/-- Evaluation of `absMomentEst`. -/
@[simp, grind =]
lemma absMomentEst_apply (p : ℝ) (n : ℕ) (x : ℕ → ℝ) :
    absMomentEst p n x = absMomentFunctional p (empProbMeasure n x) := by
  rw [absMomentEst_def, plugInEst_apply]

private lemma stronglyMeasurable_abs_rpow (p : ℝ) :
    StronglyMeasurable (fun x : ℝ ↦ |x| ^ p) :=
  (continuous_abs.measurable.pow_const p).stronglyMeasurable

/-- For `1 ≤ n`, `absMomentEst p n x` equals `(n : ℝ)⁻¹ * ∑ i : Fin n, |x i| ^ p`. -/
theorem absMomentEst_eq_mean (p : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℕ → ℝ) :
    absMomentEst p n x = (n : ℝ)⁻¹ * ∑ i : Fin n, |x i| ^ p := by
  rw [absMomentEst_apply, absMomentFunctional_apply]
  exact integral_empProbMeasure hn x (stronglyMeasurable_abs_rpow p)

/-- For `1 ≤ n`, `absMomentEst p n : (ℕ → ℝ) → ℝ` is measurable. -/
theorem measurable_absMomentEst (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (absMomentEst p n) := by
  have heq : absMomentEst p n = fun x : ℕ → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, |x i| ^ p :=
    funext (absMomentEst_eq_mean p hn)
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact ((continuous_abs.measurable.pow_const p).comp (measurable_pi_apply (i : ℕ)))

/-- Every empirical probability measure on `ℝ` has compact support. -/
private lemma empiricalProbSet_subset_compactSupportProbSet (n : ℕ) :
    empiricalProbSet ℝ n ⊆ MeasureTheory.compactSupportProbSet ℝ := by
  rw [empiricalProbSet_def]
  rintro _ ⟨x, rfl⟩
  by_cases hn : 1 ≤ n
  · let K : Set ℝ := Finset.univ.image (fun i : Fin n ↦ x i)
    have hK_comp : IsCompact K := (Finset.finite_toSet _).isCompact
    have hm : MeasurableSet Kᶜ := hK_comp.isClosed.measurableSet.compl
    rw [MeasureTheory.mem_compactSupportProbSet_iff]
    refine ⟨K, hK_comp, ?_⟩
    rw [empProbMeasure_of_one_le hn, empProbMeasureFin_apply hn _ hm]
    have hzero : ∀ i : Fin n, Kᶜ.indicator (1 : ℝ → ℝ≥0∞) (prefixProj n x i) = 0 := fun i ↦
      Set.indicator_of_notMem (by simp [K]) _
    simp only [hzero, Finset.sum_const_zero, mul_zero]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [empProbMeasure_zero]
    exact MeasureTheory.diracProba_mem_compactSupportProbSet (x 0)

end AbsMomentFunctional

/-! ### 3. Continuity and Discontinuity of `T^{(p)}` -/

section ContinuityOfAbsMoment

/-- For `0 ≤ p`, the map `x ↦ |x| ^ p` is `psiPow p`-bounded on `ℝ`. -/
theorem isPsiBounded_abs_rpow {p : ℝ} (hp : 0 ≤ p) :
    MeasureTheory.IsPsiBounded (MeasureTheory.psiPow (E := ℝ) p) (fun x : ℝ ↦ |x| ^ p) := by
  rw [MeasureTheory.isPsiBounded_iff]
  refine ⟨continuous_abs.rpow_const fun _ ↦ Or.inr hp, 1, fun x ↦ ?_⟩
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p), MeasureTheory.psiPow_apply,
    Real.norm_eq_abs]
  exact Real.rpow_le_rpow (abs_nonneg x) (by linarith) hp

/-- For `0 < p`, `absMomentFunctional p` is continuous on `psiProbSet (psiPow p)` with the
`psiPow p`-weak topology. -/
theorem absMomentFunctional_continuous_psiWeak {p : ℝ} (hp : 0 < p) :
    @Continuous (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) p)) ℝ
      (MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) p)) inferInstance
      (fun μ ↦ absMomentFunctional p μ.1) := by
  let _ : TopologicalSpace (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) p)) :=
    MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) p)
  rw [continuous_iff_le_induced, MeasureTheory.psiWeakTopology_def]
  exact iInf_le (fun f : {f : ℝ → ℝ // MeasureTheory.IsPsiBounded (MeasureTheory.psiPow p) f} ↦
    TopologicalSpace.induced
      (fun μ : MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) p) ↦
        ∫ x, f.1 x ∂(μ.1 : Measure ℝ))
      inferInstance) ⟨fun x : ℝ ↦ |x| ^ p, isPsiBounded_abs_rpow hp.le⟩

/-- For `0 < p`, `absMomentFunctional p` vanishes on `diracProba 0`. -/
lemma absMomentFunctional_dirac_zero {p : ℝ} (hp : 0 < p) :
    absMomentFunctional p (MeasureTheory.diracProba 0) = 0 := by
  rw [absMomentFunctional_apply]
  change ∫ x : ℝ, |x| ^ p ∂Measure.dirac 0 = 0
  rw [integral_dirac' _ _ (stronglyMeasurable_abs_rpow p), abs_zero, Real.zero_rpow hp.ne']

/-- For `0 < p` and every `n : ℕ`, `absMomentFunctional p (tailSpikeProbSeq p n) = 1`. -/
theorem integral_abs_rpow_tailSpikeProbSeq {p : ℝ} (hp : 0 < p) (n : ℕ) :
    absMomentFunctional p (MeasureTheory.tailSpikeProbSeq p n) = 1 := by
  rw [absMomentFunctional_apply, MeasureTheory.tailSpikeProbSeq_apply,
    MeasureTheory.integral_twoDiracProba _ _ _ _ (stronglyMeasurable_abs_rpow p)]
  have ht_pos : 0 < (n : ℝ) + 1 := by positivity
  have hx_nn : 0 ≤ ((n : ℝ) + 1) ^ (1 / p) := Real.rpow_nonneg ht_pos.le _
  rw [abs_zero, Real.zero_rpow hp.ne', mul_zero, zero_add, abs_of_nonneg hx_nn,
    ← Real.rpow_mul ht_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one,
    inv_mul_cancel₀ ht_pos.ne']

/-- For `0 ≤ q < p`, `absMomentFunctional p` is not continuous on `compactSupportProbSet ℝ`
equipped with `psiWeakOnSetTopology (psiPow q)`. -/
theorem not_absMomentFunctional_continuous_psiWeak_of_lt {p q : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q)
    (hqp : q < p) :
    ¬ @Continuous (MeasureTheory.compactSupportProbSet ℝ) ℝ
      (MeasureTheory.psiWeakOnSetTopology (MeasureTheory.psiPow (E := ℝ) q)
        (MeasureTheory.compactSupportProbSet ℝ))
      inferInstance (fun μ ↦ absMomentFunctional p μ.1) := by
  intro hcont
  let _ : TopologicalSpace (MeasureTheory.compactSupportProbSet ℝ) :=
    MeasureTheory.psiWeakOnSetTopology (MeasureTheory.psiPow (E := ℝ) q)
      (MeasureTheory.compactSupportProbSet ℝ)
  have hlim := hcont.continuousAt.tendsto.comp (tendsto_tailSpikeProbSeq_psiWeakOnSet hp hq0 hqp)
  have heq : (fun n : ℕ ↦ absMomentFunctional p (MeasureTheory.tailSpikeProbSeq p n)) =
      fun _ ↦ (1 : ℝ) :=
    funext (integral_abs_rpow_tailSpikeProbSeq hp)
  have h01 : (1 : ℝ) = 0 := by
    refine tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℝ)) (l := atTop) tendsto_const_nhds ?_
    simpa only [Function.comp_def, heq, absMomentFunctional_dirac_zero hp] using hlim
  norm_num at h01

end ContinuityOfAbsMoment

/-! ### 4. Robustness Threshold and Continuum Range -/

section RobustnessOfAbsMoment

private lemma integrable_abs_rpow_of_mem_psiProbSet {p : ℝ} (hp : 0 ≤ p)
    {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow p)) :
    Integrable (fun x : ℝ ↦ |x| ^ p) (μ : Measure ℝ) :=
  (isPsiBounded_abs_rpow hp).integrable (MeasureTheory.mem_psiProbSet_iff.mp hμ)

private lemma tendsto_tail_abs_rpow_zero {p : ℝ} {μ : Measure ℝ}
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ p) μ) :
    Tendsto (fun k : ℕ ↦ ∫ x in {x : ℝ | (k : ℝ) ≤ |x| ^ p}, |x| ^ p ∂μ) atTop (𝓝 0) := by
  have hm : Measurable (fun x : ℝ ↦ |x| ^ p) := continuous_abs.measurable.pow_const p
  have hs_m : ∀ k : ℕ, MeasurableSet {x : ℝ | (k : ℝ) ≤ |x| ^ p} := fun k ↦
    (measurableSet_le measurable_const hm)
  have hdom : Tendsto (fun k : ℕ ↦
      ∫ x, Set.indicator {x : ℝ | (k : ℝ) ≤ |x| ^ p} (fun x ↦ |x| ^ p) x ∂μ) atTop
      (𝓝 (∫ x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |x| ^ p)
      (fun k ↦ (hm.indicator (hs_m k)).aestronglyMeasurable) hμ
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · have hnn : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
      by_cases hx : (k : ℝ) ≤ |x| ^ p <;>
        simp [hx, Real.norm_eq_abs, abs_of_nonneg hnn, hnn]
    · obtain ⟨k0, hk0⟩ := exists_nat_gt (|x| ^ p)
      exact tendsto_atTop_of_eventually_const (i₀ := k0) fun k hk ↦ by
        simp [not_le.2 (hk0.trans_le (Nat.cast_le.2 hk))]
  rw [integral_zero] at hdom
  exact hdom.congr fun k ↦ integral_indicator (hs_m k)

private lemma iid_sample_mean_bounded_meas_ge_le (μ : ProbabilityMeasure ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hfB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) :
    (infinitePiProba μ : Measure (ℕ → ℝ))
      {x : ℕ → ℝ | τ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂(μ : Measure ℝ)|} ≤
        ENNReal.ofReal (B ^ 2 / ((n : ℝ) * τ ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Y : Fin n → (ℕ → ℝ) → ℝ := fun i x ↦ f (x i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hf.comp (measurable_pi_apply (i : ℕ))
  have hY_mem : ∀ i, MemLp (Y i) 2 (infinitePiProba μ : Measure (ℕ → ℝ)) := fun i ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable B (.of_forall fun x ↦ by
      simpa [Y, Real.norm_eq_abs] using hfB (x i))
  have hY_mean : ∀ i, ∫ x, Y i x ∂(infinitePiProba μ : Measure (ℕ → ℝ)) =
      ∫ y, f y ∂(μ : Measure ℝ) := fun i ↦ by
    have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (μ : Measure ℝ)) (i : ℕ)
    calc ∫ x, Y i x ∂(infinitePiProba μ : Measure (ℕ → ℝ))
        = ∫ y, f y ∂((Measure.infinitePi fun _ : ℕ ↦ (μ : Measure ℝ)).map
            fun x ↦ x (i : ℕ)) := by
          rw [infinitePiProba_toMeasure]
          exact (integral_map (measurable_pi_apply (i : ℕ)).aemeasurable
            (hmap.symm ▸ hf.aestronglyMeasurable)).symm
      _ = ∫ y, f y ∂(μ : Measure ℝ) := by rw [hmap]
  have hY_var : ∀ i, Var[Y i; (infinitePiProba μ : Measure (ℕ → ℝ))] ≤ B ^ 2 := fun i ↦ by
    refine (ProbabilityTheory.variance_le_expectation_sq
      (hY_meas i).aestronglyMeasurable).trans ?_
    have hsq : ∀ x : ℕ → ℝ, (Y i x) ^ 2 ≤ B ^ 2 := fun x ↦ by
      rw [← sq_abs (Y i x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfB (x i)) 2
    calc ∫ x, (Y i x) ^ 2 ∂(infinitePiProba μ : Measure (ℕ → ℝ))
        ≤ ∫ _x, B ^ 2 ∂(infinitePiProba μ : Measure (ℕ → ℝ)) :=
          integral_mono (hY_mem i).integrable_sq (integrable_const _) hsq
      _ = B ^ 2 := by simp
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
  have hZ_var : Var[Z; (infinitePiProba μ : Measure (ℕ → ℝ))] ≤ B ^ 2 / (n : ℝ) := by
    have hZ_smul : Z = (n : ℝ)⁻¹ • ∑ i ∈ (Finset.univ : Finset (Fin n)), Y i := by
      ext x; simp [Z]
    rw [hZ_smul, ProbabilityTheory.variance_smul, ProbabilityTheory.IndepFun.variance_sum
      (fun i _ ↦ hY_mem i) (fun i _ j _ hij ↦ hindep hij)]
    have hsum_var : ∑ i : Fin n, Var[Y i; (infinitePiProba μ : Measure (ℕ → ℝ))] ≤
        (n : ℝ) * B ^ 2 := by
      calc ∑ i : Fin n, Var[Y i; (infinitePiProba μ : Measure (ℕ → ℝ))]
          ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ hY_var i
        _ = (n : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, Var[Y i; (infinitePiProba μ : Measure (ℕ → ℝ))]
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_var (sq_nonneg _)
      _ = B ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hZ_mem hτ
  simp_rw [← hZ_mean]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc Var[Z; (infinitePiProba μ : Measure (ℕ → ℝ))] / τ ^ 2
      ≤ (B ^ 2 / (n : ℝ)) / τ ^ 2 := div_le_div_of_nonneg_right hZ_var (sq_nonneg τ)
    _ = B ^ 2 / ((n : ℝ) * τ ^ 2) := div_div _ _ _

/-- Weak law of large numbers for `absMomentEst p`: for `0 < p` and `μ ∈ psiProbSet (psiPow p)`,
`absMomentEst p n → absMomentFunctional p μ` in `infinitePiProba μ`-probability. -/
theorem tendsto_inProbability_absMomentEst {p : ℝ} (hp : 0 < p) {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) p)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ (infinitePiProba μ : Measure (ℕ → ℝ))
        {x | η ≤ dist (absMomentEst p n x) (absMomentFunctional p μ)})
      atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero.mpr fun ε_e hε_e ↦ ?_
  obtain ⟨ε, hε, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ ε_e := by
    rcases eq_or_ne ε_e ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε_e.toReal, ENNReal.toReal_pos hε_e.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  let f : ℝ → ℝ := fun y ↦ |y| ^ p
  have hf_meas : Measurable f := continuous_abs.measurable.pow_const p
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ Real.rpow_nonneg (abs_nonneg y) p
  have hf_int : Integrable f (μ : Measure ℝ) := integrable_abs_rpow_of_mem_psiProbSet hp.le hμ
  obtain ⟨k, hk⟩ := ((tendsto_tail_abs_rpow_zero hf_int).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < min (η / 3) (η * ε / 6)))).exists
  let a : ℝ := max (k : ℝ) 1
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let tailSet : Set ℝ := {y | a ≤ f y}
  have htail_meas : MeasurableSet tailSet := measurableSet_le measurable_const hf_meas
  have htail_le : ∫ y in tailSet, f y ∂(μ : Measure ℝ) ≤ min (η / 3) (η * ε / 6) :=
    (setIntegral_mono_set hf_int.integrableOn (Eventually.of_forall hf_nn)
      (Eventually.of_forall fun _ (hy : a ≤ f _) ↦ (le_max_left _ _).trans hy)).trans hk.le
  have htail_lt1 : ∫ y in tailSet, f y ∂(μ : Measure ℝ) ≤ η / 3 :=
    htail_le.trans (min_le_left _ _)
  have htail_lt2 : ∫ y in tailSet, f y ∂(μ : Measure ℝ) ≤ η * ε / 6 :=
    htail_le.trans (min_le_right _ _)
  let g_tail : ℝ → ℝ := tailSet.indicator f
  let g_head : ℝ → ℝ := tailSetᶜ.indicator f
  have hgt_meas : Measurable g_tail := hf_meas.indicator htail_meas
  have hgh_meas : Measurable g_head := hf_meas.indicator htail_meas.compl
  have hsplit_pt : ∀ y, f y = g_tail y + g_head y := fun y ↦ by
    by_cases hy : y ∈ tailSet <;> simp [g_tail, g_head, hy]
  have hgt_int : Integrable g_tail (μ : Measure ℝ) := hf_int.indicator htail_meas
  have hgh_int : Integrable g_head (μ : Measure ℝ) := hf_int.indicator htail_meas.compl
  have hsplit_int : absMomentFunctional p μ =
      ∫ y, g_tail y ∂(μ : Measure ℝ) + ∫ y, g_head y ∂(μ : Measure ℝ) := by
    rw [absMomentFunctional_apply, ← integral_add hgt_int hgh_int]
    exact integral_congr_ae (.of_forall hsplit_pt)
  have htail_int_eq : ∫ y, g_tail y ∂(μ : Measure ℝ) = ∫ y in tailSet, f y ∂(μ : Measure ℝ) :=
    integral_indicator htail_meas
  let n₀ : ℕ := Nat.ceil (2 * a ^ 2 / ((η / 3) ^ 2 * ε)) + 1
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let W_tail : (ℕ → ℝ) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g_tail (x i)
  let W_head : (ℕ → ℝ) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g_head (x i)
  have hsplit_est : ∀ x, absMomentEst p n x = W_tail x + W_head x := fun x ↦ by
    rw [absMomentEst_eq_mean p hn1 x]
    simp_rw [W_tail, W_head, ← mul_add, ← Finset.sum_add_distrib, ← hsplit_pt]
    rfl
  have hsub_event :
      {x : ℕ → ℝ | η ≤ dist (absMomentEst p n x) (absMomentFunctional p μ)} ⊆
      {x : ℕ → ℝ | η / 3 ≤ W_tail x} ∪
      {x : ℕ → ℝ | η / 3 ≤ |W_head x - ∫ y, g_head y ∂(μ : Measure ℝ)|} := by
    intro x hx
    change η ≤ dist (absMomentEst p n x) (absMomentFunctional p μ) at hx
    rw [hsplit_est x, hsplit_int, Real.dist_eq] at hx
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have hwt_nn : 0 ≤ W_tail x := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ hf_nn y) (x i))
    have hgt_μ_nn : 0 ≤ ∫ y, g_tail y ∂(μ : Measure ℝ) :=
      integral_nonneg fun y ↦ Set.indicator_nonneg (fun z _ ↦ hf_nn z) y
    have hgt_μ_le : ∫ y, g_tail y ∂(μ : Measure ℝ) ≤ η / 3 := htail_int_eq ▸ htail_lt1
    have habs_tail : |W_tail x - ∫ y, g_tail y ∂(μ : Measure ℝ)| ≤ η / 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have heq_alg : (W_tail x + W_head x) -
          (∫ y, g_tail y ∂(μ : Measure ℝ) + ∫ y, g_head y ∂(μ : Measure ℝ)) =
        (W_tail x - ∫ y, g_tail y ∂(μ : Measure ℝ)) +
          (W_head x - ∫ y, g_head y ∂(μ : Measure ℝ)) := by
      ring
    have htri : |(W_tail x + W_head x) -
          (∫ y, g_tail y ∂(μ : Measure ℝ) + ∫ y, g_head y ∂(μ : Measure ℝ))| ≤
        |W_tail x - ∫ y, g_tail y ∂(μ : Measure ℝ)| +
          |W_head x - ∫ y, g_head y ∂(μ : Measure ℝ)| := by
      rw [heq_alg]
      exact abs_add_le _ _
    linarith [hnot.1, hnot.2]
  have hS₁ : (infinitePiProba μ : Measure (ℕ → ℝ)) {x : ℕ → ℝ | η / 3 ≤ W_tail x} ≤
      ENNReal.ofReal (ε / 2) := by
    have hcoord_int : ∀ i : Fin n, Integrable (fun x : ℕ → ℝ ↦ g_tail (x i))
        (infinitePiProba μ : Measure (ℕ → ℝ)) := fun i ↦ by
      have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (μ : Measure ℝ)) (i : ℕ)
      have hgt' := hgt_int
      rw [← hmap] at hgt'
      rw [infinitePiProba_toMeasure]
      exact hgt'.comp_measurable (measurable_pi_apply (i : ℕ))
    have hW_int : Integrable W_tail (infinitePiProba μ : Measure (ℕ → ℝ)) := by
      have hsum : Integrable (fun x : ℕ → ℝ ↦ ∑ i : Fin n, g_tail (x i))
          (infinitePiProba μ : Measure (ℕ → ℝ)) :=
        Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ by
          have hfn_eq : (fun x : ℕ → ℝ ↦ ∑ j ∈ insert i s, g_tail (x j)) =
              ((fun x ↦ g_tail (x i)) + fun x ↦ ∑ j ∈ s, g_tail (x j)) := by
            ext x; simp [Finset.sum_insert hi]
          rw [hfn_eq]
          exact (hcoord_int i).add ih
      exact hsum.const_mul _
    have hW_mean : ∫ x, W_tail x ∂(infinitePiProba μ : Measure (ℕ → ℝ)) =
        ∫ y in tailSet, f y ∂(μ : Measure ℝ) := by
      simp only [W_tail]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
      have hcoord_mean : ∀ i : Fin n,
          ∫ x, g_tail (x i) ∂(infinitePiProba μ : Measure (ℕ → ℝ)) =
            ∫ y in tailSet, f y ∂(μ : Measure ℝ) := fun i ↦ by
        have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (μ : Measure ℝ)) (i : ℕ)
        calc ∫ x, g_tail (x i) ∂(infinitePiProba μ : Measure (ℕ → ℝ))
            = ∫ y, g_tail y ∂((Measure.infinitePi fun _ : ℕ ↦ (μ : Measure ℝ)).map
                fun x ↦ x (i : ℕ)) := by
              rw [infinitePiProba_toMeasure]
              exact (integral_map (measurable_pi_apply (i : ℕ)).aemeasurable
                (hmap.symm ▸ hgt_meas.aestronglyMeasurable)).symm
          _ = ∫ y in tailSet, f y ∂(μ : Measure ℝ) := by rw [hmap, htail_int_eq]
      simp_rw [hcoord_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hn_pos.ne' _
    have hW_nn : 0 ≤ᵐ[(infinitePiProba μ : Measure (ℕ → ℝ))] W_tail :=
      .of_forall fun x ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun z _ ↦ hf_nn z) (x i))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hW_nn hW_int (η / 3)
    have hreal_le : (infinitePiProba μ : Measure (ℕ → ℝ)).real {x | η / 3 ≤ W_tail x} ≤
        ε / 2 := by
      rw [hW_mean] at hmarkov
      have hη3 : 0 < η / 3 := by positivity
      calc (infinitePiProba μ : Measure (ℕ → ℝ)).real {x | η / 3 ≤ W_tail x}
          ≤ (∫ y in tailSet, f y ∂(μ : Measure ℝ)) / (η / 3) := (le_div_iff₀' hη3).mpr hmarkov
        _ ≤ (η * ε / 6) / (η / 3) := div_le_div_of_nonneg_right htail_lt2 hη3.le
        _ = ε / 2 := by field_simp [hη.ne']; ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hS₂ : (infinitePiProba μ : Measure (ℕ → ℝ))
      {x : ℕ → ℝ | η / 3 ≤ |W_head x - ∫ y, g_head y ∂(μ : Measure ℝ)|} ≤
      ENNReal.ofReal (ε / 2) := by
    have hgh_bdd : ∀ y, |g_head y| ≤ a := fun y ↦ by
      by_cases hy : y ∈ tailSet
      · simp [g_head, hy, ha.le]
      · simp only [g_head, mem_compl_iff, hy, not_false_eq_true, indicator_of_mem,
          abs_of_nonneg (hf_nn y)]
        exact le_of_lt (not_le.mp hy)
    refine (iid_sample_mean_bounded_meas_ge_le μ hgh_meas hgh_bdd hn1 (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hmul_le : 2 * a ^ 2 ≤ (n : ℝ) * ((η / 3) ^ 2 * ε) :=
      (div_le_iff₀ (by positivity)).mp
        ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hn))
    have hη3_pos : 0 < (η / 3) ^ 2 := by positivity
    calc a ^ 2 / ((n : ℝ) * (η / 3) ^ 2)
        = (2 * a ^ 2) / (2 * (n : ℝ) * (η / 3) ^ 2) := by field_simp [hn_pos.ne', hη3_pos.ne']
      _ ≤ ((n : ℝ) * ((η / 3) ^ 2 * ε)) / (2 * (n : ℝ) * (η / 3) ^ 2) :=
          div_le_div_of_nonneg_right hmul_le (by positivity)
      _ = ε / 2 := by field_simp [hn_pos.ne', hη3_pos.ne']
  calc (infinitePiProba μ : Measure (ℕ → ℝ))
        {x | η ≤ dist (absMomentEst p n x) (absMomentFunctional p μ)}
      ≤ _ := (measure_mono hsub_event).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hS₁ hS₂
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    _ ≤ ε_e := hε_le

/-- For `0 < p` and any `Θ` with `compactSupportProbSet ℝ ⊆ Θ ⊆ psiProbSet (psiPow p)`, the
sample `p`-th absolute moment estimator is `psiPow p`-robust on `Θ`. -/
theorem isPsiRobust_absMomentEst {p : ℝ} (hp : 0 < p) {Θ : Set (ProbabilityMeasure ℝ)}
    (hΘ_comp : MeasureTheory.compactSupportProbSet ℝ ⊆ Θ)
    (hΘ_psi : Θ ⊆ MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) p))
    {dΘ : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1)) :
    IsPsiRobust (MeasureTheory.psiPow (E := ℝ) p) dΘ infinitePiProba
      (fun _ ↦ absMomentFunctional p) Θ := by
  have hemp : ∀ n, 1 ≤ n → empiricalProbSet ℝ n ⊆ Θ := fun n _ ↦
    (empiricalProbSet_subset_compactSupportProbSet n).trans hΘ_comp
  refine (isPsiRobust_const_iff_continuous_psiWeak (MeasureTheory.continuous_psiPow p)
    (MeasureTheory.psiPow_ge_one hp.le) hΘ_psi hemp hdΘ
    (fun _ hn ↦ measurable_absMomentEst p hn)
    (fun μ _ hη ↦ tendsto_inProbability_absMomentEst hp (hΘ_psi μ.2) hη)).mpr ?_
  rw [MeasureTheory.psiWeakOnSetTopology_eq_induced hΘ_psi]
  have hinc : @Continuous Θ (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) p))
      (TopologicalSpace.induced (Set.inclusion hΘ_psi)
        (MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) p)))
      (MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) p))
      (Set.inclusion hΘ_psi) :=
    continuous_induced_dom
  exact @Continuous.comp Θ (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) p)) ℝ
    (TopologicalSpace.induced (Set.inclusion hΘ_psi)
      (MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) p)))
    (MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) p)) inferInstance
    (Set.inclusion hΘ_psi) (fun μ ↦ absMomentFunctional p μ.1)
    (absMomentFunctional_continuous_psiWeak hp) hinc

/-- For `0 ≤ q < p` and `compactSupportProbSet ℝ ⊆ Θ ⊆ psiProbSet (psiPow p)`, the sample `p`-th
absolute moment estimator fails `psiPow q`-robustness on `Θ`. -/
theorem not_isPsiRobust_absMomentEst_of_lt {p q : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q) (hqp : q < p)
    {Θ : Set (ProbabilityMeasure ℝ)}
    (hΘ_comp : MeasureTheory.compactSupportProbSet ℝ ⊆ Θ)
    (hΘ_psi : Θ ⊆ MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) p))
    {dΘ : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1)) :
    ¬ IsPsiRobust (MeasureTheory.psiPow (E := ℝ) q) dΘ infinitePiProba
      (fun _ ↦ absMomentFunctional p) Θ := by
  intro hrob
  have hrob_comp := hrob.mono_set hΘ_comp
  have hdΘ_comp := metrizes_subset_of_metrizes hdΘ hΘ_comp
  have hcomp_psi : MeasureTheory.compactSupportProbSet ℝ ⊆
      MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) q) :=
    MeasureTheory.compactSupportProbSet_subset_psiProbSet (MeasureTheory.continuous_psiPow q)
  have hcont := continuous_psiWeak_of_isPsiRobust (MeasureTheory.continuous_psiPow q)
    (MeasureTheory.psiPow_ge_one hq0) hcomp_psi hdΘ_comp
    (fun _ hn ↦ measurable_absMomentEst p hn) hrob_comp
    (fun μ _ hη ↦ tendsto_inProbability_absMomentEst hp (hΘ_psi (hΘ_comp μ.2)) hη)
  exact not_absMomentFunctional_continuous_psiWeak_of_lt hp hq0 hqp hcont

/-- For `0 < p` and `compactSupportProbSet ℝ ⊆ Θ ⊆ psiProbSet (psiPow (p : ℝ))`, the index of
robustness of the sample `p`-th absolute moment estimator on `Θ` equals `(p : ℝ≥0∞)⁻¹`. -/
theorem indexOfRobustness_absMomentEst {p : ℝ≥0} (hp : 0 < p)
    {Θ : Set (ProbabilityMeasure ℝ)}
    (hΘ_comp : MeasureTheory.compactSupportProbSet ℝ ⊆ Θ)
    (hΘ_psi : Θ ⊆ MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) (p : ℝ)))
    {dΘ : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1)) :
    indexOfRobustness dΘ infinitePiProba (fun _ ↦ absMomentFunctional (p : ℝ)) Θ =
      (p : ℝ≥0∞)⁻¹ := by
  have hp' : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr hp
  exact indexOfRobustness_eq_inv_of_threshold
    (isPsiRobust_absMomentEst hp' hΘ_comp hΘ_psi hdΘ)
    (fun q ⟨hq0, hqp⟩ ↦ not_isPsiRobust_absMomentEst_of_lt hp' hq0 hqp hΘ_comp hΘ_psi hdΘ)

/-- Every strictly positive extended real `ENNReal.ofReal r` (`0 < r`) is attained as the index
of robustness of some estimator sequence on `compactSupportProbSet ℝ`. -/
theorem range_indexOfRobustness_contains_Ioi {r : ℝ} (hr : 0 < r) :
    ∃ (Θ : Set (ProbabilityMeasure ℝ)) (T : ℕ → ProbabilityMeasure ℝ → ℝ),
      indexOfRobustness (prohorovDist (Γ := ℝ)) infinitePiProba T Θ = ENNReal.ofReal r := by
  let p : ℝ≥0 := ⟨r⁻¹, inv_nonneg.mpr hr.le⟩
  have hp : 0 < p := NNReal.coe_pos.mp (inv_pos.mpr hr)
  refine ⟨MeasureTheory.compactSupportProbSet ℝ, fun _ ↦ absMomentFunctional (p : ℝ), ?_⟩
  have hΘ_psi : MeasureTheory.compactSupportProbSet ℝ ⊆
      MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) (p : ℝ)) :=
    MeasureTheory.compactSupportProbSet_subset_psiProbSet
      (MeasureTheory.continuous_psiPow (p : ℝ))
  have hdΘ : Topology.MetrizesTopology
      (fun μ ν : MeasureTheory.compactSupportProbSet ℝ ↦ prohorovDist μ.1 ν.1) :=
    metrizesTopology_prohorovDist.restrict (MeasureTheory.compactSupportProbSet ℝ)
  rw [indexOfRobustness_absMomentEst hp Subset.rfl hΘ_psi hdΘ, ← ENNReal.ofReal_coe_nnreal]
  rw [show (p : ℝ) = r⁻¹ from rfl, ENNReal.ofReal_inv_of_pos hr, inv_inv]

end RobustnessOfAbsMoment

end Papers.arxiv_1406_7711
