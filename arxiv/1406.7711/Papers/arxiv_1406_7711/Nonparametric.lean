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
public import PaperLib.Statistics.Robust.Qualitative
public import PaperLib.Topology.MetricSpace.Equivalence
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Order.Disjointed
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Plug-In Estimators in Nonparametric Statistical Models (i.i.d. Case)

This module formalizes Subsection 3.1.1 and the i.i.d. plug-in theory of Subsection 3.1.2
(`main.tex` L363–511) of Henryk Zähle, *"A definition of qualitative robustness for general point
estimators, and examples"* (`arXiv:1406.7711v3`):

1. **Empirical probability measures, product laws, and plug-in estimators**:
   `empProbMeasureFin`, `empProbMeasure`, `empiricalProbSet`, `plugInEstFin`, `plugInEst`, and
   `infinitePiProba`, together with integration formulas, measurability, weak continuity, and
   `ψ`-weak continuity of finite-sample empirical measure maps.
2. **The `ψ`-weak topology and (locally) uniformly `ψ`-integrating sets** (Subsection 3.1.1,
   Definition 3.1, Lemma 3.2, Remark 3.3, Lemma 3.4):
   `def_locallyUniformlyPsiIntegrating_iff_metric`, `def_uniformlyPsiIntegrating_iff`,
   `uniformly_imp_locally_uniformly`, `locally_uniformly_subset_psiProbSet`,
   `lemma_relative_psiWeak_compact_tfae`, `remark_relative_psiWeak_compact_general`, and
   `lemma_weak_eq_psiWeak_iff_locallyUniformlyPsiIntegrating`.
3. **Asymptotic, finite-sample, and converse robustness for i.i.d. plug-in estimators**
   (Subsection 3.1.2, Theorem 3.5): general metric-space Hampel–Huber composition helper
   `hampel_huber_asymptotic_general_metric`, local uniform Lévy–Prohorov consistency of empirical
   measures on arbitrary Polish spaces (`empirical_iid_locally_uniform_prohorov_consistent`),
   `plugIn_iid_asymptotic_robust`, `plugIn_iid_finite_sample_robust`,
   `plugIn_iid_qualitatively_robust`, and `plugIn_iid_converse_continuous`.

The strongly mixing plug-in theory of Subsection 3.1.2 (Theorem 3.6) is formalized in
`Papers.«arxiv-1406.7711».StrongMixing`.

## Main declarations

- `empProbMeasureFin`, `empProbMeasure`, `empiricalProbSet`, `plugInEst`, `plugInEstFin`,
  `infinitePiProba`.
- `psiWeakTopology_eq_weak_iff_bdd`, `metrizes_psiWeakTopology_psiWeakDist`,
  `metrizes_psiWeakOnSetTopology_psiWeakDist`, `def_locallyUniformlyPsiIntegrating_iff_metric`,
  `def_uniformlyPsiIntegrating_iff`, `lemma_relative_psiWeak_compact_tfae`,
  `remark_relative_psiWeak_compact_general`,
  `lemma_weak_eq_psiWeak_iff_locallyUniformlyPsiIntegrating`.
- `hampel_huber_asymptotic_general_metric`, `empirical_iid_locally_uniform_prohorov_consistent`,
  `plugIn_iid_asymptotic_robust`, `plugIn_iid_finite_sample_robust`,
  `plugIn_iid_qualitatively_robust`, `plugIn_iid_converse_continuous`.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v3`):
- Eq. (11) (L367–373): `empProbMeasureFin`, `empProbMeasure`,
  `empiricalProbSet`, `plugInEstFin`, `plugInEst`, `infinitePiProba`.
- Eq. (12) and Definition 3.1 (L384–401):
  `psiWeakTopology_eq_weak_iff_bdd`, `metrizes_psiWeakTopology_psiWeakDist`,
  `metrizes_psiWeakOnSetTopology_psiWeakDist`, `def_locallyUniformlyPsiIntegrating_iff_metric`,
  `def_uniformlyPsiIntegrating_iff`, `uniformly_imp_locally_uniformly`,
  `locally_uniformly_subset_psiProbSet`.
- Lemma 3.2 and Remark 3.3 (L403–424):
  `lemma_relative_psiWeak_compact_tfae`, `remark_relative_psiWeak_compact_general`.
- Lemma 3.4 (L427–456):
  `lemma_weak_eq_psiWeak_iff_locallyUniformlyPsiIntegrating`.
- Theorem 3.5 (L473–510):
  `empirical_iid_locally_uniform_prohorov_consistent`, `plugIn_iid_asymptotic_robust`,
  `plugIn_iid_finite_sample_robust`, `plugIn_iid_converse_continuous`.

## Formalization Notes

- Proof of Theorem 3.5(i) (`main.tex` L489–491):
  the proof quotes Mizera (2010), Lemma 4 as asserting global uniform Prohorov convergence
  `lim_{n → ∞} sup_{μ ∈ M_1(E)} P^μ[d_P(m̂_n, μ) ≥ η] = 0` over all Borel probability measures on
  a Polish space `E`, which fails when `E` is non-compact (e.g. `E = ℝ`; see `Errata.lean`).
  Nevertheless, Theorem 3.5(i) itself holds verbatim on every Polish space `(E, d_E)`:
  single-measure tightness of `μ₁` combined with a finite open-ball cover of `K` thickened by a
  small Prohorov radius yields local uniform Lévy–Prohorov consistency
  (`empirical_iid_locally_uniform_prohorov_consistent`), which suffices for condition (b) of
  Theorem 2.1.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_1406_7711

/-! ### 1. Empirical Probability Measures, Infinite Product Laws, and Plug-In Estimators -/

section EmpiricalAndPlugIn

/-- Empirical probability measure `(n : ℝ)⁻¹ • ∑ i : Fin n, δ_{x i}` of an `n`-tuple
`x : Fin n → E` for `1 ≤ n`. -/
def empProbMeasureFin {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E) :
    ProbabilityMeasure E :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  TauCeti.Probability.empiricalMeasureOfFintype x

/-- Definitional expansion of `empProbMeasureFin`. -/
lemma empProbMeasureFin_def {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → E) :
    empProbMeasureFin hn x =
      (let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
       TauCeti.Probability.empiricalMeasureOfFintype x) := by rfl

/-- Underlying measure of `empProbMeasureFin`. -/
@[simp, grind =]
lemma empProbMeasureFin_toMeasure {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → E) :
    (empProbMeasureFin hn x : Measure E) =
      ∑ i : Fin n, (n : ℝ≥0∞)⁻¹ • Measure.dirac (x i) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empProbMeasureFin_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin]

/-- Evaluation of `empProbMeasureFin` on a measurable set `s`. -/
lemma empProbMeasureFin_apply {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → E) {s : Set E} (hs : MeasurableSet s) :
    (empProbMeasureFin hn x : Measure E) s =
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, s.indicator (1 : E → ℝ≥0∞) (x i) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empProbMeasureFin_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
    Fintype.card_fin]

/-- Real-valued integral against `empProbMeasureFin` equals the arithmetic sample mean. -/
theorem integral_empProbMeasureFin {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → E) {f : E → ℝ} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(empProbMeasureFin hn x : Measure E) = (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empProbMeasureFin_def, TauCeti.Probability.integral_empiricalMeasureOfFintype hf,
    Fintype.card_fin, smul_eq_mul]

/-- Real measure evaluation `(empProbMeasureFin hn x : Measure E).real s` as an indicator mean. -/
lemma empProbMeasureFin_real_apply {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → E) {s : Set E} (hs : MeasurableSet s) :
    (empProbMeasureFin hn x : Measure E).real s =
      (n : ℝ)⁻¹ * ∑ i : Fin n, s.indicator (1 : E → ℝ) (x i) := by
  rw [← integral_indicator_one hs]
  exact integral_empProbMeasureFin hn x (stronglyMeasurable_const.indicator hs)

/-- Measurability of `empProbMeasureFin hn : (Fin n → E) → ProbabilityMeasure E`. -/
theorem measurable_empProbMeasureFin {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n) :
    Measurable (empProbMeasureFin hn : (Fin n → E) → ProbabilityMeasure E) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact TauCeti.Probability.measurable_empiricalMeasureOfFintype

/-- Continuity of `empProbMeasureFin hn` into `ProbabilityMeasure E` with the weak topology. -/
theorem continuous_empProbMeasureFin {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} (hn : 1 ≤ n) :
    Continuous (empProbMeasureFin hn : (Fin n → E) → ProbabilityMeasure E) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact TauCeti.Probability.continuous_empiricalMeasureOfFintype

/-- Every finite-sample empirical probability measure integrates every measurable gauge `ψ`. -/
theorem empProbMeasureFin_mem_psiProbSet {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    (hψ : Measurable ψ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E) :
    empProbMeasureFin hn x ∈ MeasureTheory.psiProbSet ψ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [MeasureTheory.mem_psiProbSet_iff]
  refine ⟨hψ.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, empProbMeasureFin_def,
    TauCeti.Probability.lintegral_empiricalMeasureOfFintype hψ.eNorm, Fintype.card_fin]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hn))
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top)

/-- Continuity of `empProbMeasureFin hn` into `(psiProbSet ψ, psiWeakTopology ψ)` for any
continuous gauge `ψ : E → ℝ`. -/
theorem continuous_empProbMeasureFin_psiWeak {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ)
    {n : ℕ} (hn : 1 ≤ n) :
    @Continuous (Fin n → E) (MeasureTheory.psiProbSet ψ) inferInstance
      (MeasureTheory.psiWeakTopology ψ)
      (fun x ↦ ⟨empProbMeasureFin hn x, empProbMeasureFin_mem_psiProbSet hψ.measurable hn x⟩) := by
  let _ : TopologicalSpace (MeasureTheory.psiProbSet ψ) := MeasureTheory.psiWeakTopology ψ
  rw [MeasureTheory.continuous_psiWeakTopology_iff]
  intro f hf
  have heq : (fun x : Fin n → E ↦ ∫ y, f y ∂(empProbMeasureFin hn x : Measure E)) =
      fun x : Fin n → E ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := by
    ext x
    exact integral_empProbMeasureFin hn x hf.continuous.stronglyMeasurable
  change Continuous fun x : Fin n → E ↦ ∫ y, f y ∂(empProbMeasureFin hn x : Measure E)
  rw [heq]
  have hsum : Continuous (fun x : Fin n → E ↦ ∑ i : Fin n, f (x i)) :=
    Finset.induction_on Finset.univ (by simpa using continuous_const) fun i s hi ih ↦ by
      have hfn_eq : (fun x : Fin n → E ↦ ∑ j ∈ insert i s, f (x j)) =
          ((f ∘ fun p ↦ p i) + fun x ↦ ∑ j ∈ s, f (x j)) := by
        ext x; simp [Finset.sum_insert hi]
      rw [hfn_eq]
      exact (hf.continuous.comp (continuous_apply i)).add ih
  exact continuous_const.mul hsum

/-- Empirical probability measure of order `n` associated with the first `n` observations of a
sequence `x : ℕ → E` (using `diracProba (x 0)` as fallback when `n = 0`). -/
def empProbMeasure {E : Type*} [MeasurableSpace E] (n : ℕ) (x : ℕ → E) : ProbabilityMeasure E :=
  if hn : 1 ≤ n then empProbMeasureFin hn (prefixProj n x) else MeasureTheory.diracProba (x 0)

/-- Definitional expansion of `empProbMeasure`. -/
lemma empProbMeasure_def {E : Type*} [MeasurableSpace E] (n : ℕ) (x : ℕ → E) :
    empProbMeasure n x = if hn : 1 ≤ n then empProbMeasureFin hn (prefixProj n x)
      else MeasureTheory.diracProba (x 0) := by rfl

/-- Evaluation of `empProbMeasure n x` for `1 ≤ n`. -/
@[simp, grind =]
lemma empProbMeasure_of_one_le {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : ℕ → E) :
    empProbMeasure n x = empProbMeasureFin hn (prefixProj n x) := by
  simp [empProbMeasure_def, hn]

/-- Fallback evaluation of `empProbMeasure 0 x`. -/
@[simp, grind =]
lemma empProbMeasure_zero {E : Type*} [MeasurableSpace E] (x : ℕ → E) :
    empProbMeasure 0 x = MeasureTheory.diracProba (x 0) := by
  simp [empProbMeasure_def]

/-- Underlying measure of `empProbMeasure n x` for `1 ≤ n`. -/
lemma empProbMeasure_toMeasure_of_one_le {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : ℕ → E) :
    (empProbMeasure n x : Measure E) = ∑ i : Fin n, (n : ℝ≥0∞)⁻¹ • Measure.dirac (x i) := by
  simp [hn]

/-- Integration against `empProbMeasure n x` for `1 ≤ n` equals `(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)`.
-/
theorem integral_empProbMeasure {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : ℕ → E) {f : E → ℝ} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(empProbMeasure n x : Measure E) = (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := by
  rw [empProbMeasure_of_one_le hn, integral_empProbMeasureFin hn _ hf]
  simp only [prefixProj_apply]

/-- Real measure evaluation `(empProbMeasure n x : Measure E).real s` for `1 ≤ n`. -/
lemma empProbMeasure_real_apply {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x : ℕ → E) {s : Set E} (hs : MeasurableSet s) :
    (empProbMeasure n x : Measure E).real s =
      (n : ℝ)⁻¹ * ∑ i : Fin n, s.indicator (1 : E → ℝ) (x i) := by
  rw [empProbMeasure_of_one_le hn, empProbMeasureFin_real_apply hn _ hs]
  simp only [prefixProj_apply]

/-- Measurability of `empProbMeasure n : (ℕ → E) → ProbabilityMeasure E` for all `n : ℕ`. -/
theorem measurable_empProbMeasure {E : Type*} [MeasurableSpace E] (n : ℕ) :
    Measurable (empProbMeasure n : (ℕ → E) → ProbabilityMeasure E) := by
  by_cases hn : 1 ≤ n
  · have heq : (empProbMeasure n : (ℕ → E) → ProbabilityMeasure E) =
        empProbMeasureFin hn ∘ prefixProj n := funext (empProbMeasure_of_one_le hn)
    rw [heq]
    exact (measurable_empProbMeasureFin hn).comp (measurable_prefixProj n)
  · have hn0 : n = 0 := by omega
    subst hn0
    have heq : (empProbMeasure 0 : (ℕ → E) → ProbabilityMeasure E) =
        empProbMeasureFin (le_rfl : 1 ≤ 1) ∘ prefixProj 1 :=
      funext fun x ↦ ProbabilityMeasure.toMeasure_injective <| by
        have hd : (MeasureTheory.diracProba (x 0) : Measure E) = Measure.dirac (x 0) := rfl
        simp [empProbMeasureFin_toMeasure, hd]
    rw [heq]
    exact (measurable_empProbMeasureFin le_rfl).comp (measurable_prefixProj 1)

/-- Every empirical probability measure `empProbMeasure n x` belongs to `psiProbSet ψ` for any
measurable `ψ : E → ℝ`. -/
theorem empProbMeasure_mem_psiProbSet {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    (hψ : Measurable ψ) (n : ℕ) (x : ℕ → E) :
    empProbMeasure n x ∈ MeasureTheory.psiProbSet ψ := by
  by_cases hn : 1 ≤ n
  · rw [empProbMeasure_of_one_le hn]
    exact empProbMeasureFin_mem_psiProbSet hψ hn (prefixProj n x)
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [empProbMeasure_zero]
    exact MeasureTheory.diracProba_mem_psiProbSet hψ (x 0)

/-- The set `𝔈_n` of all empirical probability measures of order `n` on `E`. -/
def empiricalProbSet (E : Type*) [MeasurableSpace E] (n : ℕ) : Set (ProbabilityMeasure E) :=
  Set.range (empProbMeasure n : (ℕ → E) → ProbabilityMeasure E)

/-- Definitional expansion of `empiricalProbSet`. -/
lemma empiricalProbSet_def (E : Type*) [MeasurableSpace E] (n : ℕ) :
    empiricalProbSet E n = Set.range (empProbMeasure n : (ℕ → E) → ProbabilityMeasure E) := by rfl

/-- Membership characterization for `empiricalProbSet`. -/
@[simp, grind =]
lemma mem_empiricalProbSet_iff {E : Type*} [MeasurableSpace E] {n : ℕ} {μ : ProbabilityMeasure E} :
    μ ∈ empiricalProbSet E n ↔ ∃ x : ℕ → E, empProbMeasure n x = μ := by rfl

/-- `empProbMeasure n x` belongs to `empiricalProbSet E n`. -/
lemma empProbMeasure_mem_empiricalProbSet {E : Type*} [MeasurableSpace E] (n : ℕ) (x : ℕ → E) :
    empProbMeasure n x ∈ empiricalProbSet E n := ⟨x, rfl⟩

/-- `empProbMeasureFin hn x` belongs to `empiricalProbSet E n` for `1 ≤ n`. -/
lemma empProbMeasureFin_mem_empiricalProbSet {E : Type*} [MeasurableSpace E] {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → E) :
    empProbMeasureFin hn x ∈ empiricalProbSet E n := by
  refine ⟨fun k ↦ if hk : k < n then x ⟨k, hk⟩ else x ⟨0, hn⟩, ?_⟩
  rw [empProbMeasure_of_one_le hn]
  congr 1
  ext ⟨k, hk⟩
  simp [prefixProj_apply, hk]

/-- For `1 ≤ n`, `empiricalProbSet E n` equals the range of `empProbMeasureFin hn`. -/
theorem empiricalProbSet_eq_range_fin {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n) :
    empiricalProbSet E n =
      Set.range (empProbMeasureFin hn : (Fin n → E) → ProbabilityMeasure E) := by
  ext μ
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨prefixProj n x, (empProbMeasure_of_one_le hn x).symm⟩
  · rintro ⟨x, rfl⟩
    exact empProbMeasureFin_mem_empiricalProbSet hn x

/-- All empirical probability measures lie in `psiProbSet ψ` for any measurable `ψ : E → ℝ`. -/
theorem empiricalProbSet_subset_psiProbSet {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    (hψ : Measurable ψ) (n : ℕ) :
    empiricalProbSet E n ⊆ MeasureTheory.psiProbSet ψ := by
  rintro _ ⟨x, rfl⟩
  exact empProbMeasure_mem_psiProbSet hψ n x

/-- Empirical plug-in estimator `T̂_n(x) = T_n(m̂_n(x))` on infinite sample paths `x : ℕ → E`. -/
def plugInEst {E Γ : Type*} [MeasurableSpace E]
    (T : ℕ → ProbabilityMeasure E → Γ) (n : ℕ) (x : ℕ → E) : Γ :=
  T n (empProbMeasure n x)

/-- Definitional expansion of `plugInEst`. -/
lemma plugInEst_def {E Γ : Type*} [MeasurableSpace E] (T : ℕ → ProbabilityMeasure E → Γ) :
    plugInEst T = fun (n : ℕ) (x : ℕ → E) ↦ T n (empProbMeasure n x) := by rfl

/-- Evaluation of `plugInEst`. -/
@[simp, grind =]
lemma plugInEst_apply {E Γ : Type*} [MeasurableSpace E] (T : ℕ → ProbabilityMeasure E → Γ)
    (n : ℕ) (x : ℕ → E) :
    plugInEst T n x = T n (empProbMeasure n x) := by rfl

/-- Finite-coordinate empirical plug-in map `t̂_n(x_1, ..., x_n) = T_n(m̂_n(x_1, ..., x_n))` on
`Fin n → E` for `1 ≤ n`. -/
def plugInEstFin {E Γ : Type*} [MeasurableSpace E]
    (T : ℕ → ProbabilityMeasure E → Γ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E) : Γ :=
  T n (empProbMeasureFin hn x)

/-- Definitional expansion of `plugInEstFin`. -/
lemma plugInEstFin_def {E Γ : Type*} [MeasurableSpace E] (T : ℕ → ProbabilityMeasure E → Γ)
    {n : ℕ} (hn : 1 ≤ n) :
    plugInEstFin T hn = fun x : Fin n → E ↦ T n (empProbMeasureFin hn x) := by rfl

/-- Evaluation of `plugInEstFin`. -/
@[simp, grind =]
lemma plugInEstFin_apply {E Γ : Type*} [MeasurableSpace E] (T : ℕ → ProbabilityMeasure E → Γ)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E) :
    plugInEstFin T hn x = T n (empProbMeasureFin hn x) := by rfl

/-- Factorization `plugInEst T n x = plugInEstFin T hn (prefixProj n x)` for `1 ≤ n`. -/
theorem plugInEst_eq_plugInEstFin {E Γ : Type*} [MeasurableSpace E]
    (T : ℕ → ProbabilityMeasure E → Γ) {n : ℕ} (hn : 1 ≤ n) (x : ℕ → E) :
    plugInEst T n x = plugInEstFin T hn (prefixProj n x) := by
  simp [hn]

/-- Infinite i.i.d. product probability law `μ^{⊗ ℕ}` on `ℕ → E`. -/
def infinitePiProba {E : Type*} [MeasurableSpace E] (μ : ProbabilityMeasure E) :
    ProbabilityMeasure (ℕ → E) :=
  ⟨Measure.infinitePi (fun _ : ℕ ↦ (μ : Measure E)), inferInstance⟩

/-- Definitional expansion of `infinitePiProba`. -/
lemma infinitePiProba_def {E : Type*} [MeasurableSpace E] :
    infinitePiProba (E := E) =
      fun μ : ProbabilityMeasure E ↦ ⟨Measure.infinitePi (fun _ : ℕ ↦ (μ : Measure E)),
        inferInstance⟩ := by rfl

/-- Underlying measure of `infinitePiProba μ`. -/
@[simp, grind =]
lemma infinitePiProba_toMeasure {E : Type*} [MeasurableSpace E] (μ : ProbabilityMeasure E) :
    (infinitePiProba μ : Measure (ℕ → E)) = Measure.infinitePi (fun _ : ℕ ↦ (μ : Measure E)) := by
  rfl

/-- Every coordinate projection `x ↦ x i` under `infinitePiProba μ` has marginal distribution `μ`.
-/
@[simp]
theorem infinitePiProba_map_eval {E : Type*} [MeasurableSpace E] (μ : ProbabilityMeasure E)
    (i : ℕ) :
    (infinitePiProba μ).map (fun x : ℕ → E ↦ x i) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, infinitePiProba_toMeasure]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (μ : Measure E)) i

/-- Pushforward of `infinitePiProba μ` along `prefixProj n` equals the `n`-fold product
`ProbabilityMeasure.pi (fun _ : Fin n ↦ μ)`. -/
theorem infinitePiProba_map_prefixProj {E : Type*} [MeasurableSpace E]
    (μ : ProbabilityMeasure E) (n : ℕ) :
    (infinitePiProba μ).map (prefixProj n) = ProbabilityMeasure.pi (fun _ : Fin n ↦ μ) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hp : prefixProj (E := E) n = fun (x : ℕ → E) (i : Fin n) ↦ x i :=
    funext (prefixProj_def n)
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi, infinitePiProba_toMeasure,
    hp]
  exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const μ n

end EmpiricalAndPlugIn

/-! ### 2. Subsection 3.1.1: `ψ`-Weak Topology and Locally Uniformly `ψ`-Integrating Sets -/

section PsiWeakSubsection

/-- On `psiProbSet ψ`, the `ψ`-weak topology coincides with the relative weak topology iff `ψ` is
bounded above (`main.tex` L384–385). -/
theorem psiWeakTopology_eq_weak_iff_bdd {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x) :
    MeasureTheory.psiWeakTopology ψ =
        (instTopologicalSpaceSubtype : TopologicalSpace (MeasureTheory.psiProbSet ψ)) ↔
      BddAbove (Set.range ψ) :=
  MeasureTheory.psiWeakTopology_eq_subtype_iff_bdd hψ hψ1

/-- Metrization of `psiWeakTopology ψ` by `d_ψ(μ₁, μ₂) = d_w(μ₁, μ₂) + |∫ ψ dμ₁ - ∫ ψ dμ₂|` for
any weak-metrizing metric `dw` (Eq. (12), `main.tex` L385–388). -/
theorem metrizes_psiWeakTopology_psiWeakDist {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {dw : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdw : Topology.MetrizesTopology dw) {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x) :
    @Topology.MetrizesTopology (MeasureTheory.psiProbSet ψ) (MeasureTheory.psiWeakTopology ψ)
      (fun μ ν : MeasureTheory.psiProbSet ψ ↦ MeasureTheory.psiWeakDist dw ψ μ.1 ν.1) :=
  MeasureTheory.metrizesTopology_psiWeakDist hdw hψ hψ1

/-- Metrization of the relative `ψ`-weak topology `psiWeakOnSetTopology ψ Θ` on any subset
`Θ ⊆ psiProbSet ψ` by `psiWeakDist dw ψ`. -/
theorem metrizes_psiWeakOnSetTopology_psiWeakDist {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {dw : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdw : Topology.MetrizesTopology dw) {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ : Set (ProbabilityMeasure E)} (hΘ : Θ ⊆ MeasureTheory.psiProbSet ψ) :
    @Topology.MetrizesTopology Θ (MeasureTheory.psiWeakOnSetTopology ψ Θ)
      (fun μ ν : Θ ↦ MeasureTheory.psiWeakDist dw ψ μ.1 ν.1) := by
  let tψ : TopologicalSpace (MeasureTheory.psiProbSet ψ) := MeasureTheory.psiWeakTopology ψ
  have hfull : @Topology.MetrizesTopology (MeasureTheory.psiProbSet ψ) tψ
      (fun μ ν : MeasureTheory.psiProbSet ψ ↦ MeasureTheory.psiWeakDist dw ψ μ.1 ν.1) :=
    MeasureTheory.metrizesTopology_psiWeakDist hdw hψ hψ1
  rw [MeasureTheory.psiWeakOnSetTopology_eq_induced hΘ]
  let ι : Θ → MeasureTheory.psiProbSet ψ := Set.inclusion hΘ
  refine @Topology.metrizesTopology_iff Θ (TopologicalSpace.induced ι tψ) _ |>.mpr ⟨?_, ?_⟩
  · refine Metric.isMetricFun_iff.mpr
      ⟨fun x y ↦ hfull.isMetricFun.nonneg (ι x) (ι y),
       fun x ↦ hfull.isMetricFun.self (ι x),
       fun x y h ↦ Set.inclusion_injective hΘ
         (@Metric.IsMetricFun.eq_of_eq_zero _ _ hfull.isMetricFun (ι x) (ι y) h),
       fun x y ↦ hfull.isMetricFun.comm (ι x) (ι y),
       fun x y z ↦ hfull.isMetricFun.triangle (ι x) (ι y) (ι z)⟩
  · intro x s
    rw [nhds_induced, Filter.mem_comap]
    constructor
    · rintro ⟨t, ht, hts⟩
      obtain ⟨ε, hε, hεt⟩ := @Topology.MetrizesTopology.mem_nhds_iff _ tψ _ hfull (ι x) t |>.mp ht
      exact ⟨ε, hε, fun y hy ↦ hts (hεt (ι y) hy)⟩
    · rintro ⟨ε, hε, hs⟩
      refine ⟨{q : MeasureTheory.psiProbSet ψ | MeasureTheory.psiWeakDist dw ψ x.1 q.1 < ε},
        (@Topology.MetrizesTopology.mem_nhds_iff _ tψ _ hfull (ι x) _).mpr
          ⟨ε, hε, fun _ hq ↦ hq⟩,
        fun y hy ↦ hs y hy⟩

/-- Equivalence between topological local uniform `ψ`-integrability and the metric-ball condition
in Definition 3.1 (`main.tex` L390–394). -/
theorem def_locallyUniformlyPsiIntegrating_iff_metric {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Θ₀ : Set (ProbabilityMeasure E)}
    {dΘ₀ : Θ₀ → Θ₀ → ℝ} (hd : Topology.MetrizesTopology dΘ₀) (ψ : E → ℝ) :
    MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀ ↔
      ∀ μ₁ : Θ₀, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, 0 < a ∧
        ∀ μ₂ : Θ₀, dΘ₀ μ₁ μ₂ ≤ δ →
          IntegrableOn ψ {x | a ≤ ψ x} (μ₂.1 : Measure E) ∧
            ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ₂.1 : Measure E) ≤ ε :=
  (MeasureTheory.isLocallyUniformlyPsiIntegrating_iff_metric hd ψ).trans
    MeasureTheory.isLocallyUniformlyPsiIntegratingWithMetric_iff

/-- Characterization of uniform `ψ`-integrability (Definition 3.1, `main.tex` L395–399). -/
theorem def_uniformlyPsiIntegrating_iff {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    {Θ₀ : Set (ProbabilityMeasure E)} :
    MeasureTheory.IsUniformlyPsiIntegrating ψ Θ₀ ↔
      ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
        ∀ μ ∈ Θ₀, IntegrableOn ψ {x | a ≤ ψ x} (μ : Measure E) ∧
          ∫ x in {x | a ≤ ψ x}, ψ x ∂(μ : Measure E) ≤ ε :=
  MeasureTheory.isUniformlyPsiIntegrating_iff

/-- Every uniformly `ψ`-integrating set is locally uniformly `ψ`-integrating (`main.tex` L401). -/
theorem uniformly_imp_locally_uniformly {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} {Θ₀ : Set (ProbabilityMeasure E)}
    (h : MeasureTheory.IsUniformlyPsiIntegrating ψ Θ₀) :
    MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀ :=
  h.isLocallyUniformlyPsiIntegrating

/-- Every locally uniformly `ψ`-integrating set is contained in `M_1^ψ(E)` (`main.tex` L401). -/
theorem locally_uniformly_subset_psiProbSet {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)}
    (h : MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀) :
    Θ₀ ⊆ MeasureTheory.psiProbSet ψ :=
  h.subset_psiProbSet hψ fun x ↦ zero_le_one.trans (hψ1 x)

/-- **Lemma 3.2** (`main.tex` L403–411):
when each sublevel `{ψ ≤ n}` is relatively compact in a Polish space `E`, relative `ψ`-weak
compactness, uniform `ψ`-tightness, super-linear de la Vallée Poussin moment control, and uniform
`ψ`-integrability are all equivalent. -/
theorem lemma_relative_psiWeak_compact_tfae {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    (hcomp_sub : ∀ n : ℕ, IsCompact (closure {x | ψ x ≤ n}))
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ MeasureTheory.psiProbSet ψ) :
    List.TFAE [
      @IsCompact (MeasureTheory.psiProbSet ψ) (MeasureTheory.psiWeakTopology ψ)
        (@closure (MeasureTheory.psiProbSet ψ) (MeasureTheory.psiWeakTopology ψ)
          {μ : MeasureTheory.psiProbSet ψ | μ.1 ∈ Θ₀}),
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε,
      ∃ φ : E → ℝ≥0∞, Measurable φ ∧ (∀ x, 1 ≤ φ x) ∧
        (∀ n : ℕ, IsCompact (closure {x | φ x / ENNReal.ofReal (ψ x) ≤ n})) ∧
        ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ μ ∈ Θ₀, ∫⁻ x, φ x ∂(μ : Measure E) ≤ C,
      MeasureTheory.IsUniformlyPsiIntegrating ψ Θ₀
    ] :=
  MeasureTheory.isUniformlyPsiIntegrating_tfae hψ hψ1 hcomp_sub hΘ₀

/-- **Remark 3.3** (`main.tex` L413–416): without relative compactness of `{ψ ≤ n}`, conditions
(i)–(iii) remain mutually equivalent and imply (iv) (`IsUniformlyPsiIntegrating ψ Θ₀`). -/
theorem remark_relative_psiWeak_compact_general {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ MeasureTheory.psiProbSet ψ) :
    List.TFAE [
      @IsCompact (MeasureTheory.psiProbSet ψ) (MeasureTheory.psiWeakTopology ψ)
        (@closure (MeasureTheory.psiProbSet ψ) (MeasureTheory.psiWeakTopology ψ)
          {μ : MeasureTheory.psiProbSet ψ | μ.1 ∈ Θ₀}),
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε,
      ∃ φ : E → ℝ≥0∞, Measurable φ ∧ (∀ x, 1 ≤ φ x) ∧
        (∀ n : ℕ, IsCompact (closure {x | φ x / ENNReal.ofReal (ψ x) ≤ n})) ∧
        ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ μ ∈ Θ₀, ∫⁻ x, φ x ∂(μ : Measure E) ≤ C
    ] ∧ ((∀ ε : ℝ, 0 < ε →
          ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ Θ₀, ∫ x in Kᶜ, ψ x ∂(μ : Measure E) ≤ ε) →
        MeasureTheory.IsUniformlyPsiIntegrating ψ Θ₀) :=
  ⟨MeasureTheory.tfae_psiWeak_compact hψ hψ1 hΘ₀,
   MeasureTheory.isUniformlyPsiIntegrating_of_tight_psi hψ (fun x ↦ zero_le_one.trans (hψ1 x)) hΘ₀⟩

/-- **Lemma 3.4** (`main.tex` L427–456): on a separable pseudometric
Borel space `E`, `Θ₀ ⊆ M_1^ψ(E)` is locally uniformly `ψ`-integrating if and only if the relative
weak topology and the relative `ψ`-weak topology on `Θ₀` coincide. -/
theorem lemma_weak_eq_psiWeak_iff_locallyUniformlyPsiIntegrating {E : Type*}
    [PseudoMetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ MeasureTheory.psiProbSet ψ) :
    MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀ ↔
      (instTopologicalSpaceSubtype : TopologicalSpace Θ₀) =
        MeasureTheory.psiWeakOnSetTopology ψ Θ₀ :=
  MeasureTheory.isLocallyUniformlyPsiIntegrating_iff_topology_eq hψ hψ1 hΘ₀

end PsiWeakSubsection

/-! ### 3. Local Uniform Prohorov Consistency and i.i.d. Plug-In Robustness (Theorem 3.5) -/

section IidPlugIn

/-- General metric-function version of the generalized Hampel–Huber asymptotic criterion where the
intermediate space `Υ` carries an arbitrary metric function `dΥ : Υ → Υ → ℝ` (`IsMetricFun dΥ`)
rather than a `PseudoMetricSpace` typeclass instance. -/
theorem hampel_huber_asymptotic_general_metric {Θ Ω Υ Γ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {dΘ : Θ → Θ → ℝ} {dΥ : Υ → Υ → ℝ} {P : Θ → ProbabilityMeasure Ω} {Θ₀ : Set Θ}
    {T : ℕ → Θ → Γ} {T_hat : ℕ → Ω → Γ} {U : Θ → Υ} {U_hat : ℕ → Ω → Υ} {V : ℕ → Υ → Γ}
    (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0) (hdΥ : Metric.IsMetricFun dΥ)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, T n θ = V n (U θ))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = V n (U_hat n ω))
    (hU : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dΥ (U θ₁) (U θ₂) ≤ η)
    (hV : ∀ θ₁ ∈ Θ₀, ProbabilityTheory.IsAsymptoticallyContinuousAt dΥ dist V (U θ₁))
    (hb : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (P θ₂ : Measure Ω) {ω | η ≤ dΥ (U_hat n ω) (U θ₂)} ≤ ENNReal.ofReal ε) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P T_hat Θ₀ := by
  rw [ProbabilityTheory.isAsymptoticallyRobust_iff]
  intro θ₁ hθ₁ ε hε
  obtain ⟨η₀, hη₀, n₁, hn₁, hV_cont⟩ :=
    (ProbabilityTheory.isAsymptoticallyContinuousAt_iff.mp (hV θ₁ hθ₁)) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hU_cont⟩ := hU θ₁ hθ₁ (η₀ / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, n₂, hn₂, hb_bound⟩ := hb θ₁ hθ₁ (ε / 2) (half_pos hε) (η₀ / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max n₁ n₂, hn₁.trans (le_max_left n₁ n₂),
    fun θ₂ hθ₂ hle n hn ↦ ?_⟩
  have hn_ge1 : 1 ≤ n := (hn₁.trans (le_max_left n₁ n₂)).trans hn
  have hbound : ∀ θ ∈ Θ₀, dΘ θ₁ θ ≤ min δ₁ δ₂ →
      prohorovDist ((P θ).map (T_hat n)) (MeasureTheory.diracProba (T n θ₁)) ≤ ε / 2 := by
    intro θ hθ hd
    have hd1 : dΘ θ₁ θ ≤ δ₁ := hd.trans (min_le_left _ _)
    have hd2 : dΘ θ₁ θ ≤ δ₂ := hd.trans (min_le_right _ _)
    have hmeas := hT_hat_meas n hn_ge1 θ hθ
    rw [prohorovDist_apply, ProbabilityMeasure.toMeasure_map]
    have hdir : (MeasureTheory.diracProba (T n θ₁) : Measure Γ) = Measure.dirac (T n θ₁) := rfl
    rw [hdir, levyProkhorovDist_comm]
    refine ProbabilityTheory.levyProkhorovDist_dirac_le_of_measure_gt_le
      (ν := (P θ : Measure Ω).map (T_hat n)) (s₀ := T n θ₁) (half_pos hε).le ?_
    have hopen_meas : MeasurableSet {s : Γ | ε / 2 < dist s (T n θ₁)} :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
    rw [Measure.map_apply_of_aemeasurable hmeas hopen_meas]
    have hsub : (T_hat n) ⁻¹' {s : Γ | ε / 2 < dist s (T n θ₁)} ⊆
        {ω : Ω | η₀ / 2 ≤ dΥ (U_hat n ω) (U θ)} := by
      intro ω hω
      change ε / 2 < dist (T_hat n ω) (T n θ₁) at hω
      by_contra hlt
      have hlt' : dΥ (U_hat n ω) (U θ) < η₀ / 2 := not_le.mp hlt
      have htri : dΥ (U θ₁) (U_hat n ω) ≤ η₀ := by
        calc dΥ (U θ₁) (U_hat n ω)
            ≤ dΥ (U θ₁) (U θ) + dΥ (U θ) (U_hat n ω) := hdΥ.triangle _ _ _
          _ = dΥ (U θ₁) (U θ) + dΥ (U_hat n ω) (U θ) := by rw [hdΥ.comm (U θ)]
          _ ≤ η₀ / 3 + η₀ / 2 := add_le_add (hU_cont θ hθ hd1) hlt'.le
          _ ≤ η₀ := by linarith
      have hV_le := hV_cont (U_hat n ω) htri n ((le_max_left n₁ n₂).trans hn)
      rw [← hT n hn_ge1 θ₁ hθ₁, ← hT_hat n hn_ge1 ω, dist_comm] at hV_le
      linarith
    exact (measure_mono hsub).trans (hb_bound θ hθ hd2 n ((le_max_right n₁ n₂).trans hn))
  have h1 := hbound θ₁ hθ₁ (by rw [hdΘ θ₁ hθ₁]; exact (lt_min hδ₁ hδ₂).le)
  have h2 := hbound θ₂ hθ₂ hle
  simp only [prohorovDist_apply] at h1 h2 ⊢
  calc levyProkhorovDist ((P θ₁).map (T_hat n) : Measure Γ) ((P θ₂).map (T_hat n) : Measure Γ)
      ≤ levyProkhorovDist ((P θ₁).map (T_hat n) : Measure Γ)
          (MeasureTheory.diracProba (T n θ₁) : Measure Γ) +
        levyProkhorovDist (MeasureTheory.diracProba (T n θ₁) : Measure Γ)
          ((P θ₂).map (T_hat n) : Measure Γ) :=
        levyProkhorovDist_triangle _ _ _
    _ = levyProkhorovDist ((P θ₁).map (T_hat n) : Measure Γ)
          (MeasureTheory.diracProba (T n θ₁) : Measure Γ) +
        levyProkhorovDist ((P θ₂).map (T_hat n) : Measure Γ)
          (MeasureTheory.diracProba (T n θ₁) : Measure Γ) := by
        rw [levyProkhorovDist_comm (MeasureTheory.diracProba (T n θ₁) : Measure Γ)]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Deterministic finite-partition bound for `prohorovDist`: if `C : Fin M → Set E` are pairwise
disjoint measurable sets of diameter strictly less than `η'` whose union `V = ⋃ i, C i` has
`μ.real Vᶜ ≤ η' / 2`, and `∑ i, |μ.real (C i) - ν.real (C i)| ≤ η' / 2`, then
`prohorovDist ν μ ≤ η'`. -/
private lemma prohorovDist_le_of_finite_partition {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {M : ℕ} {C : Fin M → Set E}
    (hC_meas : ∀ i, MeasurableSet (C i)) (hC_disj : Pairwise (Disjoint on C))
    {η' : ℝ} (hη' : 0 < η') (hC_diam : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, dist u v < η')
    {μ ν : ProbabilityMeasure E}
    (hcompl : (μ : Measure E).real (⋃ i : Fin M, C i)ᶜ ≤ η' / 2)
    (hdiff : ∑ i : Fin M, |(μ : Measure E).real (C i) - (ν : Measure E).real (C i)| ≤ η' / 2) :
    prohorovDist ν μ ≤ η' := by
  classical
  rw [prohorovDist_apply, levyProkhorovDist_comm]
  refine levyProkhorovDist_le_of_forall_le (μ : Measure E) (ν : Measure E) hη'.le
    fun r B hr hB ↦ ?_
  let J : Finset (Fin M) := Finset.univ.filter fun i ↦ (B ∩ C i).Nonempty
  have hB_sub : B ⊆ (⋃ i : Fin M, C i)ᶜ ∪ ⋃ i ∈ J, C i := fun y hyB ↦ by
    by_cases hyV : y ∈ ⋃ i : Fin M, C i
    · obtain ⟨i, hyC⟩ := mem_iUnion.mp hyV
      exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨y, hyB, hyC⟩⟩,
        hyC⟩)
    · exact Or.inl hyV
  have hJ_thick : (⋃ i ∈ J, C i) ⊆ Metric.thickening r B := by
    intro y hy
    obtain ⟨i, hiJ, hyC⟩ := mem_iUnion₂.mp hy
    obtain ⟨b, hbB, hbC⟩ := (Finset.mem_filter.mp hiJ).2
    exact Metric.mem_thickening_iff.mpr ⟨b, hbB, (hC_diam i y hyC b hbC).trans hr⟩
  have hμB : (μ : Measure E).real B ≤
      (μ : Measure E).real (⋃ i : Fin M, C i)ᶜ + ∑ i ∈ J, (μ : Measure E).real (C i) := by
    have h1 : (μ : Measure E).real B ≤
        (μ : Measure E).real ((⋃ i : Fin M, C i)ᶜ ∪ ⋃ i ∈ J, C i) :=
      measureReal_mono hB_sub (measure_ne_top _ _)
    have h2 : (μ : Measure E).real ((⋃ i : Fin M, C i)ᶜ ∪ ⋃ i ∈ J, C i) ≤
        (μ : Measure E).real (⋃ i : Fin M, C i)ᶜ + (μ : Measure E).real (⋃ i ∈ J, C i) :=
      measureReal_union_le _ _
    have h3 : (μ : Measure E).real (⋃ i ∈ J, C i) = ∑ i ∈ J, (μ : Measure E).real (C i) :=
      measureReal_biUnion_finset (fun i _ j _ hij ↦ hC_disj hij) (fun i _ ↦ hC_meas i)
    linarith
  have hνJ : ∑ i ∈ J, (ν : Measure E).real (C i) ≤
      (ν : Measure E).real (Metric.thickening r B) := by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hC_disj hij) (fun i _ ↦ hC_meas i)]
    exact measureReal_mono hJ_thick (measure_ne_top _ _)
  have hsum_J : ∑ i ∈ J, ((μ : Measure E).real (C i) - (ν : Measure E).real (C i)) ≤
      ∑ i : Fin M, |(μ : Measure E).real (C i) - (ν : Measure E).real (C i)| :=
    (Finset.sum_le_sum fun i _ ↦ le_abs_self _).trans
      (Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg _)
  have hreal_le : (μ : Measure E).real B ≤ (ν : Measure E).real (Metric.thickening r B) + r := by
    have hsub_sum : ∑ i ∈ J, (μ : Measure E).real (C i) - ∑ i ∈ J, (ν : Measure E).real (C i) =
        ∑ i ∈ J, ((μ : Measure E).real (C i) - (ν : Measure E).real (C i)) :=
      (Finset.sum_sub_distrib _ _).symm
    linarith
  have hμ_eq : ENNReal.ofReal ((μ : Measure E).real B) = (μ : Measure E) B :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hν_eq : ENNReal.ofReal ((ν : Measure E).real (Metric.thickening r B)) =
      (ν : Measure E) (Metric.thickening r B) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← hμ_eq, ← hν_eq, ← ENNReal.ofReal_add measureReal_nonneg (hη'.trans hr).le]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Chebyshev tail bound for i.i.d. sample averages of a bounded measurable function `|f| ≤ B`. -/
private lemma iid_sample_mean_meas_ge_le {E : Type*} [MeasurableSpace E] (μ : ProbabilityMeasure E)
    {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ y, |f y| ≤ B)
    {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    (infinitePiProba μ : Measure (ℕ → E))
      {x : ℕ → E | τ ≤ |∫ y, f y ∂(empProbMeasure n x : Measure E) - ∫ y, f y ∂(μ : Measure E)|} ≤
        ENNReal.ofReal (B ^ 2 / ((n : ℝ) * τ ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Y : Fin n → (ℕ → E) → ℝ := fun i x ↦ f (x i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hf.comp (measurable_pi_apply (i : ℕ))
  have hY_mem : ∀ i, MemLp (Y i) 2 (infinitePiProba μ : Measure (ℕ → E)) := fun i ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable B (.of_forall fun x ↦ by
      simpa [Y, Real.norm_eq_abs] using hfB (x i))
  have hY_mean : ∀ i, ∫ x, Y i x ∂(infinitePiProba μ : Measure (ℕ → E)) =
      ∫ y, f y ∂(μ : Measure E) := fun i ↦ by
    have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (μ : Measure E)) (i : ℕ)
    calc ∫ x, Y i x ∂(infinitePiProba μ : Measure (ℕ → E))
        = ∫ y, f y ∂((Measure.infinitePi fun _ : ℕ ↦ (μ : Measure E)).map fun x ↦ x (i : ℕ)) := by
          rw [infinitePiProba_toMeasure]
          exact (integral_map (measurable_pi_apply (i : ℕ)).aemeasurable
            (hmap.symm ▸ hf.aestronglyMeasurable)).symm
      _ = ∫ y, f y ∂(μ : Measure E) := by rw [hmap]
  have hY_var : ∀ i, Var[Y i; (infinitePiProba μ : Measure (ℕ → E))] ≤ B ^ 2 := fun i ↦ by
    refine (ProbabilityTheory.variance_le_expectation_sq (hY_meas i).aestronglyMeasurable).trans ?_
    have hsq : ∀ x : ℕ → E, (Y i x) ^ 2 ≤ B ^ 2 := fun x ↦ by
      rw [← sq_abs (Y i x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfB (x i)) 2
    calc ∫ x, (Y i x) ^ 2 ∂(infinitePiProba μ : Measure (ℕ → E))
        ≤ ∫ _x, B ^ 2 ∂(infinitePiProba μ : Measure (ℕ → E)) :=
          integral_mono (hY_mem i).integrable_sq (integrable_const _) hsq
      _ = B ^ 2 := by simp
  have hindep : Pairwise fun i j : Fin n ↦
      ProbabilityTheory.IndepFun (Y i) (Y j) (infinitePiProba μ : Measure (ℕ → E)) := by
    intro i j hij
    rw [infinitePiProba_toMeasure]
    exact (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ y ↦ f y)
      (P := fun _ : ℕ ↦ (μ : Measure E)) (fun _ ↦ hf)).indepFun (Fin.val_ne_of_ne hij)
  let Z : (ℕ → E) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i x
  have hZ_eq : ∀ x, ∫ y, f y ∂(empProbMeasure n x : Measure E) = Z x := fun x ↦
    integral_empProbMeasure hn x hf.stronglyMeasurable
  have hZ_mem : MemLp Z 2 (infinitePiProba μ : Measure (ℕ → E)) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hY_mem i).const_mul (n : ℝ)⁻¹
  have hZ_mean : ∫ x, Z x ∂(infinitePiProba μ : Measure (ℕ → E)) = ∫ y, f y ∂(μ : Measure E) := by
    simp only [Z]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ (hY_mem i).integrable one_le_two]
    simp_rw [hY_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn_pos.ne' _
  have hZ_var : Var[Z; (infinitePiProba μ : Measure (ℕ → E))] ≤ B ^ 2 / (n : ℝ) := by
    have hZ_smul : Z = (n : ℝ)⁻¹ • ∑ i ∈ (Finset.univ : Finset (Fin n)), Y i := by
      ext x; simp [Z]
    rw [hZ_smul, ProbabilityTheory.variance_smul,
      ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hY_mem i) (fun i _ j _ hij ↦ hindep hij)]
    have hsum_var : ∑ i : Fin n, Var[Y i; (infinitePiProba μ : Measure (ℕ → E))] ≤
        (n : ℝ) * B ^ 2 := by
      calc ∑ i : Fin n, Var[Y i; (infinitePiProba μ : Measure (ℕ → E))]
          ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ hY_var i
        _ = (n : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, Var[Y i; (infinitePiProba μ : Measure (ℕ → E))]
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_var (sq_nonneg _)
      _ = B ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hZ_mem hτ
  simp_rw [hZ_eq, ← hZ_mean]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc Var[Z; (infinitePiProba μ : Measure (ℕ → E))] / τ ^ 2
      ≤ (B ^ 2 / (n : ℝ)) / τ ^ 2 := div_le_div_of_nonneg_right hZ_var (sq_nonneg τ)
    _ = B ^ 2 / ((n : ℝ) * τ ^ 2) := div_div _ _ _

/-- **Local uniform Lévy–Prohorov consistency of i.i.d. empirical measures on any Polish space**:
around every `μ₁ : ProbabilityMeasure E`, for all `ε > 0` and `η > 0`, there exist `δ > 0` and
`n₀ ≥ 1` such that `prohorovDist μ₁ μ₂ ≤ δ` and `n ≥ n₀` imply
`(infinitePiProba μ₂) {x | η ≤ prohorovDist (empProbMeasure n x) μ₂} ≤ ENNReal.ofReal ε`. -/
theorem empirical_iid_locally_uniform_prohorov_consistent {E : Type*} [MetricSpace E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ₁ : ProbabilityMeasure E) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ μ₂ : ProbabilityMeasure E,
      prohorovDist μ₁ μ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (infinitePiProba μ₂ : Measure (ℕ → E))
          {x | η ≤ prohorovDist (empProbMeasure n x) μ₂} ≤ ENNReal.ofReal ε := by
  classical
  let η' : ℝ := η / 2
  have hη' : 0 < η' := half_pos hη
  let γ : ℝ := η' / 6
  have hγ : 0 < γ := by positivity
  obtain ⟨K, hK, hK_compl⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (μ₁ : Measure E))))
      (ENNReal.ofReal γ) (ENNReal.ofReal_pos.mpr hγ)
  have hK_cover : K ⊆ ⋃ z ∈ K, Metric.ball z (η' / 8) := fun z hz ↦
    mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨F_set, _, hF_fin, hF_cover⟩ := hK.elim_finite_subcover_image
    (fun z _ ↦ Metric.isOpen_ball (x := z) (ε := η' / 8)) hK_cover
  let F : Finset E := hF_fin.toFinset
  let M : ℕ := F.card
  let pts : Fin M → E := fun i ↦ (F.equivFin.symm i).1
  have hpts_cover : K ⊆ ⋃ i : Fin M, Metric.ball (pts i) (η' / 8) := by
    intro z hz
    obtain ⟨w, hwF, hzw⟩ := mem_iUnion₂.mp (hF_cover hz)
    have hwF' : w ∈ F := hF_fin.mem_toFinset.mpr hwF
    exact mem_iUnion.mpr ⟨F.equivFin ⟨w, hwF'⟩, by simpa [pts] using hzw⟩
  let U : ℕ → Set E := fun k ↦ if hk : k < M then Metric.ball (pts ⟨k, hk⟩) (η' / 8 + γ) else ∅
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦ by
    by_cases hk : k < M <;> simp [U, hk, Metric.isOpen_ball]
  let C : Fin M → Set E := fun i ↦ disjointed U i.1
  have hC_meas : ∀ i, MeasurableSet (C i) :=
    fun i ↦ MeasurableSet.disjointed (fun k ↦ (hU_open k).measurableSet) i.1
  have hC_disj : Pairwise (Disjoint on C) :=
    fun i j hij ↦ disjoint_disjointed U (Fin.val_ne_of_ne hij)
  have hC_sub : ∀ i : Fin M, C i ⊆ Metric.ball (pts i) (η' / 8 + γ) := fun i ↦ by
    simpa [C, U, i.2] using disjointed_le U i.1
  have hC_diam : ∀ i : Fin M, ∀ u ∈ C i, ∀ v ∈ C i, dist u v < η' := fun i u hu v hv ↦ by
    have hu' : dist u (pts i) < η' / 8 + γ := Metric.mem_ball.mp (hC_sub i hu)
    have hv' : dist v (pts i) < η' / 8 + γ := Metric.mem_ball.mp (hC_sub i hv)
    have htri : dist u v ≤ dist u (pts i) + dist (pts i) v := dist_triangle _ _ _
    rw [dist_comm (pts i) v] at htri
    linarith [show γ = η' / 6 from rfl]
  have hunion_eq : (⋃ i : Fin M, C i) = ⋃ k : ℕ, U k := by
    conv_rhs => rw [← iUnion_disjointed]
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨i.1, hi⟩
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      by_cases hkm : k < M
      · exact mem_iUnion.mpr ⟨⟨k, hkm⟩, hk⟩
      · exfalso
        have hsub := disjointed_le U k hk
        simp [U, hkm] at hsub
  have hthick_sub : Metric.thickening γ K ⊆ ⋃ i : Fin M, C i := by
    rw [hunion_eq]
    intro y hy
    obtain ⟨z, hzK, hyz⟩ := Metric.mem_thickening_iff.mp hy
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hpts_cover hzK)
    refine mem_iUnion.mpr ⟨i.1, ?_⟩
    simp only [U, i.2, ↓reduceDIte, Metric.mem_ball]
    exact (dist_triangle y z (pts i)).trans_lt (by linarith [Metric.mem_ball.mp hzi])
  let δ : ℝ := γ / 2
  have hδ : 0 < δ := half_pos hγ
  let τ : ℝ := η' / (2 * (M + 1 : ℝ))
  have hτ : 0 < τ := by positivity
  let n₀ : ℕ := Nat.ceil ((M : ℝ) / (τ ^ 2 * ε)) + 1
  refine ⟨δ, hδ, n₀, Nat.le_add_left 1 _, fun μ₂ hle n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn
  have hcompl_μ₂ : (μ₂ : Measure E).real (⋃ i : Fin M, C i)ᶜ ≤ η' / 2 := by
    have hed : levyProkhorovEDist (μ₁ : Measure E) (μ₂ : Measure E) < ENNReal.ofReal γ := by
      have hfin := levyProkhorovEDist_ne_top (μ₁ : Measure E) (μ₂ : Measure E)
      rw [prohorovDist_apply] at hle
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hγ).mpr (hle.trans_lt (half_lt_self hγ))
    have hlp := left_measure_le_of_levyProkhorovEDist_lt hed hK.isClosed.measurableSet
    rw [ENNReal.toReal_ofReal hγ.le] at hlp
    have hlp' : (μ₁ : Measure E) K ≤ (μ₂ : Measure E) (⋃ i : Fin M, C i) + ENNReal.ofReal γ :=
      hlp.trans (add_le_add (measure_mono hthick_sub) le_rfl)
    have hprob_add : ∀ (ν : ProbabilityMeasure E) (s : Set E), MeasurableSet s →
        (ν : Measure E).real s + (ν : Measure E).real sᶜ = 1 := fun ν s hs ↦ by
      have ht := congrArg ENNReal.toReal (measure_add_measure_compl (μ := (ν : Measure E)) hs)
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_one] at ht
    have h1 := hprob_add μ₁ K hK.isClosed.measurableSet
    have h2 := hprob_add μ₂ (⋃ i : Fin M, C i) (MeasurableSet.iUnion hC_meas)
    have hK_real : (μ₁ : Measure E).real Kᶜ ≤ γ := by
      simpa [Measure.real, ENNReal.toReal_ofReal hγ.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_compl (μ₁ : Measure E) rfl)
    have hlp_real : (μ₁ : Measure E).real K ≤ (μ₂ : Measure E).real (⋃ i : Fin M, C i) + γ := by
      have ht := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hlp'
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hγ.le] at ht
    linarith [show γ = η' / 6 from rfl]
  have hbad_sub : {x : ℕ → E | η ≤ prohorovDist (empProbMeasure n x) μ₂} ⊆
      ⋃ i : Fin M, {x : ℕ → E |
        τ ≤ |(empProbMeasure n x : Measure E).real (C i) - (μ₂ : Measure E).real (C i)|} := by
    intro x hx
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    have hsum_le : ∑ i : Fin M,
        |(μ₂ : Measure E).real (C i) - (empProbMeasure n x : Measure E).real (C i)| ≤ η' / 2 := by
      have hstep : ∑ i : Fin M,
          |(μ₂ : Measure E).real (C i) - (empProbMeasure n x : Measure E).real (C i)| ≤
          ∑ _i : Fin M, τ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_sub_comm]; exact (hnot i).le
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hstep
      refine hstep.trans ?_
      have hMle : (M : ℝ) * (η' / (2 * (M + 1 : ℝ))) ≤ (M + 1 : ℝ) * (η' / (2 * (M + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) hτ.le
      have heq_r : (M + 1 : ℝ) * (η' / (2 * (M + 1 : ℝ))) = η' / 2 := by field_simp
      linarith
    have hproh := prohorovDist_le_of_finite_partition hC_meas hC_disj hη' hC_diam hcompl_μ₂ hsum_le
    change η ≤ prohorovDist (empProbMeasure n x) μ₂ at hx
    linarith [show η' = η / 2 from rfl]
  have hcell_bound : ∀ i : Fin M,
      (infinitePiProba μ₂ : Measure (ℕ → E)) {x : ℕ → E |
        τ ≤ |(empProbMeasure n x : Measure E).real (C i) - (μ₂ : Measure E).real (C i)|} ≤
      ENNReal.ofReal (1 / ((n : ℝ) * τ ^ 2)) := fun i ↦ by
    have hind_abs : ∀ y : E, |(C i).indicator (1 : E → ℝ) y| ≤ 1 := fun y ↦ by
      by_cases hy : y ∈ C i <;> simp [hy]
    have hbound_ind := iid_sample_mean_meas_ge_le (f := (C i).indicator (1 : E → ℝ)) μ₂
      (measurable_one.indicator (hC_meas i)) hind_abs hn1 hτ
    have hset_eq : {x : ℕ → E |
        τ ≤ |(empProbMeasure n x : Measure E).real (C i) - (μ₂ : Measure E).real (C i)|} =
        {x : ℕ → E | τ ≤ |∫ y, (C i).indicator (1 : E → ℝ) y ∂(empProbMeasure n x : Measure E) -
          ∫ y, (C i).indicator (1 : E → ℝ) y ∂(μ₂ : Measure E)|} := by
      ext x
      simp only [mem_ofPred_eq, integral_indicator_one (hC_meas i)]
    rw [hset_eq]
    simpa only [one_pow] using hbound_ind
  have hunion_bound : (infinitePiProba μ₂ : Measure (ℕ → E))
      {x : ℕ → E | η ≤ prohorovDist (empProbMeasure n x) μ₂} ≤
      ∑ i : Fin M, ENNReal.ofReal (1 / ((n : ℝ) * τ ^ 2)) :=
    ((measure_mono hbad_sub).trans (measure_iUnion_fintype_le _ _)).trans
      (Finset.sum_le_sum fun i _ ↦ hcell_bound i)
  refine hunion_bound.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Finset.sum_const, Finset.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul_le : (M : ℝ) ≤ (n : ℝ) * (τ ^ 2 * ε) :=
    (div_le_iff₀ (mul_pos (sq_pos_of_pos hτ) hε)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hn))
  calc (M : ℝ) * (1 / ((n : ℝ) * τ ^ 2))
      = (M : ℝ) / ((n : ℝ) * τ ^ 2) := mul_one_div _ _
    _ ≤ ((n : ℝ) * (τ ^ 2 * ε)) / ((n : ℝ) * τ ^ 2) :=
        div_le_div_of_nonneg_right hmul_le (by positivity)
    _ = ε := by field_simp [hn_pos.ne', hτ.ne']

/-- Local uniform consistency of `∫ ψ d(m̂_n) → ∫ ψ dμ₂` under i.i.d. sampling on any locally
uniformly `ψ`-integrating subset `Θ₀` (Eq. (13), `main.tex` L493–505). -/
private lemma empirical_iid_locally_uniform_psi_integral_consistent {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ₀ : Set (ProbabilityMeasure E)} (hloc : MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀)
    {μ₁ : ProbabilityMeasure E} (hμ₁ : μ₁ ∈ Θ₀) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ μ₂ ∈ Θ₀,
      prohorovDist μ₁ μ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (infinitePiProba μ₂ : Measure (ℕ → E))
          {x | η ≤ |∫ y, ψ y ∂(empProbMeasure n x : Measure E) - ∫ y, ψ y ∂(μ₂ : Measure E)|} ≤
            ENNReal.ofReal ε := by
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  have hΘ₀_sub := hloc.subset_psiProbSet hψ hψ0
  have hdΘ₀ : Topology.MetrizesTopology (fun μ ν : Θ₀ ↦ prohorovDist μ.1 ν.1) :=
    metrizesTopology_prohorovDist.restrict Θ₀
  obtain ⟨δ, hδ, a, ha, htail⟩ :=
    (def_locallyUniformlyPsiIntegrating_iff_metric hdΘ₀ ψ).mp hloc ⟨μ₁, hμ₁⟩
      (min (η / 3) (η * ε / 6)) (by positivity)
  let n₀ : ℕ := Nat.ceil (2 * a ^ 2 / ((η / 3) ^ 2 * ε)) + 1
  refine ⟨δ, hδ, n₀, Nat.le_add_left 1 _, fun μ₂ hμ₂ hle n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have htail_μ₂ := (htail ⟨μ₂, hμ₂⟩ hle).2
  have htail_lt1 : ∫ y in {y | a ≤ ψ y}, ψ y ∂(μ₂ : Measure E) ≤ η / 3 :=
    htail_μ₂.trans (min_le_left _ _)
  have htail_lt2 : ∫ y in {y | a ≤ ψ y}, ψ y ∂(μ₂ : Measure E) ≤ η * ε / 6 :=
    htail_μ₂.trans (min_le_right _ _)
  let tailSet : Set E := {y | a ≤ ψ y}
  have htail_meas : MeasurableSet tailSet := isClosed_le continuous_const hψ |>.measurableSet
  let g_tail : E → ℝ := tailSet.indicator ψ
  let g_head : E → ℝ := tailSetᶜ.indicator ψ
  have hgt_meas : Measurable g_tail := hψ.measurable.indicator htail_meas
  have hgh_meas : Measurable g_head := hψ.measurable.indicator htail_meas.compl
  have hsplit_pt : ∀ y, ψ y = g_tail y + g_head y := fun y ↦ by
    by_cases hy : y ∈ tailSet <;> simp [g_tail, g_head, hy]
  have hint_μ₂ : Integrable ψ (μ₂ : Measure E) := MeasureTheory.mem_psiProbSet_iff.mp (hΘ₀_sub hμ₂)
  have hsplit_int : ∀ ν : ProbabilityMeasure E, Integrable ψ (ν : Measure E) →
      ∫ y, ψ y ∂(ν : Measure E) =
        ∫ y, g_tail y ∂(ν : Measure E) + ∫ y, g_head y ∂(ν : Measure E) := fun ν hν ↦ by
    have h1 : Integrable g_tail (ν : Measure E) := hν.indicator htail_meas
    have h2 : Integrable g_head (ν : Measure E) := hν.indicator htail_meas.compl
    rw [← integral_add h1 h2]
    exact integral_congr_ae (.of_forall hsplit_pt)
  have htail_int_eq : ∫ y, g_tail y ∂(μ₂ : Measure E) =
      ∫ y in tailSet, ψ y ∂(μ₂ : Measure E) := integral_indicator htail_meas
  have hsub_event :
      {x : ℕ → E | η ≤ |∫ y, ψ y ∂(empProbMeasure n x : Measure E) -
        ∫ y, ψ y ∂(μ₂ : Measure E)|} ⊆
      {x : ℕ → E | η / 3 ≤ ∫ y, g_tail y ∂(empProbMeasure n x : Measure E)} ∪
      {x : ℕ → E | η / 3 ≤ |∫ y, g_head y ∂(empProbMeasure n x : Measure E) -
        ∫ y, g_head y ∂(μ₂ : Measure E)|} := by
    intro x hx
    change η ≤ _ at hx
    rw [hsplit_int (empProbMeasure n x)
      (MeasureTheory.mem_psiProbSet_iff.mp (empProbMeasure_mem_psiProbSet hψ.measurable n x)),
      hsplit_int μ₂ hint_μ₂] at hx
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    have hgt_nonneg : 0 ≤ ∫ y, g_tail y ∂(empProbMeasure n x : Measure E) :=
      integral_nonneg fun y ↦ Set.indicator_nonneg (fun z _ ↦ hψ0 z) y
    have hgt_μ₂_nonneg : 0 ≤ ∫ y, g_tail y ∂(μ₂ : Measure E) :=
      integral_nonneg fun y ↦ Set.indicator_nonneg (fun z _ ↦ hψ0 z) y
    have hgt_μ₂_le : ∫ y, g_tail y ∂(μ₂ : Measure E) ≤ η / 3 := htail_int_eq ▸ htail_lt1
    have htri : |(∫ y, g_tail y ∂(empProbMeasure n x : Measure E) +
          ∫ y, g_head y ∂(empProbMeasure n x : Measure E)) -
        (∫ y, g_tail y ∂(μ₂ : Measure E) + ∫ y, g_head y ∂(μ₂ : Measure E))| ≤
        |∫ y, g_tail y ∂(empProbMeasure n x : Measure E) - ∫ y, g_tail y ∂(μ₂ : Measure E)| +
        |∫ y, g_head y ∂(empProbMeasure n x : Measure E) - ∫ y, g_head y ∂(μ₂ : Measure E)| := by
      have heq_alg : (∫ y, g_tail y ∂(empProbMeasure n x : Measure E) +
            ∫ y, g_head y ∂(empProbMeasure n x : Measure E)) -
          (∫ y, g_tail y ∂(μ₂ : Measure E) + ∫ y, g_head y ∂(μ₂ : Measure E)) =
          (∫ y, g_tail y ∂(empProbMeasure n x : Measure E) - ∫ y, g_tail y ∂(μ₂ : Measure E)) +
          (∫ y, g_head y ∂(empProbMeasure n x : Measure E) -
            ∫ y, g_head y ∂(μ₂ : Measure E)) := by ring
      rw [heq_alg]; exact abs_add_le _ _
    have habs_tail :
        |∫ y, g_tail y ∂(empProbMeasure n x : Measure E) - ∫ y, g_tail y ∂(μ₂ : Measure E)| ≤
          max (∫ y, g_tail y ∂(empProbMeasure n x : Measure E))
            (∫ y, g_tail y ∂(μ₂ : Measure E)) := by
      let I₁ : ℝ := ∫ y, g_tail y ∂(empProbMeasure n x : Measure E)
      let I₂ : ℝ := ∫ y, g_tail y ∂(μ₂ : Measure E)
      have hm1 : I₁ ≤ max I₁ I₂ := le_max_left I₁ I₂
      have hm2 : I₂ ≤ max I₁ I₂ := le_max_right I₁ I₂
      change |I₁ - I₂| ≤ max I₁ I₂
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hmax_le : max (∫ y, g_tail y ∂(empProbMeasure n x : Measure E))
        (∫ y, g_tail y ∂(μ₂ : Measure E)) ≤ η / 3 := max_le hnot.1.le hgt_μ₂_le
    linarith [hnot.2]
  have hS₁ : (infinitePiProba μ₂ : Measure (ℕ → E))
      {x : ℕ → E | η / 3 ≤ ∫ y, g_tail y ∂(empProbMeasure n x : Measure E)} ≤
      ENNReal.ofReal (ε / 2) := by
    let W : (ℕ → E) → ℝ := fun x ↦ ∫ y, g_tail y ∂(empProbMeasure n x : Measure E)
    have hW_eq : ∀ x, W x = (n : ℝ)⁻¹ * ∑ i : Fin n, g_tail (x i) := fun x ↦
      integral_empProbMeasure hn1 x hgt_meas.stronglyMeasurable
    have hcoord_int : ∀ i : Fin n, Integrable (fun x : ℕ → E ↦ g_tail (x i))
        (infinitePiProba μ₂ : Measure (ℕ → E)) := fun i ↦ by
      have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (μ₂ : Measure E)) (i : ℕ)
      have hint_gt : Integrable g_tail (μ₂ : Measure E) := hint_μ₂.indicator htail_meas
      rw [← hmap] at hint_gt
      rw [infinitePiProba_toMeasure]
      exact hint_gt.comp_measurable (measurable_pi_apply (i : ℕ))
    have hW_int : Integrable W (infinitePiProba μ₂ : Measure (ℕ → E)) := by
      have hfn : W = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g_tail (x i) := funext hW_eq
      rw [hfn]
      have hsum : Integrable (fun x : ℕ → E ↦ ∑ i : Fin n, g_tail (x i))
          (infinitePiProba μ₂ : Measure (ℕ → E)) :=
        Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ by
          have hfn_eq : (fun x : ℕ → E ↦ ∑ j ∈ insert i s, g_tail (x j)) =
              ((fun x ↦ g_tail (x i)) + fun x ↦ ∑ j ∈ s, g_tail (x j)) := by
            ext x; simp [Finset.sum_insert hi]
          rw [hfn_eq]
          exact (hcoord_int i).add ih
      exact hsum.const_mul _
    have hW_mean : ∫ x, W x ∂(infinitePiProba μ₂ : Measure (ℕ → E)) =
        ∫ y in tailSet, ψ y ∂(μ₂ : Measure E) := by
      simp_rw [hW_eq]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
      have hcoord_mean : ∀ i : Fin n,
          ∫ x, g_tail (x i) ∂(infinitePiProba μ₂ : Measure (ℕ → E)) =
            ∫ y in tailSet, ψ y ∂(μ₂ : Measure E) := fun i ↦ by
        have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (μ₂ : Measure E)) (i : ℕ)
        calc ∫ x, g_tail (x i) ∂(infinitePiProba μ₂ : Measure (ℕ → E))
            = ∫ y, g_tail y ∂((Measure.infinitePi fun _ : ℕ ↦ (μ₂ : Measure E)).map
                fun x ↦ x (i : ℕ)) := by
              rw [infinitePiProba_toMeasure]
              exact (integral_map (measurable_pi_apply (i : ℕ)).aemeasurable
                (hmap.symm ▸ hgt_meas.aestronglyMeasurable)).symm
          _ = ∫ y in tailSet, ψ y ∂(μ₂ : Measure E) := by rw [hmap, htail_int_eq]
      simp_rw [hcoord_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hn_pos.ne' _
    have hW_nn : 0 ≤ᵐ[(infinitePiProba μ₂ : Measure (ℕ → E))] W :=
      .of_forall fun x ↦ integral_nonneg fun y ↦ Set.indicator_nonneg (fun z _ ↦ hψ0 z) y
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hW_nn hW_int (η / 3)
    have hreal_le : (infinitePiProba μ₂ : Measure (ℕ → E)).real {x | η / 3 ≤ W x} ≤ ε / 2 := by
      rw [hW_mean] at hmarkov
      have hη3 : 0 < η / 3 := by positivity
      calc (infinitePiProba μ₂ : Measure (ℕ → E)).real {x | η / 3 ≤ W x}
          ≤ (∫ y in tailSet, ψ y ∂(μ₂ : Measure E)) / (η / 3) :=
            (le_div_iff₀' hη3).mpr hmarkov
        _ ≤ (η * ε / 6) / (η / 3) := div_le_div_of_nonneg_right htail_lt2 hη3.le
        _ = ε / 2 := by field_simp [hη.ne']; ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hS₂ : (infinitePiProba μ₂ : Measure (ℕ → E))
      {x : ℕ → E | η / 3 ≤ |∫ y, g_head y ∂(empProbMeasure n x : Measure E) -
        ∫ y, g_head y ∂(μ₂ : Measure E)|} ≤ ENNReal.ofReal (ε / 2) := by
    have hgh_bdd : ∀ y, |g_head y| ≤ a := fun y ↦ by
      by_cases hy : y ∈ tailSet
      · simp [g_head, hy, ha.le]
      · simp only [g_head, mem_compl_iff, hy, not_false_eq_true, indicator_of_mem,
          abs_of_nonneg (hψ0 y)]
        exact le_of_lt (not_le.mp hy)
    refine (iid_sample_mean_meas_ge_le μ₂ hgh_meas hgh_bdd hn1 (by positivity)).trans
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
  calc (infinitePiProba μ₂ : Measure (ℕ → E))
        {x | η ≤ |∫ y, ψ y ∂(empProbMeasure n x : Measure E) - ∫ y, ψ y ∂(μ₂ : Measure E)|}
      ≤ _ := (measure_mono hsub_event).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hS₁ hS₂
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Theorem 3.5(i)** (`main.tex` L473–476, L487–505): on any Polish space `E`, if
`Θ ⊆ M_1^ψ(E)` contains all empirical probability measures, `dΘ` metrizes the relative weak
topology on `Θ`, `dψ` metrizes the relative `ψ`-weak topology on `Θ`, and `(T_n)` is asymptotically
`(dψ, dist)`-continuous on `Θ`, then the i.i.d. plug-in estimator `(T̂_n)` is asymptotically
`(dΘ, prohorovDist)`-robust on every locally uniformly `ψ`-integrating subset `Θ₀ ⊆ Θ`. -/
theorem plugIn_iid_asymptotic_robust {E Γ : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ : Set (ProbabilityMeasure E)} (hΘ : Θ ⊆ MeasureTheory.psiProbSet ψ)
    (hemp : ∀ n, 1 ≤ n → empiricalProbSet E n ⊆ Θ)
    {dΘ dψ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    (hdψ : @Topology.MetrizesTopology Θ (MeasureTheory.psiWeakOnSetTopology ψ Θ)
      (fun μ ν : Θ ↦ dψ μ.1 ν.1))
    {T : ℕ → ProbabilityMeasure E → Γ}
    (hT_meas : ∀ n, 1 ≤ n → Measurable (plugInEst T n))
    (hT_acont : ProbabilityTheory.IsAsymptoticallyContinuous (fun μ ν : Θ ↦ dψ μ.1 ν.1) dist
      (fun n (μ : Θ) ↦ T n μ.1))
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ Θ)
    (hloc : MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist infinitePiProba (plugInEst T) Θ₀ := by
  classical
  have hdψ_concrete := metrizes_psiWeakOnSetTopology_psiWeakDist
    metrizesTopology_prohorovDist hψ hψ1 hΘ
  have heqv_dψ := @Topology.MetrizesTopology.areEquivalentMetrics Θ
    (MeasureTheory.psiWeakOnSetTopology ψ Θ) _ _ hdψ hdψ_concrete
  have hΘ₀_psi : Θ₀ ⊆ MeasureTheory.psiProbSet ψ := hΘ₀.trans hΘ
  have htop_eq := (lemma_weak_eq_psiWeak_iff_locallyUniformlyPsiIntegrating hψ hψ1 hΘ₀_psi).mp hloc
  let ι : Θ₀ → Θ := Set.inclusion hΘ₀
  have hdΘ_Θ₀ : Topology.MetrizesTopology (fun μ ν : Θ₀ ↦ dΘ μ.1 ν.1) := by
    refine Topology.metrizesTopology_iff.mpr ⟨Metric.isMetricFun_iff.mpr
      ⟨fun x y ↦ hdΘ.isMetricFun.nonneg (ι x) (ι y),
       fun x ↦ hdΘ.isMetricFun.self (ι x),
       fun x y h ↦ Set.inclusion_injective hΘ₀
         (@Metric.IsMetricFun.eq_of_eq_zero _ _ hdΘ.isMetricFun (ι x) (ι y) h),
       fun x y ↦ hdΘ.isMetricFun.comm (ι x) (ι y),
       fun x y z ↦ hdΘ.isMetricFun.triangle (ι x) (ι y) (ι z)⟩, fun x s ↦ ?_⟩
    constructor
    · intro hs
      obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ _ _).mp hs
      obtain ⟨ε, hε, hεt⟩ := hdΘ.mem_nhds_iff.mp
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := ι x) ht)
      exact ⟨ε, hε, fun y hy ↦ hts (hεt (ι y) hy)⟩
    · rintro ⟨ε, hε, hs⟩
      have hnhds_ι : {q : Θ | dΘ (ι x).1 q.1 < ε} ∈ 𝓝 (ι x) :=
        (hdΘ.mem_nhds_iff (x := ι x)).mpr ⟨ε, hε, fun _ hq ↦ hq⟩
      exact Filter.mem_of_superset
        ((continuous_inclusion hΘ₀).continuousAt.preimage_mem_nhds hnhds_ι) fun y hy ↦ hs y hy
  have hdψ_Θ₀ : Topology.MetrizesTopology (fun μ ν : Θ₀ ↦
      MeasureTheory.psiWeakDist prohorovDist ψ μ.1 ν.1) := by
    rw [htop_eq]
    exact metrizes_psiWeakOnSetTopology_psiWeakDist metrizesTopology_prohorovDist hψ hψ1 hΘ₀_psi
  have heqv_proh_dΘ :=
    hdΘ_Θ₀.areEquivalentMetrics (metrizesTopology_prohorovDist.restrict Θ₀)
  have heqv_dΘ_dψc := hdΘ_Θ₀.areEquivalentMetrics hdψ_Θ₀
  have hT_acont_c : ∀ μ₁ : Θ, ProbabilityTheory.IsAsymptoticallyContinuousAt
      (fun μ ν : Θ ↦ MeasureTheory.psiWeakDist prohorovDist ψ μ.1 ν.1) dist
      (fun n (μ : Θ) ↦ T n μ.1) μ₁ := fun μ₁ ↦ by
    rw [ProbabilityTheory.isAsymptoticallyContinuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, n₀, hn₀, hV⟩ :=
      (ProbabilityTheory.isAsymptoticallyContinuousAt_iff.mp
        ((ProbabilityTheory.isAsymptoticallyContinuous_iff.mp hT_acont) μ₁)) ε hε
    obtain ⟨δ₂, hδ₂, hconv⟩ := ((Metric.areEquivalentMetrics_iff_le.mp heqv_dψ) μ₁).2 δ₁ hδ₁
    exact ⟨δ₂, hδ₂, n₀, hn₀, fun μ₂ hle n hn ↦ hV μ₂ (hconv μ₂ hle) n hn⟩
  let U_hat : ℕ → (ℕ → E) → Θ := fun n x ↦
    if hn : 1 ≤ n then ⟨empProbMeasure n x, hemp n hn (empProbMeasure_mem_empiricalProbSet n x)⟩
    else ⟨empProbMeasure 1 x, hemp 1 le_rfl (empProbMeasure_mem_empiricalProbSet 1 x)⟩
  have hU_hat_val : ∀ n, 1 ≤ n → ∀ x, (U_hat n x).1 = empProbMeasure n x := fun n hn x ↦ by
    simp [U_hat, hn]
  by_cases hne : Θ₀.Nonempty
  · obtain ⟨μ₀, hμ₀⟩ := hne
    let U : ProbabilityMeasure E → Θ := fun μ ↦
      if h : μ ∈ Θ then ⟨μ, h⟩ else ⟨μ₀, hΘ₀ hμ₀⟩
    have hU_val : ∀ μ ∈ Θ₀, (U μ).1 = μ := fun μ hμ ↦ by
      have hμΘ : μ ∈ Θ := hΘ₀ hμ
      simp [U, hμΘ]
    refine hampel_huber_asymptotic_general_metric (T := T)
      (U := U) (U_hat := U_hat) (V := fun n (μ : Θ) ↦ T n μ.1)
      (fun μ hμ ↦ hdΘ_Θ₀.isMetricFun.self ⟨μ, hμ⟩)
      (@Topology.MetrizesTopology.isMetricFun Θ
        (MeasureTheory.psiWeakOnSetTopology ψ Θ) _ hdψ_concrete)
      (fun n hn _ _ ↦ (hT_meas n hn).aemeasurable)
      (fun n _ μ hμ ↦ by simp [hU_val μ hμ])
      (fun n hn x ↦ by simp [hU_hat_val n hn x])
      ?_ (fun μ₁ hμ₁ ↦ hT_acont_c (U μ₁)) ?_
    · intro μ₁ hμ₁ η hη
      obtain ⟨δ, hδ, hconv⟩ :=
        ((Metric.areEquivalentMetrics_iff_le.mp heqv_dΘ_dψc) ⟨μ₁, hμ₁⟩).1 η hη
      refine ⟨δ, hδ, fun μ₂ hμ₂ hle ↦ ?_⟩
      rw [hU_val μ₁ hμ₁, hU_val μ₂ hμ₂]
      exact hconv ⟨μ₂, hμ₂⟩ hle
    · intro μ₁ hμ₁ ε hε η hη
      obtain ⟨δp, hδp, n₁, hn₁, hp_bound⟩ :=
        empirical_iid_locally_uniform_prohorov_consistent μ₁ (half_pos hε) (half_pos hη)
      obtain ⟨δi, hδi, n₂, hn₂, hi_bound⟩ :=
        empirical_iid_locally_uniform_psi_integral_consistent hψ hψ1 hloc hμ₁
          (half_pos hε) (half_pos hη)
      obtain ⟨δ, hδ, hδ_conv⟩ :=
        ((Metric.areEquivalentMetrics_iff_le.mp heqv_proh_dΘ) ⟨μ₁, hμ₁⟩).1
          (min δp δi) (lt_min hδp hδi)
      refine ⟨δ, hδ, max n₁ n₂, hn₁.trans (le_max_left n₁ n₂), fun μ₂ hμ₂ hle n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (hn₁.trans (le_max_left n₁ n₂)).trans hn
      have hproh_le : prohorovDist μ₁ μ₂ ≤ min δp δi := hδ_conv ⟨μ₂, hμ₂⟩ hle
      have hsub : {x : ℕ → E | η ≤ MeasureTheory.psiWeakDist prohorovDist ψ
            (U_hat n x).1 (U μ₂).1} ⊆
          {x : ℕ → E | η / 2 ≤ prohorovDist (empProbMeasure n x) μ₂} ∪
          {x : ℕ → E | η / 2 ≤
            |∫ y, ψ y ∂(empProbMeasure n x : Measure E) - ∫ y, ψ y ∂(μ₂ : Measure E)|} := by
        intro x hx
        change η ≤ _ at hx
        rw [hU_hat_val n hn1 x, hU_val μ₂ hμ₂, MeasureTheory.psiWeakDist_apply] at hx
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
        linarith [hnot.1, hnot.2]
      calc (infinitePiProba μ₂ : Measure (ℕ → E))
            {x | η ≤ MeasureTheory.psiWeakDist prohorovDist ψ (U_hat n x).1 (U μ₂).1}
          ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            add_le_add
              (hp_bound μ₂ (hproh_le.trans (min_le_left _ _)) n ((le_max_left n₁ n₂).trans hn))
              (hi_bound μ₂ hμ₂ (hproh_le.trans (min_le_right _ _)) n
                ((le_max_right n₁ n₂).trans hn))
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · rw [ProbabilityTheory.isAsymptoticallyRobust_iff]
    intro μ₁ hμ₁
    exact False.elim (hne ⟨μ₁, hμ₁⟩)

/-- **Theorem 3.5(ii)** (`main.tex` L477, L507):
if `dΘ` metrizes the relative weak topology on `Θ ⊆ M_1(E)`, `ρ` metrizes the weak topology on
`M_1(Γ)`, and each finite-coordinate plug-in map `t̂_n = plugInEstFin T hn : (Fin n → E) → Γ`
(`1 ≤ n`) is continuous, then `(T̂_n)` is finite-sample `(dΘ, ρ)`-robust on `Θ`. -/
theorem plugIn_iid_finite_sample_robust {E Γ : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {Θ : Set (ProbabilityMeasure E)}
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ} (hρ : Topology.MetrizesTopology ρ)
    {T : ℕ → ProbabilityMeasure E → Γ}
    (ht_cont : ∀ (n : ℕ) (hn : 1 ≤ n), Continuous (plugInEstFin T hn)) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ infinitePiProba (plugInEst T) Θ := by
  by_cases hne : Θ.Nonempty
  · obtain ⟨μ₀, _⟩ := hne
    let t_hat : ∀ n, (Fin n → E) → Γ := fun n x ↦
      if hn : 1 ≤ n then plugInEstFin T hn x else T 0 μ₀
    refine hampel_huber_finite_sample_product (t_hat := t_hat) hρ ?_ ?_ ?_
    · intro n hn
      have heq : t_hat n = plugInEstFin T hn := funext fun x ↦ by simp [t_hat, hn]
      rw [heq]
      exact ht_cont n hn
    · intro n hn x
      simp [t_hat, hn]
    · intro n _ μ₁ hμ₁ ε hε
      let g : Θ → ProbabilityMeasure (Fin n → E) :=
        fun μ ↦ ProbabilityMeasure.pi (fun _ : Fin n ↦ μ.1)
      have hg_cont : Continuous g :=
        ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_subtype_val)
      obtain ⟨δ, hδ, hδg⟩ :=
        (hdΘ.continuousOn_iff metrizesTopology_prohorovDist).mp hg_cont.continuousOn
          ⟨μ₁, hμ₁⟩ (mem_univ _) ε hε
      refine ⟨δ / 2, half_pos hδ, fun μ₂ hμ₂ hle ↦ ?_⟩
      rw [infinitePiProba_map_prefixProj, infinitePiProba_map_prefixProj]
      exact (hδg ⟨μ₂, hμ₂⟩ (mem_univ _) (hle.trans_lt (half_lt_self hδ))).le
  · rw [ProbabilityTheory.isFiniteSampleRobust_iff]
    intro μ₁ hμ₁
    exact False.elim (hne ⟨μ₁, hμ₁⟩)

/-- Full qualitative `(dΘ, prohorovDist)`-robustness of the i.i.d. plug-in estimator `(T̂_n)` on
any locally uniformly `ψ`-integrating set `Θ₀ ⊆ Θ`, combining parts (i) and (ii) of Theorem 3.5. -/
theorem plugIn_iid_qualitatively_robust {E Γ : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Γ] [SeparableSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ : Set (ProbabilityMeasure E)} (hΘ : Θ ⊆ MeasureTheory.psiProbSet ψ)
    (hemp : ∀ n, 1 ≤ n → empiricalProbSet E n ⊆ Θ)
    {dΘ dψ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    (hdψ : @Topology.MetrizesTopology Θ (MeasureTheory.psiWeakOnSetTopology ψ Θ)
      (fun μ ν : Θ ↦ dψ μ.1 ν.1))
    {T : ℕ → ProbabilityMeasure E → Γ}
    (hT_acont : ProbabilityTheory.IsAsymptoticallyContinuous (fun μ ν : Θ ↦ dψ μ.1 ν.1) dist
      (fun n (μ : Θ) ↦ T n μ.1))
    (ht_cont : ∀ (n : ℕ) (hn : 1 ≤ n), Continuous (plugInEstFin T hn))
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ Θ)
    (hloc : MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀) :
    ProbabilityTheory.IsQualitativelyRobust dΘ prohorovDist infinitePiProba (plugInEst T) Θ₀ := by
  have hT_meas : ∀ n, 1 ≤ n → Measurable (plugInEst T n) := fun n hn ↦ by
    have heq : plugInEst T n = plugInEstFin T hn ∘ prefixProj n :=
      funext (plugInEst_eq_plugInEstFin T hn)
    rw [heq]
    exact (ht_cont n hn).measurable.comp (measurable_prefixProj n)
  have hfin_Θ := plugIn_iid_finite_sample_robust hdΘ metrizesTopology_prohorovDist ht_cont
  have hfin : ProbabilityTheory.IsFiniteSampleRobust dΘ prohorovDist infinitePiProba
      (plugInEst T) Θ₀ := by
    rw [ProbabilityTheory.isFiniteSampleRobust_iff] at hfin_Θ ⊢
    exact fun μ₁ hμ₁ ε hε n₀ ↦
      let ⟨δ, hδ, h⟩ := hfin_Θ μ₁ (hΘ₀ hμ₁) ε hε n₀
      ⟨δ, hδ, fun μ₂ hμ₂ ↦ h μ₂ (hΘ₀ hμ₂)⟩
  exact isQualitativelyRobust_iff_asymptotic_and_finiteSample.mpr
    ⟨plugIn_iid_asymptotic_robust hψ hψ1 hΘ hemp hdΘ hdψ hT_meas hT_acont hΘ₀ hloc, hfin⟩

/-- **General-law converse for plug-in estimators** (`main.tex` L478, L509, L512): for an arbitrary
family `P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)` (not necessarily product measures),
if `dΘ` metrizes the relative weak topology on `Θ`, `ρ` metrizes the weak topology on `M_1(Γ)`,
`(T̂_n)` is asymptotically `(dΘ, ρ)`-robust on `Θ₀ ⊆ Θ`, and `T̂_n → T₀(μ)` in `P^μ`-probability
for every `μ ∈ Θ₀`, then `T₀ : Θ₀ → Γ` is `(dΘ, dist)`-continuous (equivalently weakly continuous
on `Θ₀`). -/
theorem plugIn_converse_continuous {E Γ : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {Θ : Set (ProbabilityMeasure E)}
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ} (hρ : Topology.MetrizesTopology ρ)
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ}
    (hT_meas : ∀ n, 1 ≤ n → Measurable (plugInEst T n))
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ Θ) {T₀ : Θ₀ → Γ}
    (hrob : ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ P (plugInEst T) Θ₀)
    (hconv : ∀ μ : Θ₀, ∀ η > 0,
      Tendsto (fun n ↦ (P μ.1 : Measure (ℕ → E)) {x | η ≤ dist (plugInEst T n x) (T₀ μ)})
        atTop (𝓝 0)) :
    Continuous T₀ ∧
      ∀ μ₁ : Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ μ₂ : Θ₀, dΘ μ₁.1 μ₂.1 ≤ δ → dist (T₀ μ₁) (T₀ μ₂) ≤ ε := by
  have hmetric := hampel_huber_reversed_subtype_metric hρ
    (fun n hn μ ↦ (hT_meas n hn).aemeasurable) hrob hconv
  refine ⟨continuous_iff_continuousAt.mpr fun μ₁ ↦ ?_, hmetric⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδr⟩ := hmetric μ₁ (ε / 2) (half_pos hε)
  let ι : Θ₀ → Θ := Set.inclusion hΘ₀
  have hnhds : {y : Θ | dΘ (ι μ₁).1 y.1 < δ} ∈ 𝓝 (ι μ₁) :=
    (hdΘ.mem_nhds_iff (x := ι μ₁)).mpr ⟨δ, hδ, fun _ hq ↦ hq⟩
  have hcont_ι : Continuous ι := continuous_inclusion hΘ₀
  filter_upwards [hcont_ι.continuousAt.preimage_mem_nhds hnhds] with μ₂ hμ₂
  rw [dist_comm]
  exact (hδr μ₂ (le_of_lt hμ₂)).trans_lt (half_lt_self hε)

/-- **Theorem 3.5(iii)** (`main.tex` L478, L509):
under `P^μ = μ^{⊗ ℕ}`, if `(T̂_n)` is asymptotically `(dΘ, ρ)`-robust on `Θ₀ ⊆ Θ` and `T̂_n`
converges in `μ^{⊗ ℕ}`-probability to `T₀(μ)` for every `μ ∈ Θ₀`, then `T₀` is `(dΘ, dist)`-
continuous on `Θ₀`. -/
theorem plugIn_iid_converse_continuous {E Γ : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {Θ : Set (ProbabilityMeasure E)}
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ} (hρ : Topology.MetrizesTopology ρ)
    {T : ℕ → ProbabilityMeasure E → Γ}
    (hT_meas : ∀ n, 1 ≤ n → Measurable (plugInEst T n))
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ Θ) {T₀ : Θ₀ → Γ}
    (hrob : ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ infinitePiProba (plugInEst T) Θ₀)
    (hconv : ∀ μ : Θ₀, ∀ η > 0,
      Tendsto (fun n ↦ (infinitePiProba μ.1 : Measure (ℕ → E))
        {x | η ≤ dist (plugInEst T n x) (T₀ μ)}) atTop (𝓝 0)) :
    Continuous T₀ ∧
      ∀ μ₁ : Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ μ₂ : Θ₀, dΘ μ₁.1 μ₂.1 ≤ δ → dist (T₀ μ₁) (T₀ μ₂) ≤ ε :=
  plugIn_converse_continuous hdΘ hρ hT_meas hΘ₀ hrob hconv

end IidPlugIn

end Papers.arxiv_1406_7711
