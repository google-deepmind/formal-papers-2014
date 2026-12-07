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

public import PaperLib.MeasureTheory.OptimalTransport.Strassen
public import PaperLib.Statistics.Robust.Qualitative
public import PaperLib.Topology.MetricSpace.Equivalence
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.MeasureTheory.Measure.PsiWeak
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Qualitative Robustness Definitions and General Criteria

This module formalizes Sections 1, 2, and 4 of Henryk Zähle, *"A definition of qualitative
robustness for general point estimators, and examples"* (`arXiv:1406.7711`), establishing general
definitions and abstract criteria for qualitative, asymptotic, and finite-sample robustness of
point estimators on statistical models.

## Main declarations

- `prohorovDist`, `prefixProj`, `IsQualitativelyRobustAt`, `IsAsymptoticallyRobustAt`,
  `IsFiniteSampleRobustAt`.
- `strassen_theorem`, `strassen_theorem_infDist`, `prohorovDist_eq_sInf_cthickening`,
  `prohorovDist_diracProba_le_of_prob_dist_le`, `prohorovDist_diracProba_eq_min`.
- `hampel_huber_asymptotic`, `hampel_huber_asymptotic_metric`, `hampel_huber_asymptotic_id`,
  `hampel_huber_asymptotic_of_integral_dist_le`, `hampel_huber_asymptotic_of_variance_le_subtype`,
  `hampel_huber_asymptotic_of_variance_le`, `hampel_huber_asymptotic_of_variance_le_id`.
- `hampel_huber_reversed`, `hampel_huber_reversed_subtype`, `hampel_huber_finite_sample`,
  `hampel_huber_finite_sample_product`, `hampel_huber_finite_sample_product_ae`.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v3`):
- Definition 1.1 (L197–214) & Remark 1.4 (L245–248): `IsQualitativelyRobustAt`,
  `IsAsymptoticallyRobustAt`, `IsFiniteSampleRobustAt`, `isQualitativelyRobust_iff_forall_at`,
  `isAsymptoticallyRobust_iff_forall_at`, `isFiniteSampleRobust_iff_forall_at`.
- Remark 1.2 (L231–234): `isQualitativelyRobust_iff_of_areEquivalentMetrics`,
  `isAsymptoticallyRobust_iff_of_areEquivalentMetrics`,
  `isFiniteSampleRobust_iff_of_areEquivalentMetrics`, and `_on` subset versions.
- Remark 1.3 (L236–243) & Remark 1.5 (L250–253):
  `isQualitativelyRobust_iff_asymptotic_and_finiteSample`,
  `isFiniteSampleRobust_iff_forall_sampleSize`,
  `isQualitativelyRobust_prohorovDist_iff_equicontinuous`,
  `isQualitativelyRobust_mono`, `isAsymptoticallyRobust_mono`, `isFiniteSampleRobust_mono`.
- Eq. (5) (L266–269) & Theorem 4.1 (L1008–1022): `prohorovDist`,
  `metrizesTopology_prohorovDist`, `strassen_theorem`, `strassen_theorem_infDist`,
  `prohorovDist_le_iff_forall_cthickening`, `prohorovDist_eq_sInf_cthickening`,
  `prohorovDist_diracProba_le_of_prob_dist_le`, `prohorovDist_diracProba_eq_min`.
- Theorem 2.1 (L278–295, L1028–1085), Remark 2.2 (L297–300), & Remark 2.3 (L303–314):
  `isAsymptoticallyContinuous_const_iff_continuous`, `isAsymptoticallyContinuous_of_equicontinuous`,
  `hampel_huber_asymptotic`, `hampel_huber_asymptotic_metric`, `hampel_huber_asymptotic_id`,
  `hampel_huber_asymptotic_of_integral_dist_le`, `hampel_huber_asymptotic_of_variance_le_subtype`,
  `hampel_huber_asymptotic_of_variance_le`, `hampel_huber_asymptotic_of_variance_le_id`.
- Theorem 2.4 (L318–325, L1091–1100):
  `hampel_huber_reversed_subtype`, `hampel_huber_reversed_metric`, `hampel_huber_reversed`.
- Theorem 2.5 (L334–341, L1105–1108) & Example 2.6 (L344–351):
  `prefixProj`, `dist_prefixProj_eq_sup'`, `hampel_huber_finite_sample`,
  `hampel_huber_finite_sample_product`, `hampel_huber_finite_sample_product_ae`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

/-! ### 1. Prohorov Metric, Prefix Projections, and Qualitative Robustness Properties -/

/-- The Lévy–Prohorov metric on probability measures over a pseudometric space. -/
def prohorovDist {Γ : Type*} [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    (μ ν : ProbabilityMeasure Γ) : ℝ :=
  MeasureTheory.levyProkhorovDist (μ : Measure Γ) (ν : Measure Γ)

/-- Definitional expansion of `prohorovDist`. -/
lemma prohorovDist_def {Γ : Type*} [PseudoMetricSpace Γ] [MeasurableSpace Γ] :
    prohorovDist (Γ := Γ) = fun (μ ν : ProbabilityMeasure Γ) ↦
      MeasureTheory.levyProkhorovDist (μ : Measure Γ) (ν : Measure Γ) := by rfl

/-- Evaluation of `prohorovDist` as `MeasureTheory.levyProkhorovDist` on underlying measures. -/
@[simp, grind =]
lemma prohorovDist_apply {Γ : Type*} [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    (μ ν : ProbabilityMeasure Γ) :
    prohorovDist μ ν = MeasureTheory.levyProkhorovDist (μ : Measure Γ) (ν : Measure Γ) := by rfl

/-- On a separable pseudometric Borel space, `prohorovDist` metrizes the weak topology on
`ProbabilityMeasure Γ`. -/
theorem metrizesTopology_prohorovDist {Γ : Type*} [PseudoMetricSpace Γ] [SeparableSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] :
    Topology.MetrizesTopology (prohorovDist (Γ := Γ)) := by
  rw [prohorovDist_def]; exact MeasureTheory.metrizesTopology_levyProkhorovDist

/-- Projection of an infinite sequence `x : ℕ → E` onto its first `n` coordinates `Fin n → E`. -/
def prefixProj {E : Type*} (n : ℕ) (x : ℕ → E) : Fin n → E := fun i ↦ x i

/-- Definitional expansion of `prefixProj`. -/
lemma prefixProj_def {E : Type*} (n : ℕ) (x : ℕ → E) :
    prefixProj n x = fun i : Fin n ↦ x i := by rfl

/-- Coordinatewise evaluation of `prefixProj`. -/
@[simp, grind =]
lemma prefixProj_apply {E : Type*} (n : ℕ) (x : ℕ → E) (i : Fin n) :
    prefixProj n x i = x i := by rfl

private lemma prefixProj_eq_tauCeti {E : Type*} (n : ℕ) :
    prefixProj (E := E) n = TauCeti.Probability.prefixProj E n := by rfl

/-- Coordinate prefix projection `prefixProj n : (ℕ → E) → (Fin n → E)` is measurable. -/
theorem measurable_prefixProj {E : Type*} [MeasurableSpace E] (n : ℕ) :
    Measurable (prefixProj (E := E) n) := by
  rw [prefixProj_eq_tauCeti]; exact TauCeti.Probability.measurable_prefixProj n

/-- Distance between `n`-coordinate prefixes (`1 ≤ n`) equals the maximum coordinate distance
across the first `n` entries. -/
theorem dist_prefixProj_eq_sup' {E : Type*} [PseudoMetricSpace E] {n : ℕ} (hn : 1 ≤ n)
    (x y : ℕ → E) : dist (prefixProj n x) (prefixProj n y) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        fun i : Fin n ↦ dist (x i) (y i) := by
  simpa only [prefixProj_apply] using
    ProbabilityTheory.dist_fin_pi_eq_sup' hn (prefixProj n x) (prefixProj n y)

section RobustnessProperties

variable {Θ Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

/-- Pointwise `(dΘ, ρ)`-robustness of `T_hat` at `θ₁` relative to perturbations in `Θ₀`. -/
def IsQualitativelyRobustAt (dΘ : Θ → Θ → ℝ)
    (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ)
    (P : Θ → ProbabilityMeasure Ω) (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) (θ₁ : Θ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n →
    ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε

/-- Pointwise asymptotic `(dΘ, ρ)`-robustness of `T_hat` at `θ₁` relative to `Θ₀`. -/
def IsAsymptoticallyRobustAt (dΘ : Θ → Θ → ℝ)
    (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ)
    (P : Θ → ProbabilityMeasure Ω) (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) (θ₁ : Θ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
    ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε

/-- Pointwise finite-sample `(dΘ, ρ)`-robustness of `T_hat` at `θ₁` relative to `Θ₀`. -/
def IsFiniteSampleRobustAt (dΘ : Θ → Θ → ℝ)
    (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ)
    (P : Θ → ProbabilityMeasure Ω) (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) (θ₁ : Θ) : Prop :=
  ∀ ε > 0, ∀ n₀ : ℕ, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n → n ≤ n₀ →
    ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε

/-- Definitional expansion of `IsQualitativelyRobustAt`. -/
lemma isQualitativelyRobustAt_def (dΘ : Θ → Θ → ℝ)
    (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ)
    (P : Θ → ProbabilityMeasure Ω) (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) (θ₁ : Θ) :
    IsQualitativelyRobustAt dΘ ρ P T_hat Θ₀ θ₁ =
      (∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n →
        ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε) := by rfl

/-- Characterization of `IsQualitativelyRobustAt`. -/
@[simp, grind =]
lemma isQualitativelyRobustAt_iff {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} {θ₁ : Θ} :
    IsQualitativelyRobustAt dΘ ρ P T_hat Θ₀ θ₁ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n →
        ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε := by rfl

/-- Definitional expansion of `IsAsymptoticallyRobustAt`. -/
lemma isAsymptoticallyRobustAt_def (dΘ : Θ → Θ → ℝ)
    (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ)
    (P : Θ → ProbabilityMeasure Ω) (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) (θ₁ : Θ) :
    IsAsymptoticallyRobustAt dΘ ρ P T_hat Θ₀ θ₁ =
      (∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε) := by rfl

/-- Characterization of `IsAsymptoticallyRobustAt`. -/
@[simp, grind =]
lemma isAsymptoticallyRobustAt_iff {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} {θ₁ : Θ} :
    IsAsymptoticallyRobustAt dΘ ρ P T_hat Θ₀ θ₁ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε := by rfl

/-- Definitional expansion of `IsFiniteSampleRobustAt`. -/
lemma isFiniteSampleRobustAt_def (dΘ : Θ → Θ → ℝ)
    (ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ)
    (P : Θ → ProbabilityMeasure Ω) (T_hat : ℕ → Ω → Γ) (Θ₀ : Set Θ) (θ₁ : Θ) :
    IsFiniteSampleRobustAt dΘ ρ P T_hat Θ₀ θ₁ =
      (∀ ε > 0, ∀ n₀ : ℕ, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n → n ≤ n₀ →
        ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε) := by rfl

/-- Characterization of `IsFiniteSampleRobustAt`. -/
@[simp, grind =]
lemma isFiniteSampleRobustAt_iff {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} {θ₁ : Θ} :
    IsFiniteSampleRobustAt dΘ ρ P T_hat Θ₀ θ₁ ↔
      ∀ ε > 0, ∀ n₀ : ℕ, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, 1 ≤ n → n ≤ n₀ →
        ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε := by rfl

variable {dΘ dΘ' dΘ₁ dΘ₂ : Θ → Θ → ℝ} {ρ ρ₁ ρ₂ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
  {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ}

/-- Qualitative `(dΘ, ρ)`-robustness on `Θ₀` holds iff pointwise robustness holds on `Θ₀`. -/
theorem isQualitativelyRobust_iff_forall_at :
    ProbabilityTheory.IsQualitativelyRobust dΘ ρ P T_hat Θ₀ ↔
      ∀ θ₁ ∈ Θ₀, IsQualitativelyRobustAt dΘ ρ P T_hat Θ₀ θ₁ := by
  simp only [ProbabilityTheory.isQualitativelyRobust_iff, isQualitativelyRobustAt_iff]

/-- Asymptotic `(dΘ, ρ)`-robustness on `Θ₀` holds iff pointwise asymptotic robustness holds. -/
theorem isAsymptoticallyRobust_iff_forall_at :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀ ↔
      ∀ θ₁ ∈ Θ₀, IsAsymptoticallyRobustAt dΘ ρ P T_hat Θ₀ θ₁ := by
  simp only [ProbabilityTheory.isAsymptoticallyRobust_iff, isAsymptoticallyRobustAt_iff]

/-- Finite-sample `(dΘ, ρ)`-robustness on `Θ₀` holds iff pointwise finite-sample robustness holds.
-/
theorem isFiniteSampleRobust_iff_forall_at :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ ↔
      ∀ θ₁ ∈ Θ₀, IsFiniteSampleRobustAt dΘ ρ P T_hat Θ₀ θ₁ := by
  simp only [ProbabilityTheory.isFiniteSampleRobust_iff, isFiniteSampleRobustAt_iff]

private lemma transfer_ball_on {Q : Θ → Θ → Prop} {a b : Θ → Θ → ℝ}
    (hab : ∀ x : Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ y : Θ₀, b x.1 y.1 ≤ δ → a x.1 y.1 ≤ ε)
    (h : ∀ θ₁ ∈ Θ₀, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, a θ₁ θ₂ ≤ δ → Q θ₁ θ₂) :
    ∀ θ₁ ∈ Θ₀, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, b θ₁ θ₂ ≤ δ → Q θ₁ θ₂ := fun θ₁ hθ₁ ↦
  let ⟨δ, hδ, hδQ⟩ := h θ₁ hθ₁
  let ⟨δ', hδ', hδ'a⟩ := hab ⟨θ₁, hθ₁⟩ δ hδ
  ⟨δ', hδ', fun θ₂ hθ₂ hle ↦ hδQ θ₂ hθ₂ (hδ'a ⟨θ₂, hθ₂⟩ hle)⟩

/-- Qualitative robustness on `Θ₀` is invariant under metrics topologically equivalent on `Θ₀`. -/
theorem isQualitativelyRobust_iff_of_areEquivalentMetrics_on
    (heq : Metric.AreEquivalentMetrics (fun x y : Θ₀ ↦ dΘ x.1 y.1)
      (fun x y : Θ₀ ↦ dΘ' x.1 y.1)) :
    ProbabilityTheory.IsQualitativelyRobust dΘ ρ P T_hat Θ₀ ↔
      ProbabilityTheory.IsQualitativelyRobust dΘ' ρ P T_hat Θ₀ := by
  have hle := Metric.areEquivalentMetrics_iff_le.mp heq
  simp only [ProbabilityTheory.isQualitativelyRobust_iff]
  exact ⟨fun h θ₁ hθ₁ ε hε ↦ transfer_ball_on (fun x ↦ (hle x).2)
      (fun t ht ↦ h t ht ε hε) θ₁ hθ₁,
    fun h θ₁ hθ₁ ε hε ↦ transfer_ball_on (fun x ↦ (hle x).1) (fun t ht ↦ h t ht ε hε) θ₁ hθ₁⟩

/-- Asymptotic robustness on `Θ₀` is invariant under metrics topologically equivalent on `Θ₀`. -/
theorem isAsymptoticallyRobust_iff_of_areEquivalentMetrics_on
    (heq : Metric.AreEquivalentMetrics (fun x y : Θ₀ ↦ dΘ x.1 y.1)
      (fun x y : Θ₀ ↦ dΘ' x.1 y.1)) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀ ↔
      ProbabilityTheory.IsAsymptoticallyRobust dΘ' ρ P T_hat Θ₀ := by
  have hle := Metric.areEquivalentMetrics_iff_le.mp heq
  have dir {a b : Θ → Θ → ℝ}
      (hab : ∀ x : Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ y : Θ₀, b x.1 y.1 ≤ δ → a x.1 y.1 ≤ ε)
      (h : ProbabilityTheory.IsAsymptoticallyRobust a ρ P T_hat Θ₀) :
      ProbabilityTheory.IsAsymptoticallyRobust b ρ P T_hat Θ₀ := by
    rw [ProbabilityTheory.isAsymptoticallyRobust_iff] at h ⊢
    intro θ₁ hθ₁ ε hε
    obtain ⟨δ, hδ, n₀, hn₀, hδr⟩ := h θ₁ hθ₁ ε hε
    obtain ⟨δ', hδ', hδ'a⟩ := hab ⟨θ₁, hθ₁⟩ δ hδ
    exact ⟨δ', hδ', n₀, hn₀, fun θ₂ hθ₂ hle' n hn ↦ hδr θ₂ hθ₂ (hδ'a ⟨θ₂, hθ₂⟩ hle') n hn⟩
  exact ⟨dir fun x ↦ (hle x).2, dir fun x ↦ (hle x).1⟩

/-- Finite-sample robustness on `Θ₀` is invariant under metrics topologically equivalent on `Θ₀`.
-/
theorem isFiniteSampleRobust_iff_of_areEquivalentMetrics_on
    (heq : Metric.AreEquivalentMetrics (fun x y : Θ₀ ↦ dΘ x.1 y.1)
      (fun x y : Θ₀ ↦ dΘ' x.1 y.1)) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ ↔
      ProbabilityTheory.IsFiniteSampleRobust dΘ' ρ P T_hat Θ₀ := by
  have hle := Metric.areEquivalentMetrics_iff_le.mp heq
  simp only [ProbabilityTheory.isFiniteSampleRobust_iff]
  exact ⟨fun h θ₁ hθ₁ ε hε n₀ ↦ transfer_ball_on (fun x ↦ (hle x).2)
      (fun t ht ↦ h t ht ε hε n₀) θ₁ hθ₁,
    fun h θ₁ hθ₁ ε hε n₀ ↦ transfer_ball_on (fun x ↦ (hle x).1)
      (fun t ht ↦ h t ht ε hε n₀) θ₁ hθ₁⟩

/-- Global topological equivalence of metrics on `Θ` preserves qualitative robustness on `Θ₀`. -/
theorem isQualitativelyRobust_iff_of_areEquivalentMetrics
    (heq : Metric.AreEquivalentMetrics dΘ dΘ') :
    ProbabilityTheory.IsQualitativelyRobust dΘ ρ P T_hat Θ₀ ↔
      ProbabilityTheory.IsQualitativelyRobust dΘ' ρ P T_hat Θ₀ :=
  ProbabilityTheory.isQualitativelyRobust_iff_of_areEquivalentMetrics heq

/-- Global topological equivalence of metrics on `Θ` preserves asymptotic robustness on `Θ₀`. -/
theorem isAsymptoticallyRobust_iff_of_areEquivalentMetrics
    (heq : Metric.AreEquivalentMetrics dΘ dΘ') :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀ ↔
      ProbabilityTheory.IsAsymptoticallyRobust dΘ' ρ P T_hat Θ₀ :=
  ProbabilityTheory.isAsymptoticallyRobust_iff_of_areEquivalentMetrics heq

/-- Global topological equivalence of metrics on `Θ` preserves finite-sample robustness on `Θ₀`. -/
theorem isFiniteSampleRobust_iff_of_areEquivalentMetrics
    (heq : Metric.AreEquivalentMetrics dΘ dΘ') :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ ↔
      ProbabilityTheory.IsFiniteSampleRobust dΘ' ρ P T_hat Θ₀ :=
  ProbabilityTheory.isFiniteSampleRobust_iff_of_areEquivalentMetrics heq

/-- Qualitative robustness holds iff both asymptotic and finite-sample robustness hold. -/
theorem isQualitativelyRobust_iff_asymptotic_and_finiteSample :
    ProbabilityTheory.IsQualitativelyRobust dΘ ρ P T_hat Θ₀ ↔
      ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀ ∧
        ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ :=
  ProbabilityTheory.isQualitativelyRobust_iff_isAsymptoticallyRobust_and_isFiniteSampleRobust

/-- Finite-sample robustness holds iff `θ ↦ (P θ).map (T_hat n)` is continuous at each `n ≥ 1`. -/
theorem isFiniteSampleRobust_iff_forall_sampleSize :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ ↔
      ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ n : ℕ, 1 ≤ n → ∃ δ > 0,
        ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ρ ((P θ₁).map (T_hat n)) ((P θ₂).map (T_hat n)) ≤ ε :=
  ProbabilityTheory.isFiniteSampleRobust_iff_forall_eq

/-- Qualitative `(dΘ, prohorovDist)`-robustness on `Θ₀` is equivalent to equicontinuity of
`{θ ↦ (P θ).map (T_hat n) | 1 ≤ n}` restricted to `Θ₀`. -/
theorem isQualitativelyRobust_prohorovDist_iff_equicontinuous [TopologicalSpace Θ]
    (hdΘ : Topology.MetrizesTopology dΘ) [PseudoMetricSpace Γ] [OpensMeasurableSpace Γ] :
    ProbabilityTheory.IsQualitativelyRobust dΘ prohorovDist P T_hat Θ₀ ↔
      Equicontinuous (fun (n : {k : ℕ // 1 ≤ k}) (θ : Θ₀) ↦
        LevyProkhorov.ofMeasure ((P θ.1).map (T_hat n.1))) := by
  rw [prohorovDist_def]; exact ProbabilityTheory.isQualitativelyRobust_iff_equicontinuous hdΘ

/-- Qualitative robustness is monotone under increasing `dΘ₁ ≤ dΘ₂` and decreasing `ρ₂ ≤ ρ₁`. -/
theorem isQualitativelyRobust_mono (h : ProbabilityTheory.IsQualitativelyRobust dΘ₁ ρ₁ P T_hat Θ₀)
    (hd : ∀ θ₁ ∈ Θ₀, ∀ θ₂ ∈ Θ₀, dΘ₁ θ₁ θ₂ ≤ dΘ₂ θ₁ θ₂) (hρ : ∀ μ ν, ρ₂ μ ν ≤ ρ₁ μ ν) :
    ProbabilityTheory.IsQualitativelyRobust dΘ₂ ρ₂ P T_hat Θ₀ :=
  (h.mono_domain hd).mono_codomain hρ

/-- Asymptotic robustness is monotone under increasing `dΘ₁ ≤ dΘ₂` and decreasing `ρ₂ ≤ ρ₁`. -/
theorem isAsymptoticallyRobust_mono
    (h : ProbabilityTheory.IsAsymptoticallyRobust dΘ₁ ρ₁ P T_hat Θ₀)
    (hd : ∀ θ₁ ∈ Θ₀, ∀ θ₂ ∈ Θ₀, dΘ₁ θ₁ θ₂ ≤ dΘ₂ θ₁ θ₂) (hρ : ∀ μ ν, ρ₂ μ ν ≤ ρ₁ μ ν) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ₂ ρ₂ P T_hat Θ₀ :=
  (h.mono_domain hd).mono_codomain hρ

/-- Finite-sample robustness is monotone under increasing `dΘ₁ ≤ dΘ₂` and decreasing `ρ₂ ≤ ρ₁`. -/
theorem isFiniteSampleRobust_mono
    (h : ProbabilityTheory.IsFiniteSampleRobust dΘ₁ ρ₁ P T_hat Θ₀)
    (hd : ∀ θ₁ ∈ Θ₀, ∀ θ₂ ∈ Θ₀, dΘ₁ θ₁ θ₂ ≤ dΘ₂ θ₁ θ₂) (hρ : ∀ μ ν, ρ₂ μ ν ≤ ρ₁ μ ν) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ₂ ρ₂ P T_hat Θ₀ :=
  (h.mono_domain hd).mono_codomain hρ

end RobustnessProperties

/-! ### 2. Strassen's Theorem and Prohorov–Strassen Identities -/

section StrassenAndProhorov

variable {Γ : Type*} [MetricSpace Γ] [CompleteSpace Γ] [SecondCountableTopology Γ]
  [MeasurableSpace Γ] [BorelSpace Γ]

/-- Strassen's coupling theorem on a Polish Borel space: closed `β`-thickening dominance with
additive slack `α` (`0 ≤ α`, `0 ≤ β`) is equivalent to existence of a probability coupling placing
mass at least `1 - α` on `{z | dist z.1 z.2 ≤ β}`. -/
theorem strassen_theorem (μ₁ μ₂ : ProbabilityMeasure Γ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∀ A : Set Γ, MeasurableSet A →
      (μ₁ : Measure Γ) A ≤ (μ₂ : Measure Γ) (Metric.cthickening β A) + ENNReal.ofReal α) ↔
      ∃ π : ProbabilityMeasure (Γ × Γ),
        π.map Prod.fst = μ₁ ∧ π.map Prod.snd = μ₂ ∧
          1 - ENNReal.ofReal α ≤ (π : Measure (Γ × Γ)) {z : Γ × Γ | dist z.1 z.2 ≤ β} := by
  rw [MeasureTheory.strassen_cthickening_iff hα hβ]
  refine ⟨fun ⟨π, hπ, hle⟩ ↦ ?_, fun ⟨πP, hfst, hsnd, hle⟩ ↦
    ⟨(πP : Measure (Γ × Γ)), TauCeti.isCoupling_toMeasure_iff.mpr ⟨hfst, hsnd⟩, hle⟩⟩
  let πP : ProbabilityMeasure (Γ × Γ) := ⟨π, hπ.isProbabilityMeasure⟩
  obtain ⟨hfst, hsnd⟩ := TauCeti.isCoupling_toMeasure_iff (π := πP).mp hπ
  exact ⟨πP, hfst, hsnd, hle⟩

/-- Infimum-distance formulation of Strassen's theorem on nonempty measurable sets, guarding
against the `ℝ`-valued convention `Metric.infDist s ∅ = 0`. -/
theorem strassen_theorem_infDist (μ₁ μ₂ : ProbabilityMeasure Γ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∀ A : Set Γ, MeasurableSet A → A.Nonempty →
      (μ₁ : Measure Γ) A ≤ (μ₂ : Measure Γ) {s : Γ | Metric.infDist s A ≤ β} +
        ENNReal.ofReal α) ↔
      ∃ π : ProbabilityMeasure (Γ × Γ),
        π.map Prod.fst = μ₁ ∧ π.map Prod.snd = μ₂ ∧
          1 - ENNReal.ofReal α ≤ (π : Measure (Γ × Γ)) {z : Γ × Γ | dist z.1 z.2 ≤ β} := by
  rw [← strassen_theorem μ₁ μ₂ hα hβ]
  refine ⟨fun h A hA ↦ ?_, fun h A hA hAne ↦ ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    · simpa only [show {s : Γ | Metric.infDist s A ≤ β} = Metric.cthickening β A from
        Set.ext fun s ↦ (TauCeti.mem_cthickening_iff_infDist_le hAne hβ).symm] using h A hA hAne
  · simpa only [show {s : Γ | Metric.infDist s A ≤ β} = Metric.cthickening β A from
      Set.ext fun s ↦ (TauCeti.mem_cthickening_iff_infDist_le hAne hβ).symm] using h A hA

/-- On a Polish Borel space, `prohorovDist μ₁ μ₂ ≤ ε` (`0 ≤ ε`) holds iff the one-sided closed
thickening bound `μ₁ A ≤ μ₂ (Metric.cthickening ε A) + ε` holds for all measurable sets `A`. -/
theorem prohorovDist_le_iff_forall_cthickening (μ₁ μ₂ : ProbabilityMeasure Γ) {ε : ℝ}
    (hε : 0 ≤ ε) : prohorovDist μ₁ μ₂ ≤ ε ↔ ∀ A : Set Γ, MeasurableSet A →
      (μ₁ : Measure Γ) A ≤ (μ₂ : Measure Γ) (Metric.cthickening ε A) + ENNReal.ofReal ε := by
  rw [prohorovDist_apply, MeasureTheory.levyProkhorovDist_le_iff_exists_isCoupling,
    MeasureTheory.strassen_cthickening_iff hε hε]

/-- On a Polish Borel space, `prohorovDist μ₁ μ₂` equals the infimum of `ε > 0` satisfying the
one-sided closed-thickening inequality across all measurable sets `A`. -/
theorem prohorovDist_eq_sInf_cthickening (μ₁ μ₂ : ProbabilityMeasure Γ) :
    prohorovDist μ₁ μ₂ = sInf {ε : ℝ | 0 < ε ∧ ∀ A : Set Γ, MeasurableSet A →
      (μ₁ : Measure Γ) A ≤ (μ₂ : Measure Γ) (Metric.cthickening ε A) + ENNReal.ofReal ε} := by
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ ∀ A : Set Γ, MeasurableSet A →
    (μ₁ : Measure Γ) A ≤ (μ₂ : Measure Γ) (Metric.cthickening ε A) + ENNReal.ofReal ε}
  have hd0 : 0 ≤ prohorovDist μ₁ μ₂ := ENNReal.toReal_nonneg
  have hSne : S.Nonempty := ⟨prohorovDist μ₁ μ₂ + 1, by positivity,
    (prohorovDist_le_iff_forall_cthickening μ₁ μ₂ (by positivity)).mp (by linarith)⟩
  refine le_antisymm (le_csInf hSne fun ε hε ↦
    (prohorovDist_le_iff_forall_cthickening μ₁ μ₂ hε.1.le).mpr hε.2) ?_
  refine le_of_forall_pos_le_add fun δ hδ ↦ csInf_le ⟨0, fun ε hε ↦ hε.1.le⟩ ⟨by positivity, ?_⟩
  exact (prohorovDist_le_iff_forall_cthickening μ₁ μ₂ (by positivity)).mp
    (le_add_of_nonneg_right hδ.le)

/-- Product-coupling Strassen bound against `diracProba s₀`: if `P {ω | dist s₀ (T_hat ω) ≤ r} ≥
1 - r` (`0 ≤ r`), `(diracProba s₀).prod (P.map T_hat)` assigns mass at least `1 - r` to
`{z | dist z.1 z.2 ≤ r}` and certifies `prohorovDist (diracProba s₀) (P.map T_hat) ≤ r`. -/
theorem prohorovDist_diracProba_le_of_prob_dist_le {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {T_hat : Ω → Γ} {s₀ : Γ} {r : ℝ}
    (hmeas : AEMeasurable T_hat P) (hr : 0 ≤ r)
    (hprob : 1 - ENNReal.ofReal r ≤ (P : Measure Ω) {ω | dist s₀ (T_hat ω) ≤ r}) :
    1 - ENNReal.ofReal r ≤ (((diracProba s₀).prod (P.map T_hat) : ProbabilityMeasure (Γ × Γ)) :
        Measure (Γ × Γ)) {z : Γ × Γ | dist z.1 z.2 ≤ r} ∧
      prohorovDist (diracProba s₀) (P.map T_hat) ≤ r := by
  have hd : (diracProba s₀ : Measure Γ) = Measure.dirac s₀ := rfl
  have hclosed : MeasurableSet {z : Γ × Γ | dist z.1 z.2 ≤ r} :=
    (isClosed_le continuous_dist continuous_const).measurableSet
  have hclosed_s : MeasurableSet {s : Γ | dist s₀ s ≤ r} :=
    (isClosed_le (continuous_const.dist continuous_id) continuous_const).measurableSet
  have hprod_eq : (((diracProba s₀).prod (P.map T_hat) : ProbabilityMeasure (Γ × Γ)) :
      Measure (Γ × Γ)) {z : Γ × Γ | dist z.1 z.2 ≤ r} =
      (P : Measure Ω) {ω | dist s₀ (T_hat ω) ≤ r} := by
    rw [ProbabilityMeasure.toMeasure_prod, hd, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left hclosed, ProbabilityMeasure.toMeasure_map]
    change ((P : Measure Ω).map T_hat) {s : Γ | dist s₀ s ≤ r} = _
    exact Measure.map_apply_of_aemeasurable hmeas hclosed_s
  have hcoup := hprod_eq ▸ hprob
  obtain ⟨hfst, hsnd⟩ := TauCeti.isCoupling_toMeasure_iff
    (π := (diracProba s₀).prod (P.map T_hat)).mp <| by
      rw [ProbabilityMeasure.toMeasure_prod]; exact TauCeti.isCoupling_prod _ _
  exact ⟨hcoup, (prohorovDist_le_iff_forall_cthickening _ _ hr).mpr <|
    (strassen_theorem (diracProba s₀) (P.map T_hat) hr hr).mpr ⟨_, hfst, hsnd, hcoup⟩⟩

end StrassenAndProhorov

/-- On any metric Borel space, the Prohorov distance between two Dirac probability measures equals
`min (dist x y) 1`. -/
theorem prohorovDist_diracProba_eq_min {Γ : Type*} [MetricSpace Γ] [MeasurableSpace Γ]
    [BorelSpace Γ] (x y : Γ) :
    prohorovDist (diracProba x) (diracProba y) = min (dist x y) 1 := by
  have hx : (diracProba x : Measure Γ) = Measure.dirac x := rfl
  have hy : (diracProba y : Measure Γ) = Measure.dirac y := rfl
  rw [prohorovDist_apply, hx, hy]
  refine le_antisymm (le_min ?_ ?_) ?_
  · refine ProbabilityTheory.levyProkhorovDist_dirac_le_of_measure_gt_le dist_nonneg ?_
    have hopen : IsOpen {s : Γ | dist x y < dist s x} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    rw [Measure.dirac_apply' y hopen.measurableSet,
      Set.indicator_of_notMem (by simp [dist_comm])]
    exact bot_le
  · refine levyProkhorovDist_le_of_forall_le _ _ zero_le_one fun ε A hε _ ↦ ?_
    exact ((measure_mono (subset_univ A)).trans_eq measure_univ).trans
      ((ENNReal.one_le_ofReal.mpr hε.le).trans le_add_self)
  · by_contra! hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
    have hr0 : 0 < r := ENNReal.toReal_nonneg.trans_lt hr_gt
    have hed : levyProkhorovEDist (Measure.dirac x) (Measure.dirac y) < ENNReal.ofReal r :=
      (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).mpr hr_gt
    have hm := left_measure_le_of_levyProkhorovEDist_lt hed (measurableSet_singleton x)
    rw [Measure.dirac_apply_of_mem (mem_singleton x), ENNReal.toReal_ofReal hr0.le] at hm
    have hynot : y ∉ Metric.thickening r ({x} : Set Γ) := by
      rw [Metric.thickening_singleton, Metric.mem_ball, dist_comm]
      exact not_lt.mpr (hr_lt.trans_le (min_le_left _ _)).le
    rw [Measure.dirac_apply' y Metric.isOpen_thickening.measurableSet,
      Set.indicator_of_notMem hynot, zero_add] at hm
    linarith [ENNReal.one_le_ofReal.mp hm, hr_lt.trans_le (min_le_right (dist x y) 1)]

/-! ### 3. Generalized Hampel–Huber Asymptotic Robustness Criteria -/

section AsymptoticCriteria

/-- For a constant sequence `fun _ ↦ V`, asymptotic continuity is equivalent to continuity of `V`.
-/
theorem isAsymptoticallyContinuous_const_iff_continuous {Υ Γ : Type*} [PseudoMetricSpace Υ]
    [PseudoMetricSpace Γ] {V : Υ → Γ} :
    ProbabilityTheory.IsAsymptoticallyContinuous dist dist (fun _ ↦ V) ↔ Continuous V := by
  refine ⟨fun h ↦ Metric.continuous_iff.mpr fun u₁ ε hε ↦ ?_,
    ProbabilityTheory.isAsymptoticallyContinuous_of_continuous⟩
  obtain ⟨δ, hδ, n₀, _, hδV⟩ := (ProbabilityTheory.isAsymptoticallyContinuousAt_iff.mp
    ((ProbabilityTheory.isAsymptoticallyContinuous_iff.mp h) u₁)) (ε / 2) (half_pos hε)
  exact ⟨δ, hδ, fun u₂ hu₂ ↦ (dist_comm (V u₂) (V u₁) ▸
    hδV u₂ (dist_comm u₁ u₂ ▸ hu₂.le) n₀ le_rfl).trans_lt (half_lt_self hε)⟩

/-- Equicontinuity of `{V n | 1 ≤ n}` implies asymptotic continuity of `V`. -/
theorem isAsymptoticallyContinuous_of_equicontinuous {Υ Γ : Type*} [PseudoMetricSpace Υ]
    [PseudoMetricSpace Γ] {V : ℕ → Υ → Γ}
    (hV : Equicontinuous (fun n : {k : ℕ // 1 ≤ k} ↦ V n.1)) :
    ProbabilityTheory.IsAsymptoticallyContinuous dist dist V := by
  rw [ProbabilityTheory.isAsymptoticallyContinuous_iff]
  intro u₁
  rw [ProbabilityTheory.isAsymptoticallyContinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδV⟩ := Metric.equicontinuousAt_iff.mp (hV u₁) ε hε
  exact ⟨δ / 2, half_pos hδ, 1, le_rfl, fun u₂ hu₂ n hn ↦
    (hδV u₂ (by rw [dist_comm]; exact hu₂.trans_lt (half_lt_self hδ)) ⟨n, hn⟩).le⟩

private lemma metric_continuousOn_of_metrizesTopology {Θ Υ : Type*} [TopologicalSpace Θ]
    [PseudoMetricSpace Υ] {dΘ : Θ → Θ → ℝ} (hdΘ : Topology.MetrizesTopology dΘ)
    {U : Θ → Υ} {Θ₀ : Set Θ} (hU : ContinuousOn U Θ₀) :
    ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (U θ₁) (U θ₂) ≤ η := by
  intro θ₁ hθ₁ η hη
  have hev : ∀ᶠ θ₂ in 𝓝[Θ₀] θ₁, dist (U θ₁) (U θ₂) ≤ η :=
    Filter.tendsto_def.mp (hU θ₁ hθ₁) {u | dist (U θ₁) u ≤ η} <|
      Filter.mem_of_superset (Metric.ball_mem_nhds (U θ₁) hη) fun u hu ↦ by
        rw [Metric.mem_ball, dist_comm] at hu; exact hu.le
  rw [eventually_nhdsWithin_iff, Filter.eventually_iff, hdΘ.mem_nhds_iff] at hev
  obtain ⟨δ, hδ, hδU⟩ := hev
  exact ⟨δ / 2, half_pos hδ, fun θ₂ hθ₂ hle ↦ hδU θ₂ (hle.trans_lt (half_lt_self hδ)) hθ₂⟩

variable {Θ Ω Υ Γ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Υ]
  [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
  {dΘ : Θ → Θ → ℝ} {P : Θ → ProbabilityMeasure Ω} {Θ₀ : Set Θ}

/-- Generalized Hampel–Huber criterion for asymptotic `(dΘ, prohorovDist)`-robustness under
`T n = V n ∘ U` and `T_hat n = V n ∘ U_hat n` (general metric-function form). -/
theorem hampel_huber_asymptotic_metric {T : ℕ → Θ → Γ} {T_hat : ℕ → Ω → Γ}
    {U : Θ → Υ} {U_hat : ℕ → Ω → Υ} {V : ℕ → Υ → Γ} (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, T n θ = V n (U θ))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = V n (U_hat n ω))
    (hU : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (U θ₁) (U θ₂) ≤ η)
    (hV : ∀ θ₁ ∈ Θ₀, ProbabilityTheory.IsAsymptoticallyContinuousAt dist dist V (U θ₁))
    (hb : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (P θ₂ : Measure Ω) {ω | η ≤ dist (U_hat n ω) (U θ₂)} ≤ ENNReal.ofReal ε) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P T_hat Θ₀ := by
  rw [prohorovDist_def]
  exact ProbabilityTheory.isAsymptoticallyRobust_of_comp hdΘ hT_hat_meas hT hT_hat hU hV hb

/-- Generalized Hampel–Huber criterion for asymptotic `(dΘ, prohorovDist)`-robustness when `dΘ`
metrizes the topology on `Θ` and `U` is continuous on `Θ₀`. -/
theorem hampel_huber_asymptotic [TopologicalSpace Θ] {T : ℕ → Θ → Γ} {T_hat : ℕ → Ω → Γ}
    {U : Θ → Υ} {U_hat : ℕ → Ω → Υ} {V : ℕ → Υ → Γ} (hdΘ : Topology.MetrizesTopology dΘ)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, T n θ = V n (U θ))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = V n (U_hat n ω))
    (hU : ContinuousOn U Θ₀) (hV : ProbabilityTheory.IsAsymptoticallyContinuous dist dist V)
    (hb : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (P θ₂ : Measure Ω) {ω | η ≤ dist (U_hat n ω) (U θ₂)} ≤ ENNReal.ofReal ε) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P T_hat Θ₀ :=
  hampel_huber_asymptotic_metric (fun θ _ ↦ hdΘ.isMetricFun.self θ) hT_hat_meas hT hT_hat
    (metric_continuousOn_of_metrizesTopology hdΘ hU)
    (fun θ₁ _ ↦ (ProbabilityTheory.isAsymptoticallyContinuous_iff.mp hV) (U θ₁)) hb

/-- Identity specialization (`V n = id`) of the generalized Hampel–Huber criterion needing only
threshold `η = ε / 2` in the deviation probability bound (general metric-function form). -/
theorem hampel_huber_asymptotic_id_metric {T : Θ → Γ} {T_hat : ℕ → Ω → Γ}
    (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (T θ₁) (T θ₂) ≤ η)
    (hb : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (P θ₂ : Measure Ω) {ω | ε / 2 ≤ dist (T_hat n ω) (T θ₂)} ≤ ENNReal.ofReal ε) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P T_hat Θ₀ := by
  rw [prohorovDist_def]; exact ProbabilityTheory.isAsymptoticallyRobust_of_id hdΘ hT_hat_meas hT hb

/-- Identity specialization (`V n = id`) of the generalized Hampel–Huber criterion when `dΘ`
metrizes the topology on `Θ` and `T` is continuous on `Θ₀`, needing only `η = ε / 2`. -/
theorem hampel_huber_asymptotic_id [TopologicalSpace Θ] {T : Θ → Γ} {T_hat : ℕ → Ω → Γ}
    (hdΘ : Topology.MetrizesTopology dΘ)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ContinuousOn T Θ₀)
    (hb : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (P θ₂ : Measure Ω) {ω | ε / 2 ≤ dist (T_hat n ω) (T θ₂)} ≤ ENNReal.ofReal ε) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P T_hat Θ₀ :=
  hampel_huber_asymptotic_id_metric (fun θ _ ↦ hdΘ.isMetricFun.self θ) hT_hat_meas
    (metric_continuousOn_of_metrizesTopology hdΘ hT) hb

/-- Markov `L¹` criterion for asymptotic `(dΘ, prohorovDist)`-robustness. -/
theorem hampel_huber_asymptotic_of_integral_dist_le {T : ℕ → Θ → Γ} {T_hat : ℕ → Ω → Γ}
    {U : Θ → Υ} {U_hat : ℕ → Ω → Υ} {V : ℕ → Υ → Γ} (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, T n θ = V n (U θ))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = V n (U_hat n ω))
    (hU : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (U θ₁) (U θ₂) ≤ η)
    (hV : ∀ θ₁ ∈ Θ₀, ProbabilityTheory.IsAsymptoticallyContinuousAt dist dist V (U θ₁))
    (hInt : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, Integrable (fun ω ↦ dist (U_hat n ω) (U θ)) (P θ))
    (hMean : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n → ∫ ω, dist (U_hat n ω) (U θ₂) ∂(P θ₂) ≤ ε) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P T_hat Θ₀ := by
  rw [prohorovDist_def]
  exact ProbabilityTheory.isAsymptoticallyRobust_of_integral_dist_le hdΘ hT_hat_meas hT hT_hat hU
    hV hInt hMean

/-- Chebyshev variance criterion for asymptotic `(dΘ, prohorovDist)`-robustness when `U` and
`U_hat n` take values in a subset `S ⊆ ℝ` and `U_hat n` is unbiased for `U` on `Θ₀`. -/
theorem hampel_huber_asymptotic_of_variance_le_subtype {S : Set ℝ} {T : ℕ → Θ → Γ}
    {T_hat : ℕ → Ω → Γ} {U : Θ → S} {U_hat : ℕ → Ω → S} {V : ℕ → S → Γ}
    (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, T n θ = V n (U θ))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = V n (U_hat n ω))
    (hU : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (U θ₁) (U θ₂) ≤ η)
    (hV : ∀ θ₁ ∈ Θ₀, ProbabilityTheory.IsAsymptoticallyContinuousAt dist dist V (U θ₁))
    (hMem : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, MemLp (fun ω ↦ (U_hat n ω : ℝ)) 2 (P θ))
    (hUnbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, ∫ ω, (U_hat n ω : ℝ) ∂(P θ) = (U θ : ℝ))
    (hVar : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n →
        ProbabilityTheory.variance (fun ω ↦ (U_hat n ω : ℝ)) (P θ₂) ≤ ε) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P T_hat Θ₀ := by
  refine hampel_huber_asymptotic_metric hdΘ hT_hat_meas hT hT_hat hU hV fun θ₁ hθ₁ ε hε η hη ↦ ?_
  obtain ⟨δ, hδ, n₀, hn₀, hδV⟩ := hVar θ₁ hθ₁ (ε * η ^ 2) (mul_pos hε (sq_pos_of_pos hη))
  refine ⟨δ, hδ, n₀, hn₀, fun θ₂ hθ₂ hle n hn ↦ ?_⟩
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (hMem n (hn₀.trans hn) θ₂ hθ₂) hη
  simp_rw [hUnbiased n (hn₀.trans hn) θ₂ hθ₂, ← Real.dist_eq] at hcheb
  exact hcheb.trans (ENNReal.ofReal_le_ofReal <|
    (div_le_div_of_nonneg_right (hδV θ₂ hθ₂ hle n hn) (sq_nonneg η)).trans_eq
      (mul_div_cancel_right₀ ε (sq_pos_of_pos hη).ne'))

/-- Chebyshev variance criterion for asymptotic `(dΘ, prohorovDist)`-robustness when `U` and
`U_hat n` are real-valued and `U_hat n` is unbiased for `U` on `Θ₀`. -/
theorem hampel_huber_asymptotic_of_variance_le {T : ℕ → Θ → Γ} {T_hat : ℕ → Ω → Γ}
    {U : Θ → ℝ} {U_hat : ℕ → Ω → ℝ} {V : ℕ → ℝ → Γ} (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, T n θ = V n (U θ))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = V n (U_hat n ω))
    (hU : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (U θ₁) (U θ₂) ≤ η)
    (hV : ∀ θ₁ ∈ Θ₀, ProbabilityTheory.IsAsymptoticallyContinuousAt dist dist V (U θ₁))
    (hMem : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, MemLp (U_hat n) 2 (P θ))
    (hUnbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, ∫ ω, U_hat n ω ∂(P θ) = U θ)
    (hVar : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n → ProbabilityTheory.variance (U_hat n) (P θ₂) ≤ ε) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P T_hat Θ₀ := by
  rw [prohorovDist_def]
  exact ProbabilityTheory.isAsymptoticallyRobust_of_variance_le hdΘ hT_hat_meas hT hT_hat hU hV
    hMem hUnbiased hVar

/-- Real-valued identity specialization (`Γ = ℝ`, `V n = id`) of the Chebyshev variance criterion
for asymptotic `(dΘ, prohorovDist)`-robustness. -/
theorem hampel_huber_asymptotic_of_variance_le_id {T : Θ → ℝ} {T_hat : ℕ → Ω → ℝ}
    (hdΘ : ∀ θ ∈ Θ₀, dΘ θ θ = 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (T θ₁) (T θ₂) ≤ η)
    (hMem : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, MemLp (T_hat n) 2 (P θ))
    (hUnbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, ∫ ω, T_hat n ω ∂(P θ) = T θ)
    (hVar : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ∀ n, n₀ ≤ n → ProbabilityTheory.variance (T_hat n) (P θ₂) ≤ ε) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P T_hat Θ₀ := by
  rw [prohorovDist_def]
  exact ProbabilityTheory.isAsymptoticallyRobust_of_variance_le_id hdΘ hT_hat_meas hT hMem
    hUnbiased hVar

end AsymptoticCriteria

/-! ### 4. Weak-Consistency Converse and Finite-Sample Robustness Criteria -/

section ConverseAndFiniteSample

/-- Weak-consistency converse of the Hampel–Huber criterion for `T₀ : Θ₀ → Γ` (metric `ε-δ` form).
-/
theorem hampel_huber_reversed_subtype_metric {Θ Ω Γ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} {T₀ : Θ₀ → Γ}
    (hρ : Topology.MetrizesTopology ρ)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ : Θ₀, AEMeasurable (T_hat n) (P θ.1))
    (hrob : ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀)
    (hconv : ∀ θ : Θ₀, ∀ η > 0,
      Tendsto (fun n ↦ (P θ.1 : Measure Ω) {ω | η ≤ dist (T_hat n ω) (T₀ θ)}) atTop (𝓝 0)) :
    ∀ θ₁ : Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ : Θ₀, dΘ θ₁.1 θ₂.1 ≤ δ → dist (T₀ θ₁) (T₀ θ₂) ≤ ε := by
  intro θ₁ ε hε
  classical
  let T₀_ext : Θ → Γ := fun θ ↦ if h : θ ∈ Θ₀ then T₀ ⟨θ, h⟩ else T₀ θ₁
  have hT₀_eq : ∀ θ : Θ₀, T₀_ext θ.1 = T₀ θ := fun θ ↦ dite_eq_left_of_eq_true (eq_true θ.2)
  obtain ⟨δ, hδ, hδr⟩ :=
    ProbabilityTheory.forall_dist_lt_of_isAsymptoticallyRobust_of_tendstoInProbability
      (T₀ := T₀_ext) hρ (fun n hn θ hθ ↦ hT_hat_meas n hn ⟨θ, hθ⟩) hrob
      (fun θ hθ η hη ↦ by simpa only [hT₀_eq ⟨θ, hθ⟩] using hconv ⟨θ, hθ⟩ η hη) θ₁.1 θ₁.2 ε hε
  exact ⟨δ, hδ, fun θ₂ hle ↦ by simpa only [hT₀_eq] using (hδr θ₂.1 θ₂.2 hle).le⟩

/-- Weak-consistency converse of the Hampel–Huber criterion for `T₀ : Θ₀ → Γ` when `dΘ` metrizes
the topology on `Θ`. -/
theorem hampel_huber_reversed_subtype {Θ Ω Γ : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {Θ₀ : Set Θ} {T₀ : Θ₀ → Γ}
    (hdΘ : Topology.MetrizesTopology dΘ) (hρ : Topology.MetrizesTopology ρ)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ : Θ₀, AEMeasurable (T_hat n) (P θ.1))
    (hrob : ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀)
    (hconv : ∀ θ : Θ₀, ∀ η > 0,
      Tendsto (fun n ↦ (P θ.1 : Measure Ω) {ω | η ≤ dist (T_hat n ω) (T₀ θ)}) atTop (𝓝 0)) :
    Continuous T₀ := by
  rw [continuous_iff_continuousAt]; intro θ₁; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδr⟩ := hampel_huber_reversed_subtype_metric hρ hT_hat_meas hrob hconv θ₁
    (ε / 2) (half_pos hε)
  rw [nhds_subtype_eq_comap, Filter.eventually_comap, Filter.eventually_iff, hdΘ.mem_nhds_iff]
  exact ⟨δ, hδ, fun _ hlt x hx ↦ by
    subst hx; rw [dist_comm]; exact (hδr x hlt.le).trans_lt (half_lt_self hε)⟩

/-- Weak-consistency converse of the Hampel–Huber criterion for `T₀ : Θ → Γ` on `Θ₀` (metric form).
-/
theorem hampel_huber_reversed_metric {Θ Ω Γ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {T₀ : Θ → Γ} {Θ₀ : Set Θ}
    (hρ : Topology.MetrizesTopology ρ)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hrob : ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀)
    (hconv : ∀ θ ∈ Θ₀, ∀ η > 0,
      Tendsto (fun n ↦ (P θ : Measure Ω) {ω | η ≤ dist (T_hat n ω) (T₀ θ)}) atTop (𝓝 0)) :
    ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → dist (T₀ θ₁) (T₀ θ₂) ≤ ε := by
  intro θ₁ hθ₁ ε hε
  obtain ⟨δ, hδ, hδr⟩ := hampel_huber_reversed_subtype_metric (T₀ := Θ₀.domRestrict T₀) hρ
    (fun n hn θ ↦ hT_hat_meas n hn θ.1 θ.2) hrob (fun θ ↦ hconv θ.1 θ.2) ⟨θ₁, hθ₁⟩ ε hε
  exact ⟨δ, hδ, fun θ₂ hθ₂ hle ↦ hδr ⟨θ₂, hθ₂⟩ hle⟩

/-- Weak-consistency converse of the Hampel–Huber criterion in `ContinuousOn T₀ Θ₀` form. -/
theorem hampel_huber_reversed {Θ Ω Γ : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {T₀ : Θ → Γ} {Θ₀ : Set Θ}
    (hdΘ : Topology.MetrizesTopology dΘ) (hρ : Topology.MetrizesTopology ρ)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hrob : ProbabilityTheory.IsAsymptoticallyRobust dΘ ρ P T_hat Θ₀)
    (hconv : ∀ θ ∈ Θ₀, ∀ η > 0,
      Tendsto (fun n ↦ (P θ : Measure Ω) {ω | η ≤ dist (T_hat n ω) (T₀ θ)}) atTop (𝓝 0)) :
    ContinuousOn T₀ Θ₀ :=
  ProbabilityTheory.continuousOn_of_isAsymptoticallyRobust_of_tendstoInProbability hdΘ hρ
    hT_hat_meas hrob hconv

/-- Finite-sample `(dΘ, ρ)`-robustness criterion under a measurable projection factorization
`T_hat n = t_hat n ∘ proj n` with continuous `t_hat n` (general metric-function form). -/
theorem hampel_huber_finite_sample_metric {Θ Ω Γ : Type*} {Ωn : ℕ → Type*}
    [MeasurableSpace Ω] [TopologicalSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    [∀ n, TopologicalSpace (Ωn n)] [∀ n, MeasurableSpace (Ωn n)]
    [∀ n, OpensMeasurableSpace (Ωn n)] {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {ρn : ∀ n, ProbabilityMeasure (Ωn n) → ProbabilityMeasure (Ωn n) → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {proj : ∀ n, Ω → Ωn n}
    {t_hat : ∀ n, Ωn n → Γ} {Θ₀ : Set Θ} (hρ : Topology.MetrizesTopology ρ)
    (hρn : ∀ n, 1 ≤ n → Topology.MetrizesTopology (ρn n))
    (hproj_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (proj n) (P θ))
    (ht_cont : ∀ n, 1 ≤ n → Continuous (t_hat n))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = t_hat n (proj n ω))
    (hproj_cont : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0,
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ρn n ((P θ₁).map (proj n)) ((P θ₂).map (proj n)) ≤ ε) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ :=
  ProbabilityTheory.isFiniteSampleRobust_of_comp_continuous hρ hρn hproj_meas ht_cont hT_hat
    hproj_cont

/-- Finite-sample `(dΘ, ρ)`-robustness criterion under `T_hat n = t_hat n ∘ proj n` when `dΘ`
metrizes the topology on `Θ` and `θ ↦ (P θ).map (proj n)` is weakly continuous on `Θ₀`. -/
theorem hampel_huber_finite_sample {Θ Ω Γ : Type*} {Ωn : ℕ → Type*}
    [TopologicalSpace Θ] [MeasurableSpace Ω] [TopologicalSpace Γ] [MeasurableSpace Γ]
    [BorelSpace Γ] [∀ n, TopologicalSpace (Ωn n)] [∀ n, MeasurableSpace (Ωn n)]
    [∀ n, OpensMeasurableSpace (Ωn n)] {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {ρn : ∀ n, ProbabilityMeasure (Ωn n) → ProbabilityMeasure (Ωn n) → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {proj : ∀ n, Ω → Ωn n}
    {t_hat : ∀ n, Ωn n → Γ} {Θ₀ : Set Θ}
    (hdΘ : Topology.MetrizesTopology dΘ) (hρ : Topology.MetrizesTopology ρ)
    (hρn : ∀ n, 1 ≤ n → Topology.MetrizesTopology (ρn n))
    (hproj_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (proj n) (P θ))
    (ht_cont : ∀ n, 1 ≤ n → Continuous (t_hat n))
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = t_hat n (proj n ω))
    (hproj_cont : ∀ n, 1 ≤ n → ContinuousOn (fun θ ↦ (P θ).map (proj n)) Θ₀) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ := by
  refine hampel_huber_finite_sample_metric hρ hρn hproj_meas ht_cont hT_hat
    fun n hn θ₁ hθ₁ ε hε ↦ ?_
  obtain ⟨δ, hδ, hδp⟩ := (hdΘ.continuousOn_iff (hρn n hn)).mp (hproj_cont n hn) θ₁ hθ₁ ε hε
  exact ⟨δ / 2, half_pos hδ, fun θ₂ hθ₂ hle ↦ (hδp θ₂ hθ₂ (hle.trans_lt (half_lt_self hδ))).le⟩

/-- Almost-everywhere continuous generalization of the finite-sample robustness criterion under
`T_hat n = t_hat n ∘ proj n`. -/
theorem hampel_huber_finite_sample_ae {Θ Ω Γ : Type*} {Ωn : ℕ → Type*}
    [MeasurableSpace Ω] [TopologicalSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    [∀ n, TopologicalSpace (Ωn n)] [∀ n, MeasurableSpace (Ωn n)]
    [∀ n, OpensMeasurableSpace (Ωn n)] [∀ n, HasOuterApproxClosed (Ωn n)] {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {ρn : ∀ n, ProbabilityMeasure (Ωn n) → ProbabilityMeasure (Ωn n) → ℝ}
    {P : Θ → ProbabilityMeasure Ω} {T_hat : ℕ → Ω → Γ} {proj : ∀ n, Ω → Ωn n}
    {t_hat : ∀ n, Ωn n → Γ} {Θ₀ : Set Θ} (hρ : Topology.MetrizesTopology ρ)
    (hρn : ∀ n, 1 ≤ n → Topology.MetrizesTopology (ρn n))
    (hproj_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (proj n) (P θ))
    (ht_meas : ∀ n, 1 ≤ n → Measurable (t_hat n))
    (ht_cont : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀,
      ∀ᵐ x ∂((P θ).map (proj n) : Measure (Ωn n)), ContinuousAt (t_hat n) x)
    (hT_hat : ∀ n, 1 ≤ n → ∀ ω, T_hat n ω = t_hat n (proj n ω))
    (hproj_cont : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0,
      ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ → ρn n ((P θ₁).map (proj n)) ((P θ₂).map (proj n)) ≤ ε) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ :=
  ProbabilityTheory.isFiniteSampleRobust_of_comp_ae_continuous hρ hρn hproj_meas ht_meas ht_cont
    hT_hat hproj_cont

/-- Finite-sample robustness criterion on `ℕ → E` via continuous maps `t_hat n` on `Fin n → E`. -/
theorem hampel_huber_finite_sample_product {Θ E Γ : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure (ℕ → E)} {T_hat : ℕ → (ℕ → E) → Γ}
    {t_hat : ∀ n, (Fin n → E) → Γ} {Θ₀ : Set Θ} (hρ : Topology.MetrizesTopology ρ)
    (ht_cont : ∀ n, 1 ≤ n → Continuous (t_hat n))
    (hT_hat : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (prefixProj n x))
    (hproj_cont : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
      prohorovDist ((P θ₁).map (prefixProj n)) ((P θ₂).map (prefixProj n)) ≤ ε) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ := by
  refine ProbabilityTheory.isFiniteSampleRobust_of_prefixProj_continuous hρ ht_cont ?_ ?_
  · intro n hn x; rw [← prefixProj_eq_tauCeti]; exact hT_hat n hn x
  · intro n hn θ₁ hθ₁ ε hε
    obtain ⟨δ, hδ, hδp⟩ := hproj_cont n hn θ₁ hθ₁ ε hε
    exact ⟨δ, hδ, fun θ₂ hθ₂ hle ↦ by
      rw [← prefixProj_eq_tauCeti, ← prohorovDist_apply]; exact hδp θ₂ hθ₂ hle⟩

/-- Almost-everywhere continuous finite-sample robustness criterion on `ℕ → E` via `prefixProj n`.
-/
theorem hampel_huber_finite_sample_product_ae {Θ E Γ : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {dΘ : Θ → Θ → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure (ℕ → E)} {T_hat : ℕ → (ℕ → E) → Γ}
    {t_hat : ∀ n, (Fin n → E) → Γ} {Θ₀ : Set Θ} (hρ : Topology.MetrizesTopology ρ)
    (ht_meas : ∀ n, 1 ≤ n → Measurable (t_hat n))
    (ht_cont : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀,
      ∀ᵐ v ∂((P θ).map (prefixProj n) : Measure (Fin n → E)), ContinuousAt (t_hat n) v)
    (hT_hat : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (prefixProj n x))
    (hproj_cont : ∀ n, 1 ≤ n → ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
      prohorovDist ((P θ₁).map (prefixProj n)) ((P θ₂).map (prefixProj n)) ≤ ε) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ := by
  refine ProbabilityTheory.isFiniteSampleRobust_of_prefixProj_ae_continuous hρ ht_meas ?_ ?_ ?_
  · intro n hn θ hθ; rw [← prefixProj_eq_tauCeti]; exact ht_cont n hn θ hθ
  · intro n hn x; rw [← prefixProj_eq_tauCeti]; exact hT_hat n hn x
  · intro n hn θ₁ hθ₁ ε hε
    obtain ⟨δ, hδ, hδp⟩ := hproj_cont n hn θ₁ hθ₁ ε hε
    exact ⟨δ, hδ, fun θ₂ hθ₂ hle ↦ by
      rw [← prefixProj_eq_tauCeti, ← prohorovDist_apply]; exact hδp θ₂ hθ₂ hle⟩

end ConverseAndFiniteSample

/-! ### 5. Concrete Non-Vacuity and Pointwise-vs-Global Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-vacuity verification on the i.i.d. Gaussian location model `N(θ, 1)^{⊗ ℕ}`:
combining `hampel_huber_asymptotic_of_variance_le_id`, `hampel_huber_finite_sample_product`, and
`isQualitativelyRobust_iff_asymptotic_and_finiteSample` proves qualitative
`(dist, prohorovDist)`-robustness of the sample mean on `ℝ`. -/
theorem isQualitativelyRobust_realPathSampleMean_prohorovDist :
    ProbabilityTheory.IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist
      ProbabilityTheory.gaussianLocationPathModel
      ProbabilityTheory.realPathSampleMean Set.univ := by
  rw [isQualitativelyRobust_iff_asymptotic_and_finiteSample]
  have hasLaw_coord (θ : ℝ) (i : ℕ) :
      ProbabilityTheory.HasLaw (fun x : ℕ → ℝ ↦ x i) (ProbabilityTheory.gaussianReal θ 1)
        (ProbabilityTheory.gaussianLocationPathModel θ) :=
    ⟨(measurable_pi_apply i).aemeasurable, by
      simpa [ProbabilityTheory.gaussianLocationPathModel_toMeasure] using
        (Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ProbabilityTheory.gaussianReal θ 1) i)⟩
  have hmem_coord (θ : ℝ) (i : ℕ) :
      MemLp (fun x : ℕ → ℝ ↦ x i) 2 (ProbabilityTheory.gaussianLocationPathModel θ) :=
    (hasLaw_coord θ i).memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  constructor
  · refine hampel_huber_asymptotic_of_variance_le_id (T := id) (fun _ _ ↦ dist_self _) ?_
      (fun _ _ η hη ↦ ⟨η, hη, fun _ _ hle ↦ hle⟩) ?_ ?_ ?_
    · intro n _ _ _; rw [ProbabilityTheory.realPathSampleMean_def]
      exact ((Finset.measurable_sum Finset.univ fun i : Fin n ↦ fun _ ↦
        measurable_pi_apply (i : ℕ)).div_const (n : ℝ)).aemeasurable
    · intro n _ θ _; rw [ProbabilityTheory.realPathSampleMean_def]
      have hsum : MemLp (fun x : ℕ → ℝ ↦ ∑ i : Fin n, x i) 2
          (ProbabilityTheory.gaussianLocationPathModel θ) :=
        memLp_finsetSum Finset.univ fun i _ ↦ hmem_coord θ i
      simpa [div_eq_inv_mul] using hsum.const_mul ((n : ℝ)⁻¹)
    · intro n hn θ _; simp only [ProbabilityTheory.realPathSampleMean_apply]
      rw [integral_div, integral_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (hmem_coord θ i).integrable one_le_two]
      simp_rw [fun i : Fin n ↦
        show ∫ x, x i ∂(ProbabilityTheory.gaussianLocationPathModel θ : Measure (ℕ → ℝ)) = θ by
          rw [(hasLaw_coord θ i).integral_eq, ProbabilityTheory.integral_id_gaussianReal],
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ θ (Nat.cast_ne_zero.mpr (by omega))
    · intro _ _ ε hε; obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
      refine ⟨1, one_pos, n₀ + 1, Nat.le_add_left 1 n₀, fun θ₂ _ _ n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hindep : Pairwise fun i j : Fin n ↦ ProbabilityTheory.IndepFun (fun x : ℕ → ℝ ↦ x i)
          (fun x : ℕ → ℝ ↦ x j) (ProbabilityTheory.gaussianLocationPathModel θ₂) := by
        intro i j hij
        rw [ProbabilityTheory.gaussianLocationPathModel_toMeasure]
        exact (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (r : ℝ) ↦ r)
          (P := fun _ : ℕ ↦ ProbabilityTheory.gaussianReal θ₂ 1)
          (fun _ ↦ measurable_id)).indepFun (Fin.val_ne_of_ne hij)
      have hvs := ProbabilityTheory.IndepFun.variance_sum (s := Finset.univ)
        (X := fun (i : Fin n) (x : ℕ → ℝ) ↦ x i) (fun i _ ↦ hmem_coord θ₂ i)
        (fun i _ j _ hij ↦ hindep hij)
      have hsum_fn : (∑ i : Fin n, fun x : ℕ → ℝ ↦ x i) = fun x ↦ ∑ i : Fin n, x i := by
        ext x; simp
      have hvar_sum : ProbabilityTheory.variance (fun x : ℕ → ℝ ↦ ∑ i : Fin n, x i)
          (ProbabilityTheory.gaussianLocationPathModel θ₂) = n := by
        rw [← hsum_fn, hvs]
        simp_rw [fun i : Fin n ↦ show ProbabilityTheory.variance (fun x : ℕ → ℝ ↦ x i)
            (ProbabilityTheory.gaussianLocationPathModel θ₂) = 1 by
          rw [(hasLaw_coord θ₂ i).variance_eq]; simp]
        simp
      have hsm : ProbabilityTheory.realPathSampleMean n =
          (n : ℝ)⁻¹ • fun x : ℕ → ℝ ↦ ∑ i : Fin n, x i := by
        ext x; simp [ProbabilityTheory.realPathSampleMean_apply, div_eq_inv_mul]
      rw [hsm, ProbabilityTheory.variance_smul, hvar_sum]
      calc ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ 1 / ((n₀ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
        _ ≤ ε := hn₀.le
  · refine hampel_huber_finite_sample_product (t_hat := fun n v ↦ (∑ i : Fin n, v i) / (n : ℝ))
      metrizesTopology_prohorovDist (fun n _ ↦ by fun_prop)
      (fun _ _ x ↦ by simp [prefixProj_apply, ProbabilityTheory.realPathSampleMean_apply]) ?_
    intro n _ θ₁ _ ε hε
    let gaussProb : ℝ → ProbabilityMeasure ℝ :=
      fun θ ↦ ⟨ProbabilityTheory.gaussianReal θ 1, inferInstance⟩
    have hmap_eq (θ : ℝ) : (ProbabilityTheory.gaussianLocationPathModel θ).map (prefixProj n) =
        ProbabilityMeasure.pi (fun _ : Fin n ↦ gaussProb θ) :=
      ProbabilityMeasure.toMeasure_injective <| by
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi,
          ProbabilityTheory.gaussianLocationPathModel_toMeasure, prefixProj_eq_tauCeti]
        exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (gaussProb θ) n
    have hgauss_cont : Continuous gaussProb :=
      (ProbabilityMeasure.continuous_map_of_ae_continuous (gaussProb 0)
        (fun θ ↦ (measurable_id.add_const θ).aemeasurable)
        (.of_forall fun _ ↦ continuous_const.add continuous_id)).congr fun θ ↦
          ProbabilityMeasure.toMeasure_injective <| by
            rw [ProbabilityMeasure.toMeasure_map]
            simpa [gaussProb, zero_add] using
              ProbabilityTheory.gaussianReal_map_add_const (μ := 0) (v := 1) θ
    have hpi_cont : Continuous (fun θ : ℝ ↦
        (ProbabilityTheory.gaussianLocationPathModel θ).map (prefixProj n)) := by
      simp_rw [hmap_eq]; exact ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦
        hgauss_cont)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp <|
      (metrizesTopology_prohorovDist (Γ := Fin n → ℝ)).tendsto_iff_le.mp
        hpi_cont.continuousAt.tendsto ε hε
    exact ⟨δ / 2, half_pos hδ, fun θ₂ _ hle ↦ hδ_ball (by
      rw [Metric.mem_ball, dist_comm]; exact hle.trans_lt (half_lt_self hδ))⟩

/-- Pointwise-vs-global separation witness: `initialJumpCoord` on `diracConstPathModel` is
pointwise finite-sample `(dist, prohorovDist)`-robust at `θ₁ = 1` relative to `Set.univ`, yet
not finite-sample robust across `Set.univ`. -/
theorem isFiniteSampleRobustAt_one_and_not_global_initialJumpCoord :
    IsFiniteSampleRobustAt (dist : ℝ → ℝ → ℝ) prohorovDist
        ProbabilityTheory.diracConstPathModel ProbabilityTheory.initialJumpCoord Set.univ 1 ∧
      ¬ ProbabilityTheory.IsFiniteSampleRobust (dist : ℝ → ℝ → ℝ) prohorovDist
        ProbabilityTheory.diracConstPathModel ProbabilityTheory.initialJumpCoord Set.univ := by
  refine ⟨?_, ?_⟩
  · rw [isFiniteSampleRobustAt_iff]; intro ε hε n₀
    refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun θ₂ _ hle n _ _ ↦ ?_⟩
    have hθ₂_pos : 0 < θ₂ := by
      have hdist : |1 - θ₂| ≤ 1 / 2 := (Real.dist_eq 1 θ₂ ▸ hle).trans (min_le_left _ _)
      linarith [(abs_le.mp hdist).2]
    have hmeas : Measurable (ProbabilityTheory.initialJumpCoord n) := by
      have hfn : ProbabilityTheory.initialJumpCoord n = fun x : ℕ → ℝ ↦
          if n = 1 then (if x 0 ≤ 0 then (0 : ℝ) else 1) else x 0 := by
        ext x; exact ProbabilityTheory.initialJumpCoord_apply n x
      rw [hfn]; by_cases h1 : n = 1 <;> simp only [h1, ↓reduceIte]
      · exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
          measurable_const measurable_const
      · exact measurable_pi_apply 0
    have hmap (θ : ℝ) :
        (ProbabilityTheory.diracConstPathModel θ).map (ProbabilityTheory.initialJumpCoord n) =
          diracProba (ProbabilityTheory.initialJumpCoord n fun _ ↦ θ) :=
      ProbabilityMeasure.toMeasure_injective <| by
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityTheory.diracConstPathModel_toMeasure,
          Measure.map_dirac' hmeas]; rfl
    rw [hmap 1, hmap θ₂, prohorovDist_diracProba_eq_min]
    refine (min_le_left _ _).trans ?_
    by_cases h1 : n = 1
    · have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [ProbabilityTheory.initialJumpCoord_apply, h1, ↓reduceIte, h10,
        not_le.mpr hθ₂_pos, dist_self]
      exact hε.le
    · simp only [ProbabilityTheory.initialJumpCoord_apply, h1, ↓reduceIte]
      exact hle.trans (min_le_right _ _)
  · rw [prohorovDist_def]; exact ProbabilityTheory.not_isFiniteSampleRobust_initialJumpCoord_dirac

end NonVacuityWitnesses

end Papers.arxiv_1406_7711
