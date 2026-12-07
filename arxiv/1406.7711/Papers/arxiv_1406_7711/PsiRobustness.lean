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

public import Papers.arxiv_1406_7711.Nonparametric
public import PaperLib.MeasureTheory.Measure.PsiWeak
public import PaperLib.MeasureTheory.Measure.PsiWeakCompactness
public import PaperLib.Statistics.Robust.Qualitative
public import PaperLib.Topology.MetricSpace.Equivalence
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# $\psi$-Robustness and the $\psi$-Weak Plug-In Criterion

This module formalizes Definition 3.7 and Theorem 3.8 (`main.tex` L573–605) of
Henryk Zähle, *"A definition of qualitative robustness for general point estimators, and
examples"* (`arXiv:1406.7711v3`):

1. **Definition of $\psi$-robustness and gauge/subset monotonicity**:
   `IsPsiRobust`, `IsPsiRobust.mono_psi`, `IsPsiRobust.mono_set`, and equivalence with classical
   Hampel qualitative robustness when `ψ ≡ 1` (`isPsiRobust_const_one_iff`).
2. **$\psi$-weak plug-in criterion**:
   `equicontinuous_psiWeakOnSet_iff_metric`, `isPsiRobust_of_equicontinuous_psiWeak`,
   `continuous_psiWeak_of_isPsiRobust`, and `isPsiRobust_const_iff_continuous_psiWeak`.
3. **Topological restriction and tail-spike convergence helpers** for the downstream examples in
   `PsiWeakWasserstein`, `AverageValueAtRisk`, and `IndexOfRobustness`:
   `metrizes_subset_of_metrizes`, `metrizesTopology_psiWeakOnSet_of_metrizes`, and
   `tendsto_tailSpikeProbSeq_psiWeakOnSet`.

## Main declarations

- `IsPsiRobust`, `IsPsiRobust.mono_psi`, `IsPsiRobust.mono_set`, `isPsiRobust_const_one_iff`.
- `equicontinuous_psiWeakOnSet_iff_metric`, `isPsiRobust_of_equicontinuous_psiWeak`,
  `continuous_psiWeak_of_isPsiRobust`, `isPsiRobust_const_iff_continuous_psiWeak`.
- `metrizes_subset_of_metrizes`, `metrizesTopology_psiWeakOnSet_of_metrizes`,
  `tendsto_tailSpikeProbSeq_psiWeakOnSet`.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v3`):
- Definition 3.7 (L575–584): `IsPsiRobust`, `IsPsiRobust.mono_psi`,
  `IsPsiRobust.mono_set`, `isPsiRobust_const_one_iff`.
- Theorem 3.8 (L585–605):
  `isPsiRobust_of_equicontinuous_psiWeak`, `continuous_psiWeak_of_isPsiRobust`,
  `isPsiRobust_const_iff_continuous_psiWeak`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

/-! ### 1. Definition of `ψ`-Robustness and Gauge Monotonicity -/

section PsiRobustnessDef

/-- A plug-in estimator sequence `(plugInEst T n)` is *`ψ`-robust* on `Θ` if it is
qualitatively `(dΘ, prohorovDist)`-robust on every locally uniformly `ψ`-integrating subset
`Θ₀ ⊆ Θ`. -/
def IsPsiRobust {E Γ : Type*} [MeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    [TopologicalSpace E] [OpensMeasurableSpace E] (ψ : E → ℝ)
    (dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ)
    (P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E))
    (T : ℕ → ProbabilityMeasure E → Γ) (Θ : Set (ProbabilityMeasure E)) : Prop :=
  ∀ Θ₀ : Set (ProbabilityMeasure E), Θ₀ ⊆ Θ →
    MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀ →
    ProbabilityTheory.IsQualitativelyRobust dΘ prohorovDist P (plugInEst T) Θ₀

/-- Definitional expansion of `IsPsiRobust`. -/
lemma isPsiRobust_def {E Γ : Type*} [MeasurableSpace E] [PseudoMetricSpace Γ]
    [MeasurableSpace Γ] [TopologicalSpace E] [OpensMeasurableSpace E] (ψ : E → ℝ)
    (dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ)
    (P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E))
    (T : ℕ → ProbabilityMeasure E → Γ) (Θ : Set (ProbabilityMeasure E)) :
    IsPsiRobust ψ dΘ P T Θ =
      (∀ Θ₀ : Set (ProbabilityMeasure E), Θ₀ ⊆ Θ →
        MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀ →
        ProbabilityTheory.IsQualitativelyRobust dΘ prohorovDist P (plugInEst T) Θ₀) := by
  rfl

/-- Characterization of `IsPsiRobust`. -/
@[simp, grind =]
lemma isPsiRobust_iff {E Γ : Type*} [MeasurableSpace E] [PseudoMetricSpace Γ]
    [MeasurableSpace Γ] [TopologicalSpace E] [OpensMeasurableSpace E] {ψ : E → ℝ}
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ : Set (ProbabilityMeasure E)} :
    IsPsiRobust ψ dΘ P T Θ ↔
      ∀ Θ₀ : Set (ProbabilityMeasure E), Θ₀ ⊆ Θ →
        MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀ →
        ProbabilityTheory.IsQualitativelyRobust dΘ prohorovDist P (plugInEst T) Θ₀ := by
  rfl

/-- Local uniform `ψ`-integrability passes downwards when `0 ≤ ψ ≤ ψ'` for continuous `ψ`. -/
theorem isLocallyUniformlyPsiIntegrating_mono_gauge {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ψ ψ' : E → ℝ} (hψ : Continuous ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hle : ∀ x, ψ x ≤ ψ' x) {Θ₀ : Set (ProbabilityMeasure E)}
    (hloc : MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ' Θ₀) :
    MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀ := by
  rw [MeasureTheory.isLocallyUniformlyPsiIntegrating_iff] at hloc ⊢
  intro μ₁ hμ₁ ε hε
  obtain ⟨U, hU, a, ha, hbound⟩ := hloc μ₁ hμ₁ ε hε
  refine ⟨U, hU, a, ha, fun μ₂ hμ₂ ↦ ?_⟩
  obtain ⟨hint', hle'⟩ := hbound μ₂ hμ₂
  have hs_m : MeasurableSet {x | a ≤ ψ x} := (isClosed_le continuous_const hψ).measurableSet
  have hsub : {x | a ≤ ψ x} ⊆ {x | a ≤ ψ' x} := fun x hx ↦ hx.trans (hle x)
  have hint : IntegrableOn ψ {x | a ≤ ψ x} (μ₂ : Measure E) :=
    (hint'.mono_set hsub).mono' hψ.measurable.aestronglyMeasurable.restrict
      (by filter_upwards [ae_restrict_mem hs_m] with x _
          simpa [Real.norm_eq_abs, abs_of_nonneg (hψ0 x)] using hle x)
  refine ⟨hint, (setIntegral_mono_on hint (hint'.mono_set hsub) hs_m fun x _ ↦ hle x).trans ?_⟩
  exact (setIntegral_mono_set hint' (Eventually.of_forall fun x ↦ (hψ0 x).trans (hle x))
    (Eventually.of_forall hsub)).trans hle'

/-- Monotonicity of `IsPsiRobust` in the gauge: `0 ≤ ψ ≤ ψ'` (`ψ` continuous) transfers
`ψ`-robustness to `ψ'`-robustness. -/
theorem IsPsiRobust.mono_psi {E Γ : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    {ψ ψ' : E → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hle : ∀ x, ψ x ≤ ψ' x)
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ : Set (ProbabilityMeasure E)}
    (h : IsPsiRobust ψ dΘ P T Θ) : IsPsiRobust ψ' dΘ P T Θ :=
  fun Θ₀ hΘ₀ hloc ↦ h Θ₀ hΘ₀ (isLocallyUniformlyPsiIntegrating_mono_gauge hψ hψ0 hle hloc)

/-- Monotonicity of `IsPsiRobust` in the model set `Θ`. -/
theorem IsPsiRobust.mono_set {E Γ : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    {ψ : E → ℝ} {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ₁ Θ₂ : Set (ProbabilityMeasure E)}
    (h : IsPsiRobust ψ dΘ P T Θ₂) (hsub : Θ₁ ⊆ Θ₂) : IsPsiRobust ψ dΘ P T Θ₁ :=
  fun Θ₀ hΘ₀ hloc ↦ h Θ₀ (hΘ₀.trans hsub) hloc

/-- Every subset of `ProbabilityMeasure E` is uniformly `(fun _ ↦ (1 : ℝ))`-integrating. -/
theorem isUniformlyPsiIntegrating_const_one {E : Type*} [MeasurableSpace E]
    (Θ₀ : Set (ProbabilityMeasure E)) :
    MeasureTheory.IsUniformlyPsiIntegrating (fun _ : E ↦ (1 : ℝ)) Θ₀ := by
  rw [MeasureTheory.isUniformlyPsiIntegrating_iff]
  intro ε hε
  refine ⟨2, by norm_num, fun μ _ ↦ ?_⟩
  have h_empty : {x : E | (2 : ℝ) ≤ (1 : ℝ)} = ∅ := by ext x; norm_num
  rw [h_empty]; simp [hε.le]

/-- Every subset of `ProbabilityMeasure E` is locally uniformly `(fun _ ↦ (1 : ℝ))`-integrating.
-/
theorem isLocallyUniformlyPsiIntegrating_const_one {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (Θ₀ : Set (ProbabilityMeasure E)) :
    MeasureTheory.IsLocallyUniformlyPsiIntegrating (fun _ : E ↦ (1 : ℝ)) Θ₀ :=
  (isUniformlyPsiIntegrating_const_one Θ₀).isLocallyUniformlyPsiIntegrating

/-- For `ψ₀ ≡ 1`, `ψ₀`-robustness on `Θ` is equivalent to classical Hampel qualitative
robustness on `Θ`. -/
theorem isPsiRobust_const_one_iff {E Γ : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ : Set (ProbabilityMeasure E)} :
    IsPsiRobust (fun _ : E ↦ (1 : ℝ)) dΘ P T Θ ↔
      ProbabilityTheory.IsQualitativelyRobust dΘ prohorovDist P (plugInEst T) Θ := by
  refine ⟨fun h ↦ h Θ Subset.rfl (isLocallyUniformlyPsiIntegrating_const_one Θ), ?_⟩
  intro h Θ₀ hΘ₀ _
  rw [ProbabilityTheory.isQualitativelyRobust_iff] at h ⊢
  exact fun θ₁ hθ₁ ε hε ↦ let ⟨δ, hδ, hδr⟩ := h θ₁ (hΘ₀ hθ₁) ε hε
    ⟨δ, hδ, fun θ₂ hθ₂ hle n hn ↦ hδr θ₂ (hΘ₀ hθ₂) hle n hn⟩

end PsiRobustnessDef

/-! ### 2. `ψ`-Weak Robustness Criterion for i.i.d. Plug-In Estimators -/

section PsiWeakPlugInCriterion

/-- On `Θ` with `psiWeakOnSetTopology ψ Θ` and a metrizing metric `dψ`, topological
equicontinuity of `{T_n : Θ → Γ | 1 ≤ n}` is equivalent to metric equicontinuity wrt `dψ`. -/
theorem equicontinuous_psiWeakOnSet_iff_metric {E Γ : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [PseudoMetricSpace Γ] {ψ : E → ℝ} {Θ : Set (ProbabilityMeasure E)}
    {dψ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdψ : @Topology.MetrizesTopology Θ (MeasureTheory.psiWeakOnSetTopology ψ Θ)
      (fun μ ν : Θ ↦ dψ μ.1 ν.1))
    (T : ℕ → ProbabilityMeasure E → Γ) :
    @Equicontinuous {k : ℕ // 1 ≤ k} Θ Γ (MeasureTheory.psiWeakOnSetTopology ψ Θ) inferInstance
        (fun n (μ : Θ) ↦ T n.1 μ.1) ↔
      ∀ μ₁ : Θ, ∀ ε > 0, ∃ δ > 0, ∀ μ₂ : Θ, dψ μ₁.1 μ₂.1 ≤ δ →
        ∀ n : ℕ, 1 ≤ n → dist (T n μ₁.1) (T n μ₂.1) ≤ ε := by
  let _ : TopologicalSpace Θ := MeasureTheory.psiWeakOnSetTopology ψ Θ
  refine ⟨fun heq μ₁ ε hε ↦ ?_, fun h μ₁ ↦ ?_⟩
  · have h_at := (Metric.equicontinuousAt_iff_right.mp (heq μ₁)) (ε / 2) (half_pos hε)
    rw [Filter.eventually_iff, hdψ.mem_nhds_iff] at h_at
    obtain ⟨δ, hδ, hδ_le⟩ := h_at
    exact ⟨δ / 2, half_pos hδ, fun μ₂ hle n hn ↦
      (hδ_le μ₂ (hle.trans_lt (half_lt_self hδ)) ⟨n, hn⟩).le.trans (half_lt_self hε).le⟩
  · rw [Metric.equicontinuousAt_iff_right]; intro ε hε
    obtain ⟨δ, hδ, hδ_le⟩ := h μ₁ (ε / 2) (half_pos hε)
    rw [Filter.eventually_iff, hdψ.mem_nhds_iff]
    exact ⟨δ, hδ, fun μ₂ hlt ⟨n, hn⟩ ↦ (hδ_le μ₂ hlt.le n hn).trans_lt (half_lt_self hε)⟩

/-- Equicontinuity with respect to `psiWeakOnSetTopology ψ Θ` implies `ψ`-robustness of the i.i.d.
plug-in estimator `(plugInEst T n)`. -/
theorem isPsiRobust_of_equicontinuous_psiWeak {E Γ : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Γ] [SeparableSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ : Set (ProbabilityMeasure E)} (hΘ : Θ ⊆ MeasureTheory.psiProbSet ψ)
    (hemp : ∀ n, 1 ≤ n → empiricalProbSet E n ⊆ Θ)
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    {T : ℕ → ProbabilityMeasure E → Γ}
    (heq : @Equicontinuous {k : ℕ // 1 ≤ k} Θ Γ (MeasureTheory.psiWeakOnSetTopology ψ Θ)
      inferInstance (fun n (μ : Θ) ↦ T n.1 μ.1)) :
    IsPsiRobust ψ dΘ infinitePiProba T Θ := by
  let _ : TopologicalSpace Θ := MeasureTheory.psiWeakOnSetTopology ψ Θ
  have hdψ : @Topology.MetrizesTopology Θ (MeasureTheory.psiWeakOnSetTopology ψ Θ)
      (fun μ ν : Θ ↦ MeasureTheory.psiWeakDist prohorovDist ψ μ.1 ν.1) :=
    metrizes_psiWeakOnSetTopology_psiWeakDist metrizesTopology_prohorovDist hψ hψ1 hΘ
  have hT_acont : ProbabilityTheory.IsAsymptoticallyContinuous
      (fun μ ν : Θ ↦ MeasureTheory.psiWeakDist prohorovDist ψ μ.1 ν.1) dist
      (fun n (μ : Θ) ↦ T n μ.1) := by
    rw [ProbabilityTheory.isAsymptoticallyContinuous_iff]; intro μ₁
    rw [ProbabilityTheory.isAsymptoticallyContinuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_le⟩ := (equicontinuous_psiWeakOnSet_iff_metric hdψ T).mp heq μ₁ ε hε
    exact ⟨δ, hδ, 1, le_rfl, fun μ₂ hle n hn ↦ hδ_le μ₂ hle n hn⟩
  have ht_cont : ∀ (n : ℕ) (hn : 1 ≤ n), Continuous (plugInEstFin T hn) := fun n hn ↦ by
    let g : (Fin n → E) → Θ := fun x ↦
      ⟨empProbMeasureFin hn x, hemp n hn (empProbMeasureFin_mem_empiricalProbSet hn x)⟩
    have hg_cont : @Continuous (Fin n → E) Θ inferInstance
        (MeasureTheory.psiWeakOnSetTopology ψ Θ) g := by
      rw [MeasureTheory.psiWeakOnSetTopology_eq_induced hΘ]
      let _ : TopologicalSpace (MeasureTheory.psiProbSet ψ) := MeasureTheory.psiWeakTopology ψ
      exact continuous_induced_rng.2 (continuous_empProbMeasureFin_psiWeak hψ hn)
    have hcomp : plugInEstFin T hn = (fun μ : Θ ↦ T n μ.1) ∘ g := by ext x; simp [g]
    rw [hcomp]; exact (heq.continuous ⟨n, hn⟩).comp hg_cont
  intro Θ₀ hΘ₀ hloc
  exact plugIn_iid_qualitatively_robust hψ hψ1 hΘ hemp hdΘ hdψ hT_acont ht_cont hΘ₀ hloc

/-- `ψ`-robustness of a weakly consistent i.i.d. plug-in estimator implies `ψ`-weak continuity of
its limit functional `T₀` on `Θ`. -/
theorem continuous_psiWeak_of_isPsiRobust {E Γ : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Γ] [SeparableSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ : Set (ProbabilityMeasure E)} (hΘ : Θ ⊆ MeasureTheory.psiProbSet ψ)
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    {T : ℕ → ProbabilityMeasure E → Γ}
    (hT_meas : ∀ n, 1 ≤ n → Measurable (plugInEst T n))
    (hrob : IsPsiRobust ψ dΘ infinitePiProba T Θ) {T₀ : Θ → Γ}
    (hconv : ∀ μ : Θ, ∀ η > 0, Tendsto (fun n ↦
      (infinitePiProba μ.1 : Measure (ℕ → E)) {x | η ≤ dist (plugInEst T n x) (T₀ μ)})
      atTop (𝓝 0)) :
    @Continuous Θ Γ (MeasureTheory.psiWeakOnSetTopology ψ Θ) inferInstance T₀ := by
  let _ : TopologicalSpace Θ := MeasureTheory.psiWeakOnSetTopology ψ Θ
  have _ : FirstCountableTopology Θ :=
    (metrizes_psiWeakOnSetTopology_psiWeakDist metrizesTopology_prohorovDist hψ hψ1
      hΘ).firstCountableTopology
  refine SeqContinuous.continuous fun μs μ hlim ↦ ?_
  let νs : ℕ → MeasureTheory.psiProbSet ψ := fun k ↦ ⟨(μs k).1, hΘ (μs k).2⟩
  let ν : MeasureTheory.psiProbSet ψ := ⟨μ.1, hΘ μ.2⟩
  have hν_lim : Tendsto νs atTop (@nhds (MeasureTheory.psiProbSet ψ)
      (MeasureTheory.psiWeakTopology ψ) ν) := by
    let _ : TopologicalSpace (MeasureTheory.psiProbSet ψ) := MeasureTheory.psiWeakTopology ψ
    rwa [MeasureTheory.psiWeakOnSetTopology_eq_induced hΘ, nhds_induced, tendsto_comap_iff] at hlim
  let Θ₀ : Set (ProbabilityMeasure E) := {μ.1} ∪ Set.range (fun k ↦ (μs k).1)
  have hΘ₀_sub : Θ₀ ⊆ Θ := by rintro ρ (rfl | ⟨k, rfl⟩); exacts [μ.2, (μs k).2]
  have hΘ₀_unif :=
    MeasureTheory.isUniformlyPsiIntegrating_insert_range_of_tendsto_psiWeak hψ hψ1 hν_lim
  have hrob_Θ₀ := hrob Θ₀ hΘ₀_sub hΘ₀_unif.isLocallyUniformlyPsiIntegrating
  let T₀' : Θ₀ → Γ := fun ρ ↦ T₀ ⟨ρ.1, hΘ₀_sub ρ.2⟩
  have hT₀'_cont : Continuous T₀' :=
    (plugIn_iid_converse_continuous hdΘ metrizesTopology_prohorovDist hT_meas hΘ₀_sub
      ((isQualitativelyRobust_iff_asymptotic_and_finiteSample.mp hrob_Θ₀).1)
      fun ρ η hη ↦ hconv ⟨ρ.1, hΘ₀_sub ρ.2⟩ η hη).1
  have h_weak :=
    ((MeasureTheory.tendsto_nhds_psiWeakTopology_iff_tendsto_and_integral_psi hψ hψ1).mp hν_lim).1
  have h_comp := hT₀'_cont.continuousAt.tendsto.comp
    (tendsto_subtype_rng.mpr h_weak : Tendsto (fun k ↦ (⟨(μs k).1, Or.inr ⟨k, rfl⟩⟩ : Θ₀))
      atTop (𝓝 (⟨μ.1, Or.inl rfl⟩ : Θ₀)))
  simpa only [Function.comp_def, T₀', Subtype.coe_eta] using h_comp

/-- When `T_n = T` is constant and weakly consistent for `T` on `Θ`,
`(plugInEst (fun _ ↦ T) n)` is `ψ`-robust on `Θ` iff `T` is `ψ`-weakly continuous on `Θ`. -/
theorem isPsiRobust_const_iff_continuous_psiWeak {E Γ : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Γ] [SeparableSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ : Set (ProbabilityMeasure E)} (hΘ : Θ ⊆ MeasureTheory.psiProbSet ψ)
    (hemp : ∀ n, 1 ≤ n → empiricalProbSet E n ⊆ Θ)
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    {T : ProbabilityMeasure E → Γ}
    (hT_meas : ∀ n, 1 ≤ n → Measurable (plugInEst (fun _ ↦ T) n))
    (hconv : ∀ μ : Θ, ∀ η > 0, Tendsto (fun n ↦
      (infinitePiProba μ.1 : Measure (ℕ → E))
        {x | η ≤ dist (plugInEst (fun _ ↦ T) n x) (T μ.1)}) atTop (𝓝 0)) :
    IsPsiRobust ψ dΘ infinitePiProba (fun _ ↦ T) Θ ↔
      @Continuous Θ Γ (MeasureTheory.psiWeakOnSetTopology ψ Θ) inferInstance
        (fun μ : Θ ↦ T μ.1) := by
  refine ⟨fun hrob ↦ continuous_psiWeak_of_isPsiRobust hψ hψ1 hΘ hdΘ hT_meas hrob hconv,
    fun hcont ↦ isPsiRobust_of_equicontinuous_psiWeak hψ hψ1 hΘ hemp hdΘ ?_⟩
  let _ : TopologicalSpace Θ := MeasureTheory.psiWeakOnSetTopology ψ Θ
  intro μ₁; rw [Metric.equicontinuousAt_iff_right]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (hcont.continuousAt.tendsto) ε hε)] with μ₂ hμ₂ _
  rwa [dist_comm]

end PsiWeakPlugInCriterion

/-! ### 3. Shared Metrization Restriction and Tail-Spike Convergence Helpers -/

section SharedHelpers

/-- Restricting a metrizing distance `d` on `Θ` to a subset `S ⊆ Θ` metrizes the subtype
topology on `S`. -/
theorem metrizes_subset_of_metrizes {E : Type*} [TopologicalSpace E] {Θ S : Set E}
    {d : E → E → ℝ} (hd : Topology.MetrizesTopology (fun x y : Θ ↦ d x.1 y.1)) (hsub : S ⊆ Θ) :
    Topology.MetrizesTopology (fun x y : S ↦ d x.1 y.1) := by
  have h1 : Metric.IsMetricFun (fun x y : S ↦ d x.1 y.1) :=
    Metric.isMetricFun_iff.mpr
      ⟨fun x y ↦ hd.isMetricFun.nonneg ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩,
       fun x ↦ hd.isMetricFun.self ⟨x.1, hsub x.2⟩,
       fun x y h ↦ Subtype.ext (congrArg (Subtype.val : Θ → E)
         (hd.isMetricFun.eq_of_eq_zero (x := (⟨x.1, hsub x.2⟩ : Θ))
           (y := (⟨y.1, hsub y.2⟩ : Θ)) h)),
       fun x y ↦ hd.isMetricFun.comm ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩,
       fun x y z ↦ hd.isMetricFun.triangle ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ ⟨z.1, hsub z.2⟩⟩
  refine Topology.metrizesTopology_iff.mpr ⟨h1, fun x s ↦ ?_⟩
  have heq : (nhds x) = Filter.comap (Set.inclusion hsub) (nhds (Set.inclusion hsub x)) := by
    rw [nhds_subtype, nhds_subtype, Filter.comap_comap]; rfl
  rw [heq, Filter.mem_comap]
  exact ⟨fun ⟨t, ht, hts⟩ ↦ let ⟨ε, hε, hball⟩ := hd.mem_nhds_iff.mp ht
      ⟨ε, hε, fun y hy ↦ hts (hball (Set.inclusion hsub y) hy)⟩,
    fun ⟨ε, hε, hball⟩ ↦ ⟨{z : Θ | d x.1 z.1 < ε}, hd.mem_nhds_iff.mpr ⟨ε, hε, fun _ h ↦ h⟩,
      fun y hy ↦ hball y hy⟩⟩

/-- A distance metrizing `psiWeakTopology ψ` on `psiProbSet ψ` restricts to a metric
metrizing `psiWeakOnSetTopology ψ Θ` on any subset `Θ ⊆ psiProbSet ψ`. -/
theorem metrizesTopology_psiWeakOnSet_of_metrizes {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {ψ : E → ℝ} {Θ : Set (ProbabilityMeasure E)}
    (hΘ : Θ ⊆ MeasureTheory.psiProbSet ψ)
    {d : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hd : @Topology.MetrizesTopology (MeasureTheory.psiProbSet ψ)
      (MeasureTheory.psiWeakTopology ψ) (fun μ ν ↦ d μ.1 ν.1)) :
    @Topology.MetrizesTopology Θ (MeasureTheory.psiWeakOnSetTopology ψ Θ)
      (fun μ ν : Θ ↦ d μ.1 ν.1) := by
  let _ : TopologicalSpace (MeasureTheory.psiProbSet ψ) := MeasureTheory.psiWeakTopology ψ
  rw [MeasureTheory.psiWeakOnSetTopology_eq_induced hΘ]
  refine @Topology.metrizesTopology_iff Θ
      (TopologicalSpace.induced (Set.inclusion hΘ) (MeasureTheory.psiWeakTopology ψ))
      (fun μ ν : Θ ↦ d μ.1 ν.1) |>.mpr
    ⟨Metric.isMetricFun_iff.mpr
      ⟨fun μ ν ↦ hd.isMetricFun.nonneg ⟨μ.1, hΘ μ.2⟩ ⟨ν.1, hΘ ν.2⟩,
       fun μ ↦ hd.isMetricFun.self ⟨μ.1, hΘ μ.2⟩,
       fun μ ν h ↦ Subtype.ext (congrArg
         (Subtype.val : MeasureTheory.psiProbSet ψ → ProbabilityMeasure E)
         (hd.isMetricFun.eq_of_eq_zero (x := ⟨μ.1, hΘ μ.2⟩) (y := ⟨ν.1, hΘ ν.2⟩) h)),
       fun μ ν ↦ hd.isMetricFun.comm ⟨μ.1, hΘ μ.2⟩ ⟨ν.1, hΘ ν.2⟩,
       fun μ ν κ ↦ hd.isMetricFun.triangle ⟨μ.1, hΘ μ.2⟩ ⟨ν.1, hΘ ν.2⟩ ⟨κ.1, hΘ κ.2⟩⟩,
     fun μ s ↦ ?_⟩
  rw [nhds_induced, Filter.mem_comap]
  exact ⟨fun ⟨t, ht, hts⟩ ↦ let ⟨ε, hε, hεt⟩ := hd.mem_nhds_iff.mp ht
      ⟨ε, hε, fun ν hν ↦ hts (hεt _ hν)⟩,
    fun ⟨ε, hε, hsub⟩ ↦ ⟨{ρ : MeasureTheory.psiProbSet ψ | d μ.1 ρ.1 < ε},
      hd.mem_nhds_iff.mpr ⟨ε, hε, fun _ h ↦ h⟩, fun ν hν ↦ hsub ν hν⟩⟩

/-- For `0 ≤ q < p`, the tail-spike sequence `tailSpikeProbSeq p n` converges to `diracProba 0`
in `compactSupportProbSet ℝ` equipped with `psiWeakOnSetTopology (psiPow q)`. -/
theorem tendsto_tailSpikeProbSeq_psiWeakOnSet {p q : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q) (hqp : q < p) :
    let _ : TopologicalSpace (MeasureTheory.compactSupportProbSet ℝ) :=
      MeasureTheory.psiWeakOnSetTopology (MeasureTheory.psiPow q)
        (MeasureTheory.compactSupportProbSet ℝ)
    Tendsto (fun n : ℕ ↦ (⟨MeasureTheory.tailSpikeProbSeq p n,
        MeasureTheory.tailSpikeSet_subset_compactSupportProbSet p (by simp)⟩ :
          MeasureTheory.compactSupportProbSet ℝ))
      atTop (𝓝 ⟨MeasureTheory.diracProba 0,
        MeasureTheory.diracProba_mem_compactSupportProbSet 0⟩) := by
  let _ : TopologicalSpace (MeasureTheory.compactSupportProbSet ℝ) :=
    MeasureTheory.psiWeakOnSetTopology (MeasureTheory.psiPow q)
      (MeasureTheory.compactSupportProbSet ℝ)
  let Θ₀ : Set (ProbabilityMeasure ℝ) := MeasureTheory.tailSpikeSet p
  have hΘ₀_psi : Θ₀ ⊆ MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) q) :=
    (MeasureTheory.tailSpikeSet_subset_compactSupportProbSet p).trans
      (MeasureTheory.compactSupportProbSet_subset_psiProbSet (MeasureTheory.continuous_psiPow q))
  have hΘ₀_loc :
      MeasureTheory.IsLocallyUniformlyPsiIntegrating (MeasureTheory.psiPow (E := ℝ) q) Θ₀ :=
    (MeasureTheory.isUniformlyPsiIntegrating_psiPow_tailSpikeSet hp hq0
      hqp).isLocallyUniformlyPsiIntegrating
  have hlim_sub : Tendsto (fun n : ℕ ↦ (⟨MeasureTheory.tailSpikeProbSeq p n,
        by simp [Θ₀]⟩ : Θ₀)) atTop
      (@nhds Θ₀ instTopologicalSpaceSubtype ⟨MeasureTheory.diracProba 0, by simp [Θ₀]⟩) :=
    tendsto_subtype_rng.mpr (MeasureTheory.tendsto_tailSpikeProbSeq_weak p)
  have h1 := (MeasureTheory.tendsto_nhds_subtype_iff_tendsto_nhds_psiWeakTopology
    (MeasureTheory.continuous_psiPow (E := ℝ) q) (MeasureTheory.psiPow_ge_one (E := ℝ) hq0)
    hΘ₀_psi hΘ₀_loc).mp hlim_sub
  let _ : TopologicalSpace (MeasureTheory.psiProbSet (MeasureTheory.psiPow (E := ℝ) q)) :=
    MeasureTheory.psiWeakTopology (MeasureTheory.psiPow (E := ℝ) q)
  have hcomp_psi := MeasureTheory.compactSupportProbSet_subset_psiProbSet
    (MeasureTheory.continuous_psiPow (E := ℝ) q)
  rw [MeasureTheory.psiWeakOnSetTopology_eq_induced hcomp_psi, nhds_induced, tendsto_comap_iff]
  exact h1

end SharedHelpers

end Papers.arxiv_1406_7711
