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
public import PaperLib.MeasureTheory.Measure.VagueCompactness
public import PaperLib.Probability.Ergodic.WeakDependence
public import PaperLib.Statistics.TimeSeries.Mixing

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.UrysohnsLemma

/-!
# Strong Mixing Plug-In Robustness in Nonparametric Models

This module formalizes the strongly mixing (`α`-mixing) plug-in estimator robustness theory of
Subsection 3.1.2 (Theorem 3.6, `main.tex` L512–568) of Henryk Zähle, *"A definition of qualitative
robustness for general point estimators, and examples"* (`arXiv:1406.7711v1`):

1. **Coordinate strong (`α`-)mixing on `ℕ → E`** (`main.tex` L513–517, Eq. (14) at L523–525):
   `coordPastSigma`, `coordFutureSigma`, `coordAlphaMixingCoeff`, the universal Bradley `1 / 4`
   bound `coordAlphaMixingCoeff_le_quarter`, `IsCoordStronglyMixing`,
   `infinitePiProba_isCoordStronglyMixing`, `HasIdenticalCoordMarginals`, and
   `IsLocallyUniformlyCoordMixing`.
2. **Countable `C_c(E, ℝ)` vague metric** (`main.tex` L533–536):
   `vagueProbDist` and `exists_vagueProbDist_metrizesTopology`, showing that on any locally compact
   Polish Borel space `E` there exists a sequence in `C_c(E, ℝ)` whose weighted difference series
   metrizes the weak topology on `ProbabilityMeasure E`.
3. **Rio–Davydov sample-mean variance/Chebyshev bound and Cesàro decay** (`main.tex` L548–565):
   `abs_covariance_coord_le`, `strongMixing_sample_mean_meas_ge_le`, and
   `cesaro_coordAlphaMixingCoeff_le_of_isLocallyUniformlyCoordMixing`.
4. **Theorem 3.6 for strongly mixing observations** (`main.tex` L519–530):
   `plugIn_strongMixing_asymptotic_robust`, `plugIn_strongMixing_finite_sample_robust`,
   `plugIn_strongMixing_finite_sample_robust_of_continuousOn`,
   `plugIn_strongMixing_qualitatively_robust`, and `plugIn_strongMixing_converse_continuous`.

## Main declarations

- `coordPastSigma`, `coordFutureSigma`, `coordAlphaMixingCoeff`,
  `coordAlphaMixingCoeff_le_quarter`, `IsCoordStronglyMixing`,
  `infinitePiProba_isCoordStronglyMixing`, `HasIdenticalCoordMarginals`,
  `IsLocallyUniformlyCoordMixing`.
- `vagueProbDist`, `exists_vagueProbDist_metrizesTopology`.
- `abs_covariance_coord_le`, `strongMixing_sample_mean_meas_ge_le`,
  `cesaro_coordAlphaMixingCoeff_le_of_isLocallyUniformlyCoordMixing`.
- `plugIn_strongMixing_asymptotic_robust`, `plugIn_strongMixing_finite_sample_robust`,
  `plugIn_strongMixing_finite_sample_robust_of_continuousOn`,
  `plugIn_strongMixing_qualitatively_robust`, `plugIn_strongMixing_converse_continuous`.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v1`):
- `main.tex` L513–517: `coordPastSigma`, `coordFutureSigma`, `coordAlphaMixingCoeff`,
  `IsCoordStronglyMixing`, `HasIdenticalCoordMarginals`.
- Theorem 3.6 (L519–530, Eq. (14)):
  `IsLocallyUniformlyCoordMixing`, `plugIn_strongMixing_asymptotic_robust`,
  `plugIn_strongMixing_finite_sample_robust`, `plugIn_strongMixing_qualitatively_robust`,
  `plugIn_strongMixing_converse_continuous`.
- `main.tex` L533–536: `vagueProbDist`, `exists_vagueProbDist_metrizesTopology`.
- `main.tex` L548–565: `abs_covariance_coord_le`, `strongMixing_sample_mean_meas_ge_le`,
  `cesaro_coordAlphaMixingCoeff_le_of_isLocallyUniformlyCoordMixing`.

## Formalization Notes

- Statement of Theorem 3.6(i) (`main.tex` L522–526): the opening sentence fixes a subset
  `Θ₀ ⊂ Θ` satisfying local uniform strong mixing (Eq. (14)), and the concluding sentence then
  quantifies over "every locally uniformly `ψ`-integrating set `Θ₀ ⊂ Θ`", shadowing the symbol
  `Θ₀`. Reading both conditions as applying to the same subset `Θ₀ ⊆ Θ` (requiring both
  `IsLocallyUniformlyCoordMixing dΘ P Θ₀` and `MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀`)
  yields the intended sound statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology ProbabilityTheory BoundedContinuousFunction CompactlySupported

namespace Papers.arxiv_1406_7711

/-! ### 1. Coordinate Strong (`α`-)Mixing on `ℕ → E` -/

section CoordMixing

/-- Past coordinate σ-algebra `σ(x ↦ x i : i ≤ k)` on `ℕ → E`. -/
@[instance_reducible]
def coordPastSigma (E : Type*) [MeasurableSpace E] (k : ℕ) : MeasurableSpace (ℕ → E) :=
  ⨆ (i : ℕ) (_ : i ≤ k), MeasurableSpace.comap (fun x : ℕ → E ↦ x i) inferInstance

/-- Definitional expansion of `coordPastSigma`. -/
lemma coordPastSigma_def (E : Type*) [MeasurableSpace E] (k : ℕ) :
    coordPastSigma E k =
      ⨆ (i : ℕ) (_ : i ≤ k), MeasurableSpace.comap (fun x : ℕ → E ↦ x i) inferInstance := by rfl

/-- Future coordinate σ-algebra `σ(x ↦ x j : m ≤ j)` on `ℕ → E`. -/
@[instance_reducible]
def coordFutureSigma (E : Type*) [MeasurableSpace E] (m : ℕ) : MeasurableSpace (ℕ → E) :=
  ⨆ (j : ℕ) (_ : m ≤ j), MeasurableSpace.comap (fun x : ℕ → E ↦ x j) inferInstance

/-- Definitional expansion of `coordFutureSigma`. -/
lemma coordFutureSigma_def (E : Type*) [MeasurableSpace E] (m : ℕ) :
    coordFutureSigma E m =
      ⨆ (j : ℕ) (_ : m ≤ j), MeasurableSpace.comap (fun x : ℕ → E ↦ x j) inferInstance := by rfl

/-- `coordPastSigma E k` is contained in the product σ-algebra on `ℕ → E`. -/
lemma coordPastSigma_le (E : Type*) [mE : MeasurableSpace E] (k : ℕ) :
    coordPastSigma E k ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

/-- `coordFutureSigma E m` is contained in the product σ-algebra on `ℕ → E`. -/
lemma coordFutureSigma_le (E : Type*) [mE : MeasurableSpace E] (m : ℕ) :
    coordFutureSigma E m ≤ MeasurableSpace.pi :=
  iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

/-- `coordPastSigma E` is monotone in `k`. -/
lemma coordPastSigma_mono (E : Type*) [MeasurableSpace E] : Monotone (coordPastSigma E) :=
  fun _ _ hk ↦ iSup₂_le fun i hi ↦ le_iSup₂_of_le i (hi.trans hk) le_rfl

/-- `coordFutureSigma E` is antitone in `m`. -/
lemma coordFutureSigma_anti (E : Type*) [MeasurableSpace E] : Antitone (coordFutureSigma E) :=
  fun _ _ hm ↦ iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hm.trans hj) le_rfl

/-- Coordinate strong (`α`-)mixing coefficient of a path probability measure `P` at lag `r`:
`sup_{k, A ∈ coordPastSigma E k, B ∈ coordFutureSigma E (k + r)} |P(A ∩ B) - P(A) P(B)|`. -/
def coordAlphaMixingCoeff {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) (r : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (k : ℕ) (A B : Set (ℕ → E)),
    MeasurableSet[coordPastSigma E k] A ∧
      MeasurableSet[coordFutureSigma E (k + r)] B ∧
      d = |(P : Measure (ℕ → E)).real (A ∩ B) -
        (P : Measure (ℕ → E)).real A * (P : Measure (ℕ → E)).real B|}

/-- Definitional expansion of `coordAlphaMixingCoeff`. -/
lemma coordAlphaMixingCoeff_def {E : Type*} [MeasurableSpace E] :
    coordAlphaMixingCoeff (E := E) = fun (P : ProbabilityMeasure (ℕ → E)) (r : ℕ) ↦
      sSup {d : ℝ | ∃ (k : ℕ) (A B : Set (ℕ → E)),
        MeasurableSet[coordPastSigma E k] A ∧
          MeasurableSet[coordFutureSigma E (k + r)] B ∧
          d = |(P : Measure (ℕ → E)).real (A ∩ B) -
            (P : Measure (ℕ → E)).real A * (P : Measure (ℕ → E)).real B|} := by rfl

/-- Evaluation of `coordAlphaMixingCoeff`. -/
@[simp, grind =]
lemma coordAlphaMixingCoeff_apply {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) (r : ℕ) :
    coordAlphaMixingCoeff P r =
      sSup {d : ℝ | ∃ (k : ℕ) (A B : Set (ℕ → E)),
        MeasurableSet[coordPastSigma E k] A ∧
          MeasurableSet[coordFutureSigma E (k + r)] B ∧
          d = |(P : Measure (ℕ → E)).real (A ∩ B) -
            (P : Measure (ℕ → E)).real A * (P : Measure (ℕ → E)).real B|} := by rfl

private lemma coordAlphaMixingCoeff_nonempty {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) (r : ℕ) :
    {d : ℝ | ∃ (k : ℕ) (A B : Set (ℕ → E)),
      MeasurableSet[coordPastSigma E k] A ∧
        MeasurableSet[coordFutureSigma E (k + r)] B ∧
        d = |(P : Measure (ℕ → E)).real (A ∩ B) -
          (P : Measure (ℕ → E)).real A * (P : Measure (ℕ → E)).real B|}.Nonempty :=
  ⟨0, 0, ∅, ∅, @MeasurableSet.empty _ (coordPastSigma E 0),
    @MeasurableSet.empty _ (coordFutureSigma E (0 + r)), by simp⟩

private lemma coordAlphaMixingCoeff_bddAbove {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) (r : ℕ) :
    BddAbove {d : ℝ | ∃ (k : ℕ) (A B : Set (ℕ → E)),
      MeasurableSet[coordPastSigma E k] A ∧
        MeasurableSet[coordFutureSigma E (k + r)] B ∧
        d = |(P : Measure (ℕ → E)).real (A ∩ B) -
          (P : Measure (ℕ → E)).real A * (P : Measure (ℕ → E)).real B|} := by
  refine ⟨1 / 4, ?_⟩
  rintro d ⟨k, A, B, hA, hB, rfl⟩
  exact (ProbabilityTheory.le_alphaMixing (μ := (P : Measure (ℕ → E))) hA hB).trans
    (ProbabilityTheory.alphaMixing_le_quarter (coordPastSigma_le E k))

/-- Nonnegativity of `coordAlphaMixingCoeff P r`. -/
lemma coordAlphaMixingCoeff_nonneg {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) (r : ℕ) : 0 ≤ coordAlphaMixingCoeff P r :=
  le_csSup (coordAlphaMixingCoeff_bddAbove P r)
    ⟨0, ∅, ∅, @MeasurableSet.empty _ (coordPastSigma E 0),
      @MeasurableSet.empty _ (coordFutureSigma E (0 + r)), by simp⟩

/-- Pointwise bound on coordinate-separated event dependence by `coordAlphaMixingCoeff P r`. -/
lemma abs_measureReal_inter_sub_mul_le_coordAlphaMixingCoeff {E : Type*} [MeasurableSpace E]
    {P : ProbabilityMeasure (ℕ → E)} {k r : ℕ} {A B : Set (ℕ → E)}
    (hA : MeasurableSet[coordPastSigma E k] A) (hB : MeasurableSet[coordFutureSigma E (k + r)] B) :
    |(P : Measure (ℕ → E)).real (A ∩ B) -
        (P : Measure (ℕ → E)).real A * (P : Measure (ℕ → E)).real B| ≤
      coordAlphaMixingCoeff P r :=
  le_csSup (coordAlphaMixingCoeff_bddAbove P r) ⟨k, A, B, hA, hB, rfl⟩

/-- Least-upper-bound characterization of `coordAlphaMixingCoeff P r ≤ c`. -/
lemma coordAlphaMixingCoeff_le_iff {E : Type*} [MeasurableSpace E]
    {P : ProbabilityMeasure (ℕ → E)} {r : ℕ} {c : ℝ} :
    coordAlphaMixingCoeff P r ≤ c ↔
      ∀ (k : ℕ) (A B : Set (ℕ → E)),
        MeasurableSet[coordPastSigma E k] A → MeasurableSet[coordFutureSigma E (k + r)] B →
          |(P : Measure (ℕ → E)).real (A ∩ B) -
            (P : Measure (ℕ → E)).real A * (P : Measure (ℕ → E)).real B| ≤ c := by
  rw [coordAlphaMixingCoeff_apply,
    csSup_le_iff (coordAlphaMixingCoeff_bddAbove P r) (coordAlphaMixingCoeff_nonempty P r)]
  exact ⟨fun h k A B hA hB ↦ h _ ⟨k, A, B, hA, hB, rfl⟩,
    fun h _ ⟨k, A, B, hA, hB, hd⟩ ↦ hd ▸ h k A B hA hB⟩

/-- Coordinate strong mixing coefficients `coordAlphaMixingCoeff P` are antitone in the lag `r`.
-/
theorem coordAlphaMixingCoeff_antitone {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) : Antitone (coordAlphaMixingCoeff P) :=
  fun _ _ hr ↦ coordAlphaMixingCoeff_le_iff.mpr fun k _ _ hA hB ↦
    abs_measureReal_inter_sub_mul_le_coordAlphaMixingCoeff hA
      (coordFutureSigma_anti E (Nat.add_le_add_left hr k) _ hB)

/-- **Bradley universal bound**: `coordAlphaMixingCoeff P r ≤ 1 / 4` for every probability measure
`P` on `ℕ → E` and every lag `r : ℕ`. -/
theorem coordAlphaMixingCoeff_le_quarter {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) (r : ℕ) : coordAlphaMixingCoeff P r ≤ 1 / 4 :=
  coordAlphaMixingCoeff_le_iff.mpr fun k _ _ hA hB ↦
    (ProbabilityTheory.le_alphaMixing (μ := (P : Measure (ℕ → E))) hA hB).trans
      (ProbabilityTheory.alphaMixing_le_quarter (coordPastSigma_le E k))

/-- A probability measure `P` on `ℕ → E` is *coordinate strongly (`α`-)mixing* if
`coordAlphaMixingCoeff P r → 0` as `r → ∞`. -/
def IsCoordStronglyMixing {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) : Prop :=
  Tendsto (coordAlphaMixingCoeff P) atTop (𝓝 0)

/-- Definitional expansion of `IsCoordStronglyMixing`. -/
lemma isCoordStronglyMixing_def {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) :
    IsCoordStronglyMixing P = Tendsto (coordAlphaMixingCoeff P) atTop (𝓝 0) := by rfl

/-- Characterization of `IsCoordStronglyMixing`. -/
@[simp, grind =]
lemma isCoordStronglyMixing_iff {E : Type*} [MeasurableSpace E]
    {P : ProbabilityMeasure (ℕ → E)} :
    IsCoordStronglyMixing P ↔ Tendsto (coordAlphaMixingCoeff P) atTop (𝓝 0) := by rfl

/-- For the i.i.d. product law `infinitePiProba μ`, all coordinate strong mixing coefficients of
lag `r ≥ 1` vanish identically. -/
theorem coordAlphaMixingCoeff_infinitePiProba_eq_zero {E : Type*} [MeasurableSpace E]
    (μ : ProbabilityMeasure E) {r : ℕ} (hr : 1 ≤ r) :
    coordAlphaMixingCoeff (infinitePiProba μ) r = 0 := by
  refine le_antisymm (coordAlphaMixingCoeff_le_iff.mpr fun k A B hA hB ↦ ?_)
    (coordAlphaMixingCoeff_nonneg (infinitePiProba μ) r)
  have hdisj : Disjoint (Iic k) (Ici (k + r)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [mem_Iic, mem_Ici] at h1 h2; omega
  have hind : ProbabilityTheory.Indep (coordPastSigma E k) (coordFutureSigma E (k + r))
      (infinitePiProba μ : Measure (ℕ → E)) := by
    rw [coordPastSigma_def, coordFutureSigma_def, infinitePiProba_toMeasure]
    have hpi := ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (y : E) ↦ y)
      (P := fun _ : ℕ ↦ (μ : Measure E)) (fun _ ↦ measurable_id)
    simpa only [mem_Iic, mem_Ici] using ProbabilityTheory.indep_iSup_of_disjoint
      (fun i ↦ (measurable_pi_apply i).comap_le) hpi.iIndep hdisj
  have hmul : (infinitePiProba μ : Measure (ℕ → E)) (A ∩ B) =
      (infinitePiProba μ : Measure (ℕ → E)) A * (infinitePiProba μ : Measure (ℕ → E)) B :=
    (hind.indepSet_of_measurableSet hA hB).measure_inter_eq_mul
  rw [Measure.real, Measure.real, Measure.real, hmul, ENNReal.toReal_mul, sub_self, abs_zero]

/-- Every i.i.d. product law `infinitePiProba μ` is coordinate strongly mixing. -/
theorem infinitePiProba_isCoordStronglyMixing {E : Type*} [MeasurableSpace E]
    (μ : ProbabilityMeasure E) : IsCoordStronglyMixing (infinitePiProba μ) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hr ↦
    coordAlphaMixingCoeff_infinitePiProba_eq_zero μ hr

/-- A family `P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)` has *identical coordinate
marginals* on `Θ` if every coordinate projection `x ↦ x i` has law `μ` under `P μ` for all
`μ ∈ Θ`. -/
def HasIdenticalCoordMarginals {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E))
    (Θ : Set (ProbabilityMeasure E)) : Prop :=
  ∀ μ ∈ Θ, ∀ i : ℕ, (P μ).map (fun x : ℕ → E ↦ x i) = μ

/-- Definitional expansion of `HasIdenticalCoordMarginals`. -/
lemma hasIdenticalCoordMarginals_def {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E))
    (Θ : Set (ProbabilityMeasure E)) :
    HasIdenticalCoordMarginals P Θ =
      (∀ μ ∈ Θ, ∀ i : ℕ, (P μ).map (fun x : ℕ → E ↦ x i) = μ) := by rfl

/-- Characterization of `HasIdenticalCoordMarginals`. -/
@[simp, grind =]
lemma hasIdenticalCoordMarginals_iff {E : Type*} [MeasurableSpace E]
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {Θ : Set (ProbabilityMeasure E)} :
    HasIdenticalCoordMarginals P Θ ↔
      ∀ μ ∈ Θ, ∀ i : ℕ, (P μ).map (fun x : ℕ → E ↦ x i) = μ := by rfl

/-- The i.i.d. product family `infinitePiProba` has identical coordinate marginals on any set `Θ`.
-/
theorem infinitePiProba_hasIdenticalCoordMarginals {E : Type*} [MeasurableSpace E]
    (Θ : Set (ProbabilityMeasure E)) :
    HasIdenticalCoordMarginals (infinitePiProba (E := E)) Θ :=
  fun μ _ i ↦ infinitePiProba_map_eval μ i

/-- A family `P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)` is *locally uniformly
coordinate strongly mixing* on `Θ₀` with respect to `dΘ` (`main.tex` L523–525) if around each
`μ₁ ∈ Θ₀` the coordinate mixing coefficients `coordAlphaMixingCoeff (P μ₂) n` vanish as `n → ∞`
uniformly on small `dΘ`-balls in `Θ₀`. -/
def IsLocallyUniformlyCoordMixing {E : Type*} [MeasurableSpace E]
    (dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ)
    (P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E))
    (Θ₀ : Set (ProbabilityMeasure E)) : Prop :=
  ∀ μ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ μ₂ ∈ Θ₀, dΘ μ₁ μ₂ ≤ δ → ∀ n, n₀ ≤ n → coordAlphaMixingCoeff (P μ₂) n ≤ ε

/-- Definitional expansion of `IsLocallyUniformlyCoordMixing`. -/
lemma isLocallyUniformlyCoordMixing_def {E : Type*} [MeasurableSpace E]
    (dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ)
    (P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E))
    (Θ₀ : Set (ProbabilityMeasure E)) :
    IsLocallyUniformlyCoordMixing dΘ P Θ₀ =
      (∀ μ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ μ₂ ∈ Θ₀, dΘ μ₁ μ₂ ≤ δ → ∀ n, n₀ ≤ n → coordAlphaMixingCoeff (P μ₂) n ≤ ε) := by rfl

/-- Characterization of `IsLocallyUniformlyCoordMixing`. -/
@[simp, grind =]
lemma isLocallyUniformlyCoordMixing_iff {E : Type*} [MeasurableSpace E]
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {Θ₀ : Set (ProbabilityMeasure E)} :
    IsLocallyUniformlyCoordMixing dΘ P Θ₀ ↔
      ∀ μ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ μ₂ ∈ Θ₀, dΘ μ₁ μ₂ ≤ δ → ∀ n, n₀ ≤ n → coordAlphaMixingCoeff (P μ₂) n ≤ ε := by rfl

/-- The i.i.d. product family `infinitePiProba` is locally uniformly coordinate strongly mixing
on every `Θ₀` for every distance `dΘ`. -/
theorem infinitePiProba_isLocallyUniformlyCoordMixing {E : Type*} [MeasurableSpace E]
    (dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ)
    (Θ₀ : Set (ProbabilityMeasure E)) :
    IsLocallyUniformlyCoordMixing dΘ (infinitePiProba (E := E)) Θ₀ := fun _ _ _ hε ↦
  ⟨1, one_pos, 1, le_rfl, fun μ₂ _ _ _ hn ↦
    (coordAlphaMixingCoeff_infinitePiProba_eq_zero μ₂ hn).symm ▸ hε.le⟩

end CoordMixing

/-! ### 2. Countable `C_c(E, ℝ)` Vague Metric Metrizing Weak Convergence -/

section VagueMetric

/-- Vague distance on `ProbabilityMeasure E` induced by a countable test sequence
`f : ℕ → C_c(E, ℝ)`:
`d_vag(μ, ν) = ∑' k : ℕ, 2⁻¹ ^ (k + 1) * min 1 |∫ f_k dμ - ∫ f_k dν|`. -/
def vagueProbDist {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : ℕ → C_c(E, ℝ)) (μ ν : ProbabilityMeasure E) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) *
    min 1 |∫ y, f k y ∂(μ : Measure E) - ∫ y, f k y ∂(ν : Measure E)|

/-- Definitional expansion of `vagueProbDist`. -/
lemma vagueProbDist_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : ℕ → C_c(E, ℝ)) :
    vagueProbDist f = fun (μ ν : ProbabilityMeasure E) ↦
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) *
        min 1 |∫ y, f k y ∂(μ : Measure E) - ∫ y, f k y ∂(ν : Measure E)| := by rfl

/-- Evaluation of `vagueProbDist`. -/
@[simp, grind =]
lemma vagueProbDist_apply {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : ℕ → C_c(E, ℝ)) (μ ν : ProbabilityMeasure E) :
    vagueProbDist f μ ν =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) *
        min 1 |∫ y, f k y ∂(μ : Measure E) - ∫ y, f k y ∂(ν : Measure E)| := by rfl

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) := by
  have h : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) = fun k : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k :=
    funext fun k ↦ by ring
  exact h ▸ (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma tsum_half_pow_succ : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)) = 1 := by
  have h : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) = fun k : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k :=
    funext fun k ↦ by ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

private lemma vagueProbDist_summable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : ℕ → C_c(E, ℝ)) (μ ν : ProbabilityMeasure E) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) *
      min 1 |∫ y, f k y ∂(μ : Measure E) - ∫ y, f k y ∂(ν : Measure E)| :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _)))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) summable_half_pow_succ

/-- Nonnegativity of `vagueProbDist`. -/
lemma vagueProbDist_nonneg {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : ℕ → C_c(E, ℝ)) (μ ν : ProbabilityMeasure E) : 0 ≤ vagueProbDist f μ ν :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))

/-- Universal upper bound `vagueProbDist f μ ν ≤ 1`. -/
lemma vagueProbDist_le_one {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : ℕ → C_c(E, ℝ)) (μ ν : ProbabilityMeasure E) : vagueProbDist f μ ν ≤ 1 :=
  ((vagueProbDist_summable f μ ν).tsum_le_tsum
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left 1 _))
    summable_half_pow_succ).trans_eq tsum_half_pow_succ

/-- Self-distance vanishes for `vagueProbDist`. -/
lemma vagueProbDist_self {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : ℕ → C_c(E, ℝ)) (μ : ProbabilityMeasure E) : vagueProbDist f μ μ = 0 := by simp

/-- Symmetry of `vagueProbDist`. -/
lemma vagueProbDist_comm {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : ℕ → C_c(E, ℝ)) (μ ν : ProbabilityMeasure E) :
    vagueProbDist f μ ν = vagueProbDist f ν μ := by
  simp only [vagueProbDist_apply, abs_sub_comm]

private lemma min_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (x + y) ≤ min 1 x + min 1 y := by
  rcases le_total 1 x with hx1 | hx1
  · exact (min_le_left _ _).trans
      (le_add_of_le_of_nonneg (le_min le_rfl hx1) (le_min zero_le_one hy))
  · rcases le_total 1 y with hy1 | hy1
    · exact (min_le_left _ _).trans
        (le_add_of_nonneg_of_le (le_min zero_le_one hx) (le_min le_rfl hy1))
    · rw [min_eq_right hx1, min_eq_right hy1]; exact min_le_right _ _

/-- Triangle inequality for `vagueProbDist`. -/
lemma vagueProbDist_triangle {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : ℕ → C_c(E, ℝ)) (μ ν κ : ProbabilityMeasure E) :
    vagueProbDist f μ κ ≤ vagueProbDist f μ ν + vagueProbDist f ν κ := by
  simp only [vagueProbDist_apply]
  rw [← (vagueProbDist_summable f μ ν).tsum_add (vagueProbDist_summable f ν κ)]
  refine (vagueProbDist_summable f μ κ).tsum_le_tsum (fun k ↦ ?_)
    ((vagueProbDist_summable f μ ν).add (vagueProbDist_summable f ν κ))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((min_le_min_left 1 (abs_sub_le _ _ _)).trans (min_one_add_le (abs_nonneg _) (abs_nonneg _)))
    (by positivity)

private lemma abs_integral_sub_le_of_uniform {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (π : ProbabilityMeasure E) {g h : C_c(E, ℝ)} {c : ℝ}
    (hc : ∀ x : E, |g x - h x| ≤ c) :
    |∫ y, g y ∂(π : Measure E) - ∫ y, h y ∂(π : Measure E)| ≤ c := by
  rw [← integral_sub g.integrable h.integrable]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ y, |g y - h y| ∂(π : Measure E)
      ≤ ∫ _y, c ∂(π : Measure E) :=
        integral_mono (g.integrable.sub h.integrable).abs (integrable_const _) hc
    _ = c := by simp

private lemma vagueProbDist_tail_lt {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (D : ℕ → C_c(E, ℝ)) (μ ν : ProbabilityMeasure E) {K : ℕ} {c : ℝ}
    (hK : (2 : ℝ)⁻¹ ^ K < c) :
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + K + 1) *
      min 1 |∫ y, D (k + K) y ∂(μ : Measure E) - ∫ y, D (k + K) y ∂(ν : Measure E)| < c := by
  have heq : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + K + 1)) =
      fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ K * (2 : ℝ)⁻¹ ^ (k + 1) := funext fun k ↦ by ring
  have hsumm : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + K + 1) :=
    heq ▸ summable_half_pow_succ.mul_left _
  have hle := ((vagueProbDist_summable D μ ν).comp_injective (add_left_injective K)).tsum_le_tsum
    (fun k ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) hsumm
  have hval : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + K + 1) = (2 : ℝ)⁻¹ ^ K := by
    rw [heq, tsum_mul_left, tsum_half_pow_succ, mul_one]
  exact hle.trans_lt (hval ▸ hK)

private lemma isMetricFun_vagueProbDist_of_dense {E : Type*} [MetricSpace E] [CompleteSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (D : ℕ → C_c(E, ℝ))
    (hD : ∀ f : C_c(E, ℝ), ∃ K : Set E, IsCompact K ∧ tsupport (f : E → ℝ) ⊆ K ∧
      ∀ ε > 0, ∃ k : ℕ, tsupport (D k : E → ℝ) ⊆ K ∧ ∀ x : E, |f x - D k x| ≤ ε) :
    Metric.IsMetricFun (vagueProbDist D) := by
  refine Metric.isMetricFun_iff.mpr ⟨vagueProbDist_nonneg D, vagueProbDist_self D, ?_,
    vagueProbDist_comm D, vagueProbDist_triangle D⟩
  intro μ ν h0
  have hint : ∀ k : ℕ, ∫ y, D k y ∂(μ : Measure E) = ∫ y, D k y ∂(ν : Measure E) := fun k ↦ by
    have hterm0 : (2 : ℝ)⁻¹ ^ (k + 1) *
        min 1 |∫ y, D k y ∂(μ : Measure E) - ∫ y, D k y ∂(ν : Measure E)| = 0 := le_antisymm
      (((vagueProbDist_summable D μ ν).le_tsum k fun _ _ ↦
        mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))).trans h0.le)
      (mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _)))
    have hk := (mul_eq_zero.mp hterm0).resolve_left (by positivity)
    rcases min_eq_iff.mp hk with ⟨_, hle⟩ | ⟨habs, _⟩
    · linarith
    · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  have hD_approx : ∀ g : C_c(E, ℝ),
      ∫ y, g y ∂(μ : Measure E) = ∫ y, g y ∂(ν : Measure E) := fun g ↦
    eq_of_forall_dist_le fun ε hε ↦ by
      obtain ⟨_, _, _, hg⟩ := hD g; obtain ⟨k, _, hk⟩ := hg (ε / 2) (half_pos hε)
      rw [Real.dist_eq]
      calc |∫ y, g y ∂(μ : Measure E) - ∫ y, g y ∂(ν : Measure E)|
          ≤ |∫ y, g y ∂(μ : Measure E) - ∫ y, D k y ∂(μ : Measure E)| +
              |∫ y, D k y ∂(ν : Measure E) - ∫ y, g y ∂(ν : Measure E)| := by
            rw [hint k]; exact abs_sub_le _ _ _
        _ ≤ ε / 2 + ε / 2 := by
            rw [abs_sub_comm (∫ y, D k y ∂(ν : Measure E))]
            exact add_le_add (abs_integral_sub_le_of_uniform μ hk)
              (abs_integral_sub_le_of_uniform ν hk)
        _ = ε := add_halves ε
  have : (μ : Measure E).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μ : Measure E)
  have : (ν : Measure E).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (ν : Measure E)
  exact ProbabilityMeasure.toMeasure_injective
    (Measure.ext_of_integral_eq_on_compactlySupported hD_approx)

private lemma prohorovDist_to_vagueProbDist_of_dense {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (D : ℕ → C_c(E, ℝ)) (μ : ProbabilityMeasure E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ν : ProbabilityMeasure E, prohorovDist μ ν < δ → vagueProbDist D μ ν < ε := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hcont : ∀ k : ℕ, ∃ δ > 0, ∀ ν : ProbabilityMeasure E, prohorovDist μ ν < δ →
      |∫ y, D k y ∂(μ : Measure E) - ∫ y, D k y ∂(ν : Measure E)| < ε / 2 := fun k ↦ by
    have hc := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (D k).toBoundedContinuousFunction
    have hball := hc.continuousAt.tendsto (Metric.ball_mem_nhds
      (∫ y, (D k).toBoundedContinuousFunction y ∂(μ : Measure E)) (half_pos hε))
    have hnhds : {ν : ProbabilityMeasure E |
        |∫ y, D k y ∂(μ : Measure E) - ∫ y, D k y ∂(ν : Measure E)| < ε / 2} ∈ 𝓝 μ := by
      filter_upwards [hball] with ν hν
      simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hν
    exact (metrizesTopology_prohorovDist (Γ := E)).mem_nhds_iff.mp hnhds
  choose δs hδs_pos hδs_bound using hcont
  let δ : ℝ :=
    Finset.inf' (Finset.range (K + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ δs
  refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδs_pos k, fun ν hν ↦ ?_⟩
  rw [vagueProbDist_apply, ← (vagueProbDist_summable D μ ν).sum_add_tsum_nat_add K]
  have hhead : ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) *
      min 1 |∫ y, D k y ∂(μ : Measure E) - ∫ y, D k y ∂(ν : Measure E)| ≤ ε / 2 := by
    have hsum_le : ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) *
          min 1 |∫ y, D k y ∂(μ : Measure E) - ∫ y, D k y ∂(ν : Measure E)| ≤
        ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * (ε / 2) :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        (hδs_bound k ν (hν.trans_le (Finset.inf'_le δs (Finset.mem_range.mpr
          ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self K)))))).le) (by positivity)
    rw [← Finset.sum_mul] at hsum_le
    have hsum_one : ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := by
      rw [← tsum_half_pow_succ]
      exact summable_half_pow_succ.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
    exact hsum_le.trans (mul_le_of_le_one_left (half_pos hε).le hsum_one)
  linarith [vagueProbDist_tail_lt D μ ν hK]

private lemma vagueProbDist_to_prohorovDist_of_dense {E : Type*} [MetricSpace E] [CompleteSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (D : ℕ → C_c(E, ℝ))
    (hD : ∀ f : C_c(E, ℝ), ∃ K : Set E, IsCompact K ∧ tsupport (f : E → ℝ) ⊆ K ∧
      ∀ ε > 0, ∃ k : ℕ, tsupport (D k : E → ℝ) ⊆ K ∧ ∀ x : E, |f x - D k x| ≤ ε)
    (μ : ProbabilityMeasure E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ν : ProbabilityMeasure E, vagueProbDist D μ ν < δ → prohorovDist μ ν < ε := by
  by_contra! hbad
  choose ν hν_d hν_proh using fun m : ℕ ↦ hbad ((m + 1 : ℝ)⁻¹) (by positivity)
  have hDk_lim : ∀ k : ℕ, Tendsto (fun m : ℕ ↦ ∫ y, D k y ∂(ν m : Measure E)) atTop
      (𝓝 (∫ y, D k y ∂(μ : Measure E))) := fun k ↦ by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt
      (mul_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1)) (lt_min zero_lt_one hη))
    refine ⟨M, fun m hm ↦ ?_⟩
    have hle_tsum : (2 : ℝ)⁻¹ ^ (k + 1) *
        min 1 |∫ y, D k y ∂(μ : Measure E) - ∫ y, D k y ∂(ν m : Measure E)| ≤
        vagueProbDist D μ (ν m) := (vagueProbDist_summable D μ (ν m)).le_tsum k fun _ _ ↦
      mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))
    have hlt_pow : (2 : ℝ)⁻¹ ^ (k + 1) *
        min 1 |∫ y, D k y ∂(μ : Measure E) - ∫ y, D k y ∂(ν m : Measure E)| <
        (2 : ℝ)⁻¹ ^ (k + 1) * min 1 η := by
      refine (hle_tsum.trans_lt (hν_d m)).trans_le ?_
      have hm1 : ((m : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact hm1.trans (by simpa [one_div] using hM.le)
    have hmin_lt := lt_of_mul_lt_mul_left hlt_pow (by positivity)
    have hle_one : |∫ y, D k y ∂(μ : Measure E) - ∫ y, D k y ∂(ν m : Measure E)| ≤ 1 := by
      by_contra h1
      linarith [min_eq_left (not_le.mp h1).le ▸ hmin_lt.trans_le (min_le_left 1 η)]
    rw [min_eq_right hle_one] at hmin_lt
    rw [Real.dist_eq, abs_sub_comm]
    exact hmin_lt.trans_le (min_le_right 1 η)
  have hg_lim : ∀ g : C_c(E, ℝ), Tendsto (fun m : ℕ ↦ ∫ y, g y ∂(ν m : Measure E)) atTop
      (𝓝 (∫ y, g y ∂(μ : Measure E))) := fun g ↦ by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨_, _, _, hg⟩ := hD g; obtain ⟨k, _, hk⟩ := hg (η / 3) (by positivity)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hDk_lim k) (η / 3) (by positivity)
    refine ⟨M, fun m hm ↦ ?_⟩
    have hmid : |∫ y, D k y ∂(ν m : Measure E) - ∫ y, D k y ∂(μ : Measure E)| < η / 3 := by
      simpa [Real.dist_eq] using hM m hm
    rw [Real.dist_eq]
    have h1 := abs_sub_le (∫ y, g y ∂(ν m : Measure E))
      (∫ y, D k y ∂(ν m : Measure E)) (∫ y, g y ∂(μ : Measure E))
    have h2 := abs_sub_le (∫ y, D k y ∂(ν m : Measure E))
      (∫ y, D k y ∂(μ : Measure E)) (∫ y, g y ∂(μ : Measure E))
    rw [abs_sub_comm (∫ y, D k y ∂(μ : Measure E))] at h2
    linarith [abs_integral_sub_le_of_uniform (ν m) hk, abs_integral_sub_le_of_uniform μ hk]
  have hweak : Tendsto ν atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro h
    rw [Metric.tendsto_atTop]
    intro η hη
    let η₁ : ℝ := η / (6 * (‖h‖ + 1))
    have hη₁ : 0 < η₁ := by positivity
    obtain ⟨K, hK, hK_compl⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le (S := {(μ : Measure E)})).mp
        isTightMeasureSet_singleton (ENNReal.ofReal η₁) (ENNReal.ofReal_pos.mpr hη₁)
    obtain ⟨χ₀, hχ1, hχ2, _, hχ4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      hK isOpen_univ (subset_univ K)
    let χ : C_c(E, ℝ) := ⟨χ₀, hasCompactSupport_def.mpr hχ2⟩
    let χh : C_c(E, ℝ) :=
      ⟨⟨fun y ↦ χ y * h y, χ.continuous.mul h.continuous⟩, χ.hasCompactSupport.mul_right⟩
    have hχ_one : 1 - ∫ y, χ y ∂(μ : Measure E) ≤ η₁ := by
      have hsub_ind : ∀ y, 1 - χ y ≤ Kᶜ.indicator (1 : E → ℝ) y := fun y ↦ by
        by_cases hy : y ∈ K
        · have hcy : χ y = 1 := hχ1 hy
          simp [hy, hcy]
        · simp only [mem_compl_iff, hy, not_false_eq_true, indicator_of_mem, Pi.one_apply,
            tsub_le_iff_right, le_add_iff_nonneg_right]
          exact (hχ4 y).1
      have h1_int : 1 - ∫ y, χ y ∂(μ : Measure E) = ∫ y, (1 - χ y) ∂(μ : Measure E) := by
        rw [integral_sub (integrable_const _) χ.integrable, integral_const]; simp
      have hle_ind : ∫ y, (1 - χ y) ∂(μ : Measure E) ≤
          ∫ y, Kᶜ.indicator (1 : E → ℝ) y ∂(μ : Measure E) :=
        integral_mono ((integrable_const _).sub χ.integrable)
          ((integrable_const (1 : ℝ)).indicator hK.isClosed.measurableSet.compl) hsub_ind
      rw [integral_indicator_one hK.isClosed.measurableSet.compl] at hle_ind
      have hK_real : (μ : Measure E).real Kᶜ ≤ η₁ := by
        simpa [Measure.real, ENNReal.toReal_ofReal hη₁.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_compl (μ : Measure E) rfl)
      exact h1_int ▸ hle_ind.trans hK_real
    have htrunc_err : ∀ π : ProbabilityMeasure E,
        |∫ y, h y ∂(π : Measure E) - ∫ y, χh y ∂(π : Measure E)| ≤
          ‖h‖ * (1 - ∫ y, χ y ∂(π : Measure E)) := fun π ↦ by
      rw [← integral_sub (h.integrable (π : Measure E)) χh.integrable]
      refine abs_integral_le_integral_abs.trans ?_
      have hpt : ∀ y : E, |(h - χh) y| ≤ ‖h‖ * (1 - χ y) := fun y ↦ by
        have hsub_pt : (h - χh) y = (1 - χ y) * h y := by
          change h y - χ y * h y = (1 - χ y) * h y; ring
        have hchi_le : 0 ≤ 1 - χ y := sub_nonneg.mpr (hχ4 y).2
        rw [hsub_pt, abs_mul, abs_of_nonneg hchi_le]
        have hy : |h y| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm y
        exact (mul_le_mul_of_nonneg_left hy hchi_le).trans_eq (mul_comm _ _)
      calc ∫ y, |(h - χh) y| ∂(π : Measure E)
          ≤ ∫ y, ‖h‖ * (1 - χ y) ∂(π : Measure E) :=
            integral_mono ((h.integrable (π : Measure E)).sub χh.integrable).abs
              (((integrable_const _).sub χ.integrable).const_mul _) hpt
        _ = ‖h‖ * (1 - ∫ y, χ y ∂(π : Measure E)) := by
            rw [integral_const_mul, integral_sub (integrable_const _) χ.integrable, integral_const]
            simp
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (hg_lim χ) η₁ hη₁
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp (hg_lim χh) (η / 3) (by positivity)
    refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
    have hχ_m : 1 - ∫ y, χ y ∂(ν m : Measure E) ≤ 2 * η₁ := by
      have h1 : |∫ y, χ y ∂(ν m : Measure E) - ∫ y, χ y ∂(μ : Measure E)| < η₁ := by
        simpa [Real.dist_eq] using hM₁ m ((le_max_left M₁ M₂).trans hm)
      rw [abs_lt] at h1; linarith
    have hχh_m : |∫ y, χh y ∂(ν m : Measure E) - ∫ y, χh y ∂(μ : Measure E)| < η / 3 := by
      simpa [Real.dist_eq] using hM₂ m ((le_max_right M₁ M₂).trans hm)
    have hdiv_le : ‖h‖ / (‖h‖ + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
    have h_err_m : ‖h‖ * (1 - ∫ y, χ y ∂(ν m : Measure E)) ≤ η / 3 :=
      (mul_le_mul_of_nonneg_left hχ_m (norm_nonneg h)).trans
        ((show ‖h‖ * (2 * η₁) = (‖h‖ / (‖h‖ + 1)) * (η / 3) by simp only [η₁]; field_simp; ring) ▸
          mul_le_of_le_one_left (by positivity) hdiv_le)
    have h_err_μ : ‖h‖ * (1 - ∫ y, χ y ∂(μ : Measure E)) ≤ η / 6 :=
      (mul_le_mul_of_nonneg_left hχ_one (norm_nonneg h)).trans
        ((show ‖h‖ * η₁ = (‖h‖ / (‖h‖ + 1)) * (η / 6) by simp only [η₁]; field_simp) ▸
          mul_le_of_le_one_left (by positivity) hdiv_le)
    rw [Real.dist_eq]
    have htri1 := abs_sub_le (∫ y, h y ∂(ν m : Measure E)) (∫ y, χh y ∂(ν m : Measure E))
      (∫ y, h y ∂(μ : Measure E))
    have htri2 := abs_sub_le (∫ y, χh y ∂(ν m : Measure E)) (∫ y, χh y ∂(μ : Measure E))
      (∫ y, h y ∂(μ : Measure E))
    rw [abs_sub_comm (∫ y, χh y ∂(μ : Measure E))] at htri2
    linarith [htrunc_err (ν m), htrunc_err μ]
  obtain ⟨m, hm⟩ := (eventually_atTop.mp
    ((metrizesTopology_prohorovDist (Γ := E)).tendsto_iff.mp hweak ε hε))
  exact (hν_proh m).not_gt (hm m le_rfl)

/-- On a locally compact Polish Borel space `E`, there exists a countable family `f : ℕ → C_c(E, ℝ)`
whose vague distance `vagueProbDist f` metrizes the weak topology on `ProbabilityMeasure E`. -/
theorem exists_vagueProbDist_metrizesTopology {E : Type*} [MetricSpace E] [CompleteSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    ∃ f : ℕ → C_c(E, ℝ), Topology.MetrizesTopology (vagueProbDist f) := by
  obtain ⟨D, hD⟩ := MeasureTheory.exists_countable_dense_compactlySupported (α := E)
  have heqv : Metric.AreEquivalentMetrics (prohorovDist (Γ := E)) (vagueProbDist D) := by
    rw [Metric.areEquivalentMetrics_iff]
    exact fun μ ↦
      ⟨fun ε hε ↦ prohorovDist_to_vagueProbDist_of_dense D μ hε,
       fun ε hε ↦ vagueProbDist_to_prohorovDist_of_dense D hD μ hε⟩
  exact ⟨D, (metrizesTopology_prohorovDist (Γ := E)).of_areEquivalentMetrics
    (isMetricFun_vagueProbDist_of_dense D hD) heqv⟩

end VagueMetric

/-! ### 3. Rio–Davydov Sample-Mean Covariance Bound and Cesàro Decay -/

section StrongMixingCovariance

private lemma pastSigmaAt_le_coordPastSigma {E : Type*} [MeasurableSpace E] {f : E → ℝ}
    (hf : Measurable f) (k : ℕ) :
    ProbabilityTheory.pastSigmaAt (fun i (x : ℕ → E) ↦ f (x i)) k ≤ coordPastSigma E k := by
  rw [ProbabilityTheory.pastSigmaAt_def]
  exact iSup₂_le fun i hi ↦ (hf.comp ((comap_measurable (fun x : ℕ → E ↦ x i)).mono
    (le_iSup₂_of_le i hi le_rfl) le_rfl)).comap_le

private lemma futureSigmaAt_le_coordFutureSigma {E : Type*} [MeasurableSpace E] {f : E → ℝ}
    (hf : Measurable f) (m : ℕ) :
    ProbabilityTheory.futureSigmaAt (fun i (x : ℕ → E) ↦ f (x i)) m ≤ coordFutureSigma E m := by
  rw [ProbabilityTheory.futureSigmaAt_def]
  exact iSup₂_le fun j hj ↦ (hf.comp ((comap_measurable (fun x : ℕ → E ↦ x j)).mono
    (le_iSup₂_of_le j hj le_rfl) le_rfl)).comap_le

private lemma rosenblattAlphaCoeff_le_coordAlphaMixingCoeff {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) {f : E → ℝ} (hf : Measurable f) (r : ℕ) :
    ProbabilityTheory.rosenblattAlphaCoeff (fun i (x : ℕ → E) ↦ f (x i))
      (P : Measure (ℕ → E)) r ≤ coordAlphaMixingCoeff P r :=
  ProbabilityTheory.rosenblattAlphaCoeff_le_iff.mpr fun k _ _ hA hB ↦
    abs_measureReal_inter_sub_mul_le_coordAlphaMixingCoeff
      (pastSigmaAt_le_coordPastSigma hf k _ hA)
      (futureSigmaAt_le_coordFutureSigma hf (k + r) _ hB)

private lemma nonneg_of_abs_le_proba {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) {f : E → ℝ} {B : ℝ} (hfB : ∀ y, |f y| ≤ B) : 0 ≤ B := by
  by_contra hlt
  have h1 : (P : Measure (ℕ → E)) Set.univ = 1 := measure_univ
  let _ : IsEmpty (ℕ → E) :=
    ⟨fun x ↦ (abs_nonneg (f (x 0))).not_gt ((hfB (x 0)).trans_lt (not_le.mp hlt))⟩
  rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1; exact zero_ne_one h1

/-- **Davydov–Rio coordinate covariance bound**: if `f : E → ℝ` is measurable and bounded by
`|f y| ≤ B` everywhere, then for `i ≤ j` the coordinate covariance satisfies
`|cov[x ↦ f (x i), x ↦ f (x j); P]| ≤ 4 * B ^ 2 * coordAlphaMixingCoeff P (j - i)`. -/
theorem abs_covariance_coord_le {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) {f : E → ℝ} (hf : Measurable f) {B : ℝ}
    (hfB : ∀ y, |f y| ≤ B) {i j : ℕ} (hij : i ≤ j) :
    |cov[fun x : ℕ → E ↦ f (x i), fun x : ℕ → E ↦ f (x j); (P : Measure (ℕ → E))]| ≤
      4 * B ^ 2 * coordAlphaMixingCoeff P (j - i) := by
  have hB0 : 0 ≤ B := nonneg_of_abs_le_proba P hfB
  rcases eq_or_lt_of_le hB0 with rfl | hBpos
  · have hf0 : ∀ y, f y = 0 := fun y ↦ abs_nonpos_iff.mp (hfB y)
    simp [hf0]
  · let Xf : ℕ → (ℕ → E) → ℝ := fun k x ↦ f (x k)
    have hXf : ∀ k, Measurable (Xf k) := fun k ↦ hf.comp (measurable_pi_apply k)
    let Y : (ℕ → E) → ℝ := fun x ↦ B⁻¹ * f (x i)
    let Z : (ℕ → E) → ℝ := fun x ↦ B⁻¹ * f (x j)
    have hYm : Measurable[ProbabilityTheory.pastSigmaAt Xf i] Y :=
      ((comap_measurable (Xf i)).mono (by
        rw [ProbabilityTheory.pastSigmaAt_def]
        exact le_iSup₂_of_le i le_rfl le_rfl) le_rfl).const_mul _
    have hZm : Measurable[ProbabilityTheory.futureSigmaAt Xf (i + (j - i))] Z := by
      rw [Nat.add_sub_of_le hij]
      exact ((comap_measurable (Xf j)).mono (by
        rw [ProbabilityTheory.futureSigmaAt_def]
        exact le_iSup₂_of_le j le_rfl le_rfl) le_rfl).const_mul _
    have hYb : ∀ x, |Y x| ≤ 1 := fun x ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hBpos)]
      exact (mul_le_mul_of_nonneg_left (hfB (x i)) (inv_pos.mpr hBpos).le).trans_eq
        (inv_mul_cancel₀ hBpos.ne')
    have hZb : ∀ x, |Z x| ≤ 1 := fun x ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hBpos)]
      exact (mul_le_mul_of_nonneg_left (hfB (x j)) (inv_pos.mpr hBpos).le).trans_eq
        (inv_mul_cancel₀ hBpos.ne')
    have hcov_YZ := (ProbabilityTheory.abs_covariance_le_four_mul_rosenblattAlphaCoeff
      (P := (P : Measure (ℕ → E))) hXf hYm hZm hYb hZb).trans
      (mul_le_mul_of_nonneg_left (rosenblattAlphaCoeff_le_coordAlphaMixingCoeff P hf (j - i))
        (by norm_num))
    have hXi_eq : (fun x : ℕ → E ↦ f (x i)) = fun x ↦ B * Y x :=
      funext fun x ↦ by simp [Y, mul_inv_cancel_left₀ hBpos.ne']
    have hXj_eq : (fun x : ℕ → E ↦ f (x j)) = fun x ↦ B * Z x :=
      funext fun x ↦ by simp [Z, mul_inv_cancel_left₀ hBpos.ne']
    rw [hXi_eq, hXj_eq, ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_right, abs_mul, abs_mul, abs_of_pos hBpos]
    calc B * (B * |cov[Y, Z; (P : Measure (ℕ → E))]|)
        = B ^ 2 * |cov[Y, Z; (P : Measure (ℕ → E))]| := by ring
      _ ≤ B ^ 2 * (4 * coordAlphaMixingCoeff P (j - i)) :=
          mul_le_mul_of_nonneg_left hcov_YZ (sq_nonneg B)
      _ = 4 * B ^ 2 * coordAlphaMixingCoeff P (j - i) := by ring

/-- **Strong-mixing sample-mean Chebyshev tail bound** (`main.tex` L548): for any bounded
measurable `f : E → ℝ` (`|f y| ≤ B`) and any `P` with identical coordinate marginals `μ`,
`(P {x | τ ≤ |∫ f d(m̂_n x) - ∫ f dμ|}) ≤ (8 B² / τ²) * (n⁻¹ ∑_{r=1}^n α_{r-1}(P))`. -/
theorem strongMixing_sample_mean_meas_ge_le {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) (μ : ProbabilityMeasure E)
    (hmarg : ∀ i : ℕ, P.map (fun x : ℕ → E ↦ x i) = μ)
    {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ y, |f y| ≤ B)
    {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    (P : Measure (ℕ → E))
      {x : ℕ → E | τ ≤ |∫ y, f y ∂(empProbMeasure n x : Measure E) - ∫ y, f y ∂(μ : Measure E)|} ≤
        ENNReal.ofReal ((8 * B ^ 2 / τ ^ 2) *
          ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1))) := by
  have hB0 : 0 ≤ B := nonneg_of_abs_le_proba P hfB
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Y : Fin n → (ℕ → E) → ℝ := fun i x ↦ f (x i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hf.comp (measurable_pi_apply (i : ℕ))
  have hY_mem : ∀ i, MemLp (Y i) 2 (P : Measure (ℕ → E)) := fun i ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable B (.of_forall fun x ↦ by
      simpa [Y, Real.norm_eq_abs] using hfB (x i))
  have hY_mean : ∀ i : Fin n, ∫ x, Y i x ∂(P : Measure (ℕ → E)) = ∫ y, f y ∂(μ : Measure E) :=
    fun i ↦ by
      have hmap : (P : Measure (ℕ → E)).map (fun x : ℕ → E ↦ x (i : ℕ)) = (μ : Measure E) := by
        simpa [ProbabilityMeasure.toMeasure_map] using congrArg Subtype.val (hmarg i)
      calc ∫ x, Y i x ∂(P : Measure (ℕ → E))
          = ∫ y, f y ∂((P : Measure (ℕ → E)).map fun x ↦ x (i : ℕ)) :=
            (integral_map (measurable_pi_apply (i : ℕ)).aemeasurable
              (hmap.symm ▸ hf.aestronglyMeasurable)).symm
        _ = ∫ y, f y ∂(μ : Measure E) := by rw [hmap]
  let Z : (ℕ → E) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i x
  have hZ_eq : ∀ x, ∫ y, f y ∂(empProbMeasure n x : Measure E) = Z x := fun x ↦
    integral_empProbMeasure hn x hf.stronglyMeasurable
  have hZ_mem : MemLp Z 2 (P : Measure (ℕ → E)) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hY_mem i).const_mul (n : ℝ)⁻¹
  have hZ_mean : ∫ x, Z x ∂(P : Measure (ℕ → E)) = ∫ y, f y ∂(μ : Measure E) := by
    simp only [Z]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ (hY_mem i).integrable one_le_two]
    simp_rw [hY_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn_pos.ne' _
  have hcov_pair : ∀ i j : Fin n, |cov[Y i, Y j; (P : Measure (ℕ → E))]| ≤
      (if i ≤ j then 4 * B ^ 2 * coordAlphaMixingCoeff P (j.1 - i.1) else 0) +
      (if j ≤ i then 4 * B ^ 2 * coordAlphaMixingCoeff P (i.1 - j.1) else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.le, ↓reduceIte, not_le.mpr hij, add_zero]
      exact abs_covariance_coord_le P hf hfB hij.le
    · simp only [le_refl, ↓reduceIte, tsub_self]
      have h0 := abs_covariance_coord_le P hf hfB (le_refl (i : ℕ))
      rw [tsub_self] at h0
      have hnn : 0 ≤ 4 * B ^ 2 * coordAlphaMixingCoeff P 0 :=
        mul_nonneg (by positivity) (coordAlphaMixingCoeff_nonneg P 0)
      change |cov[fun x : ℕ → E ↦ f (x i), fun x : ℕ → E ↦ f (x i); (P : Measure (ℕ → E))]| ≤ _
      linarith
    · simp only [not_le.mpr hji, ↓reduceIte, hji.le, zero_add]
      rw [ProbabilityTheory.covariance_comm]; exact abs_covariance_coord_le P hf hfB hji.le
  have hslice : ∀ i : Fin n,
      ∑ j : Fin n, (if i ≤ j then coordAlphaMixingCoeff P (j.1 - i.1) else 0) ≤
        ∑ r ∈ Finset.range n, coordAlphaMixingCoeff P r := fun i ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_injOn (fun j : Fin n ↦ j.1 - i.1)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj₁ hj₂
        ext; have hj1 : i.1 ≤ j₁.1 := hj₁; have hj2 : i.1 ≤ j₂.1 := hj₂
        have heq' : j₁.1 - i.1 = j₂.1 - i.1 := heq; omega)
      (fun r hr ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le j.1 i.1) j.2))
      (fun _ _ ↦ le_rfl) (fun r _ _ ↦ coordAlphaMixingCoeff_nonneg P r)
  have hsum_range : ∑ r ∈ Finset.range n, coordAlphaMixingCoeff P r =
      ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1) :=
    Finset.sum_bij (fun r _ ↦ r + 1)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 r, Finset.mem_range.mp hr⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun s hs ↦ ⟨s - 1, Finset.mem_range.mpr (by
        have hs1 := (Finset.mem_Icc.mp hs).1; have hs2 := (Finset.mem_Icc.mp hs).2; omega),
        by have hs1 := (Finset.mem_Icc.mp hs).1; omega⟩)
      fun _ _ ↦ by simp
  have hvar_sum : Var[fun x ↦ ∑ i : Fin n, Y i x; (P : Measure (ℕ → E))] ≤
      8 * (n : ℝ) * B ^ 2 * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1) := by
    rw [ProbabilityTheory.variance_fun_sum hY_mem]
    have hpart : ∀ a : Fin n, (∑ b : Fin n,
        if a ≤ b then 4 * B ^ 2 * coordAlphaMixingCoeff P (b.1 - a.1) else 0) ≤
        4 * B ^ 2 * ∑ r ∈ Finset.range n, coordAlphaMixingCoeff P r := fun a ↦ by
      have heq : (fun b : Fin n ↦
          if a ≤ b then 4 * B ^ 2 * coordAlphaMixingCoeff P (b.1 - a.1) else 0) =
          fun b : Fin n ↦
            4 * B ^ 2 * (if a ≤ b then coordAlphaMixingCoeff P (b.1 - a.1) else 0) :=
        funext fun b ↦ by split_ifs <;> ring
      rw [heq, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hslice a) (by positivity)
    calc ∑ i : Fin n, ∑ j : Fin n, cov[Y i, Y j; (P : Measure (ℕ → E))]
        ≤ ∑ i : Fin n, ∑ j : Fin n, |cov[Y i, Y j; (P : Measure (ℕ → E))]| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            ((if i ≤ j then 4 * B ^ 2 * coordAlphaMixingCoeff P (j.1 - i.1) else 0) +
             (if j ≤ i then 4 * B ^ 2 * coordAlphaMixingCoeff P (i.1 - j.1) else 0)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcov_pair i j
      _ = (∑ i : Fin n, ∑ j : Fin n,
            if i ≤ j then 4 * B ^ 2 * coordAlphaMixingCoeff P (j.1 - i.1) else 0) +
          (∑ j : Fin n, ∑ i : Fin n,
            if j ≤ i then 4 * B ^ 2 * coordAlphaMixingCoeff P (i.1 - j.1) else 0) := by
          simp_rw [Finset.sum_add_distrib]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      _ ≤ (n : ℝ) * (4 * B ^ 2 * ∑ r ∈ Finset.range n, coordAlphaMixingCoeff P r) +
          (n : ℝ) * (4 * B ^ 2 * ∑ r ∈ Finset.range n, coordAlphaMixingCoeff P r) :=
          add_le_add
            ((Finset.sum_le_sum fun i _ ↦ hpart i).trans_eq (by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
            ((Finset.sum_le_sum fun j _ ↦ hpart j).trans_eq (by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
      _ = 8 * (n : ℝ) * B ^ 2 * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1) := by
          rw [hsum_range]; ring
  have hZ_var : Var[Z; (P : Measure (ℕ → E))] ≤
      8 * B ^ 2 * ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1)) := by
    have hZ_fn : Z = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i x := rfl
    rw [hZ_fn, ProbabilityTheory.variance_const_mul]
    calc ((n : ℝ)⁻¹) ^ 2 * Var[fun x ↦ ∑ i : Fin n, Y i x; (P : Measure (ℕ → E))]
        ≤ ((n : ℝ)⁻¹) ^ 2 *
            (8 * (n : ℝ) * B ^ 2 * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1)) :=
          mul_le_mul_of_nonneg_left hvar_sum (sq_nonneg _)
      _ = 8 * B ^ 2 * ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1)) := by
          field_simp [hn_pos.ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hZ_mem hτ
  simp_rw [hZ_eq, ← hZ_mean]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc Var[Z; (P : Measure (ℕ → E))] / τ ^ 2
      ≤ (8 * B ^ 2 * ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1))) /
          τ ^ 2 := div_le_div_of_nonneg_right hZ_var (sq_nonneg τ)
    _ = (8 * B ^ 2 / τ ^ 2) *
          ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1)) := by ring

/-- **Cesàro decay of coordinate strong mixing coefficients** (`main.tex` L554–558): if
`IsLocallyUniformlyCoordMixing dΘ P Θ₀`, then around every `μ₁ ∈ Θ₀`, the Cesàro average
`(n : ℝ)⁻¹ * (1 + ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) r)` becomes arbitrarily small
locally uniformly in `μ₂ ∈ Θ₀` for all sufficiently large `n`. -/
theorem cesaro_coordAlphaMixingCoeff_le_of_isLocallyUniformlyCoordMixing {E : Type*}
    [MeasurableSpace E] {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {Θ₀ : Set (ProbabilityMeasure E)} (hmix : IsLocallyUniformlyCoordMixing dΘ P Θ₀)
    {μ₁ : ProbabilityMeasure E} (hμ₁ : μ₁ ∈ Θ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ μ₂ ∈ Θ₀, dΘ μ₁ μ₂ ≤ δ → ∀ n, n₀ ≤ n →
      (n : ℝ)⁻¹ * (1 + ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) r) ≤ ε := by
  obtain ⟨δ, hδ, n₀', hn₀', hmix_bound⟩ := hmix μ₁ hμ₁ (ε / 2) (half_pos hε)
  let n₀ : ℕ := max n₀' (Nat.ceil ((1 + (n₀' : ℝ) / 4) / (ε / 2)) + 1)
  refine ⟨δ, hδ, n₀, hn₀'.trans (le_max_left _ _), fun μ₂ hμ₂ hle n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (hn₀'.trans (le_max_left _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsplit : ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) r =
      (∑ r ∈ (Finset.Icc 1 n).filter (· ≤ n₀'), coordAlphaMixingCoeff (P μ₂) r) +
        (∑ r ∈ (Finset.Icc 1 n).filter (fun r ↦ ¬ r ≤ n₀'), coordAlphaMixingCoeff (P μ₂) r) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (· ≤ n₀')
      (fun r ↦ coordAlphaMixingCoeff (P μ₂) r)).symm
  have hhead_le : (∑ r ∈ (Finset.Icc 1 n).filter (· ≤ n₀'), coordAlphaMixingCoeff (P μ₂) r) ≤
      (n₀' : ℝ) / 4 := by
    have hsub : (Finset.Icc 1 n).filter (· ≤ n₀') ⊆ Finset.Icc 1 n₀' := fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢; exact ⟨hr.1.1, hr.2⟩
    have hcard : ((Finset.Icc 1 n).filter (· ≤ n₀')).card ≤ n₀' :=
      (Finset.card_le_card hsub).trans (by simp)
    calc (∑ r ∈ (Finset.Icc 1 n).filter (· ≤ n₀'), coordAlphaMixingCoeff (P μ₂) r)
        ≤ ∑ _r ∈ (Finset.Icc 1 n).filter (· ≤ n₀'), (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ coordAlphaMixingCoeff_le_quarter (P μ₂) r
      _ = (((Finset.Icc 1 n).filter (· ≤ n₀')).card : ℝ) * (1 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n₀' : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = (n₀' : ℝ) / 4 := by ring
  have htail_le : (∑ r ∈ (Finset.Icc 1 n).filter (fun r ↦ ¬ r ≤ n₀'),
      coordAlphaMixingCoeff (P μ₂) r) ≤ (n : ℝ) * (ε / 2) := by
    have hcard : ((Finset.Icc 1 n).filter (fun r ↦ ¬ r ≤ n₀')).card ≤ n :=
      (Finset.card_filter_le _ _).trans (by simp)
    calc (∑ r ∈ (Finset.Icc 1 n).filter (fun r ↦ ¬ r ≤ n₀'), coordAlphaMixingCoeff (P μ₂) r)
        ≤ ∑ _r ∈ (Finset.Icc 1 n).filter (fun r ↦ ¬ r ≤ n₀'), (ε / 2) :=
          Finset.sum_le_sum fun r hr ↦
            hmix_bound μ₂ hμ₂ hle r (Nat.le_of_lt (not_le.mp (Finset.mem_filter.mp hr).2))
      _ = (((Finset.Icc 1 n).filter (fun r ↦ ¬ r ≤ n₀')).card : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (ε / 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (half_pos hε).le
  have hceil_le : (1 + (n₀' : ℝ) / 4) ≤ (n : ℝ) * (ε / 2) :=
    (div_le_iff₀ (half_pos hε)).mp ((Nat.le_ceil _).trans (by
      exact_mod_cast ((Nat.le_add_right _ 1).trans (le_max_right _ _)).trans hn))
  have hnum_le : 1 + ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) r ≤
      (n : ℝ) * (ε / 2) + (n : ℝ) * (ε / 2) := by rw [hsplit]; linarith
  calc (n : ℝ)⁻¹ * (1 + ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) r)
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (ε / 2) + (n : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hnum_le (by positivity)
    _ = ε := by field_simp [hn_pos.ne']; ring

private lemma sum_coordAlphaMixingCoeff_sub_one_le {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℕ → E)) {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P (r - 1) ≤
      1 + ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P r := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : coordAlphaMixingCoeff P (1 - 1) ≤ 1 :=
    (coordAlphaMixingCoeff_le_quarter P 0).trans (by norm_num)
  have htail : ∑ r ∈ Finset.Icc 2 n, coordAlphaMixingCoeff P (r - 1) ≤
      ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff P r :=
    Finset.sum_le_sum_of_injOn (fun r ↦ r - 1)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
        have heq' : r₁ - 1 = r₂ - 1 := heq; omega)
      (fun s hs ↦ by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
        simp only [Finset.mem_Icc] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ ↦ le_rfl) (fun r _ _ ↦ coordAlphaMixingCoeff_nonneg P r)
  rw [← hsplit]; exact add_le_add h0 htail

end StrongMixingCovariance

/-! ### 4. Theorem 3.6: Robustness of Plug-In Estimators under Strong Mixing -/

section StrongMixingRobustness

private lemma metrizesTopology_restrict_subset {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Θ₀ Θ : Set (ProbabilityMeasure E)}
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hΘ₀ : Θ₀ ⊆ Θ) (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1)) :
    Topology.MetrizesTopology (fun μ ν : Θ₀ ↦ dΘ μ.1 ν.1) := by
  let ι : Θ₀ → Θ := Set.inclusion hΘ₀
  refine Topology.metrizesTopology_iff.mpr ⟨Metric.isMetricFun_iff.mpr
    ⟨fun x y ↦ hdΘ.isMetricFun.nonneg (ι x) (ι y), fun x ↦ hdΘ.isMetricFun.self (ι x),
      fun _ _ h ↦ Set.inclusion_injective hΘ₀ (hdΘ.isMetricFun.eq_of_eq_zero h),
      fun x y ↦ hdΘ.isMetricFun.comm (ι x) (ι y),
      fun x y z ↦ hdΘ.isMetricFun.triangle (ι x) (ι y) (ι z)⟩, fun x s ↦ ?_⟩
  constructor
  · intro hs
    obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ _ _).mp hs
    obtain ⟨ε, hε, hεt⟩ := hdΘ.mem_nhds_iff.mp
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := ι x) ht)
    exact ⟨ε, hε, fun y hy ↦ hts (hεt (ι y) hy)⟩
  · rintro ⟨ε, hε, hs⟩
    have hnhds : {q : Θ | dΘ (ι x).1 q.1 < ε} ∈ 𝓝 (ι x) :=
      (hdΘ.mem_nhds_iff (x := ι x)).mpr ⟨ε, hε, fun _ hq ↦ hq⟩
    exact Filter.mem_of_superset
      ((continuous_inclusion hΘ₀).continuousAt.preimage_mem_nhds hnhds) fun y hy ↦ hs y hy

private lemma empirical_strongMixing_locally_uniform_vague_consistent {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (D : ℕ → C_c(E, ℝ))
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {Θ₀ : Set (ProbabilityMeasure E)}
    (hmarg : ∀ μ ∈ Θ₀, ∀ i : ℕ, (P μ).map (fun x : ℕ → E ↦ x i) = μ)
    (hmix : IsLocallyUniformlyCoordMixing dΘ P Θ₀)
    {μ₁ : ProbabilityMeasure E} (hμ₁ : μ₁ ∈ Θ₀) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ μ₂ ∈ Θ₀,
      dΘ μ₁ μ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (P μ₂ : Measure (ℕ → E)) {x | η ≤ vagueProbDist D (empProbMeasure n x) μ₂} ≤
          ENNReal.ofReal ε := by
  obtain ⟨k₀', hk₀'⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (2 : ℝ)⁻¹ < 1)
  let k₀ : ℕ := k₀' + 1
  have hk₀_pos : 1 ≤ k₀ := Nat.le_add_left 1 _
  have hk₀_lt : (2 : ℝ)⁻¹ ^ k₀ < η / 2 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ _)).trans_lt hk₀'
  let τ : ℝ := η / (2 * (k₀ : ℝ))
  have hτ : 0 < τ := by positivity
  let B : ℝ := 1 + Finset.sup' (Finset.range k₀)
    ⟨0, Finset.mem_range.mpr hk₀_pos⟩ fun k ↦ ‖(D k).toBoundedContinuousFunction‖
  have hD_bdd : ∀ k ∈ Finset.range k₀, ∀ y : E, |D k y| ≤ B := fun k hk y ↦ by
    have hy : |D k y| ≤ ‖(D k).toBoundedContinuousFunction‖ := by
      simpa [Real.norm_eq_abs] using (D k).toBoundedContinuousFunction.norm_coe_le_norm y
    linarith [Finset.le_sup' (fun k ↦ ‖(D k).toBoundedContinuousFunction‖) hk]
  let C : ℝ := (k₀ : ℝ) * (8 * B ^ 2 / τ ^ 2)
  have hC_pos : 0 < C := by
    have h0 : 0 ≤ Finset.sup' (Finset.range k₀) ⟨0, Finset.mem_range.mpr hk₀_pos⟩
        fun k ↦ ‖(D k).toBoundedContinuousFunction‖ :=
      (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖(D k).toBoundedContinuousFunction‖)
        (Finset.mem_range.mpr hk₀_pos))
    have hB_pos : 0 < B := by linarith
    positivity
  obtain ⟨δ, hδ, n₀, hn₀, hces⟩ :=
    cesaro_coordAlphaMixingCoeff_le_of_isLocallyUniformlyCoordMixing hmix hμ₁ (div_pos hε hC_pos)
  refine ⟨δ, hδ, n₀, hn₀, fun μ₂ hμ₂ hle n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hn₀.trans hn
  have hbad_sub : {x : ℕ → E | η ≤ vagueProbDist D (empProbMeasure n x) μ₂} ⊆
      ⋃ k ∈ Finset.range k₀, {x : ℕ → E |
        τ ≤ |∫ y, D k y ∂(empProbMeasure n x : Measure E) - ∫ y, D k y ∂(μ₂ : Measure E)|} := by
    intro x hx
    change η ≤ vagueProbDist D (empProbMeasure n x) μ₂ at hx
    rw [vagueProbDist_apply,
      ← (vagueProbDist_summable D (empProbMeasure n x) μ₂).sum_add_tsum_nat_add k₀] at hx
    have htail_lt := vagueProbDist_tail_lt D (empProbMeasure n x) μ₂ hk₀_lt
    have hhead_ge : η / 2 ≤ ∑ k ∈ Finset.range k₀,
        |∫ y, D k y ∂(empProbMeasure n x : Measure E) - ∫ y, D k y ∂(μ₂ : Measure E)| := by
      have hterm : ∑ k ∈ Finset.range k₀, (2 : ℝ)⁻¹ ^ (k + 1) *
            min 1 |∫ y, D k y ∂(empProbMeasure n x : Measure E) - ∫ y, D k y ∂(μ₂ : Measure E)| ≤
          ∑ k ∈ Finset.range k₀,
            |∫ y, D k y ∂(empProbMeasure n x : Measure E) - ∫ y, D k y ∂(μ₂ : Measure E)| :=
        Finset.sum_le_sum fun k _ ↦
          (mul_le_of_le_one_left (le_min zero_le_one (abs_nonneg _))
            (pow_le_one₀ (by positivity) (by norm_num))).trans (min_le_right _ _)
      linarith
    by_contra hnot
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have hsum_lt := Finset.sum_lt_sum (fun k hk ↦ (hnot k hk).le)
      ⟨0, Finset.mem_range.mpr hk₀_pos, hnot 0 (Finset.mem_range.mpr hk₀_pos)⟩
    have hτ_sum : (∑ _k ∈ Finset.range k₀, τ) = η / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp only [τ]; field_simp
    linarith
  have hunion : (P μ₂ : Measure (ℕ → E)) {x | η ≤ vagueProbDist D (empProbMeasure n x) μ₂} ≤
      ∑ _k ∈ Finset.range k₀, ENNReal.ofReal ((8 * B ^ 2 / τ ^ 2) *
        ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) (r - 1))) :=
    ((measure_mono hbad_sub).trans (measure_biUnion_finset_le _ _)).trans
      (Finset.sum_le_sum fun k hk ↦ strongMixing_sample_mean_meas_ge_le (P μ₂) μ₂ (hmarg μ₂ hμ₂)
        (D k).continuous.measurable (hD_bdd k hk) hn1 hτ)
  refine hunion.trans ?_
  rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hces_sub : (n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) (r - 1) ≤
      ε / C :=
    (mul_le_mul_of_nonneg_left (sum_coordAlphaMixingCoeff_sub_one_le (P μ₂) hn1)
      (by positivity)).trans (hces μ₂ hμ₂ hle n hn)
  calc (k₀ : ℝ) * ((8 * B ^ 2 / τ ^ 2) *
        ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) (r - 1)))
      = C * ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) (r - 1)) := by
        simp only [C]; ring
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hces_sub hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma empirical_strongMixing_locally_uniform_psi_integral_consistent {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ : Set (ProbabilityMeasure E)}
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ Θ)
    (hmarg : ∀ μ ∈ Θ₀, ∀ i : ℕ, (P μ).map (fun x : ℕ → E ↦ x i) = μ)
    (hmix : IsLocallyUniformlyCoordMixing dΘ P Θ₀)
    (hloc : MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀)
    {μ₁ : ProbabilityMeasure E} (hμ₁ : μ₁ ∈ Θ₀) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ μ₂ ∈ Θ₀,
      dΘ μ₁ μ₂ ≤ δ → ∀ n, n₀ ≤ n →
        (P μ₂ : Measure (ℕ → E))
          {x | η ≤ |∫ y, ψ y ∂(empProbMeasure n x : Measure E) - ∫ y, ψ y ∂(μ₂ : Measure E)|} ≤
            ENNReal.ofReal ε := by
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦ zero_le_one.trans (hψ1 x)
  have hΘ₀_psi := hloc.subset_psiProbSet hψ hψ0
  have hdΘ_Θ₀ := metrizesTopology_restrict_subset hΘ₀ hdΘ
  obtain ⟨δ₁, hδ₁, a, ha, htail⟩ :=
    (def_locallyUniformlyPsiIntegrating_iff_metric hdΘ_Θ₀ ψ).mp hloc ⟨μ₁, hμ₁⟩
      (min (η / 3) (η * ε / 6)) (by positivity)
  let C : ℝ := 8 * a ^ 2 / (η / 3) ^ 2
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ₂, hδ₂, n₀, hn₀, hces⟩ :=
    cesaro_coordAlphaMixingCoeff_le_of_isLocallyUniformlyCoordMixing hmix hμ₁
      (div_pos (half_pos hε) hC_pos)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, n₀, hn₀, fun μ₂ hμ₂ hle n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hn₀.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have htail_μ₂ := (htail ⟨μ₂, hμ₂⟩ (hle.trans (min_le_left _ _))).2
  have htail_lt1 : ∫ y in {y | a ≤ ψ y}, ψ y ∂(μ₂ : Measure E) ≤ η / 3 :=
    htail_μ₂.trans (min_le_left _ _)
  have htail_lt2 : ∫ y in {y | a ≤ ψ y}, ψ y ∂(μ₂ : Measure E) ≤ η * ε / 6 :=
    htail_μ₂.trans (min_le_right _ _)
  let tailSet : Set E := {y | a ≤ ψ y}
  have htail_meas : MeasurableSet tailSet := (isClosed_le continuous_const hψ).measurableSet
  let g_tail : E → ℝ := tailSet.indicator ψ
  let g_head : E → ℝ := tailSetᶜ.indicator ψ
  have hgt_meas : Measurable g_tail := hψ.measurable.indicator htail_meas
  have hgh_meas : Measurable g_head := hψ.measurable.indicator htail_meas.compl
  have hint_μ₂ : Integrable ψ (μ₂ : Measure E) := MeasureTheory.mem_psiProbSet_iff.mp (hΘ₀_psi hμ₂)
  have hsplit_int : ∀ ν : ProbabilityMeasure E, Integrable ψ (ν : Measure E) →
      ∫ y, ψ y ∂(ν : Measure E) =
        ∫ y, g_tail y ∂(ν : Measure E) + ∫ y, g_head y ∂(ν : Measure E) := fun ν hν ↦ by
    rw [← integral_add (hν.indicator htail_meas) (hν.indicator htail_meas.compl)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tailSet
    · have hyc : y ∉ tailSetᶜ := fun h ↦ h hy
      change ψ y = tailSet.indicator ψ y + tailSetᶜ.indicator ψ y
      rw [indicator_of_mem hy, indicator_of_notMem hyc, add_zero]
    · have hyc : y ∈ tailSetᶜ := hy
      change ψ y = tailSet.indicator ψ y + tailSetᶜ.indicator ψ y
      rw [indicator_of_notMem hy, indicator_of_mem hyc, zero_add]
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
    have hgt_nn : 0 ≤ ∫ y, g_tail y ∂(empProbMeasure n x : Measure E) :=
      integral_nonneg fun y ↦ indicator_nonneg (fun z _ ↦ hψ0 z) y
    have hgt_μ₂_nn : 0 ≤ ∫ y, g_tail y ∂(μ₂ : Measure E) :=
      integral_nonneg fun y ↦ indicator_nonneg (fun z _ ↦ hψ0 z) y
    have hgt_μ₂_le : ∫ y, g_tail y ∂(μ₂ : Measure E) ≤ η / 3 := htail_int_eq ▸ htail_lt1
    have htri : |(∫ y, g_tail y ∂(empProbMeasure n x : Measure E) +
          ∫ y, g_head y ∂(empProbMeasure n x : Measure E)) -
        (∫ y, g_tail y ∂(μ₂ : Measure E) + ∫ y, g_head y ∂(μ₂ : Measure E))| ≤
        |∫ y, g_tail y ∂(empProbMeasure n x : Measure E) - ∫ y, g_tail y ∂(μ₂ : Measure E)| +
        |∫ y, g_head y ∂(empProbMeasure n x : Measure E) - ∫ y, g_head y ∂(μ₂ : Measure E)| :=
      (show (∫ y, g_tail y ∂(empProbMeasure n x : Measure E) +
          ∫ y, g_head y ∂(empProbMeasure n x : Measure E)) -
          (∫ y, g_tail y ∂(μ₂ : Measure E) + ∫ y, g_head y ∂(μ₂ : Measure E)) =
          (∫ y, g_tail y ∂(empProbMeasure n x : Measure E) - ∫ y, g_tail y ∂(μ₂ : Measure E)) +
          (∫ y, g_head y ∂(empProbMeasure n x : Measure E) -
          ∫ y, g_head y ∂(μ₂ : Measure E)) by ring) ▸ abs_add_le _ _
    have habs_tail :
        |∫ y, g_tail y ∂(empProbMeasure n x : Measure E) - ∫ y, g_tail y ∂(μ₂ : Measure E)| ≤
          η / 3 := abs_le.mpr ⟨by linarith, by linarith [hnot.1]⟩
    linarith [hnot.2]
  have hS₁ : (P μ₂ : Measure (ℕ → E))
      {x : ℕ → E | η / 3 ≤ ∫ y, g_tail y ∂(empProbMeasure n x : Measure E)} ≤
      ENNReal.ofReal (ε / 2) := by
    let W : (ℕ → E) → ℝ := fun x ↦ ∫ y, g_tail y ∂(empProbMeasure n x : Measure E)
    have hW_eq : ∀ x, W x = (n : ℝ)⁻¹ * ∑ i : Fin n, g_tail (x i) := fun x ↦
      integral_empProbMeasure hn1 x hgt_meas.stronglyMeasurable
    have hmap_i : ∀ i : ℕ, (P μ₂ : Measure (ℕ → E)).map (fun x : ℕ → E ↦ x i) =
        (μ₂ : Measure E) := fun i ↦ by
      simpa [ProbabilityMeasure.toMeasure_map] using congrArg Subtype.val (hmarg μ₂ hμ₂ i)
    have hcoord_int : ∀ i : Fin n, Integrable (fun x : ℕ → E ↦ g_tail (x i))
        (P μ₂ : Measure (ℕ → E)) := fun i ↦ by
      have hint_gt : Integrable g_tail (μ₂ : Measure E) := hint_μ₂.indicator htail_meas
      rw [← hmap_i i] at hint_gt; exact hint_gt.comp_measurable (measurable_pi_apply (i : ℕ))
    have hW_int : Integrable W (P μ₂ : Measure (ℕ → E)) :=
      (funext hW_eq : W = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g_tail (x i)) ▸
        (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i).const_mul _
    have hW_mean : ∫ x, W x ∂(P μ₂ : Measure (ℕ → E)) =
        ∫ y in tailSet, ψ y ∂(μ₂ : Measure E) := by
      simp_rw [hW_eq]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
      have hcoord_mean : ∀ i : Fin n, ∫ x, g_tail (x i) ∂(P μ₂ : Measure (ℕ → E)) =
          ∫ y in tailSet, ψ y ∂(μ₂ : Measure E) := fun i ↦ by
        calc ∫ x, g_tail (x i) ∂(P μ₂ : Measure (ℕ → E))
            = ∫ y, g_tail y ∂((P μ₂ : Measure (ℕ → E)).map fun x ↦ x (i : ℕ)) :=
              (integral_map (measurable_pi_apply (i : ℕ)).aemeasurable
                ((hmap_i i).symm ▸ hgt_meas.aestronglyMeasurable)).symm
          _ = ∫ y in tailSet, ψ y ∂(μ₂ : Measure E) := by rw [hmap_i i, htail_int_eq]
      simp_rw [hcoord_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hn_pos.ne' _
    have hW_nn : 0 ≤ᵐ[(P μ₂ : Measure (ℕ → E))] W :=
      .of_forall fun x ↦ integral_nonneg fun y ↦ indicator_nonneg (fun z _ ↦ hψ0 z) y
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hW_nn hW_int (η / 3)
    have hreal_le : (P μ₂ : Measure (ℕ → E)).real {x | η / 3 ≤ W x} ≤ ε / 2 := by
      rw [hW_mean] at hmarkov; have hη3 : 0 < η / 3 := by positivity
      calc (P μ₂ : Measure (ℕ → E)).real {x | η / 3 ≤ W x}
          ≤ (∫ y in tailSet, ψ y ∂(μ₂ : Measure E)) / (η / 3) := (le_div_iff₀' hη3).mpr hmarkov
        _ ≤ (η * ε / 6) / (η / 3) := div_le_div_of_nonneg_right htail_lt2 hη3.le
        _ = ε / 2 := by field_simp [hη.ne']; ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hS₂ : (P μ₂ : Measure (ℕ → E))
      {x : ℕ → E | η / 3 ≤ |∫ y, g_head y ∂(empProbMeasure n x : Measure E) -
        ∫ y, g_head y ∂(μ₂ : Measure E)|} ≤ ENNReal.ofReal (ε / 2) := by
    have hgh_bdd : ∀ y, |g_head y| ≤ a := fun y ↦ by
      by_cases hy : y ∈ tailSet
      · simp [g_head, hy, ha.le]
      · simp only [g_head, mem_compl_iff, hy, not_false_eq_true, indicator_of_mem,
          abs_of_nonneg (hψ0 y)]
        exact le_of_lt (not_le.mp hy)
    refine (strongMixing_sample_mean_meas_ge_le (P μ₂) μ₂ (hmarg μ₂ hμ₂) hgh_meas hgh_bdd hn1
      (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hces_sub : (n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) (r - 1) ≤
        (ε / 2) / C :=
      (mul_le_mul_of_nonneg_left (sum_coordAlphaMixingCoeff_sub_one_le (P μ₂) hn1)
        (by positivity)).trans (hces μ₂ hμ₂ (hle.trans (min_le_right _ _)) n hn)
    calc (8 * a ^ 2 / (η / 3) ^ 2) *
          ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) (r - 1))
        = C * ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (P μ₂) (r - 1)) := rfl
      _ ≤ C * ((ε / 2) / C) := mul_le_mul_of_nonneg_left hces_sub hC_pos.le
      _ = ε / 2 := mul_div_cancel₀ _ hC_pos.ne'
  calc (P μ₂ : Measure (ℕ → E))
        {x | η ≤ |∫ y, ψ y ∂(empProbMeasure n x : Measure E) - ∫ y, ψ y ∂(μ₂ : Measure E)|}
      ≤ _ := (measure_mono hsub_event).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hS₁ hS₂
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Theorem 3.6(i)** (`main.tex` L519–526, L532–566): on a locally compact Polish space `E`, if
`Θ ⊆ M_1^ψ(E)` contains all empirical probability measures, `P` has identical coordinate marginals
`μ` for `μ ∈ Θ`, `dΘ` metrizes the relative weak topology on `Θ`, `dψ` metrizes the relative
`ψ`-weak topology on `Θ`, `(T_n)` is asymptotically `(dψ, dist)`-continuous on `Θ`, and `Θ₀ ⊆ Θ` is
both locally uniformly coordinate strongly mixing and locally uniformly `ψ`-integrating, then the
plug-in estimator `(T̂_n)` is asymptotically `(dΘ, prohorovDist)`-robust on `Θ₀`. -/
theorem plugIn_strongMixing_asymptotic_robust {E Γ : Type*} [MetricSpace E] [CompleteSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ : Set (ProbabilityMeasure E)} (hΘ : Θ ⊆ MeasureTheory.psiProbSet ψ)
    (hemp : ∀ n, 1 ≤ n → empiricalProbSet E n ⊆ Θ)
    {dΘ dψ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    (hdψ : @Topology.MetrizesTopology Θ (MeasureTheory.psiWeakOnSetTopology ψ Θ)
      (fun μ ν : Θ ↦ dψ μ.1 ν.1))
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    (hmarg : HasIdenticalCoordMarginals P Θ)
    {T : ℕ → ProbabilityMeasure E → Γ}
    (hT_meas : ∀ n, 1 ≤ n → Measurable (plugInEst T n))
    (hT_acont : ProbabilityTheory.IsAsymptoticallyContinuous (fun μ ν : Θ ↦ dψ μ.1 ν.1) dist
      (fun n (μ : Θ) ↦ T n μ.1))
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ Θ)
    (hmix : IsLocallyUniformlyCoordMixing dΘ P Θ₀)
    (hloc : MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀) :
    ProbabilityTheory.IsAsymptoticallyRobust dΘ prohorovDist P (plugInEst T) Θ₀ := by
  classical
  obtain ⟨D, hdvag⟩ := exists_vagueProbDist_metrizesTopology (E := E)
  let dvag : ProbabilityMeasure E → ProbabilityMeasure E → ℝ := vagueProbDist D
  have hdψ_concrete := metrizes_psiWeakOnSetTopology_psiWeakDist hdvag hψ hψ1 hΘ
  have heqv_dψ := @Topology.MetrizesTopology.areEquivalentMetrics Θ
    (MeasureTheory.psiWeakOnSetTopology ψ Θ) _ _ hdψ hdψ_concrete
  have hΘ₀_psi : Θ₀ ⊆ MeasureTheory.psiProbSet ψ := hΘ₀.trans hΘ
  have htop_eq := (lemma_weak_eq_psiWeak_iff_locallyUniformlyPsiIntegrating hψ hψ1 hΘ₀_psi).mp hloc
  have hdΘ_Θ₀ := metrizesTopology_restrict_subset hΘ₀ hdΘ
  have hdψ_Θ₀ : Topology.MetrizesTopology (fun μ ν : Θ₀ ↦
      MeasureTheory.psiWeakDist dvag ψ μ.1 ν.1) := by
    rw [htop_eq]
    exact metrizes_psiWeakOnSetTopology_psiWeakDist hdvag hψ hψ1 hΘ₀_psi
  have heqv_dΘ_dψc := hdΘ_Θ₀.areEquivalentMetrics hdψ_Θ₀
  have hT_acont_c : ∀ μ₁ : Θ, ProbabilityTheory.IsAsymptoticallyContinuousAt
      (fun μ ν : Θ ↦ MeasureTheory.psiWeakDist dvag ψ μ.1 ν.1) dist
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
  have hmarg_Θ₀ : ∀ μ ∈ Θ₀, ∀ i : ℕ, (P μ).map (fun x : ℕ → E ↦ x i) = μ :=
    fun μ hμ ↦ hmarg μ (hΘ₀ hμ)
  by_cases hne : Θ₀.Nonempty
  · obtain ⟨μ₀, hμ₀⟩ := hne
    let U : ProbabilityMeasure E → Θ := fun μ ↦ if h : μ ∈ Θ then ⟨μ, h⟩ else ⟨μ₀, hΘ₀ hμ₀⟩
    have hU_val : ∀ μ ∈ Θ₀, (U μ).1 = μ := fun μ hμ ↦ by
      have hμΘ : μ ∈ Θ := hΘ₀ hμ; simp [U, hμΘ]
    refine hampel_huber_asymptotic_general_metric (T := T) (U := U) (U_hat := U_hat)
      (V := fun n (μ : Θ) ↦ T n μ.1) (fun μ hμ ↦ hdΘ_Θ₀.isMetricFun.self ⟨μ, hμ⟩)
      (@Topology.MetrizesTopology.isMetricFun Θ
        (MeasureTheory.psiWeakOnSetTopology ψ Θ) _ hdψ_concrete)
      (fun n hn _ _ ↦ (hT_meas n hn).aemeasurable)
      (fun n _ μ hμ ↦ by simp [hU_val μ hμ]) (fun n hn x ↦ by simp [hU_hat_val n hn x])
      ?_ (fun μ₁ hμ₁ ↦ hT_acont_c (U μ₁)) ?_
    · intro μ₁ hμ₁ η hη
      obtain ⟨δ, hδ, hconv⟩ :=
        ((Metric.areEquivalentMetrics_iff_le.mp heqv_dΘ_dψc) ⟨μ₁, hμ₁⟩).1 η hη
      refine ⟨δ, hδ, fun μ₂ hμ₂ hle ↦ ?_⟩
      rw [hU_val μ₁ hμ₁, hU_val μ₂ hμ₂]; exact hconv ⟨μ₂, hμ₂⟩ hle
    · intro μ₁ hμ₁ ε hε η hη
      obtain ⟨δv, hδv, n₁, hn₁, hv_bound⟩ :=
        empirical_strongMixing_locally_uniform_vague_consistent D hmarg_Θ₀ hmix hμ₁
          (half_pos hε) (half_pos hη)
      obtain ⟨δi, hδi, n₂, hn₂, hi_bound⟩ :=
        empirical_strongMixing_locally_uniform_psi_integral_consistent hψ hψ1 hdΘ hΘ₀
          hmarg_Θ₀ hmix hloc hμ₁ (half_pos hε) (half_pos hη)
      refine ⟨min δv δi, lt_min hδv hδi, max n₁ n₂, hn₁.trans (le_max_left n₁ n₂),
        fun μ₂ hμ₂ hle n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (hn₁.trans (le_max_left n₁ n₂)).trans hn
      have hsub : {x : ℕ → E | η ≤ MeasureTheory.psiWeakDist dvag ψ
            (U_hat n x).1 (U μ₂).1} ⊆
          {x : ℕ → E | η / 2 ≤ dvag (empProbMeasure n x) μ₂} ∪
          {x : ℕ → E | η / 2 ≤
            |∫ y, ψ y ∂(empProbMeasure n x : Measure E) - ∫ y, ψ y ∂(μ₂ : Measure E)|} := by
        intro x hx
        change η ≤ _ at hx
        rw [hU_hat_val n hn1 x, hU_val μ₂ hμ₂, MeasureTheory.psiWeakDist_apply] at hx
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
        linarith [hnot.1, hnot.2]
      calc (P μ₂ : Measure (ℕ → E))
            {x | η ≤ MeasureTheory.psiWeakDist dvag ψ (U_hat n x).1 (U μ₂).1}
          ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add
            (hv_bound μ₂ hμ₂ (hle.trans (min_le_left _ _)) n ((le_max_left n₁ n₂).trans hn))
            (hi_bound μ₂ hμ₂ (hle.trans (min_le_right _ _)) n ((le_max_right n₁ n₂).trans hn))
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · rw [ProbabilityTheory.isAsymptoticallyRobust_iff]
    exact fun μ₁ hμ₁ ↦ False.elim (hne ⟨μ₁, hμ₁⟩)

/-- **Theorem 3.6(ii)** (`main.tex` L527): for any family
`P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)` (requiring neither mixing nor local
compactness), if `ρ` metrizes the weak topology on `ProbabilityMeasure Γ`, each `ρn n` (`1 ≤ n`)
metrizes the weak topology on `ProbabilityMeasure (Fin n → E)`,
`μ ↦ (P μ).map (prefixProj n)` is `(dΘ, ρn n)`-continuous on `Θ₀`, and each finite-coordinate
plug-in map `t̂_n = plugInEstFin T hn` is continuous, then `(T̂_n)` is finite-sample
`(dΘ, ρ)`-robust on `Θ₀`. -/
theorem plugIn_strongMixing_finite_sample_robust {E Γ : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ} (hρ : Topology.MetrizesTopology ρ)
    {ρn : ∀ n, ProbabilityMeasure (Fin n → E) → ProbabilityMeasure (Fin n → E) → ℝ}
    (hρn : ∀ n, 1 ≤ n → Topology.MetrizesTopology (ρn n))
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ₀ : Set (ProbabilityMeasure E)}
    (hP_cont : ∀ n, 1 ≤ n → ∀ μ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0,
      ∀ μ₂ ∈ Θ₀, dΘ μ₁ μ₂ ≤ δ →
        ρn n ((P μ₁).map (prefixProj n)) ((P μ₂).map (prefixProj n)) ≤ ε)
    (ht_cont : ∀ (n : ℕ) (hn : 1 ≤ n), Continuous (plugInEstFin T hn)) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P (plugInEst T) Θ₀ := by
  by_cases hne : Θ₀.Nonempty
  · obtain ⟨μ₀, _⟩ := hne
    let t_hat : ∀ n, (Fin n → E) → Γ := fun n x ↦
      if hn : 1 ≤ n then plugInEstFin T hn x else T 0 μ₀
    refine hampel_huber_finite_sample_metric (proj := fun n ↦ prefixProj n) (t_hat := t_hat)
      hρ hρn (fun n _ _ _ ↦ (measurable_prefixProj n).aemeasurable)
      (fun n hn ↦ by
        have heq : t_hat n = plugInEstFin T hn := funext fun x ↦ by simp [t_hat, hn]
        rw [heq]; exact ht_cont n hn)
      (fun n hn x ↦ by simp [t_hat, hn]) hP_cont
  · rw [ProbabilityTheory.isFiniteSampleRobust_iff]
    exact fun μ₁ hμ₁ ↦ False.elim (hne ⟨μ₁, hμ₁⟩)

/-- Topological `ContinuousOn` variant of `plugIn_strongMixing_finite_sample_robust`: when `dΘ`
metrizes the relative weak topology on `Θ ⊇ Θ₀` and `μ ↦ (P μ).map (prefixProj n)` is
`ContinuousOn` on `Θ₀`, `(T̂_n)` is finite-sample `(dΘ, ρ)`-robust on `Θ₀`. -/
theorem plugIn_strongMixing_finite_sample_robust_of_continuousOn {E Γ : Type*}
    [TopologicalSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {Θ : Set (ProbabilityMeasure E)}
    {dΘ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ} (hρ : Topology.MetrizesTopology ρ)
    {ρn : ∀ n, ProbabilityMeasure (Fin n → E) → ProbabilityMeasure (Fin n → E) → ℝ}
    (hρn : ∀ n, 1 ≤ n → Topology.MetrizesTopology (ρn n))
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    {T : ℕ → ProbabilityMeasure E → Γ} {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ Θ)
    (hP_cont : ∀ n, 1 ≤ n → ContinuousOn (fun μ ↦ (P μ).map (prefixProj n)) Θ₀)
    (ht_cont : ∀ (n : ℕ) (hn : 1 ≤ n), Continuous (plugInEstFin T hn)) :
    ProbabilityTheory.IsFiniteSampleRobust dΘ ρ P (plugInEst T) Θ₀ := by
  refine plugIn_strongMixing_finite_sample_robust hρ hρn (fun n hn μ₁ hμ₁ ε hε ↦ ?_) ht_cont
  have hcont_sub : Continuous (fun μ : Θ₀ ↦ (P μ.1).map (prefixProj n)) :=
    continuousOn_iff_continuous_domRestrict.mp (hP_cont n hn)
  have hdΘ_Θ₀ := metrizesTopology_restrict_subset hΘ₀ hdΘ
  have hnhds : {μ₂ : Θ₀ | ρn n ((P μ₁).map (prefixProj n)) ((P μ₂.1).map (prefixProj n)) < ε} ∈
      𝓝 (⟨μ₁, hμ₁⟩ : Θ₀) := by
    have hball : {ν : ProbabilityMeasure (Fin n → E) |
        ρn n ((P μ₁).map (prefixProj n)) ν < ε} ∈ 𝓝 ((P μ₁).map (prefixProj n)) :=
      (hρn n hn).mem_nhds_iff.mpr ⟨ε, hε, fun _ h ↦ h⟩
    exact (hcont_sub.continuousAt (x := ⟨μ₁, hμ₁⟩)).preimage_mem_nhds hball
  obtain ⟨δ, hδ, hδ_ball⟩ := hdΘ_Θ₀.mem_nhds_iff.mp hnhds
  exact ⟨δ / 2, half_pos hδ, fun μ₂ hμ₂ hle ↦
    (hδ_ball ⟨μ₂, hμ₂⟩ (hle.trans_lt (half_lt_self hδ))).le⟩

/-- **Full qualitative `(dΘ, prohorovDist)`-robustness** combining parts (i) and (ii) of
Theorem 3.6 (`main.tex` L519–527). -/
theorem plugIn_strongMixing_qualitatively_robust {E Γ : Type*} [MetricSpace E] [CompleteSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Γ] [SeparableSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ x, 1 ≤ ψ x)
    {Θ : Set (ProbabilityMeasure E)} (hΘ : Θ ⊆ MeasureTheory.psiProbSet ψ)
    (hemp : ∀ n, 1 ≤ n → empiricalProbSet E n ⊆ Θ)
    {dΘ dψ : ProbabilityMeasure E → ProbabilityMeasure E → ℝ}
    (hdΘ : Topology.MetrizesTopology (fun μ ν : Θ ↦ dΘ μ.1 ν.1))
    (hdψ : @Topology.MetrizesTopology Θ (MeasureTheory.psiWeakOnSetTopology ψ Θ)
      (fun μ ν : Θ ↦ dψ μ.1 ν.1))
    {ρn : ∀ n, ProbabilityMeasure (Fin n → E) → ProbabilityMeasure (Fin n → E) → ℝ}
    (hρn : ∀ n, 1 ≤ n → Topology.MetrizesTopology (ρn n))
    {P : ProbabilityMeasure E → ProbabilityMeasure (ℕ → E)}
    (hmarg : HasIdenticalCoordMarginals P Θ)
    {T : ℕ → ProbabilityMeasure E → Γ}
    (hT_acont : ProbabilityTheory.IsAsymptoticallyContinuous (fun μ ν : Θ ↦ dψ μ.1 ν.1) dist
      (fun n (μ : Θ) ↦ T n μ.1))
    (ht_cont : ∀ (n : ℕ) (hn : 1 ≤ n), Continuous (plugInEstFin T hn))
    {Θ₀ : Set (ProbabilityMeasure E)} (hΘ₀ : Θ₀ ⊆ Θ)
    (hmix : IsLocallyUniformlyCoordMixing dΘ P Θ₀)
    (hloc : MeasureTheory.IsLocallyUniformlyPsiIntegrating ψ Θ₀)
    (hP_cont : ∀ n, 1 ≤ n → ∀ μ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0,
      ∀ μ₂ ∈ Θ₀, dΘ μ₁ μ₂ ≤ δ →
        ρn n ((P μ₁).map (prefixProj n)) ((P μ₂).map (prefixProj n)) ≤ ε) :
    ProbabilityTheory.IsQualitativelyRobust dΘ prohorovDist P (plugInEst T) Θ₀ := by
  have hT_meas : ∀ n, 1 ≤ n → Measurable (plugInEst T n) := fun n hn ↦ by
    have heq : plugInEst T n = plugInEstFin T hn ∘ prefixProj n :=
      funext (plugInEst_eq_plugInEstFin T hn)
    rw [heq]; exact (ht_cont n hn).measurable.comp (measurable_prefixProj n)
  exact isQualitativelyRobust_iff_asymptotic_and_finiteSample.mpr
    ⟨plugIn_strongMixing_asymptotic_robust hψ hψ1 hΘ hemp hdΘ hdψ hmarg hT_meas hT_acont hΘ₀
        hmix hloc,
     plugIn_strongMixing_finite_sample_robust metrizesTopology_prohorovDist hρn hP_cont ht_cont⟩

/-- **Theorem 3.6(iii)** (`main.tex` L528, L532–533): for a general family `P`, if `(T̂_n)` is
asymptotically `(dΘ, ρ)`-robust on `Θ₀ ⊆ Θ` and converges in `P^μ`-probability to `T₀(μ)` for every
`μ ∈ Θ₀`, then `T₀` is `(dΘ, dist)`-continuous on `Θ₀`. -/
theorem plugIn_strongMixing_converse_continuous {E Γ : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoMetricSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] {Θ : Set (ProbabilityMeasure E)}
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
      ∀ μ₁ : Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ μ₂ : Θ₀, dΘ μ₁.1 μ₂.1 ≤ δ → dist (T₀ μ₁) (T₀ μ₂) ≤ ε :=
  plugIn_converse_continuous hdΘ hρ hT_meas hΘ₀ hrob hconv

end StrongMixingRobustness

end Papers.arxiv_1406_7711
