module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, "Random Attractors of Stochastic
   Lattice Dynamical Systems Driven by Fractional Brownian Motions and its Erratum",
   arXiv:1408.6128 (v1), https://arxiv.org/abs/1408.6128, DOI:
   https://doi.org/10.1142/S0218127413500417. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Compactness.Compact

/-!
# Metric Dynamical Systems, Continuous Random Dynamical Systems, and Random Attractors

This module formalizes Section 2 of Gu (2013/2014) (`arXiv:1408.6128v1`), introducing metric
dynamical systems, continuous random dynamical systems (RDS), tempered attracting universes,
pullback absorbing families, random attractors, and random equilibria, together with the abstract
existence and uniqueness theorem (Theorem 1) for compact pullback absorbing sets
and a non-compactness proof for closed balls of positive radius in `\ell^2(\mathbb{Z}, \mathbb{R})`
explaining why Theorem 1 cannot be applied directly to closed-ball absorbing sets in
infinite dimensions (`Erratum__IJBC.tex`).

## Main declarations

* `Papers.«arxiv-1408.6128».IsMetricDynamicalSystem`: two-sided `\mathbb{R}`-flow preserving a
  probability measure `P` (Definition 2.1).
* `Papers.«arxiv-1408.6128».IsErgodicMDS`: metric dynamical system whose time-`t` maps are ergodic
  for all `t ≠ 0`.
* `Papers.«arxiv-1408.6128».IsContinuousRDS`: continuous random dynamical system cocycle
  `φ : ℝ≥0 → Ω → E → E` over `(θ_t)_{t ∈ ℝ}` (Definition 2.2).
* `Papers.«arxiv-1408.6128».IsUniverse`,
  `Papers.«arxiv-1408.6128».IsTemperedPositiveRV`,
  `Papers.«arxiv-1408.6128».IsTemperedSet`,
  `Papers.«arxiv-1408.6128».temperedUniverse`: inclusion-closed random set universes, tempered
  positive random variables, and the tempered universe `\mathcal{D}`.
* `Papers.«arxiv-1408.6128».IsPhiInvariant`,
  `Papers.«arxiv-1408.6128».IsPullbackAttracting`,
  `Papers.«arxiv-1408.6128».IsRandomCompactSet`,
  `Papers.«arxiv-1408.6128».IsRandomAttractor`,
  `Papers.«arxiv-1408.6128».IsPullbackAbsorbing`,
  `Papers.«arxiv-1408.6128».IsRandomEquilibrium`: invariance, pullback attraction, measurability of
  random compact sets, random attractors, and pullback absorbing families.
* `Papers.«arxiv-1408.6128».randomAttractorCandidate`,
  `Papers.«arxiv-1408.6128».exists_randomAttractor_of_compact_pullbackAbsorbing`,
  `Papers.«arxiv-1408.6128».unique_randomAttractor`,
  `Papers.«arxiv-1408.6128».isPhiInvariant_singleton_iff_randomEquilibrium`:
  Theorem 1, attractor uniqueness in `\mathcal{D}`, and singleton stationary
  equilibria.
* `Papers.«arxiv-1408.6128».not_isCompact_closedBall_lp_two`: closed balls of positive radius in
  `lp (fun _ : ℤ ↦ ℝ) 2` are never compact.

## Source correspondence

* Definition 2.1 (`fBm_RA12.tex`, lines 165–180): `IsMetricDynamicalSystem`.
* Definition 2.2 (`fBm_RA12.tex`, lines 182–197): `IsContinuousRDS`.
* Section 2 definitions (`fBm_RA12.tex`, lines 199–242): `IsUniverse`,
  `IsTemperedPositiveRV`, `IsTemperedSet`, `temperedUniverse`, `IsPhiInvariant`,
  `IsPullbackAttracting`, `IsRandomAttractor`, `IsPullbackAbsorbing`.
* Theorem 1 & singleton remark (`fBm_RA12.tex`, lines 244–261):
  `randomAttractorCandidate`, `exists_randomAttractor_of_compact_pullbackAbsorbing`,
  `unique_randomAttractor`, `isPhiInvariant_singleton_iff_randomEquilibrium`.
* `Erratum__IJBC.tex` (lines 112–120): `not_isCompact_closedBall_lp_two`.

## Formalization Notes

See `Papers/arxiv-1408.6128/README.md` (`## Formalization Notes`, notably `Erratum__IJBC.tex`
regarding non-compactness of closed balls in `\ell^2`).
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### Metric dynamical systems and continuous RDS -/

section MetricDynamicalSystem

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Metric dynamical system**: a two-sided measurable flow `θ : ℝ → Ω → Ω` satisfying the group
flow laws `θ 0 = id` and `θ (t + s) = θ t ∘ θ s` and preserving the probability measure `P`
(`MeasurePreserving (θ t) P P`). -/
structure IsMetricDynamicalSystem (P : Measure Ω) (θ : ℝ → Ω → Ω) : Prop where
  /-- The underlying measure `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Joint measurability of `(t, ω) ↦ θ t ω` for `ℬ(ℝ) ⊗ ℱ`. -/
  measurable_uncurry : Measurable (Function.uncurry θ)
  /-- Identity law at time `0`: `θ 0 ω = ω`. -/
  map_zero : ∀ ω : Ω, θ 0 ω = ω
  /-- Two-sided flow law: `θ (t + s) ω = θ t (θ s ω)`. -/
  map_add : ∀ t s : ℝ, ∀ ω : Ω, θ (t + s) ω = θ t (θ s ω)
  /-- Measure preservation: `(θ t)_* P = P` for every `t : ℝ`. -/
  measurePreserving : ∀ t : ℝ, MeasurePreserving (θ t) P P

/-- An **ergodic metric dynamical system** with two-sided time `ℝ`: a metric dynamical system
whose shift `θ t` is ergodic with respect to `P` for every nonzero `t : ℝ`. -/
structure IsErgodicMDS (P : Measure Ω) (θ : ℝ → Ω → Ω) : Prop extends
    IsMetricDynamicalSystem P θ where
  /-- Ergodicity of each nontrivial shift `θ t` (`t ≠ 0`) under `P`. -/
  ergodic : ∀ {t : ℝ}, t ≠ 0 → Ergodic (θ t) P

namespace IsMetricDynamicalSystem

variable {P : Measure Ω} {θ : ℝ → Ω → Ω}

lemma measurable (hθ : IsMetricDynamicalSystem P θ) (t : ℝ) : Measurable (θ t) :=
  hθ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

lemma comp_apply (hθ : IsMetricDynamicalSystem P θ) (t s : ℝ) (ω : Ω) :
    θ t (θ s ω) = θ (t + s) ω :=
  (hθ.map_add t s ω).symm

lemma neg_comp_self (hθ : IsMetricDynamicalSystem P θ) (t : ℝ) (ω : Ω) :
    θ (-t) (θ t ω) = ω := by
  rw [hθ.comp_apply, neg_add_cancel, hθ.map_zero]

lemma self_comp_neg (hθ : IsMetricDynamicalSystem P θ) (t : ℝ) (ω : Ω) :
    θ t (θ (-t) ω) = ω := by
  rw [hθ.comp_apply, add_neg_cancel, hθ.map_zero]

end IsMetricDynamicalSystem

end MetricDynamicalSystem

section ContinuousRDS

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]

/-- **Continuous random dynamical system**: a jointly `(ℬ(ℝ⁺) ⊗ ℱ ⊗ ℬ(E), ℬ(E))`-measurable map
`φ : ℝ≥0 → Ω → E → E` satisfying the identity law at `t = 0`, the cocycle property over `θ`, and
spatial continuity for every `(t, ω)`. -/
structure IsContinuousRDS (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → E → E) : Prop where
  /-- Joint measurability of `(t, ω, x) ↦ φ t ω x`. -/
  measurable_uncurry : Measurable (fun p : ℝ≥0 × Ω × E ↦ φ p.1 p.2.1 p.2.2)
  /-- Identity at `t = 0`: `φ 0 ω x = x`. -/
  map_zero : ∀ (ω : Ω) (x : E), φ 0 ω x = x
  /-- Cocycle property: `φ (t + s) ω x = φ t (θ s ω) (φ s ω x)`. -/
  cocycle : ∀ (s t : ℝ≥0) (ω : Ω) (x : E), φ (t + s) ω x = φ t (θ (s : ℝ) ω) (φ s ω x)
  /-- Spatial continuity of `x ↦ φ t ω x` for each `(t, ω)`. -/
  continuous_space : ∀ (t : ℝ≥0) (ω : Ω), Continuous (φ t ω)

namespace IsContinuousRDS

variable {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E}

lemma image_cocycle (hφ : IsContinuousRDS θ φ) (s t : ℝ≥0) (ω : Ω) (S : Set E) :
    φ (t + s) ω '' S = φ t (θ (s : ℝ) ω) '' (φ s ω '' S) := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨φ s ω x, ⟨x, hx, rfl⟩, (hφ.cocycle s t ω x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, hφ.cocycle s t ω x⟩

lemma image_zero (hφ : IsContinuousRDS θ φ) (ω : Ω) (S : Set E) :
    φ 0 ω '' S = S := by
  ext y
  simp [hφ.map_zero]

end IsContinuousRDS

end ContinuousRDS

/-! ### Tempered universes, attractors, and pullback absorbing families -/

section UniversesAndAttractors

variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]

/-- A **universe** `\mathcal{D}` of nonempty random subsets of `E` closed under nonempty
pointwise inclusion (`D' ω ⊆ D ω`). -/
structure IsUniverse (𝒟 : Set (Ω → Set E)) : Prop where
  /-- Every family `D ∈ 𝒟` has nonempty fibers `D ω`. -/
  nonempty : ∀ D ∈ 𝒟, ∀ ω : Ω, (D ω).Nonempty
  /-- Inclusion closure: every nonempty family pointwise contained in `D ∈ 𝒟` belongs to `𝒟`. -/
  mono : ∀ D ∈ 𝒟, ∀ D' : Ω → Set E, (∀ ω : Ω, (D' ω).Nonempty) →
    (∀ ω : Ω, D' ω ⊆ D ω) → D' ∈ 𝒟

/-- A **tempered positive random variable** `r : Ω → ℝ` over `(Ω, ℱ, P, θ)`: `r` is measurable,
strictly positive everywhere (guarding `Real.log` against zero/negative inputs), and satisfies
`log (r (θ_t ω)) / |t| → 0` as `t → ±∞` `P`-almost surely. -/
structure IsTemperedPositiveRV (θ : ℝ → Ω → Ω) (P : Measure Ω) (r : Ω → ℝ) : Prop where
  /-- `r` is `ℱ`-measurable. -/
  measurable : Measurable r
  /-- Strict positivity of `r ω` for all `ω ∈ Ω`. -/
  pos : ∀ ω : Ω, 0 < r ω
  /-- Forward subexponential growth `P`-a.s.: `log (r (θ_t ω)) / |t| → 0` as `t → +∞`. -/
  tendsto_top : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ Real.log (r (θ t ω)) / |t|) atTop (𝓝 0)
  /-- Backward subexponential growth `P`-a.s.: `log (r (θ_t ω)) / |t| → 0` as `t → -∞`. -/
  tendsto_bot : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ Real.log (r (θ t ω)) / |t|) atBot (𝓝 0)

lemma IsTemperedPositiveRV.tendsto_neg_mul_exp {θ : ℝ → Ω → Ω} {P : Measure Ω} {r : Ω → ℝ}
    (hr : IsTemperedPositiveRV θ P r) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ r (θ (-t) ω) * Real.exp (-c * t)) atTop (𝓝 0) := by
  filter_upwards [hr.tendsto_bot] with ω hbot
  have hcomp : Tendsto (fun t : ℝ ↦ Real.log (r (θ (-t) ω)) / |-t|) atTop (𝓝 0) :=
    hbot.comp tendsto_neg_atTop_atBot
  have hev : ∀ᶠ t : ℝ in atTop, r (θ (-t) ω) * Real.exp (-c * t) ≤ Real.exp (-(c / 2) * t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hcomp.eventually (Ioo_mem_nhds (by linarith : -(c / 2) < 0) (by linarith : (0 : ℝ) < c / 2))]
      with t ht ht_mem
    have hlog_le : Real.log (r (θ (-t) ω)) ≤ (c / 2) * t := by
      have habs : |-t| = t := by rw [abs_neg, abs_of_pos ht]
      rw [habs] at ht_mem
      exact (div_le_iff₀ ht).mp ht_mem.2.le
    have hr_le : r (θ (-t) ω) ≤ Real.exp ((c / 2) * t) := by
      rw [← Real.exp_log (hr.pos _)]
      exact Real.exp_le_exp.mpr hlog_le
    calc
      r (θ (-t) ω) * Real.exp (-c * t) ≤ Real.exp ((c / 2) * t) * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right hr_le (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun t ↦ mul_nonneg (hr.pos _).le (Real.exp_pos _).le) hev
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

/-- A random set `D : Ω → Set E` is **tempered** if every fiber `D ω` is nonempty and contained
in `Metric.closedBall 0 (r ω)` for some tempered positive random variable `r`. -/
def IsTemperedSet [Zero E] (θ : ℝ → Ω → Ω) (P : Measure Ω) (D : Ω → Set E) : Prop :=
  (∀ ω : Ω, (D ω).Nonempty) ∧
    ∃ r : Ω → ℝ, IsTemperedPositiveRV θ P r ∧ ∀ ω : Ω, D ω ⊆ Metric.closedBall (0 : E) (r ω)

/-- The **tempered universe** `\mathcal{D}` of all tempered random sets in `E` over
`(Ω, ℱ, P, θ)`. -/
def temperedUniverse [Zero E] (θ : ℝ → Ω → Ω) (P : Measure Ω) : Set (Ω → Set E) :=
  {D : Ω → Set E | IsTemperedSet (E := E) θ P D}

omit [MeasurableSpace E] in
@[simp, grind =]
lemma mem_temperedUniverse_iff [Zero E] {θ : ℝ → Ω → Ω} {P : Measure Ω} {D : Ω → Set E} :
    D ∈ temperedUniverse (E := E) θ P ↔ IsTemperedSet (E := E) θ P D :=
  Iff.rfl

omit [MeasurableSpace E] in
/-- The collection of tempered random sets forms a universe. -/
theorem isUniverse_temperedUniverse [Zero E] (θ : ℝ → Ω → Ω) (P : Measure Ω) :
    IsUniverse (temperedUniverse (E := E) θ P) where
  nonempty _ hD := hD.1
  mono _ hD _ hD'_ne hD'_sub :=
    ⟨hD'_ne, let ⟨r, hr, hsub⟩ := hD.2; ⟨r, hr, fun ω ↦ (hD'_sub ω).trans (hsub ω)⟩⟩

/-- A **pathwise tempered positive random variable** `r : Ω → ℝ` over `(Ω, ℱ, θ)`: `r` is
measurable, strictly positive everywhere, and satisfies `log (r (θ_t ω)) / |t| → 0` as `t → ±∞`
for every `ω ∈ Ω`. -/
structure IsPathwiseTemperedPositiveRV (θ : ℝ → Ω → Ω) (r : Ω → ℝ) : Prop where
  /-- `r` is `ℱ`-measurable. -/
  measurable : Measurable r
  /-- Strict positivity of `r ω` for all `ω ∈ Ω`. -/
  pos : ∀ ω : Ω, 0 < r ω
  /-- Forward subexponential growth for every `ω ∈ Ω`. -/
  tendsto_top : ∀ ω : Ω, Tendsto (fun t : ℝ ↦ Real.log (r (θ t ω)) / |t|) atTop (𝓝 0)
  /-- Backward subexponential growth for every `ω ∈ Ω`. -/
  tendsto_bot : ∀ ω : Ω, Tendsto (fun t : ℝ ↦ Real.log (r (θ t ω)) / |t|) atBot (𝓝 0)

lemma IsPathwiseTemperedPositiveRV.toIsTemperedPositiveRV {θ : ℝ → Ω → Ω} {r : Ω → ℝ}
    (hr : IsPathwiseTemperedPositiveRV θ r) (P : Measure Ω) :
    IsTemperedPositiveRV θ P r where
  measurable := hr.measurable
  pos := hr.pos
  tendsto_top := .of_forall hr.tendsto_top
  tendsto_bot := .of_forall hr.tendsto_bot

lemma IsPathwiseTemperedPositiveRV.tendsto_neg_mul_exp {θ : ℝ → Ω → Ω} {r : Ω → ℝ}
    (hr : IsPathwiseTemperedPositiveRV θ r) {c : ℝ} (hc : 0 < c) (ω : Ω) :
    Tendsto (fun t : ℝ ↦ r (θ (-t) ω) * Real.exp (-c * t)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun t : ℝ ↦ Real.log (r (θ (-t) ω)) / |-t|) atTop (𝓝 0) :=
    (hr.tendsto_bot ω).comp tendsto_neg_atTop_atBot
  have hev : ∀ᶠ t : ℝ in atTop, r (θ (-t) ω) * Real.exp (-c * t) ≤ Real.exp (-(c / 2) * t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hcomp.eventually (Ioo_mem_nhds (by linarith : -(c / 2) < 0) (by linarith : (0 : ℝ) < c / 2))]
      with t ht ht_mem
    have hlog_le : Real.log (r (θ (-t) ω)) ≤ (c / 2) * t := by
      have habs : |-t| = t := by rw [abs_neg, abs_of_pos ht]
      rw [habs] at ht_mem
      exact (div_le_iff₀ ht).mp ht_mem.2.le
    have hr_le : r (θ (-t) ω) ≤ Real.exp ((c / 2) * t) := by
      rw [← Real.exp_log (hr.pos _)]
      exact Real.exp_le_exp.mpr hlog_le
    calc
      r (θ (-t) ω) * Real.exp (-c * t) ≤ Real.exp ((c / 2) * t) * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right hr_le (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun t ↦ mul_nonneg (hr.pos _).le (Real.exp_pos _).le) hev
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

/-- A random set `D : Ω → Set E` is **pathwise tempered** if every fiber `D ω` is nonempty and
contained in `Metric.closedBall 0 (r ω)` for some pathwise tempered positive random variable `r`. -/
def IsPathwiseTemperedSet [Zero E] (θ : ℝ → Ω → Ω) (D : Ω → Set E) : Prop :=
  (∀ ω : Ω, (D ω).Nonempty) ∧
    ∃ r : Ω → ℝ, IsPathwiseTemperedPositiveRV θ r ∧ ∀ ω : Ω, D ω ⊆ Metric.closedBall (0 : E) (r ω)

/-- The **pathwise tempered universe** `\mathcal{D}` of all pathwise tempered random sets in `E`
over `(Ω, ℱ, θ)`. -/
def pathwiseTemperedUniverse [Zero E] (θ : ℝ → Ω → Ω) : Set (Ω → Set E) :=
  {D : Ω → Set E | IsPathwiseTemperedSet (E := E) θ D}

omit [MeasurableSpace E] in
@[simp, grind =]
lemma mem_pathwiseTemperedUniverse_iff [Zero E] {θ : ℝ → Ω → Ω} {D : Ω → Set E} :
    D ∈ pathwiseTemperedUniverse (E := E) θ ↔ IsPathwiseTemperedSet (E := E) θ D :=
  Iff.rfl

omit [MeasurableSpace E] in
/-- The collection of pathwise tempered random sets forms a universe. -/
theorem isUniverse_pathwiseTemperedUniverse [Zero E] (θ : ℝ → Ω → Ω) :
    IsUniverse (pathwiseTemperedUniverse (E := E) θ) where
  nonempty _ hD := hD.1
  mono _ hD _ hD'_ne hD'_sub :=
    ⟨hD'_ne, let ⟨r, hr, hsub⟩ := hD.2; ⟨r, hr, fun ω ↦ (hD'_sub ω).trans (hsub ω)⟩⟩

omit [MeasurableSpace E] in
lemma pathwiseTemperedUniverse_subset_temperedUniverse [Zero E] (θ : ℝ → Ω → Ω) (P : Measure Ω) :
    pathwiseTemperedUniverse (E := E) θ ⊆ temperedUniverse (E := E) θ P :=
  fun _ ⟨hne, r, hr, hsub⟩ ↦ ⟨hne, r, hr.toIsTemperedPositiveRV P, hsub⟩

/-- **φ-invariance** of a family `A : Ω → Set E`: `φ t ω '' A ω = A (θ t ω)` for all `t ≥ 0`
and `ω ∈ Ω`. -/
def IsPhiInvariant (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → E → E) (A : Ω → Set E) : Prop :=
  ∀ (t : ℝ≥0) (ω : Ω), φ t ω '' A ω = A (θ (t : ℝ) ω)

/-- **Pathwise pullback attraction** of `A` on universe `𝒟`: for every `D ∈ 𝒟` and `ω ∈ Ω`,
`H_d^*(φ(t, θ_{-t} ω, D(θ_{-t} ω)), A(ω)) → 0` as `t → ∞`, expressed in extended Hausdorff
semidistance `Metric.hausdorffESemidist` in `ℝ≥0∞` (guarding against `⊤.toReal = 0`). -/
def IsPullbackAttracting (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → E → E) (𝒟 : Set (Ω → Set E))
    (A : Ω → Set E) : Prop :=
  ∀ D ∈ 𝒟, ∀ ω : Ω,
    Tendsto (fun t : ℝ≥0 ↦
      Metric.hausdorffESemidist (φ t (θ (-(t : ℝ)) ω) '' D (θ (-(t : ℝ)) ω)) (A ω))
      atTop (𝓝 0)

omit [MeasurableSpace Ω] [MeasurableSpace E] in
lemma IsPullbackAttracting.tendsto_hausdorffSemidist {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E}
    {𝒟 : Set (Ω → Set E)} {A : Ω → Set E} (hatt : IsPullbackAttracting θ φ 𝒟 A) :
    ∀ D ∈ 𝒟, ∀ ω : Ω,
      Tendsto (fun t : ℝ≥0 ↦
        Metric.hausdorffSemidist (φ t (θ (-(t : ℝ)) ω) '' D (θ (-(t : ℝ)) ω)) (A ω))
        atTop (𝓝 0) := fun D hD ω ↦ by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hatt D hD ω)
  simpa [Function.comp_def, Metric.hausdorffSemidist_def] using h

/-- A family of nonempty compact subsets `A : Ω → Set E` is a **random compact set** if
`ω ↦ infDist x (A ω)` is `ℱ`-measurable for every `x : E`. -/
def IsRandomCompactSet (A : Ω → Set E) : Prop :=
  (∀ ω : Ω, (A ω).Nonempty ∧ IsCompact (A ω)) ∧
    ∀ x : E, Measurable (fun ω : Ω ↦ Metric.infDist x (A ω))

lemma IsRandomCompactSet.of_singleton [BorelSpace E] {u : Ω → E} (hu : Measurable u) :
    IsRandomCompactSet (fun ω ↦ ({u ω} : Set E)) := by
  refine ⟨fun ω ↦ ⟨singleton_nonempty _, isCompact_singleton⟩, fun x ↦ ?_⟩
  have hdist : Continuous fun y : E ↦ dist x y := continuous_const.dist continuous_id
  simpa only [Function.comp_def, Metric.infDist_singleton] using hdist.measurable.comp hu

/-- A **random attractor**: a family `A : Ω → Set E` of nonempty Borel-measurable compact subsets
of `E` that is `φ`-invariant and pathwise pullback attracting for every `D ∈ 𝒟`. -/
def IsRandomAttractor (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → E → E) (𝒟 : Set (Ω → Set E))
    (A : Ω → Set E) : Prop :=
  (∀ ω : Ω, (A ω).Nonempty ∧ MeasurableSet (A ω) ∧ IsCompact (A ω)) ∧
    IsPhiInvariant θ φ A ∧ IsPullbackAttracting θ φ 𝒟 A

/-- A **pullback absorbing family**: for every `D ∈ 𝒟` and `ω ∈ Ω`, there exists an absorption time
`T_D(ω) ≥ 0` such that `φ(t, θ_{-t} ω, D(θ_{-t} ω)) ⊆ B(ω)` for all `t ≥ T_D(ω)`. -/
def IsPullbackAbsorbing (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → E → E) (𝒟 : Set (Ω → Set E))
    (B : Ω → Set E) : Prop :=
  ∀ D ∈ 𝒟, ∀ ω : Ω, ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t →
    φ t (θ (-(t : ℝ)) ω) '' D (θ (-(t : ℝ)) ω) ⊆ B ω

/-- A **random equilibrium** (`u^* : Ω → E`) of `(θ, φ)`: a measurable map satisfying
`φ t ω (u ω) = u (θ t ω)` for all `t ≥ 0` and `ω ∈ Ω`. -/
def IsRandomEquilibrium (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → E → E) (u : Ω → E) : Prop :=
  Measurable u ∧ ∀ (t : ℝ≥0) (ω : Ω), φ t ω (u ω) = u (θ (t : ℝ) ω)

end UniversesAndAttractors

/-- Singleton invariance equivalence: for a measurable map `u : Ω → E`, the singleton family
`ω ↦ {u ω}` is `φ`-invariant if and only if `u` is a random equilibrium
(`φ t ω (u ω) = u (θ t ω)`). -/
theorem isPhiInvariant_singleton_iff_randomEquilibrium {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E}
    {u : Ω → E} (hu : Measurable u) :
    IsPhiInvariant θ φ (fun ω ↦ {u ω}) ↔ IsRandomEquilibrium θ φ u := by
  simp [IsPhiInvariant, IsRandomEquilibrium, hu, Set.image_singleton,
    Set.singleton_eq_singleton_iff]

/-! ### Compact pullback absorbing attractor existence -/

section TheoremOne

section Candidate

variable {Ω E : Type*} [MetricSpace E]

/-- The ω-limit pullback intersection candidate:
`A(ω) = ⋂_{τ > 0} closure (⋃_{t ≥ τ} φ(t, θ_{-t} ω, B(θ_{-t} ω)))`. -/
def randomAttractorCandidate (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → E → E) (B : Ω → Set E)
    (ω : Ω) : Set E :=
  ⋂ τ : {τ : ℝ≥0 // 0 < τ},
    closure (⋃ t : {t : ℝ≥0 // τ.1 ≤ t}, φ t.1 (θ (-(t.1 : ℝ)) ω) '' B (θ (-(t.1 : ℝ)) ω))

private def tailClosure (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → E → E) (B : Ω → Set E)
    (ω : Ω) (τ : ℝ≥0) : Set E :=
  closure (⋃ t : {t : ℝ≥0 // τ ≤ t}, φ t.1 (θ (-(t.1 : ℝ)) ω) '' B (θ (-(t.1 : ℝ)) ω))

private lemma tailClosure_antitone {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E} {B : Ω → Set E}
    (ω : Ω) {τ₁ τ₂ : ℝ≥0} (h : τ₁ ≤ τ₂) :
    tailClosure θ φ B ω τ₂ ⊆ tailClosure θ φ B ω τ₁ := by
  refine closure_mono (iUnion_subset fun t ↦ ?_)
  exact subset_iUnion_of_subset ⟨t.1, h.trans t.2⟩ Subset.rfl

private lemma tailClosure_nonempty {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E} {B : Ω → Set E}
    (hB_ne : ∀ ω, (B ω).Nonempty) (ω : Ω) (τ : ℝ≥0) :
    (tailClosure θ φ B ω τ).Nonempty := by
  rcases hB_ne (θ (-(τ : ℝ)) ω) with ⟨b, hb⟩
  exact ⟨φ τ (θ (-(τ : ℝ)) ω) b,
    subset_closure (mem_iUnion.mpr ⟨⟨τ, le_rfl⟩, mem_image_of_mem _ hb⟩)⟩

private lemma tailClosure_subset_absorbing {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E} {B : Ω → Set E}
    {𝒟 : Set (Ω → Set E)} (hB_in : B ∈ 𝒟) (hB_abs : IsPullbackAbsorbing θ φ 𝒟 B)
    (hB_comp : ∀ ω, IsCompact (B ω)) (ω : Ω) :
    ∃ T : ℝ≥0, 0 < T ∧ tailClosure θ φ B ω T ⊆ B ω := by
  obtain ⟨T₀, hT₀⟩ := hB_abs B hB_in ω
  refine ⟨T₀ + 1, add_pos_of_nonneg_of_pos T₀.coe_nonneg zero_lt_one, ?_⟩
  refine (hB_comp ω).isClosed.closure_subset_iff.mpr (iUnion_subset fun t ↦ ?_)
  exact hT₀ t.1 (le_trans le_self_add t.2)

private lemma randomAttractorCandidate_subset_absorbing {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E}
    {B : Ω → Set E} {𝒟 : Set (Ω → Set E)} (hB_in : B ∈ 𝒟)
    (hB_abs : IsPullbackAbsorbing θ φ 𝒟 B) (hB_comp : ∀ ω, IsCompact (B ω)) (ω : Ω) :
    randomAttractorCandidate θ φ B ω ⊆ B ω := by
  obtain ⟨T, hT_pos, hT_sub⟩ := tailClosure_subset_absorbing hB_in hB_abs hB_comp ω
  exact (iInter_subset (fun τ : {τ : ℝ≥0 // 0 < τ} ↦ tailClosure θ φ B ω τ.1)
    ⟨T, hT_pos⟩).trans hT_sub

private lemma mem_randomAttractorCandidate_iff_tail {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E}
    {B : Ω → Set E} {ω : Ω} {y : E} :
    y ∈ randomAttractorCandidate θ φ B ω ↔ ∀ τ : ℝ≥0, 0 < τ → y ∈ tailClosure θ φ B ω τ :=
  ⟨fun hy τ hτ ↦ mem_iInter.mp hy ⟨τ, hτ⟩, fun h ↦ mem_iInter.mpr fun τ ↦ h τ.1 τ.2⟩

private lemma isClosed_randomAttractorCandidate (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → E → E)
    (B : Ω → Set E) (ω : Ω) : IsClosed (randomAttractorCandidate θ φ B ω) :=
  isClosed_iInter fun _ ↦ isClosed_closure

private lemma nonempty_compact_randomAttractorCandidate {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E}
    {B : Ω → Set E} {𝒟 : Set (Ω → Set E)} (h𝒟 : IsUniverse 𝒟) (hB_in : B ∈ 𝒟)
    (hB_abs : IsPullbackAbsorbing θ φ 𝒟 B) (hB_comp : ∀ ω, IsCompact (B ω)) (ω : Ω) :
    (randomAttractorCandidate θ φ B ω).Nonempty ∧
      IsCompact (randomAttractorCandidate θ φ B ω) := by
  obtain ⟨T, hT_pos, hT_sub⟩ := tailClosure_subset_absorbing hB_in hB_abs hB_comp ω
  have hK_comp : IsCompact (tailClosure θ φ B ω T) :=
    (hB_comp ω).of_isClosed_subset isClosed_closure hT_sub
  let F : ℕ → Set E := fun n ↦ tailClosure θ φ B ω (T + (n : ℝ≥0))
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ tailClosure_nonempty (h𝒟.nonempty B hB_in) ω _
  have hF_closed : ∀ n, IsClosed (F n) := fun _ ↦ isClosed_closure
  have hF_anti : Antitone F := fun m n hmn ↦
    tailClosure_antitone ω (add_le_add le_rfl (Nat.cast_le.mpr hmn))
  have hF_comp : IsCompact (F 0) := by simpa [F] using hK_comp
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun n ↦ hF_anti (Nat.le_succ n)) hF_ne hF_comp hF_closed
  have hy_all : y ∈ randomAttractorCandidate θ φ B ω := by
    rw [mem_randomAttractorCandidate_iff_tail]
    intro τ _
    obtain ⟨n, hn⟩ := exists_nat_ge (τ : ℝ)
    have hle : τ ≤ T + (n : ℝ≥0) := by
      change (τ : ℝ) ≤ (T : ℝ) + (n : ℝ)
      linarith [T.coe_nonneg]
    exact tailClosure_antitone ω hle (mem_iInter.mp hy n)
  have hA_comp : IsCompact (randomAttractorCandidate θ φ B ω) :=
    (hB_comp ω).of_isClosed_subset (isClosed_randomAttractorCandidate θ φ B ω)
      (randomAttractorCandidate_subset_absorbing hB_in hB_abs hB_comp ω)
  exact ⟨⟨y, hy_all⟩, hA_comp⟩

private lemma exists_seq_tendsto_of_mem_randomAttractorCandidate {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → E → E} {B : Ω → Set E} {ω : Ω} {y : E}
    (hy : y ∈ randomAttractorCandidate θ φ B ω) :
    ∃ (t : ℕ → ℝ≥0) (b : ℕ → E), (∀ n : ℕ, (n : ℝ≥0) + 1 ≤ t n) ∧
      (∀ n : ℕ, b n ∈ B (θ (-(t n : ℝ)) ω)) ∧
      Tendsto (fun n ↦ φ (t n) (θ (-(t n : ℝ)) ω) (b n)) atTop (𝓝 y) := by
  have h_ex : ∀ n : ℕ, ∃ (t : ℝ≥0) (b : E), (n : ℝ≥0) + 1 ≤ t ∧
      b ∈ B (θ (-(t : ℝ)) ω) ∧ dist (φ t (θ (-(t : ℝ)) ω) b) y < 1 / ((n : ℝ) + 1) := by
    intro n
    have hn_pos : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by exact_mod_cast Nat.succ_pos n
    have hy_cl := mem_randomAttractorCandidate_iff_tail.mp hy ((n : ℝ≥0) + 1) hn_pos
    obtain ⟨z, hz_mem, hz_dist⟩ :=
      Metric.mem_closure_iff.mp hy_cl (1 / ((n : ℝ) + 1)) (by positivity)
    rw [mem_iUnion] at hz_mem
    rcases hz_mem with ⟨⟨t, ht⟩, ⟨b, hb, rfl⟩⟩
    exact ⟨t, b, ht, hb, by rwa [dist_comm]⟩
  choose t b ht hb hdist using h_ex
  refine ⟨t, b, ht, hb, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hdist n).trans (lt_of_le_of_lt ?_ hN)⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)

private lemma mem_randomAttractorCandidate_of_tendsto {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E}
    {B : Ω → Set E} {ω : Ω} {t : ℕ → ℝ≥0} {b : ℕ → E} {y : E}
    (ht : Tendsto (fun n ↦ (t n : ℝ)) atTop atTop)
    (hb : ∀ n, b n ∈ B (θ (-(t n : ℝ)) ω))
    (hlim : Tendsto (fun n ↦ φ (t n) (θ (-(t n : ℝ)) ω) (b n)) atTop (𝓝 y)) :
    y ∈ randomAttractorCandidate θ φ B ω := by
  rw [mem_randomAttractorCandidate_iff_tail]
  intro τ _
  rw [tailClosure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp ht (τ : ℝ)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim ε hε
  let N := max N₁ N₂
  have hle : τ ≤ t N := hN₁ N (le_max_left _ _)
  have hmem : φ (t N) (θ (-(t N : ℝ)) ω) (b N) ∈
      ⋃ s : {s : ℝ≥0 // τ ≤ s}, φ s.1 (θ (-(s.1 : ℝ)) ω) '' B (θ (-(s.1 : ℝ)) ω) :=
    mem_iUnion.mpr ⟨⟨t N, hle⟩, ⟨b N, hb N, rfl⟩⟩
  exact ⟨_, hmem, by simpa [dist_comm] using hN₂ N (le_max_right _ _)⟩

end Candidate

section MainTheoremOne

variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]

private lemma isPhiInvariant_randomAttractorCandidate {P : Measure Ω} {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → E → E} {B : Ω → Set E} {𝒟 : Set (Ω → Set E)}
    (hθ : IsMetricDynamicalSystem P θ) (hφ : IsContinuousRDS θ φ)
    (hB_in : B ∈ 𝒟) (hB_abs : IsPullbackAbsorbing θ φ 𝒟 B) (hB_comp : ∀ ω, IsCompact (B ω)) :
    IsPhiInvariant θ φ (randomAttractorCandidate θ φ B) := by
  intro t ω
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, b, hs, hb, hlim⟩ := exists_seq_tendsto_of_mem_randomAttractorCandidate hx
    have hlim' :
        Tendsto (fun n ↦ φ t ω (φ (s n) (θ (-(s n : ℝ)) ω) (b n))) atTop (𝓝 (φ t ω x)) :=
      (hφ.continuous_space t ω).continuousAt.tendsto.comp hlim
    have hshift : ∀ n, θ (-(s n : ℝ)) ω = θ (-((t + s n : ℝ≥0) : ℝ)) (θ (t : ℝ) ω) := fun n ↦ by
      rw [NNReal.coe_add, add_comm (t : ℝ), neg_add, hθ.map_add, hθ.neg_comp_self]
    have hcoc : ∀ n, φ t ω (φ (s n) (θ (-(s n : ℝ)) ω) (b n)) =
        φ (t + s n) (θ (-((t + s n : ℝ≥0) : ℝ)) (θ (t : ℝ) ω)) (b n) := fun n ↦ by
      have harg : θ ((s n : ℝ)) (θ (-((t + s n : ℝ≥0) : ℝ)) (θ (t : ℝ) ω)) = ω := by
        rw [← hshift n, hθ.self_comp_neg]
      rw [hφ.cocycle (s n) t (θ (-((t + s n : ℝ≥0) : ℝ)) (θ (t : ℝ) ω)) (b n), harg, ← hshift n]
    simp_rw [hcoc] at hlim'
    refine mem_randomAttractorCandidate_of_tendsto ?_
      (fun n ↦ by rw [← hshift n]; exact hb n) hlim'
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine ⟨N, fun n hn ↦ ?_⟩
    have hs_ge : (n : ℝ) + 1 ≤ (s n : ℝ) := hs n
    have : (n : ℝ) ≤ (t : ℝ) + (s n : ℝ) := by linarith [t.coe_nonneg]
    simpa [NNReal.coe_add] using le_trans hN (le_trans (Nat.cast_le.mpr hn) this)
  · intro hy
    obtain ⟨r, b, hr, hb, hlim⟩ := exists_seq_tendsto_of_mem_randomAttractorCandidate hy
    obtain ⟨T₀, hT₀⟩ := hB_abs B hB_in ω
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((t : ℝ) + (T₀ : ℝ))
    let s : ℕ → ℝ≥0 := fun n ↦ r (n + N₀) - t
    have hs_ge : ∀ n, t + s n = r (n + N₀) := fun n ↦ by
      have ht_le : t ≤ r (n + N₀) := by
        change (t : ℝ) ≤ (r (n + N₀) : ℝ)
        have hrn := hr (n + N₀)
        change ((n + N₀ : ℕ) : ℝ) + 1 ≤ (r (n + N₀) : ℝ) at hrn
        push_cast at hrn
        linarith [T₀.coe_nonneg]
      exact add_tsub_cancel_of_le ht_le
    have hshift : ∀ n, θ (-(r (n + N₀) : ℝ)) (θ (t : ℝ) ω) = θ (-(s n : ℝ)) ω := fun n ↦ by
      rw [← hs_ge n, NNReal.coe_add, neg_add, add_comm (-(t : ℝ)), hθ.map_add, hθ.neg_comp_self]
    let z : ℕ → E := fun n ↦ φ (s n) (θ (-(s n : ℝ)) ω) (b (n + N₀))
    have hz_mem : ∀ n, z n ∈ B ω := fun n ↦ by
      refine hT₀ (s n) ?_ ⟨b (n + N₀), ?_, rfl⟩
      · change (T₀ : ℝ) ≤ (s n : ℝ)
        have hrn := hr (n + N₀)
        change ((n + N₀ : ℕ) : ℝ) + 1 ≤ (r (n + N₀) : ℝ) at hrn
        have hs_eq : (t : ℝ) + (s n : ℝ) = (r (n + N₀) : ℝ) := by
          exact_mod_cast congrArg NNReal.toReal (hs_ge n)
        push_cast at hrn
        linarith
      · rw [← hshift n]; exact hb (n + N₀)
    obtain ⟨x, hxB, φ_sub, hφ_mono, hx_lim⟩ := (hB_comp ω).isSeqCompact hz_mem
    have hx_cand : x ∈ randomAttractorCandidate θ φ B ω := by
      refine mem_randomAttractorCandidate_of_tendsto ?_ (fun n ↦ ?_) hx_lim
      · rw [tendsto_atTop_atTop]
        intro M
        obtain ⟨K, hK⟩ := exists_nat_ge (M + (t : ℝ))
        refine ⟨K, fun n hn ↦ ?_⟩
        have hkn : K ≤ φ_sub n := le_trans hn (StrictMono.id_le hφ_mono n)
        have hrg := hr (φ_sub n + N₀)
        change ((φ_sub n + N₀ : ℕ) : ℝ) + 1 ≤ (r (φ_sub n + N₀) : ℝ) at hrg
        have hs_eq : (t : ℝ) + (s (φ_sub n) : ℝ) = (r (φ_sub n + N₀) : ℝ) := by
          exact_mod_cast congrArg NNReal.toReal (hs_ge (φ_sub n))
        push_cast at hrg
        have hk' : (K : ℝ) ≤ (φ_sub n : ℝ) := Nat.cast_le.mpr hkn
        linarith
      · rw [← hshift (φ_sub n)]; exact hb (φ_sub n + N₀)
    have hphi_eq : ∀ n, φ t ω (z (φ_sub n)) =
        φ (r (φ_sub n + N₀)) (θ (-(r (φ_sub n + N₀) : ℝ)) (θ (t : ℝ) ω)) (b (φ_sub n + N₀)) :=
      fun n ↦ by
        dsimp [z]
        rw [hshift (φ_sub n), ← hs_ge (φ_sub n), hφ.cocycle (s (φ_sub n)) t, hθ.self_comp_neg]
    have hlim1 : Tendsto (fun n ↦ φ t ω (z (φ_sub n))) atTop (𝓝 (φ t ω x)) :=
      (hφ.continuous_space t ω).continuousAt.tendsto.comp hx_lim
    have hlim2 : Tendsto (fun n ↦ φ t ω (z (φ_sub n))) atTop (𝓝 y) := by
      simp_rw [hphi_eq]
      exact hlim.comp (StrictMono.tendsto_atTop (StrictMono.add_const hφ_mono N₀))
    exact ⟨x, hx_cand, tendsto_nhds_unique hlim1 hlim2⟩

private lemma isPullbackAttracting_randomAttractorCandidate {P : Measure Ω} {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → E → E} {B : Ω → Set E} {𝒟 : Set (Ω → Set E)}
    (hθ : IsMetricDynamicalSystem P θ) (hφ : IsContinuousRDS θ φ)
    (hB_abs : IsPullbackAbsorbing θ φ 𝒟 B)
    (hB_comp : ∀ ω, IsCompact (B ω)) :
    IsPullbackAttracting θ φ 𝒟 (randomAttractorCandidate θ φ B) := by
  intro D hD ω
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨ε_r, hε_r_pos, hε_le⟩ : ∃ ε_r : ℝ, 0 < ε_r ∧ ENNReal.ofReal ε_r ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop), ?_⟩
      calc
        ENNReal.ofReal (ε.toReal / 2) ≤ ENNReal.ofReal ε.toReal :=
          ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = ε := ENNReal.ofReal_toReal htop
  by_contra! hnot
  have hfreq : ∀ T : ℝ≥0, ∃ t ≥ T,
      ENNReal.ofReal ε_r < Metric.hausdorffESemidist
        (φ t (θ (-(t : ℝ)) ω) '' D (θ (-(t : ℝ)) ω)) (randomAttractorCandidate θ φ B ω) := by
    intro T
    obtain ⟨t, ht, hgt⟩ := hnot T
    exact ⟨t, ht, hε_le.trans_lt hgt⟩
  have hpick : ∀ n : ℕ, ∃ (t : ℝ≥0) (x : E), ((n : ℝ≥0) + 1) ≤ t ∧ x ∈ D (θ (-(t : ℝ)) ω) ∧
      ENNReal.ofReal ε_r < Metric.infEDist (φ t (θ (-(t : ℝ)) ω) x)
        (randomAttractorCandidate θ φ B ω) := by
    intro n
    obtain ⟨t, ht_ge, ht_gt⟩ := hfreq ((n : ℝ≥0) + 1)
    rw [Metric.lt_hausdorffESemidist_iff] at ht_gt
    rcases ht_gt with ⟨_, ⟨x, hx, rfl⟩, hx_gt⟩
    exact ⟨t, x, ht_ge, hx, hx_gt⟩
  choose t x ht_ge hx_mem hx_dist using hpick
  obtain ⟨TD, hTD⟩ := hB_abs D hD ω
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (TD : ℝ)
  let y : ℕ → E := fun n ↦ φ (t (n + N₀)) (θ (-(t (n + N₀) : ℝ)) ω) (x (n + N₀))
  have hyB : ∀ n, y n ∈ B ω := fun n ↦ by
    refine hTD (t (n + N₀)) ?_ ⟨x (n + N₀), hx_mem (n + N₀), rfl⟩
    change (TD : ℝ) ≤ (t (n + N₀) : ℝ)
    have h1 : ((n + N₀ : ℕ) : ℝ) + 1 ≤ (t (n + N₀) : ℝ) := ht_ge (n + N₀)
    push_cast at h1; linarith
  obtain ⟨y₀, hy₀B, φ_sub, hφ_mono, hy₀_lim⟩ := (hB_comp ω).isSeqCompact hyB
  have hy₀_cand : y₀ ∈ randomAttractorCandidate θ φ B ω := by
    rw [mem_randomAttractorCandidate_iff_tail]
    intro τ _
    obtain ⟨TDτ, hTDτ⟩ := hB_abs D hD (θ (-(τ : ℝ)) ω)
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((τ : ℝ) + (TDτ : ℝ))
    have hmem_tail : ∀ n ≥ N₁, y (φ_sub n) ∈
        ⋃ s : {s : ℝ≥0 // τ ≤ s}, φ s.1 (θ (-(s.1 : ℝ)) ω) '' B (θ (-(s.1 : ℝ)) ω) := by
      intro n hn
      have hkn : N₁ ≤ φ_sub n := le_trans hn (StrictMono.id_le hφ_mono n)
      have ht_big : τ + TDτ ≤ t (φ_sub n + N₀) := by
        change (τ : ℝ) + (TDτ : ℝ) ≤ (t (φ_sub n + N₀) : ℝ)
        have h1 : ((φ_sub n + N₀ : ℕ) : ℝ) + 1 ≤ (t (φ_sub n + N₀) : ℝ) := ht_ge _
        push_cast at h1
        have : (N₁ : ℝ) ≤ (φ_sub n : ℝ) := Nat.cast_le.mpr hkn
        linarith
      let s : ℝ≥0 := t (φ_sub n + N₀) - τ
      have hts : τ + s = t (φ_sub n + N₀) := add_tsub_cancel_of_le (le_trans le_self_add ht_big)
      have hs_ge : TDτ ≤ s := le_tsub_of_add_le_left ht_big
      have hshift : θ (-(t (φ_sub n + N₀) : ℝ)) ω = θ (-(s : ℝ)) (θ (-(τ : ℝ)) ω) := by
        rw [← hts, NNReal.coe_add, neg_add, add_comm (-(τ : ℝ)), hθ.map_add]
      have hz_mem :
          φ s (θ (-(s : ℝ)) (θ (-(τ : ℝ)) ω)) (x (φ_sub n + N₀)) ∈ B (θ (-(τ : ℝ)) ω) :=
        hTDτ s hs_ge ⟨x (φ_sub n + N₀), by rw [← hshift]; exact hx_mem _, rfl⟩
      have hcoc : y (φ_sub n) = φ τ (θ (-(τ : ℝ)) ω)
          (φ s (θ (-(s : ℝ)) (θ (-(τ : ℝ)) ω)) (x (φ_sub n + N₀))) := by
        dsimp [y]
        rw [← hts, hφ.cocycle s τ, hts, hshift, hθ.self_comp_neg]
      rw [hcoc]
      exact mem_iUnion.mpr ⟨⟨τ, le_rfl⟩, ⟨_, hz_mem, rfl⟩⟩
    exact isClosed_closure.mem_of_tendsto hy₀_lim (eventually_atTop.mpr ⟨N₁, fun n hn ↦
      subset_closure (hmem_tail n hn)⟩)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy₀_lim ε_r hε_r_pos
  have hed : Metric.infEDist (y (φ_sub N₂)) (randomAttractorCandidate θ φ B ω) ≤
      edist (y (φ_sub N₂)) y₀ := Metric.infEDist_le_edist_of_mem hy₀_cand
  have hed_lt : edist (y (φ_sub N₂)) y₀ < ENNReal.ofReal ε_r := by
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hε_r_pos).mpr (hN₂ N₂ le_rfl)
  exact (hed.trans_lt hed_lt).not_gt (hx_dist (φ_sub N₂ + N₀))

/-- Existence of a random attractor from a compact pullback absorbing family: if `(θ, φ)` is a
continuous RDS admitting a compact pullback absorbing family `B ∈ 𝒟`, then
`randomAttractorCandidate θ φ B` is a random attractor in `𝒟`. -/
theorem exists_randomAttractor_of_compact_pullbackAbsorbing [BorelSpace E]
    {P : Measure Ω} {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E} {𝒟 : Set (Ω → Set E)} {B : Ω → Set E}
    (hθ : IsMetricDynamicalSystem P θ) (hφ : IsContinuousRDS θ φ)
    (h𝒟 : IsUniverse 𝒟) (hB_in : B ∈ 𝒟) (hB_abs : IsPullbackAbsorbing θ φ 𝒟 B)
    (hB_comp : ∀ ω : Ω, IsCompact (B ω)) :
    IsRandomAttractor θ φ 𝒟 (randomAttractorCandidate θ φ B) ∧
      randomAttractorCandidate θ φ B ∈ 𝒟 := by
  have hnc := fun ω ↦ nonempty_compact_randomAttractorCandidate h𝒟 hB_in hB_abs hB_comp ω
  refine ⟨⟨fun ω ↦ ⟨(hnc ω).1, (hnc ω).2.isClosed.measurableSet, (hnc ω).2⟩,
      isPhiInvariant_randomAttractorCandidate hθ hφ hB_in hB_abs hB_comp,
      isPullbackAttracting_randomAttractorCandidate hθ hφ hB_abs hB_comp⟩, ?_⟩
  exact h𝒟.mono B hB_in (randomAttractorCandidate θ φ B) (fun ω ↦ (hnc ω).1)
    (randomAttractorCandidate_subset_absorbing hB_in hB_abs hB_comp)

/-- Uniqueness of random attractors within a universe `𝒟`: any two random attractors belonging to
`𝒟` coincide pointwise. -/
theorem unique_randomAttractor {P : Measure Ω} {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → E → E}
    {𝒟 : Set (Ω → Set E)} {A₁ A₂ : Ω → Set E}
    (hθ : IsMetricDynamicalSystem P θ)
    (hA₁_in : A₁ ∈ 𝒟) (hA₂_in : A₂ ∈ 𝒟)
    (hA₁ : IsRandomAttractor θ φ 𝒟 A₁) (hA₂ : IsRandomAttractor θ φ 𝒟 A₂) :
    A₁ = A₂ := by
  have hsub : ∀ {C₁ C₂ : Ω → Set E}, C₁ ∈ 𝒟 → IsRandomAttractor θ φ 𝒟 C₁ →
      IsRandomAttractor θ φ 𝒟 C₂ → ∀ ω, C₁ ω ⊆ C₂ ω := by
    intro C₁ C₂ hC₁_in hC₁ hC₂ ω
    have heq : ∀ t : ℝ≥0, φ t (θ (-(t : ℝ)) ω) '' C₁ (θ (-(t : ℝ)) ω) = C₁ ω := fun t ↦ by
      rw [hC₁.2.1 t (θ (-(t : ℝ)) ω), hθ.self_comp_neg]
    have htend := hC₂.2.2 C₁ hC₁_in ω
    simp_rw [heq] at htend
    have hzero : Metric.hausdorffESemidist (C₁ ω) (C₂ ω) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds htend
    rw [← (hC₂.1 ω).2.2.isClosed.closure_eq]
    exact Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mp hzero
  funext ω
  exact Subset.antisymm (hsub hA₁_in hA₁ hA₂ ω) (hsub hA₂_in hA₂ hA₁ ω)

end MainTheoremOne

/-! ### Non-compactness of positive-radius closed balls in `ℓ²(ℤ, ℝ)` -/

/-- In `lp (fun _ : ℤ ↦ ℝ) 2`, no closed ball of positive radius `r > 0` is compact. -/
theorem not_isCompact_closedBall_lp_two (c : lp (fun _ : ℤ ↦ ℝ) 2) {r : ℝ} (hr : 0 < r) :
    ¬ IsCompact (Metric.closedBall c r) := by
  intro hc
  let e : ℕ → lp (fun _ : ℤ ↦ ℝ) 2 := fun n ↦ c + lp.single 2 (n : ℤ) r
  have he_mem : ∀ n : ℕ, e n ∈ Metric.closedBall c r := fun n ↦ by
    simp [e, dist_eq_norm, lp.norm_single, abs_of_pos hr]
  have he_sep : ∀ {m n : ℕ}, m ≠ n → r ≤ dist (e m) (e n) := fun {m n} hmn ↦ by
    have hm_coord : ((e m - e n) : ℤ → ℝ) (m : ℤ) = r := by
      have hne : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast hmn.symm
      change (c (m : ℤ) + (lp.single 2 (m : ℤ) r : lp (fun _ : ℤ ↦ ℝ) 2) (m : ℤ)) -
          (c (m : ℤ) + (lp.single 2 (n : ℤ) r : lp (fun _ : ℤ ↦ ℝ) 2) (m : ℤ)) = r
      simp [hne]
    have hle : ‖((e m - e n) : ℤ → ℝ) (m : ℤ)‖ ≤ ‖e m - e n‖ :=
      lp.norm_apply_le_norm (by norm_num) (e m - e n) (m : ℤ)
    simpa [hm_coord, dist_eq_norm, abs_of_pos hr] using hle
  obtain ⟨t, ht_fin, hcov⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded (r / 2) (half_pos hr)
  have he_cov : ∀ n : ℕ, ∃ y : t, e n ∈ Metric.ball (y : lp (fun _ : ℤ ↦ ℝ) 2) (r / 2) :=
    fun n ↦ by
      obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (hcov (he_mem n))
      exact ⟨⟨y, hyt⟩, hy⟩
  choose f hf_ball using he_cov
  have : Finite t := ht_fin.to_subtype
  obtain ⟨m, n, hmn, hcmn⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hlt1 : dist (e m) (f m : lp (fun _ : ℤ ↦ ℝ) 2) < r / 2 := mem_ball.mp (hf_ball m)
  have hlt2 : dist (f m : lp (fun _ : ℤ ↦ ℝ) 2) (e n) < r / 2 := by
    rw [hcmn, dist_comm]
    exact mem_ball.mp (hf_ball n)
  linarith [he_sep hmn, dist_triangle (e m) (f m : lp (fun _ : ℤ ↦ ℝ) 2) (e n)]

end TheoremOne

end Papers.arxiv_1408_6128
