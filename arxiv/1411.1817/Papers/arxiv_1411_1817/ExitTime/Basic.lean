module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanial Burch, Marta D'Elia, R. B.
   Lehoucq, "The exit-time problem for a Markov jump process", arXiv:1411.1817 (v1),
   https://arxiv.org/abs/1411.1817, DOI: https://doi.org/10.1140/epjst/e2014-02331-7. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.JumpDirichletHeatKernel.SubMarkovKernel
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import PaperLib.Probability.MarkovProcess.PathStopping
public import Papers.arxiv_1411_1817.Fluctuations
public import Papers.arxiv_1411_1817.MasterEquation

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Generalized Exit Times, Boundary Avoidance, and Volume-Constrained Exit PDE

This module develops the foundational definitions and results for Section 8 (the exit-time
problem) of Nathanial Burch, Marta D'Elia, and R. B. Lehoucq, *The exit-time problem for a Markov
jump process* (`arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under standard
Lean axioms. It is re-exported by `Papers.arxiv_1411_1817.ExitTime`.

## Main declarations

* **Generalized exit time and domain monotonicity**: `generalizedExitTime`,
  `generalizedExitTime_empty`, `generalizedExitTime_anti_domain`,
  `prob_generalizedExitTime_gt_anti_domain`, `prob_generalizedExitTime_le_mono_domain`,
  `prob_generalizedExitTime_empty_le_eq_zero`, and continuous-path `clampedStopTime`
  measurability and compatibility (`measurable_generalizedExitTime_of_isOpen`,
  `clampedStopTime_generalizedExitTime_eq_min`).
* **Almost-sure boundary avoidance and interaction-domain exits**: `IsPureJumpPathFamily`,
  `ae_forall_notMem_frontier_of_isPureJumpPathFamily`, `IsFiniteRangeStepJumpPath`,
  `ae_firstExit_mem_interactionDomain`, `ae_generalizedExitTime_compl_eq_interactionDomain`,
  together with a concrete finite-range compound-Poisson jump-chain witness `cpJumpProcess` on
  `ℝ` built from `truncAlphaStableApproxMeasure`.
* **Backward master operator and volume-constrained exit PDE**: `backwardMasterOp`,
  `integral_mul_confinedMasterOp_eq_integral_mul_backwardMasterOp`, `IsExitDensitySolution`,
  homogeneous Neumann (`Ω_d = ∅`) and homogeneous Dirichlet (`Ω_d = interactionDomain Ω lam`)
  specializations, and `HasInhomNeumannSource`.

## Source correspondence

* Section 8, Eq. (16) (lines 405–409) and lines 402–410, 476:
  `generalizedExitTime`, `generalizedExitTime_anti_domain`,
  `prob_generalizedExitTime_gt_anti_domain`, `prob_generalizedExitTime_le_mono_domain`,
  `prob_generalizedExitTime_empty_le_eq_zero`.
* Section 8, line 413 (boundary avoidance and exit into $\Omega_{\mathcal{I}}$):
  `IsPureJumpPathFamily`, `ae_forall_notMem_frontier_of_isPureJumpPathFamily`,
  `IsFiniteRangeStepJumpPath`, `ae_firstExit_mem_interactionDomain`.
* Section 8, Eq. (17) and lines 435–450 (Dirichlet/Neumann/source $g$):
  `backwardMasterOp`, `IsExitDensitySolution`, `HasInhomNeumannSource`,
  `confinedMasterOp_union_eq_add_source`.
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
open _root_.TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Part 1: Generalized exit time and domain monotonicity -/

section GeneralizedExitTime

variable {E Ω_prob : Type*}

/-- Generalized exit time $T(\omega) = \inf \{ t \ge 0 \mid X_t(\omega) \in \Omega_d \}$ in
$[0, \infty]$ for a stochastic process $X : \mathbb{R} \to \Omega_{\mathrm{prob}} \to E$ and
absorbing region $\Omega_d \subseteq E$. -/
def generalizedExitTime (X : ℝ → Ω_prob → E) (Ω_d : Set E) (ω : Ω_prob) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧ X t ω ∈ Ω_d }

/-- Unfolding equality for `generalizedExitTime`. -/
theorem generalizedExitTime_def (X : ℝ → Ω_prob → E) (Ω_d : Set E) (ω : Ω_prob) :
    generalizedExitTime X Ω_d ω =
      sInf { r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧ X t ω ∈ Ω_d } := by rfl

/-- Evaluation formula for `generalizedExitTime`. -/
@[grind =]
theorem generalizedExitTime_apply (X : ℝ → Ω_prob → E) (Ω_d : Set E) (ω : Ω_prob) :
    generalizedExitTime X Ω_d ω =
      sInf { r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧ X t ω ∈ Ω_d } := by rfl

/-- Upper bound on `generalizedExitTime` from a single hitting time $t \ge 0$ with
$X_t(\omega) \in \Omega_d$. -/
theorem generalizedExitTime_le_of_mem {X : ℝ → Ω_prob → E} {Ω_d : Set E} {ω : Ω_prob} {t : ℝ}
    (ht : 0 ≤ t) (hmem : X t ω ∈ Ω_d) :
    generalizedExitTime X Ω_d ω ≤ ENNReal.ofReal t :=
  sInf_le ⟨t, ht, rfl, hmem⟩

/-- When the absorbing set is empty, the generalized exit time is $+\infty$ everywhere. -/
@[simp, grind =]
theorem generalizedExitTime_empty (X : ℝ → Ω_prob → E) (ω : Ω_prob) :
    generalizedExitTime X ∅ ω = ⊤ := by
  simp [generalizedExitTime_apply]

/-- Lower bound characterization: $r \le T(\omega)$ whenever every hitting time $t \ge 0$ with
$X_t(\omega) \in \Omega_d$ satisfies $r \le \mathrm{ofReal}(t)$. -/
theorem le_generalizedExitTime_iff {X : ℝ → Ω_prob → E} {Ω_d : Set E} {ω : Ω_prob}
    {r : ℝ≥0∞} :
    r ≤ generalizedExitTime X Ω_d ω ↔
      ∀ t : ℝ, 0 ≤ t → X t ω ∈ Ω_d → r ≤ ENNReal.ofReal t := by
  rw [generalizedExitTime_def, le_sInf_iff]
  constructor
  · intro h t ht hmem
    exact h (ENNReal.ofReal t) ⟨t, ht, rfl, hmem⟩
  · rintro h s ⟨t, ht, rfl, hmem⟩
    exact h t ht hmem

/-- Domain antitoneness of the generalized exit time: enlarging the absorbing set $\Omega_{d,1}
\subseteq \Omega_{d,2}$ cannot increase the exit time. -/
theorem generalizedExitTime_anti_domain (X : ℝ → Ω_prob → E) {Ω_d1 Ω_d2 : Set E}
    (hsub : Ω_d1 ⊆ Ω_d2) (ω : Ω_prob) :
    generalizedExitTime X Ω_d2 ω ≤ generalizedExitTime X Ω_d1 ω :=
  sInf_le_sInf fun _ ⟨t, ht, hr, hmem⟩ ↦ ⟨t, ht, hr, hsub hmem⟩

/-- Generalized exit time into a union of absorbing regions equals the minimum of the two
exit times. -/
theorem generalizedExitTime_union (X : ℝ → Ω_prob → E) (Ω_d1 Ω_d2 : Set E) (ω : Ω_prob) :
    generalizedExitTime X (Ω_d1 ∪ Ω_d2) ω =
      min (generalizedExitTime X Ω_d1 ω) (generalizedExitTime X Ω_d2 ω) := by
  refine le_antisymm (le_min
    (generalizedExitTime_anti_domain X subset_union_left ω)
    (generalizedExitTime_anti_domain X subset_union_right ω)) ?_
  rw [le_generalizedExitTime_iff]
  rintro t ht (h1 | h2)
  · exact min_le_of_left_le (generalizedExitTime_le_of_mem ht h1)
  · exact min_le_of_right_le (generalizedExitTime_le_of_mem ht h2)

/-- Antitoneness of survival probability in the absorbing set $\Omega_d$. -/
theorem prob_generalizedExitTime_gt_anti_domain [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) (X : ℝ → Ω_prob → E) {Ω_d1 Ω_d2 : Set E}
    (hsub : Ω_d1 ⊆ Ω_d2) (x : E) (t : ℝ) :
    (prob x) {ω | ENNReal.ofReal t < generalizedExitTime X Ω_d2 ω} ≤
      (prob x) {ω | ENNReal.ofReal t < generalizedExitTime X Ω_d1 ω} :=
  measure_mono fun ω hω ↦ lt_of_lt_of_le hω (generalizedExitTime_anti_domain X hsub ω)

/-- Real-valued antitoneness of survival probability in $\Omega_d$ under a probability law. -/
theorem probReal_generalizedExitTime_gt_anti_domain [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) [∀ y, IsProbabilityMeasure (prob y)]
    (X : ℝ → Ω_prob → E) {Ω_d1 Ω_d2 : Set E} (hsub : Ω_d1 ⊆ Ω_d2) (x : E) (t : ℝ) :
    (prob x).real {ω | ENNReal.ofReal t < generalizedExitTime X Ω_d2 ω} ≤
      (prob x).real {ω | ENNReal.ofReal t < generalizedExitTime X Ω_d1 ω} :=
  measureReal_mono fun ω hω ↦ lt_of_lt_of_le hω (generalizedExitTime_anti_domain X hsub ω)

/-- Monotonicity of the exit-time cumulative distribution function in the absorbing set
$\Omega_d$. -/
theorem prob_generalizedExitTime_le_mono_domain [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) (X : ℝ → Ω_prob → E) {Ω_d1 Ω_d2 : Set E}
    (hsub : Ω_d1 ⊆ Ω_d2) (x : E) (t : ℝ) :
    (prob x) {ω | generalizedExitTime X Ω_d1 ω ≤ ENNReal.ofReal t} ≤
      (prob x) {ω | generalizedExitTime X Ω_d2 ω ≤ ENNReal.ofReal t} :=
  measure_mono fun ω hω ↦ (generalizedExitTime_anti_domain X hsub ω).trans hω

/-- Real-valued monotonicity of the exit-time CDF in $\Omega_d$ under a probability law. -/
theorem probReal_generalizedExitTime_le_mono_domain [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) [∀ y, IsProbabilityMeasure (prob y)]
    (X : ℝ → Ω_prob → E) {Ω_d1 Ω_d2 : Set E} (hsub : Ω_d1 ⊆ Ω_d2) (x : E) (t : ℝ) :
    (prob x).real {ω | generalizedExitTime X Ω_d1 ω ≤ ENNReal.ofReal t} ≤
      (prob x).real {ω | generalizedExitTime X Ω_d2 ω ≤ ENNReal.ofReal t} :=
  measureReal_mono fun ω hω ↦ (generalizedExitTime_anti_domain X hsub ω).trans hω

/-- When $\Omega_d = \emptyset$, the probability of exiting by any finite time $t$ is $0$. -/
theorem prob_generalizedExitTime_empty_le_eq_zero [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) (X : ℝ → Ω_prob → E) (x : E) (t : ℝ) :
    (prob x) {ω | generalizedExitTime X ∅ ω ≤ ENNReal.ofReal t} = 0 := by
  have hempty : {ω | generalizedExitTime X ∅ ω ≤ ENNReal.ofReal t} = ∅ := by
    ext ω
    simp
  rw [hempty, measure_empty]

/-- When $\Omega_d = \emptyset$ and `prob x` is a probability measure, survival past every finite
time $t$ has probability $1$. -/
theorem prob_generalizedExitTime_empty_gt_eq_one [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) [∀ y, IsProbabilityMeasure (prob y)]
    (X : ℝ → Ω_prob → E) (x : E) (t : ℝ) :
    (prob x) {ω | ENNReal.ofReal t < generalizedExitTime X ∅ ω} = 1 := by
  have huniv : {ω | ENNReal.ofReal t < generalizedExitTime X ∅ ω} = Set.univ := by
    ext ω
    simp [ENNReal.ofReal_lt_top]
  rw [huniv, measure_univ]

/-! #### Connection with continuous paths and `clampedStopTime` -/

/-- Evaluation of a continuous path $\omega \in C(\mathbb{R}_{\ge 0}, E)$ at a real time $t$ via
`Real.toNNReal t`. -/
def pathEvalX [TopologicalSpace E] (t : ℝ) (ω : C(ℝ≥0, E)) : E :=
  ω (Real.toNNReal t)

/-- Unfolding equality for `pathEvalX`. -/
theorem pathEvalX_def [TopologicalSpace E] (t : ℝ) (ω : C(ℝ≥0, E)) :
    pathEvalX t ω = ω (Real.toNNReal t) := by rfl

/-- Evaluation formula for `pathEvalX`. -/
@[simp, grind =]
theorem pathEvalX_apply [TopologicalSpace E] (t : ℝ) (ω : C(ℝ≥0, E)) :
    pathEvalX t ω = ω (Real.toNNReal t) := by rfl

/-- On $C(\mathbb{R}_{\ge 0}, E)$, `generalizedExitTime pathEvalX Ω_d ω` equals the infimum over
nonnegative times $s \in \mathbb{R}_{\ge 0}$ where $\omega(s) \in \Omega_d$. -/
theorem generalizedExitTime_pathEvalX_eq [TopologicalSpace E] (Ω_d : Set E) (ω : C(ℝ≥0, E)) :
    generalizedExitTime (pathEvalX (E := E)) Ω_d ω =
      sInf { r : ℝ≥0∞ | ∃ s : ℝ≥0, r = (s : ℝ≥0∞) ∧ ω s ∈ Ω_d } := by
  rw [generalizedExitTime_def]
  congr 1
  ext r
  constructor
  · rintro ⟨t, ht, rfl, hmem⟩
    refine ⟨Real.toNNReal t, ?_, ?_⟩
    · rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t ht]
    · simpa [pathEvalX_apply] using hmem
  · rintro ⟨s, rfl, hmem⟩
    refine ⟨(s : ℝ), s.coe_nonneg, ENNReal.ofReal_coe_nnreal.symm, ?_⟩
    simpa [pathEvalX_apply] using hmem

/-- The clamped finite-horizon exit time `clampedStopTime t (generalizedExitTime pathEvalX Ω_d)`
coincides with $\min(t, T_{\Omega_d}(\omega))$ in $[0, \infty]$. -/
theorem clampedStopTime_generalizedExitTime_eq_min [TopologicalSpace E]
    (t : ℝ≥0) (Ω_d : Set E) (ω : C(ℝ≥0, E)) :
    ((clampedStopTime t (generalizedExitTime (pathEvalX (E := E)) Ω_d) ω : ℝ≥0) : ℝ≥0∞) =
      min (t : ℝ≥0∞) (generalizedExitTime (pathEvalX (E := E)) Ω_d ω) := by
  rw [clampedStopTime_apply, ENNReal.coe_toNNReal]
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)

/-- When $T_{\Omega_d}(\omega) \le t$, the clamped stopping time recovers the exact generalized
exit time. -/
theorem generalizedExitTime_eq_clampedStopTime_of_le [TopologicalSpace E]
    {t : ℝ≥0} {Ω_d : Set E} {ω : C(ℝ≥0, E)}
    (hle : generalizedExitTime (pathEvalX (E := E)) Ω_d ω ≤ (t : ℝ≥0∞)) :
    generalizedExitTime (pathEvalX (E := E)) Ω_d ω =
      (clampedStopTime t (generalizedExitTime (pathEvalX (E := E)) Ω_d) ω : ℝ≥0∞) := by
  rw [clampedStopTime_generalizedExitTime_eq_min, min_eq_right hle]

/-- On $C(\mathbb{R}_{\ge 0}, E)$, the generalized exit time into any open absorbing set
$\Omega_d$ is Borel measurable. -/
theorem measurable_generalizedExitTime_of_isOpen [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {Ω_d : Set E} (hΩ : IsOpen Ω_d) :
    Measurable (generalizedExitTime (pathEvalX (E := E)) Ω_d) := by
  refine measurable_of_Iio fun r ↦ ?_
  have hpre : generalizedExitTime (pathEvalX (E := E)) Ω_d ⁻¹' Iio r =
      ⋃ q : {q : ℚ // 0 ≤ q ∧ ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ≥0∞) < r},
        (fun ω : C(ℝ≥0, E) ↦ ω (Real.toNNReal (q.1 : ℝ))) ⁻¹' Ω_d := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, Subtype.exists]
    constructor
    · intro hlt
      rw [generalizedExitTime_pathEvalX_eq, sInf_lt_iff] at hlt
      rcases hlt with ⟨_, ⟨s, rfl, hmem⟩, hsr⟩
      have hopen_pre : IsOpen {u : ℝ≥0 | ω u ∈ Ω_d} := hΩ.preimage ω.continuous
      rcases Metric.isOpen_iff.mp hopen_pre s hmem with ⟨δ, hδ_pos, hδ⟩
      have hsub : ∃ r0 : ℝ≥0, s < r0 ∧ (r0 : ℝ≥0∞) ≤ r ∧ r0 < s + Real.toNNReal δ := by
        cases r with
        | top =>
          refine ⟨s + Real.toNNReal (δ / 2), ?_, le_top, ?_⟩
          · exact lt_add_of_pos_right s (Real.toNNReal_pos.mpr (half_pos hδ_pos))
          · gcongr
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (half_pos hδ_pos).le,
              Real.coe_toNNReal _ hδ_pos.le]
            exact half_lt_self hδ_pos
        | coe r0 =>
          have hsr0 : s < r0 := ENNReal.coe_lt_coe.mp hsr
          refine ⟨min r0 (s + Real.toNNReal (δ / 2)), lt_min hsr0 ?_,
            ENNReal.coe_le_coe.mpr (min_le_left _ _), ?_⟩
          · exact lt_add_of_pos_right s (Real.toNNReal_pos.mpr (half_pos hδ_pos))
          · refine (min_le_right _ _).trans_lt ?_
            gcongr
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (half_pos hδ_pos).le,
              Real.coe_toNNReal _ hδ_pos.le]
            exact half_lt_self hδ_pos
      rcases hsub with ⟨r0, hsr0, hr0r, hr0δ⟩
      obtain ⟨q, hsq, hqr0⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hsr0)
      have hq0 : 0 ≤ q := by exact_mod_cast (s.coe_nonneg.trans hsq.le)
      have hq_nn : Real.toNNReal (q : ℝ) < r0 := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hq0)]
        exact hqr0
      have hq_lt_r : ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ≥0∞) < r :=
        (ENNReal.coe_lt_coe.mpr hq_nn).trans_le hr0r
      refine ⟨q, ⟨hq0, hq_lt_r⟩, hδ ?_⟩
      rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
      have hq_coe : (Real.toNNReal (q : ℝ) : ℝ) = q :=
        Real.coe_toNNReal _ (by exact_mod_cast hq0)
      have hr0_coe : (r0 : ℝ) < (s : ℝ) + δ := by
        have := NNReal.coe_lt_coe.mpr hr0δ
        rwa [NNReal.coe_add, Real.coe_toNNReal _ hδ_pos.le] at this
      constructor <;> linarith
    · rintro ⟨q, ⟨hq0, hqr⟩, hmem⟩
      have hle : generalizedExitTime (pathEvalX (E := E)) Ω_d ω ≤ ENNReal.ofReal (q : ℝ) :=
        generalizedExitTime_le_of_mem (by exact_mod_cast hq0) hmem
      refine lt_of_le_of_lt hle ?_
      rwa [← Real.coe_toNNReal (q : ℝ) (by exact_mod_cast hq0), ENNReal.ofReal_coe_nnreal]
  rw [hpre]
  exact MeasurableSet.iUnion fun q ↦
    hΩ.measurableSet.preimage (ContinuousMap.measurable_eval (Real.toNNReal (q.1 : ℝ)))

/-- Borel measurability of the clamped exit time `clampedStopTime t (generalizedExitTime ...)`
for open absorbing sets $\Omega_d$. -/
theorem measurable_clampedStopTime_generalizedExitTime_of_isOpen [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {Ω_d : Set E} (hΩ : IsOpen Ω_d) (t : ℝ≥0) :
    Measurable (clampedStopTime t (generalizedExitTime (pathEvalX (E := E)) Ω_d)) :=
  measurable_clampedStopTime (measurable_generalizedExitTime_of_isOpen hΩ) t

end GeneralizedExitTime

/-! ### Part 2: Almost-sure boundary avoidance and pure-jump exit into $\Omega_{\mathcal{I}}$ -/

section BoundaryAvoidance

/-- A family `(prob, X, jumpState)` is a pure-jump path family dominated by a reference measure
`μ` if each `prob x` is a probability measure starting almost surely at `x`, every trajectory
takes values exclusively in `{X 0 ω} ∪ {jumpState n ω | n : ℕ}` for all `t ≥ 0`, and each
post-jump state law `(prob x).map (jumpState n)` is measurable and absolutely continuous with
respect to `μ`. -/
def IsPureJumpPathFamily {E Ω_prob : Type*} [MeasurableSpace E] [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) (X : ℝ → Ω_prob → E) (jumpState : ℕ → Ω_prob → E)
    (μ : Measure E := by volume_tac) : Prop :=
  (∀ x, IsProbabilityMeasure (prob x)) ∧
  (∀ x, ∀ᵐ ω ∂prob x, X 0 ω = x) ∧
  (∀ t ≥ 0, ∀ ω, X t ω = X 0 ω ∨ ∃ n : ℕ, X t ω = jumpState n ω) ∧
  (∀ x n, Measurable (jumpState n) ∧ (prob x).map (jumpState n) ≪ μ)

/-- Unfolding equality for `IsPureJumpPathFamily`. -/
theorem isPureJumpPathFamily_def {E Ω_prob : Type*} [MeasurableSpace E] [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) (X : ℝ → Ω_prob → E) (jumpState : ℕ → Ω_prob → E)
    (μ : Measure E) :
    IsPureJumpPathFamily prob X jumpState μ =
      ((∀ x, IsProbabilityMeasure (prob x)) ∧
       (∀ x, ∀ᵐ ω ∂prob x, X 0 ω = x) ∧
       (∀ t ≥ 0, ∀ ω, X t ω = X 0 ω ∨ ∃ n : ℕ, X t ω = jumpState n ω) ∧
       (∀ x n, Measurable (jumpState n) ∧ (prob x).map (jumpState n) ≪ μ)) := by rfl

/-- Characterization equivalence for `IsPureJumpPathFamily`. -/
@[simp, grind =]
theorem isPureJumpPathFamily_iff {E Ω_prob : Type*} [MeasurableSpace E] [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) (X : ℝ → Ω_prob → E) (jumpState : ℕ → Ω_prob → E)
    (μ : Measure E) :
    IsPureJumpPathFamily prob X jumpState μ ↔
      (∀ x, IsProbabilityMeasure (prob x)) ∧
      (∀ x, ∀ᵐ ω ∂prob x, X 0 ω = x) ∧
      (∀ t ≥ 0, ∀ ω, X t ω = X 0 ω ∨ ∃ n : ℕ, X t ω = jumpState n ω) ∧
      (∀ x n, Measurable (jumpState n) ∧ (prob x).map (jumpState n) ≪ μ) := by rfl

/-- Almost-sure boundary avoidance for pure-jump path families: if $x \notin \partial \Omega$
and $\mu(\partial \Omega) = 0$, then almost surely $X_t \notin \partial \Omega$ simultaneously
for all $t \ge 0$. -/
theorem ae_forall_notMem_frontier_of_isPureJumpPathFamily {E Ω_prob : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω_prob]
    {prob : E → Measure Ω_prob} {X : ℝ → Ω_prob → E} {jumpState : ℕ → Ω_prob → E}
    {μ : Measure E} (hjump : IsPureJumpPathFamily prob X jumpState μ) {Ω : Set E} {x : E}
    (hx : x ∉ frontier Ω) (hfront : μ (frontier Ω) = 0) :
    ∀ᵐ ω ∂prob x, ∀ t ≥ 0, X t ω ∉ frontier Ω := by
  have hzero : ∀ n : ℕ, ∀ᵐ ω ∂prob x, jumpState n ω ∉ frontier Ω := by
    intro n
    rw [ae_iff]
    have hset : {ω | ¬ jumpState n ω ∉ frontier Ω} = jumpState n ⁻¹' frontier Ω := by
      ext ω; simp
    rw [hset, ← Measure.map_apply (hjump.2.2.2 x n).1 isClosed_frontier.measurableSet]
    exact (hjump.2.2.2 x n).2 hfront
  filter_upwards [hjump.2.1 x, ae_all_iff.mpr hzero] with ω hinit hstates t ht
  rcases hjump.2.2.1 t ht ω with h0 | ⟨n, hn⟩
  · rwa [h0, hinit]
  · rw [hn]
    exact hstates n

/-- Corollary for open domains: if $\Omega$ is open, $x \in \Omega$, and
$\mu(\partial \Omega) = 0$, then almost surely $X_t \notin \partial \Omega$ for all $t \ge 0$. -/
theorem ae_forall_notMem_frontier_of_isOpen {E Ω_prob : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω_prob]
    {prob : E → Measure Ω_prob} {X : ℝ → Ω_prob → E} {jumpState : ℕ → Ω_prob → E}
    {μ : Measure E} (hjump : IsPureJumpPathFamily prob X jumpState μ) {Ω : Set E}
    (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) (hfront : μ (frontier Ω) = 0) :
    ∀ᵐ ω ∂prob x, ∀ t ≥ 0, X t ω ∉ frontier Ω :=
  ae_forall_notMem_frontier_of_isPureJumpPathFamily hjump
    (fun hmem ↦ (hΩ.frontier_eq.symm ▸ hmem).2 hx) hfront

/-- Step-jump path specification with finite jump range $\lambda > 0$: trajectories evolve
piecewise constantly along strictly increasing, diverging jump times `jumpTime n` and sequential
post-jump states `jumpState n` separated by distance strictly less than $\lambda$. -/
def IsFiniteRangeStepJumpPath {E Ω_prob : Type*} [PseudoMetricSpace E] [MeasurableSpace Ω_prob]
    (prob : E → Measure Ω_prob) (X : ℝ → Ω_prob → E) (jumpTime : ℕ → Ω_prob → ℝ)
    (jumpState : ℕ → Ω_prob → E) (lam : ℝ) : Prop :=
  0 < lam ∧
  (∀ x, IsProbabilityMeasure (prob x)) ∧
  (∀ x, ∀ᵐ ω ∂prob x, X 0 ω = x) ∧
  (∀ x, ∀ᵐ ω ∂prob x,
    0 < jumpTime 0 ω ∧ StrictMono (fun n ↦ jumpTime n ω) ∧
      Tendsto (fun n ↦ jumpTime n ω) atTop atTop) ∧
  (∀ x, ∀ᵐ ω ∂prob x,
    (∀ t, 0 ≤ t → t < jumpTime 0 ω → X t ω = X 0 ω) ∧
    ∀ n t, jumpTime n ω ≤ t → t < jumpTime (n + 1) ω → X t ω = jumpState n ω) ∧
  (∀ x, ∀ᵐ ω ∂prob x,
    dist (jumpState 0 ω) (X 0 ω) < lam ∧ ∀ n, dist (jumpState (n + 1) ω) (jumpState n ω) < lam)

/-- Unfolding equality for `IsFiniteRangeStepJumpPath`. -/
theorem isFiniteRangeStepJumpPath_def {E Ω_prob : Type*} [PseudoMetricSpace E]
    [MeasurableSpace Ω_prob] (prob : E → Measure Ω_prob) (X : ℝ → Ω_prob → E)
    (jumpTime : ℕ → Ω_prob → ℝ) (jumpState : ℕ → Ω_prob → E) (lam : ℝ) :
    IsFiniteRangeStepJumpPath prob X jumpTime jumpState lam =
      (0 < lam ∧
       (∀ x, IsProbabilityMeasure (prob x)) ∧
       (∀ x, ∀ᵐ ω ∂prob x, X 0 ω = x) ∧
       (∀ x, ∀ᵐ ω ∂prob x,
         0 < jumpTime 0 ω ∧ StrictMono (fun n ↦ jumpTime n ω) ∧
           Tendsto (fun n ↦ jumpTime n ω) atTop atTop) ∧
       (∀ x, ∀ᵐ ω ∂prob x,
         (∀ t, 0 ≤ t → t < jumpTime 0 ω → X t ω = X 0 ω) ∧
         ∀ n t, jumpTime n ω ≤ t → t < jumpTime (n + 1) ω → X t ω = jumpState n ω) ∧
       (∀ x, ∀ᵐ ω ∂prob x,
         dist (jumpState 0 ω) (X 0 ω) < lam ∧
           ∀ n, dist (jumpState (n + 1) ω) (jumpState n ω) < lam)) := by rfl

/-- Characterization equivalence for `IsFiniteRangeStepJumpPath`. -/
@[simp, grind =]
theorem isFiniteRangeStepJumpPath_iff {E Ω_prob : Type*} [PseudoMetricSpace E]
    [MeasurableSpace Ω_prob] (prob : E → Measure Ω_prob) (X : ℝ → Ω_prob → E)
    (jumpTime : ℕ → Ω_prob → ℝ) (jumpState : ℕ → Ω_prob → E) (lam : ℝ) :
    IsFiniteRangeStepJumpPath prob X jumpTime jumpState lam ↔
      0 < lam ∧
      (∀ x, IsProbabilityMeasure (prob x)) ∧
      (∀ x, ∀ᵐ ω ∂prob x, X 0 ω = x) ∧
      (∀ x, ∀ᵐ ω ∂prob x,
        0 < jumpTime 0 ω ∧ StrictMono (fun n ↦ jumpTime n ω) ∧
          Tendsto (fun n ↦ jumpTime n ω) atTop atTop) ∧
      (∀ x, ∀ᵐ ω ∂prob x,
        (∀ t, 0 ≤ t → t < jumpTime 0 ω → X t ω = X 0 ω) ∧
        ∀ n t, jumpTime n ω ≤ t → t < jumpTime (n + 1) ω → X t ω = jumpState n ω) ∧
      (∀ x, ∀ᵐ ω ∂prob x,
        dist (jumpState 0 ω) (X 0 ω) < lam ∧
          ∀ n, dist (jumpState (n + 1) ω) (jumpState n ω) < lam) := by rfl

private lemma step_eval_lt_of_firstExit {E : Type*} {X : ℝ → E} {jumpTime : ℕ → ℝ}
    {jumpState : ℕ → E} {Ω : Set E} (hx : X 0 ∈ Ω)
    (hτ_mono : StrictMono jumpTime) (hτ_top : Tendsto jumpTime atTop atTop)
    (hX0 : ∀ t, 0 ≤ t → t < jumpTime 0 → X t = X 0)
    (hXn : ∀ n t, jumpTime n ≤ t → t < jumpTime (n + 1) → X t = jumpState n)
    {n₀ : ℕ} (hprev : ∀ m < n₀, jumpState m ∈ Ω) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < jumpTime n₀) :
    X t ∈ Ω := by
  by_cases ht_init : t < jumpTime 0
  · rwa [hX0 t ht0 ht_init]
  · have ht_ge : jumpTime 0 ≤ t := not_lt.mp ht_init
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hτ_top (t + 1)).exists
    let S : Finset ℕ := (Finset.range (N + 1)).filter fun m ↦ jumpTime m ≤ t
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht_ge⟩⟩
    let k : ℕ := S.max' hS_ne
    have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
    have hk_le : jumpTime k ≤ t := (Finset.mem_filter.mp hk_mem).2
    have hk_lt_n0 : k < n₀ := by
      by_contra hge
      have hn0_le : jumpTime n₀ ≤ jumpTime k := hτ_mono.monotone (not_lt.mp hge)
      linarith
    have hk1_gt : t < jumpTime (k + 1) := by
      by_contra hle
      have hk1_le : jumpTime (k + 1) ≤ t := not_lt.mp hle
      have hk1_lt_N : k + 1 < N + 1 := by
        by_contra hge
        have hN_le : N ≤ k + 1 := by omega
        have := hτ_mono.monotone hN_le
        linarith
      have hk1_mem : k + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt_N, hk1_le⟩
      have := Finset.le_max' S (k + 1) hk1_mem
      omega
    rw [hXn k t hk_le hk1_gt]
    exact hprev k hk_lt_n0

/-- Almost surely under a finite-range step-jump process starting at $x \in \Omega$, at the first
exit index $n_0$ from $\Omega$, the generalized exit time out of $\Omega$ equals
`ENNReal.ofReal (jumpTime n₀ ω)` and the exit state $X_{\tau}(\omega)$ lies in the interaction
domain $\Omega_{\mathcal{I}}$. -/
theorem ae_firstExit_mem_interactionDomain {E Ω_prob : Type*} [PseudoMetricSpace E]
    [MeasurableSpace Ω_prob] {prob : E → Measure Ω_prob} {X : ℝ → Ω_prob → E}
    {jumpTime : ℕ → Ω_prob → ℝ} {jumpState : ℕ → Ω_prob → E} {lam : ℝ}
    (hstep : IsFiniteRangeStepJumpPath prob X jumpTime jumpState lam)
    {Ω : Set E} {x : E} (hx : x ∈ Ω) :
    ∀ᵐ ω ∂prob x, ∀ n₀ : ℕ, jumpState n₀ ω ∉ Ω → (∀ m < n₀, jumpState m ω ∈ Ω) →
      generalizedExitTime X Ωᶜ ω = ENNReal.ofReal (jumpTime n₀ ω) ∧
      generalizedExitTime X (interactionDomain Ω lam) ω = ENNReal.ofReal (jumpTime n₀ ω) ∧
      X (jumpTime n₀ ω) ω = jumpState n₀ ω ∧
      X (jumpTime n₀ ω) ω ∈ interactionDomain Ω lam := by
  filter_upwards [hstep.2.2.1 x, hstep.2.2.2.1 x, hstep.2.2.2.2.1 x, hstep.2.2.2.2.2 x]
    with ω hinit ⟨hτ0, hτ_mono, hτ_top⟩ ⟨hX0, hXn⟩ ⟨hd0, hdn⟩ n₀ hn₀ hprev
  have hτ_pos : 0 ≤ jumpTime n₀ ω := (hτ0.trans_le (hτ_mono.monotone (Nat.zero_le n₀))).le
  have hX_eq : X (jumpTime n₀ ω) ω = jumpState n₀ ω :=
    hXn n₀ (jumpTime n₀ ω) le_rfl (hτ_mono (Nat.lt_succ_self n₀))
  have h_in_I : jumpState n₀ ω ∈ interactionDomain Ω lam := by
    rw [mem_interactionDomain_iff_dist]
    refine ⟨?_, hn₀⟩
    cases n₀ with
    | zero => exact ⟨x, hx, by simpa [hinit] using hd0⟩
    | succ m => exact ⟨jumpState m ω, hprev m (Nat.lt_succ_self m), hdn m⟩
  have hX_mem_I : X (jumpTime n₀ ω) ω ∈ interactionDomain Ω lam := hX_eq ▸ h_in_I
  have hT_compl : generalizedExitTime X Ωᶜ ω = ENNReal.ofReal (jumpTime n₀ ω) := by
    refine le_antisymm (generalizedExitTime_le_of_mem hτ_pos (by rwa [hX_eq])) ?_
    rw [le_generalizedExitTime_iff]
    intro t ht hmem
    by_contra hlt
    have h_t_lt : t < jumpTime n₀ ω := by
      have hnot : ENNReal.ofReal t < ENNReal.ofReal (jumpTime n₀ ω) := not_le.mp hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (hτ0.trans_le (hτ_mono.monotone (Nat.zero_le n₀)))).mp
        hnot
    exact hmem (step_eval_lt_of_firstExit (hinit.symm ▸ hx) hτ_mono hτ_top hX0 hXn hprev ht
      h_t_lt)
  have hT_I : generalizedExitTime X (interactionDomain Ω lam) ω = ENNReal.ofReal (jumpTime n₀ ω) :=
    le_antisymm (generalizedExitTime_le_of_mem hτ_pos hX_mem_I)
      (hT_compl ▸ generalizedExitTime_anti_domain X (interactionDomain_subset_compl Ω lam) ω)
  exact ⟨hT_compl, hT_I, hX_eq, hX_mem_I⟩

/-- Almost surely for a finite-range step-jump process starting at $x \in \Omega$, the exit time
from $\Omega$ coincides with the exit time into the interaction domain $\Omega_{\mathcal{I}}$. -/
theorem ae_generalizedExitTime_compl_eq_interactionDomain {E Ω_prob : Type*} [PseudoMetricSpace E]
    [MeasurableSpace Ω_prob] {prob : E → Measure Ω_prob} {X : ℝ → Ω_prob → E}
    {jumpTime : ℕ → Ω_prob → ℝ} {jumpState : ℕ → Ω_prob → E} {lam : ℝ}
    (hstep : IsFiniteRangeStepJumpPath prob X jumpTime jumpState lam)
    {Ω : Set E} {x : E} (hx : x ∈ Ω) :
    ∀ᵐ ω ∂prob x,
      generalizedExitTime X Ωᶜ ω = generalizedExitTime X (interactionDomain Ω lam) ω := by
  classical
  filter_upwards [hstep.2.2.1 x, hstep.2.2.2.1 x, hstep.2.2.2.2.1 x,
    ae_firstExit_mem_interactionDomain hstep hx] with ω hinit ⟨_, hτ_mono, hτ_top⟩ ⟨hX0, hXn⟩
    hfirst
  by_cases hex : ∃ n : ℕ, jumpState n ω ∉ Ω
  · let n₀ : ℕ := Nat.find hex
    rcases hfirst n₀ (Nat.find_spec hex) (fun m hm ↦ not_not.mp (Nat.find_min hex hm)) with
      ⟨h1, h2, _⟩
    exact h1.trans h2.symm
  · have hall : ∀ n : ℕ, jumpState n ω ∈ Ω := fun n ↦ not_not.mp (not_exists.mp hex n)
    have hX_all : ∀ t ≥ 0, X t ω ∈ Ω := by
      intro t ht
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hτ_top (t + 1)).exists
      exact step_eval_lt_of_firstExit (hinit.symm ▸ hx) hτ_mono hτ_top hX0 hXn
        (fun m _ ↦ hall m) ht (lt_of_lt_of_le (lt_add_one t) hN)
    have hT_compl : generalizedExitTime X Ωᶜ ω = ⊤ := by
      rw [eq_top_iff, le_generalizedExitTime_iff]
      intro t ht hmem
      exact absurd (hX_all t ht) hmem
    have hT_I : generalizedExitTime X (interactionDomain Ω lam) ω = ⊤ :=
      eq_top_iff.mpr (hT_compl ▸ generalizedExitTime_anti_domain X
        (interactionDomain_subset_compl Ω lam) ω)
    exact hT_compl.trans hT_I.symm

/-! #### Concrete finite-range compound-Poisson jump chain witness on `ℝ` -/

/-- Uniform jump distribution on $(-1, 1)$ realized as `truncAlphaStableApproxMeasure 2 (-1) 1 1`.
-/
def unifJumpMeasure : Measure ℝ :=
  truncAlphaStableApproxMeasure 2 (-1) 1 1

/-- Unfolding equality for `unifJumpMeasure`. -/
theorem unifJumpMeasure_def :
    unifJumpMeasure = truncAlphaStableApproxMeasure 2 (-1) 1 1 := by rfl

private lemma truncAlphaStableApprox_unif_eq (y : ℝ) :
    truncAlphaStableApprox 2 (-1) 1 1 y =
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) y := by
  rw [truncAlphaStableApprox_def]
  by_cases hy : |y| < 1
  · have hy_mem : y ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy
    rw [ite_eq_left hy, indicator_of_mem hy_mem]
    norm_num
  · have hy_not : y ∉ Ioo (-1 : ℝ) 1 := fun hmem ↦ hy (abs_lt.mpr hmem)
    rw [ite_eq_right hy, ite_eq_right hy, indicator_of_notMem hy_not]

/-- `unifJumpMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnifJumpMeasure : IsProbabilityMeasure unifJumpMeasure := by
  refine ⟨?_⟩
  rw [unifJumpMeasure_def, truncAlphaStableApproxMeasure_def, withDensity_apply _ .univ,
    Measure.restrict_univ]
  have heq : (fun y ↦ ENNReal.ofReal (truncAlphaStableApprox 2 (-1) 1 1 y)) =
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) := by
    ext y
    rw [truncAlphaStableApprox_unif_eq]
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1 <;> simp [hy]
  rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
  have h2 : (ENNReal.ofReal (1 - -1) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- `unifJumpMeasure` is absolutely continuous with respect to Lebesgue measure. -/
theorem unifJumpMeasure_absolutelyContinuous : unifJumpMeasure ≪ volume := by
  rw [unifJumpMeasure_def, truncAlphaStableApproxMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- Almost surely under `unifJumpMeasure`, jump increments have norm `< 1`. -/
theorem ae_abs_lt_one_unifJumpMeasure : ∀ᵐ z ∂unifJumpMeasure, |z| < 1 := by
  rw [ae_iff, unifJumpMeasure_def, truncAlphaStableApproxMeasure_def]
  have hS : {a : ℝ | ¬ |a| < 1} = {a : ℝ | 1 ≤ |a|} := by ext a; simp
  rw [hS, withDensity_apply _ (measurableSet_le measurable_const continuous_abs.measurable)]
  refine (setLIntegral_congr_fun
    (measurableSet_le measurable_const continuous_abs.measurable) fun y hy ↦ ?_).trans
    lintegral_zero
  rw [truncAlphaStableApprox_of_ge hy hy, ENNReal.ofReal_zero]

/-- Sample space $\mathbb{R} \times (\mathbb{N} \to \mathbb{R}_{\ge 0}) \times (\mathbb{N} \to
\mathbb{R})$ for the canonical finite-range compound-Poisson jump chain. -/
abbrev CPJumpSample : Type := ℝ × (ℕ → ℝ≥0) × (ℕ → ℝ)

/-- Initial-position-indexed probability measure family for the uniform finite-range compound
Poisson jump process on `ℝ`. -/
def cpJumpProb (x : ℝ) : Measure CPJumpSample :=
  (Measure.dirac x).prod (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ unifJumpMeasure))

/-- Trajectory of the canonical finite-range compound-Poisson jump process on `ℝ`. -/
def cpJumpProcess (t : ℝ) (ω : CPJumpSample) : ℝ :=
  ω.1 + ∑ k ∈ Finset.range (poissonCountingProcess 1 (Real.toNNReal t) ω.2.1), ω.2.2 k

/-- Jump times $T_{n+1}$ of the canonical compound-Poisson jump process. -/
def cpJumpTime (n : ℕ) (ω : CPJumpSample) : ℝ :=
  ((arrival (fun k (w : ℕ → ℝ≥0) ↦ w k) (n + 1) ω.2.1 : ℝ≥0) : ℝ)

/-- Post-jump states $X_{T_{n+1}}$ of the canonical compound-Poisson jump process. -/
def cpJumpState (n : ℕ) (ω : CPJumpSample) : ℝ :=
  ω.1 + ∑ k ∈ Finset.range (n + 1), ω.2.2 k

private lemma measurable_cpJumpState (n : ℕ) : Measurable (cpJumpState n) := by
  refine measurable_fst.add (Finset.measurable_sum _ fun k _ ↦ ?_)
  exact (measurable_pi_apply k).comp measurable_snd.snd

private lemma ae_pos_unitExpSeqLaw : ∀ᵐ w ∂unitExpSeqLaw, ∀ k : ℕ, 0 < w k := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  rw [ae_all_iff]
  intro k
  have hlaw : HasLaw (fun w : ℕ → ℝ≥0 ↦ w k) (nnrealExpMeasure 1) unitExpSeqLaw := by
    rw [unitExpSeqLaw_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) k).hasLaw
  have hnull : (nnrealExpMeasure 1) {0} = 0 := by
    rw [nnrealExpMeasure_def,
      Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0)]
    have hpre : Real.toNNReal ⁻¹' {0} = Iic (0 : ℝ) := by
      ext y; simp [Real.toNNReal_eq_zero]
    have hle : Iic (0 : ℝ) = {a : ℝ | ¬ 0 < a} := by ext y; simp
    rw [hpre, hle]
    exact ae_iff.mp (ae_pos_expMeasure 1)
  rw [ae_iff]
  have hset : {w : ℕ → ℝ≥0 | ¬ 0 < w k} = (fun w ↦ w k) ⁻¹' {0} := by
    ext w; simp [pos_iff_ne_zero]
  rw [hset, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton 0), hlaw.map_eq,
    hnull]

private lemma map_snd_fst_cpJumpProb (x : ℝ) :
    (cpJumpProb x).map (Prod.fst ∘ Prod.snd) = unitExpSeqLaw := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  rw [cpJumpProb, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_snd_cpJumpProb (x : ℝ) :
    (cpJumpProb x).map (Prod.snd ∘ Prod.snd) =
      Measure.infinitePi fun _ : ℕ ↦ unifJumpMeasure := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  rw [cpJumpProb, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- The canonical compound-Poisson jump chain `(cpJumpProb, cpJumpProcess, cpJumpState)` is a
pure-jump path family dominated by Lebesgue measure, and satisfies `IsFiniteRangeStepJumpPath`
with range `1`. -/
theorem isPureJumpPathFamily_cpJumpProcess :
    IsPureJumpPathFamily cpJumpProb cpJumpProcess cpJumpState volume ∧
    IsFiniteRangeStepJumpPath cpJumpProb cpJumpProcess cpJumpTime cpJumpState 1 := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let unifSeqLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unifJumpMeasure
  have hprob : ∀ x, IsProbabilityMeasure (cpJumpProb x) := fun x ↦ by
    rw [cpJumpProb]
    infer_instance
  have hinit : ∀ x, ∀ᵐ ω ∂cpJumpProb x, cpJumpProcess 0 ω = x := by
    intro x
    have h0 : ∀ ω : CPJumpSample, cpJumpProcess 0 ω = ω.1 := fun ω ↦ by
      simp [cpJumpProcess]
    have hdir : ∀ᵐ ω ∂cpJumpProb x, ω.1 = x := by
      rw [ae_iff]
      have hset : {ω : CPJumpSample | ¬ ω.1 = x} = Prod.fst ⁻¹' {x}ᶜ := by
        ext ω; simp
      rw [hset, cpJumpProb, Measure.dirac_prod,
        Measure.map_apply measurable_prodMk_left ((measurableSet_singleton x).compl.preimage
          measurable_fst)]
      have hempty : Prod.mk x ⁻¹' (Prod.fst ⁻¹' ({x}ᶜ : Set ℝ)) =
          (∅ : Set ((ℕ → ℝ≥0) × (ℕ → ℝ))) := by
        ext q; simp
      rw [hempty, measure_empty]
    filter_upwards [hdir] with ω hω
    rw [h0 ω, hω]
  have hdecomp : ∀ t ≥ 0, ∀ ω,
      cpJumpProcess t ω = cpJumpProcess 0 ω ∨ ∃ n : ℕ, cpJumpProcess t ω = cpJumpState n ω := by
    intro t _ ω
    cases hN : poissonCountingProcess 1 (Real.toNNReal t) ω.2.1 with
    | zero =>
      left
      simp [cpJumpProcess, hN]
    | succ n =>
      right
      exact ⟨n, by simp [cpJumpProcess, cpJumpState, hN]⟩
  have hmap_ac : ∀ x n,
      Measurable (cpJumpState n) ∧ (cpJumpProb x).map (cpJumpState n) ≪ volume := by
    intro x n
    refine ⟨measurable_cpJumpState n, ?_⟩
    intro A hA_zero
    let A' : Set ℝ := toMeasurable volume A
    have hA'_meas : MeasurableSet A' := measurableSet_toMeasurable volume A
    have hA'_zero : volume A' = 0 := by rw [measure_toMeasurable, hA_zero]
    refine measure_mono_null (fun y hy ↦ subset_toMeasurable volume A hy) ?_
    rw [Measure.map_apply (measurable_cpJumpState n) hA'_meas]
    have hS_disj : Disjoint {k : ℕ | k < n} {n} := by
      rw [Set.disjoint_singleton_right]
      simp
    have hsum_meas : Measurable (fun z : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, z k) :=
      Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
    have hind : IndepFun (fun z : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, z k) (fun z : ℕ → ℝ ↦ z n)
        unifSeqLaw := by
      have hdom := indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ unifJumpMeasure) hS_disj
      have hφ : Measurable (fun f : ↥({k : ℕ | k < n}) → ℝ ↦
          ∑ k : Finset.range n, f ⟨k.1, Finset.mem_range.mp k.2⟩) :=
        Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply _
      have hψ : Measurable (fun f : ↥({n} : Set ℕ) → ℝ ↦ f ⟨n, Set.mem_singleton n⟩) :=
        measurable_pi_apply _
      refine (hdom.comp hφ hψ).congr (ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ rfl)
      simp [Set.domRestrict, Finset.sum_attach]
    have hprod_map : unifSeqLaw.map (fun z : ℕ → ℝ ↦ (∑ k ∈ Finset.range n, z k, z n)) =
        (unifSeqLaw.map (fun z ↦ ∑ k ∈ Finset.range n, z k)).prod unifJumpMeasure := by
      rw [hind.map_prod_eq_prod_map_map hsum_meas.aemeasurable (measurable_pi_apply n).aemeasurable,
        Measure.infinitePi_map_eval]
    have hpre_prod :
        cpJumpProb x (cpJumpState n ⁻¹' A') =
          unifSeqLaw {z : ℕ → ℝ | x + ∑ k ∈ Finset.range (n + 1), z k ∈ A'} := by
      have hset_meas : MeasurableSet (cpJumpState n ⁻¹' A') :=
        hA'_meas.preimage (measurable_cpJumpState n)
      rw [cpJumpProb, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hset_meas]
      have hpre_x : Prod.mk x ⁻¹' (cpJumpState n ⁻¹' A') =
          {q : (ℕ → ℝ≥0) × (ℕ → ℝ) | x + ∑ k ∈ Finset.range (n + 1), q.2 k ∈ A'} := by
        ext q; simp [cpJumpState]
      have hq_meas : MeasurableSet
          {q : (ℕ → ℝ≥0) × (ℕ → ℝ) | x + ∑ k ∈ Finset.range (n + 1), q.2 k ∈ A'} :=
        hA'_meas.preimage (measurable_const.add
          (Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).comp measurable_snd))
      rw [hpre_x, Measure.prod_apply hq_meas]
      have hpre_const : ∀ w : ℕ → ℝ≥0,
          Prod.mk w ⁻¹' {q : (ℕ → ℝ≥0) × (ℕ → ℝ) |
            x + ∑ k ∈ Finset.range (n + 1), q.2 k ∈ A'} =
            {z : ℕ → ℝ | x + ∑ k ∈ Finset.range (n + 1), z k ∈ A'} := fun _ ↦ rfl
      simp_rw [hpre_const, lintegral_const, measure_univ, mul_one]
      rfl
    rw [hpre_prod]
    have hpre_pair :
        {z : ℕ → ℝ | x + ∑ k ∈ Finset.range (n + 1), z k ∈ A'} =
          (fun z : ℕ → ℝ ↦ (∑ k ∈ Finset.range n, z k, z n)) ⁻¹'
            {p : ℝ × ℝ | x + p.1 + p.2 ∈ A'} := by
      ext z; simp [Finset.sum_range_succ, add_assoc]
    have hB_meas : MeasurableSet {p : ℝ × ℝ | x + p.1 + p.2 ∈ A'} :=
      hA'_meas.preimage ((measurable_const.add measurable_fst).add measurable_snd)
    rw [hpre_pair, ← Measure.map_apply (hsum_meas.prodMk (measurable_pi_apply n)) hB_meas,
      hprod_map, Measure.prod_apply hB_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
    change unifJumpMeasure ((fun u ↦ x + y + u) ⁻¹' A') = 0
    exact unifJumpMeasure_absolutelyContinuous (by rw [measure_preimage_add, hA'_zero])
  have hae_exp : ∀ x, ∀ᵐ ω ∂cpJumpProb x,
      (∀ k : ℕ, 0 < ω.2.1 k) ∧
      Tendsto (fun n ↦ arrival (fun k (w : ℕ → ℝ≥0) ↦ w k) n ω.2.1) atTop atTop := by
    intro x
    let S_good : Set (ℕ → ℝ≥0) :=
      (⋂ k : ℕ, (fun w : ℕ → ℝ≥0 ↦ w k) ⁻¹' Ioi 0) ∩
        {w : ℕ → ℝ≥0 | Tendsto (fun n ↦ arrival (fun k (w : ℕ → ℝ≥0) ↦ w k) n w) atTop atTop}
    have hS_meas : MeasurableSet S_good :=
      (MeasurableSet.iInter fun k ↦ measurableSet_Ioi.preimage (measurable_pi_apply k)).inter
        (measurableSet_tendsto atTop fun n ↦ measurable_arrival (fun k ↦ measurable_pi_apply k) n)
    have hae_good : ∀ᵐ w ∂unitExpSeqLaw, w ∈ S_good := by
      filter_upwards [ae_pos_unitExpSeqLaw,
        ae_tendsto_arrival_atTop_of_expMeasure (r := (1 : ℝ≥0))
          (by
            rw [unitExpSeqLaw_def]
            exact iIndepFun_eval_infinitePi fun _ ↦ nnrealExpMeasure 1)
          (fun n ↦ by
            have heval : HasLaw (fun w : ℕ → ℝ≥0 ↦ w n) (nnrealExpMeasure 1) unitExpSeqLaw := by
              rw [unitExpSeqLaw_def]
              exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) n).hasLaw
            have hmap : (nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
              rw [nnrealExpMeasure_def, Measure.map_map (by fun_prop) measurable_real_toNNReal]
              refine (Measure.map_congr ?_).trans Measure.map_id
              filter_upwards [ae_pos_expMeasure 1] with y hy
              exact Real.coe_toNNReal y hy.le
            simpa [hmap] using
              (hasLaw_map (P := nnrealExpMeasure 1) (X := NNReal.toReal) (by fun_prop)).fun_comp
                heval)] with w hpos hlim
      exact ⟨mem_iInter.mpr fun k ↦ hpos k, hlim⟩
    have hae_cp : ∀ᵐ ω ∂cpJumpProb x, (Prod.fst ∘ Prod.snd) ω ∈ S_good := by
      rw [ae_iff] at hae_good ⊢
      have hpre : {ω : CPJumpSample | ¬ (Prod.fst ∘ Prod.snd) ω ∈ S_good} =
          (Prod.fst ∘ Prod.snd) ⁻¹' S_goodᶜ := rfl
      rw [hpre, ← Measure.map_apply (measurable_fst.comp measurable_snd) hS_meas.compl,
        map_snd_fst_cpJumpProb]
      exact hae_good
    filter_upwards [hae_cp] with ω hω
    exact ⟨fun k ↦ mem_iInter.mp hω.1 k, hω.2⟩
  have htimes : ∀ x, ∀ᵐ ω ∂cpJumpProb x,
      0 < cpJumpTime 0 ω ∧ StrictMono (fun n ↦ cpJumpTime n ω) ∧
        Tendsto (fun n ↦ cpJumpTime n ω) atTop atTop := by
    intro x
    filter_upwards [hae_exp x] with ω ⟨hpos, hlim⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [cpJumpTime, arrival_succ, zero_add, arrival_zero]
      exact NNReal.coe_pos.mpr (hpos 0)
    · refine strictMono_nat_of_lt_succ fun n ↦ ?_
      simp only [cpJumpTime, arrival_succ]
      exact NNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ (hpos (n + 1)))
    · rw [tendsto_atTop]
      intro B
      rw [eventually_atTop]
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_atTop.mp (hlim.comp (tendsto_add_atTop_nat 1))) (Real.toNNReal B))
      exact ⟨N, fun n hn ↦ Real.toNNReal_le_iff_le_coe.mp (hN n hn)⟩
  have hpath_rules : ∀ x, ∀ᵐ ω ∂cpJumpProb x,
      (∀ t, 0 ≤ t → t < cpJumpTime 0 ω → cpJumpProcess t ω = cpJumpProcess 0 ω) ∧
      ∀ n t, cpJumpTime n ω ≤ t → t < cpJumpTime (n + 1) ω →
        cpJumpProcess t ω = cpJumpState n ω := by
    intro x
    filter_upwards [hae_exp x] with ω ⟨hpos, hlim⟩
    have h0_eq : renewalCountNat (fun k (w : ℕ → ℝ≥0) ↦ w k) 0 ω.2.1 = 0 := by
      rw [renewalCountNat_eq_iff hlim]
      simp [arrival_succ, hpos 0]
    refine ⟨fun t ht0 ht_lt ↦ ?_, fun n t hle hlt ↦ ?_⟩
    · have h_arr1 : cpJumpTime 0 ω = (ω.2.1 0 : ℝ) := by
        simp [cpJumpTime, arrival_succ, arrival_zero]
      have hN0 : poissonCountingProcess 1 (Real.toNNReal t) ω.2.1 = 0 := by
        rw [poissonCountingProcess_def, h0_eq, Nat.sub_zero, one_mul,
          renewalCountNat_eq_iff hlim, arrival_zero]
        refine ⟨bot_le, ?_⟩
        rw [arrival_succ, arrival_zero, zero_add]
        rw [h_arr1, ← Real.coe_toNNReal t ht0] at ht_lt
        exact NNReal.coe_lt_coe.mp ht_lt
      simp [cpJumpProcess, hN0]
    · have ht0 : 0 ≤ t :=
        (NNReal.coe_nonneg _).trans hle
      have hNn : poissonCountingProcess 1 (Real.toNNReal t) ω.2.1 = n + 1 := by
        rw [poissonCountingProcess_def, h0_eq, Nat.sub_zero, one_mul,
          renewalCountNat_eq_iff hlim]
        constructor
        · rw [cpJumpTime, ← Real.coe_toNNReal t ht0] at hle
          exact NNReal.coe_le_coe.mp hle
        · rw [cpJumpTime, ← Real.coe_toNNReal t ht0] at hlt
          exact NNReal.coe_lt_coe.mp hlt
      simp [cpJumpProcess, cpJumpState, hNn]
  have hrange : ∀ x, ∀ᵐ ω ∂cpJumpProb x,
      dist (cpJumpState 0 ω) (cpJumpProcess 0 ω) < 1 ∧
      ∀ n, dist (cpJumpState (n + 1) ω) (cpJumpState n ω) < 1 := by
    intro x
    let T_good : Set (ℕ → ℝ) := ⋂ k : ℕ, (fun z : ℕ → ℝ ↦ |z k|) ⁻¹' Iio 1
    have hT_meas : MeasurableSet T_good :=
      MeasurableSet.iInter fun k ↦
        measurableSet_Iio.preimage (continuous_abs.measurable.comp (measurable_pi_apply k))
    have hae_T : ∀ᵐ z ∂unifSeqLaw, z ∈ T_good := by
      have hall : ∀ᵐ z ∂unifSeqLaw, ∀ k : ℕ, |z k| < 1 := by
        rw [ae_all_iff]
        intro k
        have hlaw : HasLaw (fun z : ℕ → ℝ ↦ z k) unifJumpMeasure unifSeqLaw :=
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unifJumpMeasure) k).hasLaw
        rw [ae_iff]
        have hset : {z : ℕ → ℝ | ¬ |z k| < 1} = (fun z ↦ z k) ⁻¹' ({y : ℝ | |y| < 1}ᶜ) := rfl
        rw [hset, ← Measure.map_apply (measurable_pi_apply k)
          (measurableSet_lt continuous_abs.measurable measurable_const).compl, hlaw.map_eq]
        simpa only [compl_def, mem_ofPred_eq] using ae_iff.mp ae_abs_lt_one_unifJumpMeasure
      filter_upwards [hall] with z hz
      exact mem_iInter.mpr hz
    have hae_z : ∀ᵐ ω ∂cpJumpProb x, (Prod.snd ∘ Prod.snd) ω ∈ T_good := by
      rw [ae_iff] at hae_T ⊢
      have hpre : {ω : CPJumpSample | ¬ (Prod.snd ∘ Prod.snd) ω ∈ T_good} =
          (Prod.snd ∘ Prod.snd) ⁻¹' T_goodᶜ := rfl
      rw [hpre, ← Measure.map_apply (measurable_snd.comp measurable_snd) hT_meas.compl,
        map_snd_snd_cpJumpProb]
      exact hae_T
    filter_upwards [hae_z] with ω hz
    have hz' : ∀ k : ℕ, |ω.2.2 k| < 1 := fun k ↦ mem_iInter.mp hz k
    refine ⟨?_, fun n ↦ ?_⟩
    · simp only [cpJumpState, cpJumpProcess, poissonCountingProcess_zero_time, Real.toNNReal_zero,
        Finset.range_zero, Finset.sum_empty, add_zero, Real.dist_eq, add_sub_cancel_left]
      rw [zero_add, Finset.sum_range_one]
      exact hz' 0
    · rw [cpJumpState, cpJumpState, Real.dist_eq, add_sub_add_left_eq_sub, Nat.add_assoc,
        Finset.sum_range_succ, add_sub_cancel_left]
      exact hz' (n + 1)
  exact ⟨⟨hprob, hinit, hdecomp, hmap_ac⟩,
    ⟨one_pos, hprob, hinit, htimes, hpath_rules, hrange⟩⟩

/-- Concrete boundary-avoidance and interaction-domain-exit witness on $\Omega = (0, 1)$
($\lambda = 1$) for the compound-Poisson process `cpJumpProcess` with uniform jump measure
`unifJumpMeasure = truncAlphaStableApproxMeasure 2 (-1) 1 1`. -/
theorem cpJumpProcess_ae_notMem_frontier_and_exit_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∀ᵐ ω ∂cpJumpProb x, ∀ t ≥ 0, cpJumpProcess t ω ∉ frontier (Ioo (0 : ℝ) 1)) ∧
    (∀ᵐ ω ∂cpJumpProb x,
      generalizedExitTime cpJumpProcess (Ioo (0 : ℝ) 1)ᶜ ω =
        generalizedExitTime cpJumpProcess (interactionDomain (Ioo (0 : ℝ) 1) 1) ω) ∧
    IsConvSemigroup (compoundPoissonSemigroup (truncAlphaStableApproxMeasure 2 (-1) 1 1)) := by
  have hfront : volume (frontier (Ioo (0 : ℝ) 1)) = 0 := by
    rw [frontier_Ioo zero_lt_one]
    exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
  have hpair := isPureJumpPathFamily_cpJumpProcess
  exact ⟨ae_forall_notMem_frontier_of_isOpen hpair.1 isOpen_Ioo hx hfront,
    ae_generalizedExitTime_compl_eq_interactionDomain hpair.2 hx,
    isConvSemigroup_compoundPoissonSemigroup_truncAlphaStableApprox 2 (-1) 1 one_pos⟩

end BoundaryAvoidance

/-! ### Part 3: Backward master operator, volume-constrained exit PDE, and source $g$ -/

section BackwardMasterAndExitPDE

variable {E : Type*}

/-- Backward master (Kolmogorov generator) operator on $(E, \mu)$ confined to $S \subseteq E$
with jump-rate kernel $\gamma$:
$(\mathcal{A}_{\mu, S, \gamma} w)(x) = \int_S (w(y) - w(x))\,\gamma(x, y)\,d\mu(y)$. -/
def backwardMasterOp [MeasurableSpace E] (μ : Measure E) (S : Set E) (γ : E → E → ℝ)
    (w : E → ℝ) (x : E) : ℝ :=
  ∫ y in S, (w y - w x) * γ x y ∂μ

/-- Unfolding equality for `backwardMasterOp`. -/
theorem backwardMasterOp_def [MeasurableSpace E] (μ : Measure E) (S : Set E) (γ : E → E → ℝ)
    (w : E → ℝ) (x : E) :
    backwardMasterOp μ S γ w x = ∫ y in S, (w y - w x) * γ x y ∂μ := by rfl

/-- Evaluation formula for `backwardMasterOp`. -/
@[simp, grind =]
theorem backwardMasterOp_apply [MeasurableSpace E] (μ : Measure E) (S : Set E) (γ : E → E → ℝ)
    (w : E → ℝ) (x : E) :
    backwardMasterOp μ S γ w x = ∫ y in S, (w y - w x) * γ x y ∂μ := by rfl

/-- The backward master operator vanishes on the zero function. -/
theorem backwardMasterOp_zero [MeasurableSpace E] (μ : Measure E) (S : Set E) (γ : E → E → ℝ)
    (x : E) :
    backwardMasterOp μ S γ 0 x = 0 := by
  simp

/-- The backward master operator vanishes on every constant function. -/
theorem backwardMasterOp_const [MeasurableSpace E] (μ : Measure E) (S : Set E) (γ : E → E → ℝ)
    (c : ℝ) (x : E) :
    backwardMasterOp μ S γ (fun _ ↦ c) x = 0 := by
  simp

/-- Negation linearity of `backwardMasterOp`. -/
theorem backwardMasterOp_neg [MeasurableSpace E] (μ : Measure E) (S : Set E) (γ : E → E → ℝ)
    (w : E → ℝ) (x : E) :
    backwardMasterOp μ S γ (-w) x = -backwardMasterOp μ S γ w x := by
  simp only [backwardMasterOp_apply, Pi.neg_apply, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Scalar homogeneity of `backwardMasterOp`. -/
theorem backwardMasterOp_smul [MeasurableSpace E] (μ : Measure E) (S : Set E) (γ : E → E → ℝ)
    (c : ℝ) (w : E → ℝ) (x : E) :
    backwardMasterOp μ S γ (c • w) x = c * backwardMasterOp μ S γ w x := by
  simp only [backwardMasterOp_apply, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Additivity of `backwardMasterOp` under integrability on $S$. -/
theorem backwardMasterOp_add [MeasurableSpace E] {μ : Measure E} {S : Set E}
    {γ : E → E → ℝ} {w₁ w₂ : E → ℝ} {x : E}
    (h₁ : IntegrableOn (fun y ↦ (w₁ y - w₁ x) * γ x y) S μ)
    (h₂ : IntegrableOn (fun y ↦ (w₂ y - w₂ x) * γ x y) S μ) :
    backwardMasterOp μ S γ (w₁ + w₂) x =
      backwardMasterOp μ S γ w₁ x + backwardMasterOp μ S γ w₂ x := by
  simp only [backwardMasterOp_apply, Pi.add_apply]
  have heq : (fun y ↦ (w₁ y + w₂ y - (w₁ x + w₂ x)) * γ x y) =
      fun y ↦ (w₁ y - w₁ x) * γ x y + (w₂ y - w₂ x) * γ x y :=
    funext fun _ ↦ by ring
  rw [heq, integral_add h₁ h₂]

/-- Subtraction linearity of `backwardMasterOp` under integrability on $S$. -/
theorem backwardMasterOp_sub [MeasurableSpace E] {μ : Measure E} {S : Set E}
    {γ : E → E → ℝ} {w₁ w₂ : E → ℝ} {x : E}
    (h₁ : IntegrableOn (fun y ↦ (w₁ y - w₁ x) * γ x y) S μ)
    (h₂ : IntegrableOn (fun y ↦ (w₂ y - w₂ x) * γ x y) S μ) :
    backwardMasterOp μ S γ (w₁ - w₂) x =
      backwardMasterOp μ S γ w₁ x - backwardMasterOp μ S γ w₂ x := by
  simp only [backwardMasterOp_apply, Pi.sub_apply]
  have heq : (fun y ↦ (w₁ y - w₂ y - (w₁ x - w₂ x)) * γ x y) =
      fun y ↦ (w₁ y - w₁ x) * γ x y - (w₂ y - w₂ x) * γ x y :=
    funext fun _ ↦ by ring
  rw [heq, integral_sub h₁ h₂]

/-- For symmetric jump kernels $\gamma(x, y) = \gamma(y, x)$, `confinedMasterOp` coincides with
`backwardMasterOp`. -/
theorem confinedMasterOp_eq_backwardMasterOp_of_symm [MeasurableSpace E] (μ : Measure E)
    (S : Set E) {γ : E → E → ℝ} (hγ : ∀ a b, γ a b = γ b a) (u : E → ℝ) (x : E) :
    confinedMasterOp μ S γ u x = backwardMasterOp μ S γ u x := by
  simp only [confinedMasterOp_apply, backwardMasterOp_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [hγ y x]
  ring

/-- `backwardMasterOp` equals `-TauCeti.PDE.nonlocalOperator (μ.restrict S) γ` for every
kernel $\gamma$. -/
theorem backwardMasterOp_eq_neg_nonlocalOperator [MeasurableSpace E] (μ : Measure E) (S : Set E)
    (γ : E → E → ℝ) (w : E → ℝ) (x : E) :
    backwardMasterOp μ S γ w x = -TauCeti.PDE.nonlocalOperator (μ.restrict S) γ w x := by
  rw [backwardMasterOp_apply, TauCeti.PDE.nonlocalOperator_apply, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  ring

/-- Formal adjoint duality between `confinedMasterOp` and `backwardMasterOp` on $S \subseteq E$:
$\int_S v(x) (\mathcal{A}^\ast u)(x)\,d\mu(x) = \int_S u(x) (\mathcal{A} v)(x)\,d\mu(x)$. -/
theorem integral_mul_confinedMasterOp_eq_integral_mul_backwardMasterOp [MeasurableSpace E]
    {μ : Measure E} [SFinite μ] {S : Set E} {γ : E → E → ℝ} {u v : E → ℝ}
    (hgain : IntegrableOn (Function.uncurry fun x y ↦ v x * u y * γ y x) (S ×ˢ S) (μ.prod μ))
    (hloss : IntegrableOn (Function.uncurry fun x y ↦ u x * v x * γ x y) (S ×ˢ S) (μ.prod μ)) :
    ∫ x in S, v x * confinedMasterOp μ S γ u x ∂μ =
      ∫ x in S, u x * backwardMasterOp μ S γ v x ∂μ := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hgain hloss
  have hgain_swap : Integrable (Function.uncurry fun x y ↦ u x * v y * γ x y)
      ((μ.restrict S).prod (μ.restrict S)) := by
    refine hgain.swap.congr (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def, Function.uncurry, Prod.swap]
    ring
  have hLHS_split : ∫ x in S, v x * confinedMasterOp μ S γ u x ∂μ =
      (∫ x in S, ∫ y in S, v x * u y * γ y x ∂μ ∂μ) -
        ∫ x in S, ∫ y in S, u x * v x * γ x y ∂μ ∂μ := by
    have h1 : ∀ᵐ x ∂μ.restrict S,
        v x * confinedMasterOp μ S γ u x =
          (∫ y in S, v x * u y * γ y x ∂μ) - ∫ y in S, u x * v x * γ x y ∂μ := by
      filter_upwards [hgain.prod_right_ae, hloss.prod_right_ae] with x hxg hxl
      dsimp only [Function.uncurry] at hxg hxl
      rw [confinedMasterOp_apply, ← integral_const_mul]
      have hcongr : (fun y ↦ v x * (u y * γ y x - u x * γ x y)) =
          fun y ↦ v x * u y * γ y x - u x * v x * γ x y := funext fun y ↦ by ring
      rw [hcongr, integral_sub hxg hxl]
    have hg_int : Integrable (fun x ↦ ∫ y in S, v x * u y * γ y x ∂μ) (μ.restrict S) := by
      simpa only [Function.uncurry] using hgain.integral_prod_left
    have hl_int : Integrable (fun x ↦ ∫ y in S, u x * v x * γ x y ∂μ) (μ.restrict S) := by
      simpa only [Function.uncurry] using hloss.integral_prod_left
    rw [integral_congr_ae h1, integral_sub hg_int hl_int]
  have hRHS_split : ∫ x in S, u x * backwardMasterOp μ S γ v x ∂μ =
      (∫ x in S, ∫ y in S, u x * v y * γ x y ∂μ ∂μ) -
        ∫ x in S, ∫ y in S, u x * v x * γ x y ∂μ ∂μ := by
    have h1 : ∀ᵐ x ∂μ.restrict S,
        u x * backwardMasterOp μ S γ v x =
          (∫ y in S, u x * v y * γ x y ∂μ) - ∫ y in S, u x * v x * γ x y ∂μ := by
      filter_upwards [hgain_swap.prod_right_ae, hloss.prod_right_ae] with x hxg hxl
      dsimp only [Function.uncurry] at hxg hxl
      rw [backwardMasterOp_apply, ← integral_const_mul]
      have hcongr : (fun y ↦ u x * ((v y - v x) * γ x y)) =
          fun y ↦ u x * v y * γ x y - u x * v x * γ x y := funext fun y ↦ by ring
      rw [hcongr, integral_sub hxg hxl]
    have hg_int : Integrable (fun x ↦ ∫ y in S, u x * v y * γ x y ∂μ) (μ.restrict S) := by
      simpa only [Function.uncurry] using hgain_swap.integral_prod_left
    have hl_int : Integrable (fun x ↦ ∫ y in S, u x * v x * γ x y ∂μ) (μ.restrict S) := by
      simpa only [Function.uncurry] using hloss.integral_prod_left
    rw [integral_congr_ae h1, integral_sub hg_int hl_int]
  rw [hLHS_split, hRHS_split, integral_integral_swap hgain]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  ring

/-- Volume-constrained nonlocal exit-density PDE problem on $\Omega \cup \Omega_d$:
1. $u_0 \ge 0$ on $\Omega$ and $\int_{\Omega} u_0\,d\mu = 1$;
2. $u_t(x, t) = (\mathcal{A}^\ast_{\Omega \cup \Omega_d} u(\cdot, t))(x)$ for all $t \ge 0$,
   $x \in \Omega$;
3. volume constraint $u(x, t) = 0$ for all $t \ge 0$, $x \in \Omega_d$;
4. initial condition $u(x, 0) = u_0(x)$ for all $x \in \Omega$. -/
def IsExitDensitySolution {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (Ω Ω_d : Set E) (γ : E → E → ℝ) (u₀ : E → ℝ) (u : E → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, 0 ≤ u₀ x) ∧
  (∫ x in Ω, u₀ x ∂μ = 1) ∧
  (∀ t ≥ 0, ∀ x ∈ Ω,
    HasDerivAt (fun s ↦ u x s) (confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y t) x) t) ∧
  (∀ t ≥ 0, ∀ x ∈ Ω_d, u x t = 0) ∧
  (∀ x ∈ Ω, u x 0 = u₀ x)

/-- Unfolding equality for `IsExitDensitySolution`. -/
theorem isExitDensitySolution_def {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (Ω Ω_d : Set E) (γ : E → E → ℝ) (u₀ : E → ℝ) (u : E → ℝ → ℝ) :
    IsExitDensitySolution μ Ω Ω_d γ u₀ u =
      ((∀ x ∈ Ω, 0 ≤ u₀ x) ∧
       (∫ x in Ω, u₀ x ∂μ = 1) ∧
       (∀ t ≥ 0, ∀ x ∈ Ω,
         HasDerivAt (fun s ↦ u x s) (confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y t) x) t) ∧
       (∀ t ≥ 0, ∀ x ∈ Ω_d, u x t = 0) ∧
       (∀ x ∈ Ω, u x 0 = u₀ x)) := by rfl

/-- Characterization equivalence for `IsExitDensitySolution`. -/
@[simp, grind =]
theorem isExitDensitySolution_iff {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (Ω Ω_d : Set E) (γ : E → E → ℝ) (u₀ : E → ℝ) (u : E → ℝ → ℝ) :
    IsExitDensitySolution μ Ω Ω_d γ u₀ u ↔
      (∀ x ∈ Ω, 0 ≤ u₀ x) ∧
      (∫ x in Ω, u₀ x ∂μ = 1) ∧
      (∀ t ≥ 0, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ u x s) (confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y t) x) t) ∧
      (∀ t ≥ 0, ∀ x ∈ Ω_d, u x t = 0) ∧
      (∀ x ∈ Ω, u x 0 = u₀ x) := by rfl

/-- Initial density nonnegativity $u_0(x) \ge 0$ on $\Omega$ for `IsExitDensitySolution`. -/
theorem IsExitDensitySolution.init_nonneg {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_d : Set E} {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {x : E} (hx : x ∈ Ω) : 0 ≤ u₀ x :=
  hu.1 x hx

/-- Unit initial mass $\int_\Omega u_0\,d\mu = 1$ for `IsExitDensitySolution`. -/
theorem IsExitDensitySolution.integral_init {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_d : Set E} {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) : ∫ x in Ω, u₀ x ∂μ = 1 :=
  hu.2.1

/-- Pointwise confined master PDE evolution of `IsExitDensitySolution` on $\Omega$. -/
theorem IsExitDensitySolution.hasDerivAt_pde {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_d : Set E} {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ Ω) :
    HasDerivAt (fun s ↦ u x s) (confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y t) x) t :=
  hu.2.2.1 t ht x hx

/-- Absorbing volume constraint $u(x, t) = 0$ on $\Omega_d$ for `IsExitDensitySolution`. -/
theorem IsExitDensitySolution.volume_constraint {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_d : Set E} {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ Ω_d) :
    u x t = 0 :=
  hu.2.2.2.1 t ht x hx

/-- Initial condition $u(x, 0) = u_0(x)$ on $\Omega$ for `IsExitDensitySolution`. -/
theorem IsExitDensitySolution.init_eq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_d : Set E} {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {x : E} (hx : x ∈ Ω) : u x 0 = u₀ x :=
  hu.2.2.2.2 x hx

/-- Homogeneous Neumann (censored) specialization $\Omega_d = \emptyset$: the volume constraint
is vacuous and the PDE reduces to the master equation confined strictly to $\Omega$. -/
theorem isExitDensitySolution_empty_iff [MeasurableSpace E] (μ : Measure E)
    (Ω : Set E) (γ : E → E → ℝ) (u₀ : E → ℝ) (u : E → ℝ → ℝ) :
    IsExitDensitySolution μ Ω ∅ γ u₀ u ↔
      (∀ x ∈ Ω, 0 ≤ u₀ x) ∧
      (∫ x in Ω, u₀ x ∂μ = 1) ∧
      (∀ t ≥ 0, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ u x s) (confinedMasterOp μ Ω γ (fun y ↦ u y t) x) t) ∧
      (∀ x ∈ Ω, u x 0 = u₀ x) := by
  simp [IsExitDensitySolution]

/-- Homogeneous Dirichlet specialization $\Omega_d = \Omega_{\mathcal{I}}$ with finite-range
kernel $\gamma$ of radius $\lambda$: the time derivative on $\Omega$ equals `freeSpaceMasterOp`. -/
theorem IsExitDensitySolution.hasDerivAt_freeSpaceMasterOp_of_isFiniteRangeKernel
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {Ω : Set E} {lam : ℝ} {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hγ : IsFiniteRangeKernel γ lam)
    (hu : IsExitDensitySolution μ Ω (interactionDomain Ω lam) γ u₀ u)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ Ω) :
    HasDerivAt (fun s ↦ u x s) (freeSpaceMasterOp μ γ (fun y ↦ u y t) x) t := by
  rw [freeSpaceMasterOp_eq_confinedMasterOp_of_mem_domain μ hγ Ω _ hx]
  exact hu.hasDerivAt_pde ht hx

/-- Inhomogeneous Neumann flux source $g(x)$ on the uncensored collar
$\Omega_{\mathcal{I}} \setminus \Omega_d$. -/
def HasInhomNeumannSource [MeasurableSpace E] (μ : Measure E)
    (Ω Ω_I Ω_d : Set E) (γ : E → E → ℝ) (u : E → ℝ → ℝ) (g : E → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ x ∈ Ω,
    ∫ y in Ω_I \ Ω_d, (u y t * γ y x - u x t * γ x y) ∂μ = g x

/-- Unfolding equality for `HasInhomNeumannSource`. -/
theorem hasInhomNeumannSource_def [MeasurableSpace E] (μ : Measure E)
    (Ω Ω_I Ω_d : Set E) (γ : E → E → ℝ) (u : E → ℝ → ℝ) (g : E → ℝ) :
    HasInhomNeumannSource μ Ω Ω_I Ω_d γ u g =
      (∀ t ≥ 0, ∀ x ∈ Ω,
        ∫ y in Ω_I \ Ω_d, (u y t * γ y x - u x t * γ x y) ∂μ = g x) := by rfl

/-- Characterization equivalence for `HasInhomNeumannSource`. -/
@[simp, grind =]
theorem hasInhomNeumannSource_iff [MeasurableSpace E] (μ : Measure E)
    (Ω Ω_I Ω_d : Set E) (γ : E → E → ℝ) (u : E → ℝ → ℝ) (g : E → ℝ) :
    HasInhomNeumannSource μ Ω Ω_I Ω_d γ u g ↔
      ∀ t ≥ 0, ∀ x ∈ Ω,
        ∫ y in Ω_I \ Ω_d, (u y t * γ y x - u x t * γ x y) ∂μ = g x := by rfl

/-- Splitting the full confined operator on $\Omega \cup \Omega_{\mathcal{I}}$ into the
mixed Dirichlet/Neumann operator on $\Omega \cup \Omega_d$ plus the inhomogeneous Neumann
source density $g(x)$. -/
theorem confinedMasterOp_union_eq_add_source [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_I Ω_d : Set E} (hsub : Ω_d ⊆ Ω_I) (hdisj : Disjoint Ω Ω_I)
    (hdiff_meas : MeasurableSet (Ω_I \ Ω_d))
    {γ : E → E → ℝ} {u : E → ℝ → ℝ} {g : E → ℝ}
    (hg : HasInhomNeumannSource μ Ω Ω_I Ω_d γ u g)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ Ω)
    (hint : IntegrableOn (fun y ↦ u y t * γ y x - u x t * γ x y) (Ω ∪ Ω_I) μ) :
    confinedMasterOp μ (Ω ∪ Ω_I) γ (fun y ↦ u y t) x =
      confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y t) x + g x := by
  have hunion : Ω ∪ Ω_I = (Ω ∪ Ω_d) ∪ (Ω_I \ Ω_d) := by
    ext y
    constructor
    · rintro (hy | hy)
      · exact Or.inl (Or.inl hy)
      · by_cases hyd : y ∈ Ω_d
        · exact Or.inl (Or.inr hyd)
        · exact Or.inr ⟨hy, hyd⟩
    · rintro ((hy | hy) | ⟨hy, _⟩)
      · exact Or.inl hy
      · exact Or.inr (hsub hy)
      · exact Or.inr hy
  have hdisj_ud : Disjoint (Ω ∪ Ω_d) (Ω_I \ Ω_d) := by
    rw [Set.disjoint_left]
    rintro y (hyΩ | hyd) ⟨hyI, hynd⟩
    · exact Set.disjoint_left.mp hdisj hyΩ hyI
    · exact hynd hyd
  have hint1 : IntegrableOn (fun y ↦ u y t * γ y x - u x t * γ x y) (Ω ∪ Ω_d) μ :=
    hint.mono_set (hunion ▸ subset_union_left)
  have hint2 : IntegrableOn (fun y ↦ u y t * γ y x - u x t * γ x y) (Ω_I \ Ω_d) μ :=
    hint.mono_set (hunion ▸ subset_union_right)
  rw [confinedMasterOp_apply, hunion, setIntegral_union hdisj_ud hdiff_meas hint1 hint2,
    hg t ht x hx, confinedMasterOp_apply]

/-- When the inhomogeneous Neumann source vanishes ($g = 0$ on $\Omega$), the full operator on
$\Omega \cup \Omega_{\mathcal{I}}$ coincides with the mixed operator on $\Omega \cup \Omega_d$.
-/
theorem confinedMasterOp_union_eq_of_source_zero [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_I Ω_d : Set E} (hsub : Ω_d ⊆ Ω_I) (hdisj : Disjoint Ω Ω_I)
    (hdiff_meas : MeasurableSet (Ω_I \ Ω_d))
    {γ : E → E → ℝ} {u : E → ℝ → ℝ}
    (hg : HasInhomNeumannSource μ Ω Ω_I Ω_d γ u 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ Ω)
    (hint : IntegrableOn (fun y ↦ u y t * γ y x - u x t * γ x y) (Ω ∪ Ω_I) μ) :
    confinedMasterOp μ (Ω ∪ Ω_I) γ (fun y ↦ u y t) x =
      confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y t) x := by
  rw [confinedMasterOp_union_eq_add_source hsub hdisj hdiff_meas hg ht hx hint,
    Pi.zero_apply, add_zero]

end BackwardMasterAndExitPDE

end Papers.arxiv_1411_1817
