module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim G. Seddik, "On the Stability of
   Random Multiple Access with Feedback Exploitation and Queue Priority", arXiv:1401.1513 (v1),
   https://arxiv.org/abs/1401.1513. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_1513.SystemModel
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.MarkovChain.LyapunovTransience
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path-Law Indistinguishability and Exponential-Markov Escape Bounds (Lemma 3.3 Necessity)

This module formalizes the stochastic-dominance indistinguishability and drift-escape machinery
underlying the necessity proof in Lemma 3.3 (`paper.tex:229-231`) of Seddik (2014),
`arXiv:1401.1513v1`.

## Main results

* `Papers.«arxiv-1401.1513».markovChainLaw_stay_mem_eq_of_eqOn`: general countable-state path-law
  agreement on `{ω | ∀ k : ℕ, ω k ∈ B}` whenever two Markov kernels `κ₁, κ₂` agree on `B : Set α`.
* `Papers.«arxiv-1401.1513».markovChainLaw_exists_le_of_uniform_drift`,
  `Papers.«arxiv-1401.1513».markovChainLaw_exists_visitCount_le_and_le`,
  `Papers.«arxiv-1401.1513».markovChainLaw_exists_mem_boundary_le_of_subset`: exponential-Markov
  bounded-increment escape bounds under uniform positive drift and under boundary-constrained
  positive drift.
* `Papers.«arxiv-1401.1513».isTransient_initTwoQueueState_origKernel_of_stay_mem_pos`: transience
  of `origKernel` at `initTwoQueueState` whenever a reachable state `y` stays inside an agreement
  region `B` (`initTwoQueueState ∉ B`) with positive probability.
* `Papers.«arxiv-1401.1513».isTransient_initTwoQueueState_of_dom3_supercritical`: concrete
  application showing transience of `origKernel` whenever both queues are supercritical in
  Dominant System 3.
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open Finset Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators

/-! ### 1. Countable-state path-law indistinguishability on an agreement set -/

private lemma measurableSet_of_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (S : Set α) : MeasurableSet S :=
  S.to_countable.measurableSet

private lemma summable_and_tsum_kernel_real_singleton {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    Summable (fun z : α ↦ (κ x).real {z}) ∧ ∑' z : α, (κ x).real {z} = 1 := by
  have h1 : ∑' z : α, κ x {z} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton (κ x) Set.univ MeasurableSet.univ
  have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  refine ⟨hs, ENNReal.ofReal_eq_one.mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (f := fun z ↦ (κ x).real {z})
    (fun _ ↦ ENNReal.toReal_nonneg) hs]
  refine (tsum_congr fun z ↦ ?_).trans h1
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (κ x) {z})]

/-- Finite-horizon path-law agreement: if two Markov kernels `κ₁, κ₂` on a countable discrete
state space agree on `B : Set α`, then started at any `y : α`, the chains stay inside `B` up to
time `n` with identical probabilities. -/
theorem markovChainLaw_prefix_stay_mem_eq_of_eqOn
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ₁ κ₂ : Kernel α α) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {B : Set α} (hagree : ∀ x ∈ B, κ₁ x = κ₂ x) (y : α) (n : ℕ) :
    (markovChainLaw (Measure.dirac y) κ₁) {ω | ∀ k ≤ n, ω k ∈ B} =
      (markovChainLaw (Measure.dirac y) κ₂) {ω | ∀ k ≤ n, ω k ∈ B} := by
  let S : Set (Fin (n + 1) → α) := {w | ∀ i : Fin (n + 1), w i ∈ B}
  have hS_meas : MeasurableSet S := measurableSet_of_countable S
  have hpre : {ω : ℕ → α | ∀ k ≤ n, ω k ∈ B} =
      (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' S := by
    ext ω
    simp only [S, mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2),
      fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  have hmeas_proj : Measurable fun (ω : ℕ → α) (i : Fin (n + 1)) ↦ ω i.1 := by fun_prop
  have hS_eq_biUnion : S = ⋃ w ∈ S, ({w} : Set (Fin (n + 1) → α)) :=
    (Set.biUnion_of_singleton S).symm
  have hmass (κ : Kernel α α) [IsMarkovKernel κ] :
      (markovChainLaw (Measure.dirac y) κ) {ω | ∀ k ≤ n, ω k ∈ B} =
        ∑' w : S, ((Measure.dirac y) {w.1 0} *
          ∏ i : Fin n, κ (w.1 i.castSucc) {w.1 i.succ}) := by
    rw [hpre, ← Measure.map_apply hmeas_proj hS_meas]
    conv_lhs => rw [hS_eq_biUnion]
    rw [measure_biUnion S.to_countable
      (fun u _ v _ huv ↦ Set.disjoint_singleton.mpr huv)
      (fun u _ ↦ measurableSet_singleton u)]
    refine tsum_congr fun w ↦ ?_
    exact markovChainLaw_map_prefix_apply_singleton (Measure.dirac y) κ n w.1
  rw [hmass κ₁, hmass κ₂]
  refine tsum_congr fun w ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hagree (w.1 i.castSucc) (w.2 i.castSucc)]

/-- **Countable-state kernel indistinguishability on a region `B`:** if two Markov kernels
`κ₁, κ₂` agree on `B : Set α`, then from any start `y : α`, the chains remain inside `B` forever
with equal probabilities. -/
theorem markovChainLaw_stay_mem_eq_of_eqOn
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ₁ κ₂ : Kernel α α) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {B : Set α} (hagree : ∀ x ∈ B, κ₁ x = κ₂ x) (y : α) :
    (markovChainLaw (Measure.dirac y) κ₁) {ω | ∀ k : ℕ, ω k ∈ B} =
      (markovChainLaw (Measure.dirac y) κ₂) {ω | ∀ k : ℕ, ω k ∈ B} := by
  let E : ℕ → Set (ℕ → α) := fun n ↦ {ω | ∀ k ≤ n, ω k ∈ B}
  have hB_meas : MeasurableSet B := measurableSet_of_countable B
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := by
    intro n
    have hEq : E n = ⋂ k ∈ Finset.range (n + 1), (fun ω : ℕ → α ↦ ω k) ⁻¹' B := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_iInter, Finset.mem_range, Set.mem_preimage]
      exact ⟨fun h k hk ↦ h k (Nat.lt_succ_iff.mp hk),
        fun h k hk ↦ h k (Nat.lt_succ_of_le hk)⟩
    rw [hEq]
    exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range (n + 1)))
      fun k _ ↦ (measurable_pi_apply k) hB_meas
  have hE_anti : Antitone E := fun m n hmn ω hω k hk ↦ hω k (hk.trans hmn)
  have hE_iInter : (⋂ n : ℕ, E n) = {ω | ∀ k : ℕ, ω k ∈ B} := by
    ext ω
    simp only [E, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h k ↦ h k k le_rfl, fun h n k _ ↦ h k⟩
  have ht1 : Tendsto (fun n ↦ (markovChainLaw (Measure.dirac y) κ₁) (E n)) atTop
      (nhds ((markovChainLaw (Measure.dirac y) κ₁) (⋂ n : ℕ, E n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top _ _⟩
  have ht2 : Tendsto (fun n ↦ (markovChainLaw (Measure.dirac y) κ₂) (E n)) atTop
      (nhds ((markovChainLaw (Measure.dirac y) κ₂) (⋂ n : ℕ, E n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top _ _⟩
  have heq_fn : (fun n ↦ (markovChainLaw (Measure.dirac y) κ₁) (E n)) =
      (fun n ↦ (markovChainLaw (Measure.dirac y) κ₂) (E n)) :=
    funext fun n ↦ markovChainLaw_prefix_stay_mem_eq_of_eqOn κ₁ κ₂ hagree y n
  rw [heq_fn] at ht1
  rw [← hE_iInter]
  exact tendsto_nhds_unique ht1 ht2

/-! ### 2. Exponential-Markov bounded-increment drift and boundary-drift escape bounds -/

/-- Exponential tilting parameter `θ > 0` for jump bound `d > 0` and positive drift `ε > 0`. -/
noncomputable def expTiltTheta (ε d : ℝ) : ℝ :=
  min (1 / (2 * d)) (min (ε / (2 * d ^ 2)) (1 / ε))

/-- Exponential contraction rate `δ > 0` associated with `expTiltTheta ε d`. -/
noncomputable def expTiltDelta (ε d : ℝ) : ℝ :=
  -Real.log (1 - expTiltTheta ε d * ε / 2)

/-- Positivity of the exponential tilting parameter `expTiltTheta ε d` for `ε > 0`, `d > 0`. -/
lemma expTiltTheta_pos {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) : 0 < expTiltTheta ε d :=
  lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- The product `expTiltTheta ε d * d` is at most `1 / 2` when `d > 0`. -/
lemma expTiltTheta_mul_le_half {ε d : ℝ} (hd : 0 < d) :
    expTiltTheta ε d * d ≤ 1 / 2 := by
  calc expTiltTheta ε d * d ≤ (1 / (2 * d)) * d :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le
    _ = 1 / 2 := by field_simp [hd.ne']

/-- Quadratic error bound `expTiltTheta ε d ^ 2 * d ^ 2 ≤ expTiltTheta ε d * (ε / 2)`. -/
lemma expTiltTheta_sq_mul_sq_le {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    expTiltTheta ε d ^ 2 * d ^ 2 ≤ expTiltTheta ε d * (ε / 2) := by
  have hθ_pos := expTiltTheta_pos hε hd
  have hle : expTiltTheta ε d ≤ ε / (2 * d ^ 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  calc expTiltTheta ε d ^ 2 * d ^ 2
      = expTiltTheta ε d * (expTiltTheta ε d * d ^ 2) := by ring
    _ ≤ expTiltTheta ε d * ((ε / (2 * d ^ 2)) * d ^ 2) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hle (sq_nonneg d)) hθ_pos.le
    _ = expTiltTheta ε d * (ε / 2) := by field_simp [hd.ne']

/-- Bounds `1 / 2 ≤ 1 - expTiltTheta ε d * ε / 2 < 1` for the contraction factor. -/
lemma one_sub_expTiltTheta_bounds {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    1 / 2 ≤ 1 - expTiltTheta ε d * ε / 2 ∧ 1 - expTiltTheta ε d * ε / 2 < 1 := by
  have hθ_pos := expTiltTheta_pos hε hd
  have hle : expTiltTheta ε d ≤ 1 / ε :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hprod : expTiltTheta ε d * ε ≤ 1 := by
    calc expTiltTheta ε d * ε ≤ (1 / ε) * ε := mul_le_mul_of_nonneg_right hle hε.le
      _ = 1 := one_div_mul_cancel hε.ne'
  exact ⟨by linarith, by nlinarith⟩

/-- Positivity of the exponential contraction rate `expTiltDelta ε d` for `ε > 0`, `d > 0`. -/
lemma expTiltDelta_pos {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) : 0 < expTiltDelta ε d := by
  obtain ⟨hb1, hb2⟩ := one_sub_expTiltTheta_bounds hε hd
  dsimp only [expTiltDelta]
  exact neg_pos.mpr (Real.log_neg (by linarith) hb2)

/-- Exponential contraction identity
`Real.exp (-expTiltDelta ε d) = 1 - expTiltTheta ε d * ε / 2`. -/
lemma exp_neg_expTiltDelta {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    Real.exp (-expTiltDelta ε d) = 1 - expTiltTheta ε d * ε / 2 := by
  obtain ⟨hb1, _⟩ := one_sub_expTiltTheta_bounds hε hd
  dsimp only [expTiltDelta]
  rw [neg_neg, Real.exp_log (by linarith)]

/-- One-step exponential moment generating function bound for bounded-increment observables. -/
theorem tsum_exp_neg_mul_le_of_drift
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] {f : α → ℝ} {ε d μ : ℝ}
    (hε : 0 < ε) (hd : 0 < d)
    (hjump : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ d)
    (x : α) (hdrift : μ ≤ ∑' z, (κ x).real {z} * (f z - f x)) :
    ∑' z, (κ x).real {z} * Real.exp (-expTiltTheta ε d * (f z - f x)) ≤
      1 - expTiltTheta ε d * μ + expTiltTheta ε d ^ 2 * d ^ 2 := by
  set θ : ℝ := expTiltTheta ε d
  have hθ_pos : 0 < θ := expTiltTheta_pos hε hd
  have hθd : θ * d ≤ 1 / 2 := expTiltTheta_mul_le_half hd
  obtain ⟨hsp, hp1⟩ := summable_and_tsum_kernel_real_singleton κ x
  have hs_diff : Summable fun z ↦ (κ x).real {z} * (f z - f x) :=
    Summable.of_norm_bounded (hsp.mul_right d) fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      by_cases hp : 0 < (κ x).real {z}
      · exact mul_le_mul_of_nonneg_left (hjump x z hp) measureReal_nonneg
      · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
        simp [hp0]
  have hs_exp : Summable fun z ↦ (κ x).real {z} * Real.exp (-θ * (f z - f x)) :=
    Summable.of_norm_bounded (hsp.mul_right (Real.exp (θ * d))) fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
        abs_of_pos (Real.exp_pos _)]
      by_cases hp : 0 < (κ x).real {z}
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) measureReal_nonneg
        have habs := (abs_le.mp (hjump x z hp)).1
        nlinarith
      · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
        simp [hp0]
  have hs_rhs : Summable fun z ↦
      (κ x).real {z} - θ * ((κ x).real {z} * (f z - f x)) + θ ^ 2 * d ^ 2 * (κ x).real {z} :=
    (hsp.sub (hs_diff.mul_left θ)).add (hsp.mul_left (θ ^ 2 * d ^ 2))
  have hpt : ∀ z : α, (κ x).real {z} * Real.exp (-θ * (f z - f x)) ≤
      (κ x).real {z} - θ * ((κ x).real {z} * (f z - f x)) + θ ^ 2 * d ^ 2 * (κ x).real {z} := by
    intro z
    by_cases hp : 0 < (κ x).real {z}
    · have habs := hjump x z hp
      have hu : -θ * (f z - f x) ≤ 1 / 2 := by
        have h1 : -(f z - f x) ≤ d := by linarith [(abs_le.mp habs).1]
        nlinarith
      have hexp := exp_le_one_add_add_sq_of_le_half hu
      have hsq : (f z - f x) ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hd])
      have hquad : Real.exp (-θ * (f z - f x)) ≤ 1 - θ * (f z - f x) + θ ^ 2 * d ^ 2 := by
        calc Real.exp (-θ * (f z - f x))
            ≤ 1 + (-θ * (f z - f x)) + (-θ * (f z - f x)) ^ 2 := hexp
          _ = 1 - θ * (f z - f x) + θ ^ 2 * (f z - f x) ^ 2 := by ring
          _ ≤ 1 - θ * (f z - f x) + θ ^ 2 * d ^ 2 := by nlinarith [sq_nonneg θ]
      calc (κ x).real {z} * Real.exp (-θ * (f z - f x))
          ≤ (κ x).real {z} * (1 - θ * (f z - f x) + θ ^ 2 * d ^ 2) :=
            mul_le_mul_of_nonneg_left hquad hp.le
        _ = (κ x).real {z} - θ * ((κ x).real {z} * (f z - f x)) +
              θ ^ 2 * d ^ 2 * (κ x).real {z} := by ring
    · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
      simp [hp0]
  calc ∑' z, (κ x).real {z} * Real.exp (-θ * (f z - f x))
      ≤ ∑' z, ((κ x).real {z} - θ * ((κ x).real {z} * (f z - f x)) +
          θ ^ 2 * d ^ 2 * (κ x).real {z}) :=
        hs_exp.tsum_le_tsum hpt hs_rhs
    _ = (∑' z, (κ x).real {z}) - θ * (∑' z, (κ x).real {z} * (f z - f x)) +
          θ ^ 2 * d ^ 2 * (∑' z, (κ x).real {z}) := by
        rw [(hsp.sub (hs_diff.mul_left θ)).tsum_add (hsp.mul_left (θ ^ 2 * d ^ 2)),
          hsp.tsum_sub (hs_diff.mul_left θ), tsum_mul_left, tsum_mul_left]
    _ = 1 - θ * (∑' z, (κ x).real {z} * (f z - f x)) + θ ^ 2 * d ^ 2 := by
        rw [hp1, mul_one]
    _ ≤ 1 - θ * μ + θ ^ 2 * d ^ 2 := by nlinarith

/-- One-step exponential contraction `≤ Real.exp (-expTiltDelta ε d)` when drift is at least `ε`. -/
theorem tsum_exp_neg_mul_le_exp_neg_delta
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] {f : α → ℝ} {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d)
    (hjump : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ d)
    (x : α) (hdrift : ε ≤ ∑' z, (κ x).real {z} * (f z - f x)) :
    ∑' z, (κ x).real {z} * Real.exp (-expTiltTheta ε d * (f z - f x)) ≤
      Real.exp (-expTiltDelta ε d) := by
  calc ∑' z, (κ x).real {z} * Real.exp (-expTiltTheta ε d * (f z - f x))
      ≤ 1 - expTiltTheta ε d * ε + expTiltTheta ε d ^ 2 * d ^ 2 :=
        tsum_exp_neg_mul_le_of_drift κ hε hd hjump x hdrift
    _ ≤ 1 - expTiltTheta ε d * ε / 2 := by
        linarith [expTiltTheta_sq_mul_sq_le hε hd]
    _ = Real.exp (-expTiltDelta ε d) := (exp_neg_expTiltDelta hε hd).symm

/-- Number of visits of a trajectory `ω : ℕ → α` to a boundary set `Z` strictly before time `k`. -/
noncomputable def boundaryVisitCount {α : Type*} (Z : Set α) (k : ℕ) (ω : ℕ → α) : ℕ := by
  classical
  exact (Finset.filter (fun j ↦ ω j ∈ Z) (Finset.range k)).card

private lemma boundaryVisitCount_zero {α : Type*} (Z : Set α) (ω : ℕ → α) :
    boundaryVisitCount Z 0 ω = 0 := by
  classical
  simp [boundaryVisitCount]

private lemma boundaryVisitCount_succ {α : Type*} (Z : Set α) (k : ℕ) (ω : ℕ → α) :
    boundaryVisitCount Z (k + 1) ω =
      boundaryVisitCount Z k ω + by classical exact if ω k ∈ Z then 1 else 0 := by
  classical
  dsimp only [boundaryVisitCount]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h <;> simp [add_comm]

private lemma boundaryVisitCount_eq_zero_iff {α : Type*} (Z : Set α) (k : ℕ) (ω : ℕ → α) :
    boundaryVisitCount Z k ω = 0 ↔ ∀ j < k, ω j ∉ Z := by
  classical
  simp [boundaryVisitCount, Finset.filter_eq_empty_iff]

private noncomputable def finPrefixVisitCount {α : Type*} (Z : Set α) {k : ℕ}
    (v : Fin (k + 1) → α) : ℕ := by
  classical
  exact (Finset.filter (fun i : Fin k ↦ v i.castSucc ∈ Z) Finset.univ).card

private lemma boundaryVisitCount_eq_finPrefixVisitCount {α : Type*} (Z : Set α) (k : ℕ)
    (ω : ℕ → α) :
    boundaryVisitCount Z k ω = finPrefixVisitCount Z (fun i : Fin (k + 1) ↦ ω i.1) := by
  classical
  dsimp only [boundaryVisitCount, finPrefixVisitCount, Fin.val_castSucc]
  refine Finset.card_bij
    (fun j hj ↦ (⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩ : Fin k))
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun a _ b _ hab ↦ congrArg Fin.val hab) (fun i hi ↦ ?_)
  exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2⟩, rfl⟩

private noncomputable def boundarySupermartWeight {α : Type*} (Z : Set α) (f : α → ℝ)
    (y : α) (θ δ γ : ℝ) (k : ℕ) (ω : ℕ → α) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-γ * (boundaryVisitCount Z k ω : ℝ) +
    δ * (k : ℝ) - θ * (f (ω k) - f y)))

private lemma lintegral_boundarySupermartWeight_le_one
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] {Z : Set α} {f : α → ℝ} {ε d C : ℝ}
    (hε : 0 < ε) (hd : 0 < d)
    (hjump : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ d)
    (hdrift_out : ∀ x, x ∉ Z → ε ≤ ∑' z, (κ x).real {z} * (f z - f x))
    (hdrift_in : ∀ x, x ∈ Z → -C ≤ ∑' z, (κ x).real {z} * (f z - f x))
    (y : α) (k : ℕ) :
    ∫⁻ ω, boundarySupermartWeight Z f y (expTiltTheta ε d) (expTiltDelta ε d)
      (expTiltDelta ε d + expTiltTheta ε d * C + expTiltTheta ε d ^ 2 * d ^ 2) k ω
      ∂markovChainLaw (Measure.dirac y) κ ≤ 1 := by
  classical
  set θ : ℝ := expTiltTheta ε d
  set δ : ℝ := expTiltDelta ε d
  set γ : ℝ := δ + θ * C + θ ^ 2 * d ^ 2
  set μ := markovChainLaw (Measure.dirac y) κ
  induction k with
  | zero =>
    have heq : ∫⁻ ω, boundarySupermartWeight Z f y θ δ γ 0 ω ∂μ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ y] with ω hω
      simp [boundarySupermartWeight, boundaryVisitCount_zero, hω]
    rw [heq, lintegral_const, measure_univ, one_mul]
  | succ k ih =>
    let finProj : (ℕ → α) → (Fin (k + 1) → α) := fun ω i ↦ ω i.1
    let pairProj : (ℕ → α) → (Fin (k + 1) → α) × α := fun ω ↦ (finProj ω, ω (k + 1))
    let G : (Fin (k + 1) → α) → ℝ≥0∞ := fun v ↦
      ENNReal.ofReal (Real.exp (-γ * (finPrefixVisitCount Z v : ℝ) +
        δ * (k : ℝ) - θ * (f (v (Fin.last k)) - f y)))
    let H : α → α → ℝ≥0∞ := fun x z ↦
      ENNReal.ofReal (Real.exp (-γ * (if x ∈ Z then (1 : ℝ) else 0) + δ - θ * (f z - f x)))
    have hdecomp (ω : ℕ → α) :
        boundarySupermartWeight Z f y θ δ γ (k + 1) ω =
          G (finProj ω) * H (ω k) (ω (k + 1)) := by
      dsimp only [boundarySupermartWeight, G, H]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      rw [boundaryVisitCount_succ, boundaryVisitCount_eq_finPrefixVisitCount]
      have hlast : finProj ω (Fin.last k) = ω k := rfl
      rw [hlast]
      push_cast
      split_ifs <;> ring
    have hstep_bound (x : α) : ∑' z : α, H x z * κ x {z} ≤ 1 := by
      have hterm (z : α) : H x z * κ x {z} =
          ENNReal.ofReal (Real.exp (-γ * (if x ∈ Z then (1 : ℝ) else 0) + δ) *
            ((κ x).real {z} * Real.exp (-θ * (f z - f x)))) := by
        dsimp only [H]
        rw [Measure.real_def, ← ENNReal.ofReal_toReal (measure_ne_top (κ x) {z}),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_toReal (measure_ne_top (κ x) {z})]
        congr 1
        rw [show Real.exp (-γ * (if x ∈ Z then (1 : ℝ) else 0) + δ - θ * (f z - f x)) =
            Real.exp (-γ * (if x ∈ Z then (1 : ℝ) else 0) + δ) *
              Real.exp (-θ * (f z - f x)) from by
          rw [← Real.exp_add]; congr 1; ring]
        ring
      simp_rw [hterm]
      obtain ⟨hsp, _⟩ := summable_and_tsum_kernel_real_singleton κ x
      have hs_exp : Summable fun z ↦ (κ x).real {z} * Real.exp (-θ * (f z - f x)) :=
        Summable.of_norm_bounded (hsp.mul_right (Real.exp (θ * d))) fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
            abs_of_pos (Real.exp_pos _)]
          by_cases hp : 0 < (κ x).real {z}
          · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) measureReal_nonneg
            have habs := (abs_le.mp (hjump x z hp)).1
            have hθ_pos := expTiltTheta_pos hε hd
            nlinarith
          · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
            simp [hp0]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (mul_nonneg measureReal_nonneg (Real.exp_nonneg _)))
        (hs_exp.mul_left _), tsum_mul_left, ENNReal.ofReal_le_one]
      by_cases hxZ : x ∈ Z
      · simp only [hxZ, ↓reduceIte, mul_one]
        have hsum1 := tsum_exp_neg_mul_le_of_drift κ hε hd hjump x (hdrift_in x hxZ)
        have hsum2 : ∑' z, (κ x).real {z} * Real.exp (-θ * (f z - f x)) ≤
            Real.exp (θ * C + θ ^ 2 * d ^ 2) := by
          refine hsum1.trans ?_
          have hid : 1 - θ * (-C) + θ ^ 2 * d ^ 2 = (θ * C + θ ^ 2 * d ^ 2) + 1 := by ring
          rw [hid]
          exact Real.add_one_le_exp _
        calc Real.exp (-γ + δ) * ∑' z, (κ x).real {z} * Real.exp (-θ * (f z - f x))
            ≤ Real.exp (-γ + δ) * Real.exp (θ * C + θ ^ 2 * d ^ 2) :=
              mul_le_mul_of_nonneg_left hsum2 (Real.exp_nonneg _)
          _ = Real.exp (-γ + δ + (θ * C + θ ^ 2 * d ^ 2)) := (Real.exp_add _ _).symm
          _ = 1 := by
              have hzero : -γ + δ + (θ * C + θ ^ 2 * d ^ 2) = 0 := by dsimp only [γ]; ring
              rw [hzero, Real.exp_zero]
      · simp only [hxZ, ↓reduceIte, mul_zero, zero_add]
        have hsum1 := tsum_exp_neg_mul_le_exp_neg_delta κ hε hd hjump x (hdrift_out x hxZ)
        calc Real.exp δ * ∑' z, (κ x).real {z} * Real.exp (-θ * (f z - f x))
            ≤ Real.exp δ * Real.exp (-δ) :=
              mul_le_mul_of_nonneg_left hsum1 (Real.exp_nonneg _)
          _ = Real.exp (δ + -δ) := (Real.exp_add _ _).symm
          _ = 1 := by simp
    have hstep_lintegral :
        ∫⁻ ω, G (finProj ω) * H (ω k) (ω (k + 1)) ∂μ ≤ ∫⁻ ω, G (finProj ω) ∂μ := by
      have hmap_pair :
          ∫⁻ ω, G (finProj ω) * H (ω k) (ω (k + 1)) ∂μ =
            ∫⁻ p : (Fin (k + 1) → α) × α, G p.1 * H (p.1 (Fin.last k)) p.2
              ∂(μ.map pairProj) := by
        rw [lintegral_map (Measurable.of_discrete) (by fun_prop)]
        rfl
      have hmap_fin :
          ∫⁻ ω, G (finProj ω) ∂μ = ∫⁻ v : Fin (k + 1) → α, G v ∂(μ.map finProj) := by
        rw [lintegral_map (Measurable.of_discrete) (by fun_prop)]
      rw [hmap_pair, hmap_fin, markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac y) κ k,
        lintegral_countable', lintegral_countable',
        tsum_prod (f := fun v z ↦ G v * H (v (Fin.last k)) z *
          ((μ.map finProj) ⊗ₘ κ.comap (fun w : Fin (k + 1) → α ↦ w (Fin.last k))
            (measurable_pi_apply (Fin.last k))) {(v, z)})]
      refine tsum_le_tsum fun v ↦ ?_
      have hcomp_apply (z : α) :
          ((μ.map finProj) ⊗ₘ
            κ.comap (fun w : Fin (k + 1) → α ↦ w (Fin.last k))
              (measurable_pi_apply (Fin.last k))) {(v, z)} =
            (μ.map finProj) {v} * κ (v (Fin.last k)) {z} := by
        rw [← Set.singleton_prod_singleton,
          Measure.compProd_apply_prod (measurableSet_singleton v) (measurableSet_singleton z),
          Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
          Kernel.comap_apply]
      simp_rw [hcomp_apply, ← mul_assoc]
      have hpull (z : α) :
          G v * H (v (Fin.last k)) z * (μ.map finProj) {v} * κ (v (Fin.last k)) {z} =
            (G v * (μ.map finProj) {v}) * (H (v (Fin.last k)) z * κ (v (Fin.last k)) {z}) := by
        ring
      simp_rw [hpull, ENNReal.tsum_mul_left]
      simpa only [mul_one] using mul_le_mul_right (hstep_bound (v (Fin.last k))) _
    have hk_eq : ∀ ω : ℕ → α, boundarySupermartWeight Z f y θ δ γ k ω = G (finProj ω) := by
      intro ω
      dsimp only [boundarySupermartWeight, G]
      rw [boundaryVisitCount_eq_finPrefixVisitCount]
      rfl
    calc ∫⁻ ω, boundarySupermartWeight Z f y θ δ γ (k + 1) ω ∂μ
        = ∫⁻ ω, G (finProj ω) * H (ω k) (ω (k + 1)) ∂μ := lintegral_congr hdecomp
      _ ≤ ∫⁻ ω, G (finProj ω) ∂μ := hstep_lintegral
      _ = ∫⁻ ω, boundarySupermartWeight Z f y θ δ γ k ω ∂μ :=
          lintegral_congr fun ω ↦ (hk_eq ω).symm
      _ ≤ 1 := ih

/-- **Boundary-drift exponential-Markov escape bound:** when `f` has bounded jumps `≤ d`, drift
`≥ ε > 0` outside a boundary set `Z`, and drift `≥ -C` (`C ≥ 0`) on `Z`, the probability of
reaching `{f ≤ M}` after at most `m` visits to `Z` is bounded by
`exp (m * (δ + θ * C + θ ^ 2 * d ^ 2) - θ * (f y - M)) / (1 - exp (-δ))`. -/
theorem markovChainLaw_exists_visitCount_le_and_le
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] {Z : Set α} {f : α → ℝ} {ε d C : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hC : 0 ≤ C)
    (hjump : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ d)
    (hdrift_out : ∀ x, x ∉ Z → ε ≤ ∑' z, (κ x).real {z} * (f z - f x))
    (hdrift_in : ∀ x, x ∈ Z → -C ≤ ∑' z, (κ x).real {z} * (f z - f x))
    (y : α) (m : ℕ) (M : ℝ) :
    (markovChainLaw (Measure.dirac y) κ)
      {ω | ∃ k : ℕ, boundaryVisitCount Z k ω ≤ m ∧ f (ω k) ≤ M} ≤
      ENNReal.ofReal (Real.exp ((expTiltDelta ε d + expTiltTheta ε d * C +
        expTiltTheta ε d ^ 2 * d ^ 2) * (m : ℝ) - expTiltTheta ε d * (f y - M)) /
        (1 - Real.exp (-expTiltDelta ε d))) := by
  set θ : ℝ := expTiltTheta ε d
  set δ : ℝ := expTiltDelta ε d
  set γ : ℝ := δ + θ * C + θ ^ 2 * d ^ 2
  set μ := markovChainLaw (Measure.dirac y) κ
  have hθ_pos : 0 < θ := expTiltTheta_pos hε hd
  have hδ_pos : 0 < δ := expTiltDelta_pos hε hd
  have hγ_nonneg : 0 ≤ γ := by dsimp only [γ]; positivity
  have hr_lt_one : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hk_bound (k : ℕ) :
      μ {ω | boundaryVisitCount Z k ω ≤ m ∧ f (ω k) ≤ M} ≤
        ENNReal.ofReal (Real.exp (γ * (m : ℝ) - θ * (f y - M)) * (Real.exp (-δ)) ^ k) := by
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-γ * (m : ℝ) + δ * (k : ℝ) + θ * (f y - M)))
    have hc_ne_zero : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hc_ne_top : c ≠ ∞ := ENNReal.ofReal_ne_top
    have hsub : {ω : ℕ → α | boundaryVisitCount Z k ω ≤ m ∧ f (ω k) ≤ M} ⊆
        {ω | c ≤ boundarySupermartWeight Z f y θ δ γ k ω} := by
      intro ω ⟨hm, hfM⟩
      dsimp only [c, boundarySupermartWeight, mem_ofPred_eq]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hm' : (boundaryVisitCount Z k ω : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith
    have hmeas_w : AEMeasurable (boundarySupermartWeight Z f y θ δ γ k) μ := by
      have heq_fn : boundarySupermartWeight Z f y θ δ γ k =
          (fun v : Fin (k + 1) → α ↦ ENNReal.ofReal (Real.exp (-γ *
            (finPrefixVisitCount Z v : ℝ) + δ * (k : ℝ) - θ * (f (v (Fin.last k)) - f y)))) ∘
            (fun ω : ℕ → α ↦ fun i : Fin (k + 1) ↦ ω i.1) := by
        funext ω
        dsimp only [boundarySupermartWeight, Function.comp_apply]
        rw [boundaryVisitCount_eq_finPrefixVisitCount]
        rfl
      rw [heq_fn]
      exact (Measurable.of_discrete.comp (by fun_prop)).aemeasurable
    have hmul := (mul_meas_ge_le_lintegral₀ hmeas_w c).trans
      (lintegral_boundarySupermartWeight_le_one κ hε hd hjump hdrift_out hdrift_in y k)
    have hle_inv : μ {ω | c ≤ boundarySupermartWeight Z f y θ δ γ k ω} ≤ c⁻¹ := by
      simpa only [mul_one] using (ENNReal.mul_le_iff_le_inv hc_ne_zero hc_ne_top).mp hmul
    refine (measure_mono hsub).trans (hle_inv.trans ?_)
    dsimp only [c]
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, ← Real.exp_nat_mul,
      ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hlin : -(-γ * (m : ℝ) + δ * (k : ℝ) + θ * (f y - M)) =
        (γ * (m : ℝ) - θ * (f y - M)) + (k : ℝ) * -δ := by ring
    linarith
  have hunion : {ω : ℕ → α | ∃ k : ℕ, boundaryVisitCount Z k ω ≤ m ∧ f (ω k) ≤ M} =
      ⋃ k : ℕ, {ω | boundaryVisitCount Z k ω ≤ m ∧ f (ω k) ≤ M} := by
    ext ω; simp
  rw [hunion]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hk_bound).trans ?_)
  have hs_geom : Summable fun k : ℕ ↦
      Real.exp (γ * (m : ℝ) - θ * (f y - M)) * (Real.exp (-δ)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt_one).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (pow_nonneg (Real.exp_nonneg _) _)) hs_geom,
    tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt_one, div_eq_mul_inv]

/-- **Uniform positive-drift exponential-Markov escape bound:** when `f` has bounded jumps `≤ d`
and uniform positive drift `≥ ε > 0` everywhere, the probability of ever reaching `{f ≤ M}`
from `y` is at most `exp (-θ * (f y - M)) / (1 - exp (-δ))`. -/
theorem markovChainLaw_exists_le_of_uniform_drift
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] {f : α → ℝ} {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d)
    (hjump : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ d)
    (hdrift : ∀ x, ε ≤ ∑' z, (κ x).real {z} * (f z - f x))
    (y : α) (M : ℝ) :
    (markovChainLaw (Measure.dirac y) κ) {ω | ∃ k : ℕ, f (ω k) ≤ M} ≤
      ENNReal.ofReal (Real.exp (-expTiltTheta ε d * (f y - M)) /
        (1 - Real.exp (-expTiltDelta ε d))) := by
  have hbound := markovChainLaw_exists_visitCount_le_and_le κ (Z := ∅) (C := 0)
    hε hd le_rfl hjump (fun x _ ↦ hdrift x) (fun _ hx ↦ False.elim hx) y 0 M
  have heq : {ω : ℕ → α | ∃ k : ℕ, f (ω k) ≤ M} =
      {ω | ∃ k : ℕ, boundaryVisitCount (∅ : Set α) k ω ≤ 0 ∧ f (ω k) ≤ M} := by
    ext ω
    simp only [mem_ofPred_eq, boundaryVisitCount_eq_zero_iff, mem_empty_iff_false,
      not_false_eq_true, implies_true, nonpos_iff_eq_zero, true_and]
  rw [heq]
  simpa using hbound

/-- **Boundary-hitting exponential-Markov bound:** when `f` has bounded jumps `≤ d`, positive
drift `≥ ε > 0` outside `Z`, and `Z ⊆ {x | f x ≤ M}`, the probability of ever hitting `Z` from `y`
is bounded by `exp (-θ * (f y - M)) / (1 - exp (-δ))`. -/
theorem markovChainLaw_exists_mem_boundary_le_of_subset
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] {Z : Set α} {f : α → ℝ} {ε d M : ℝ}
    (hε : 0 < ε) (hd : 0 < d)
    (hjump : ∀ x y, 0 < (κ x).real {y} → |f y - f x| ≤ d)
    (hdrift_out : ∀ x, x ∉ Z → ε ≤ ∑' z, (κ x).real {z} * (f z - f x))
    (hZ_le : ∀ x ∈ Z, f x ≤ M)
    (y : α) :
    (markovChainLaw (Measure.dirac y) κ) {ω | ∃ k : ℕ, ω k ∈ Z} ≤
      ENNReal.ofReal (Real.exp (-expTiltTheta ε d * (f y - M)) /
        (1 - Real.exp (-expTiltDelta ε d))) := by
  have hbound := markovChainLaw_exists_visitCount_le_and_le κ (Z := Z) (C := d)
    hε hd hd.le hjump hdrift_out (fun x _ ↦ ?_) y 0 M
  · have hsub : {ω : ℕ → α | ∃ k : ℕ, ω k ∈ Z} ⊆
        {ω | ∃ k : ℕ, boundaryVisitCount Z k ω ≤ 0 ∧ f (ω k) ≤ M} := by
      classical
      rintro ω ⟨k, hk⟩
      let k₀ := Nat.find (⟨k, hk⟩ : ∃ n, ω n ∈ Z)
      refine ⟨k₀, ?_, hZ_le _ (Nat.find_spec (⟨k, hk⟩ : ∃ n, ω n ∈ Z))⟩
      rw [nonpos_iff_eq_zero, boundaryVisitCount_eq_zero_iff]
      exact fun j hj ↦ Nat.find_min (⟨k, hk⟩ : ∃ n, ω n ∈ Z) hj
    exact (measure_mono hsub).trans (by simpa using hbound)
  · obtain ⟨hsp, hp1⟩ := summable_and_tsum_kernel_real_singleton κ x
    have hs_diff : Summable fun z ↦ (κ x).real {z} * (f z - f x) :=
      Summable.of_norm_bounded (hsp.mul_right d) fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
        by_cases hp : 0 < (κ x).real {z}
        · exact mul_le_mul_of_nonneg_left (hjump x z hp) measureReal_nonneg
        · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
          simp [hp0]
    have hlow : ∑' z, (-d) * (κ x).real {z} ≤ ∑' z, (κ x).real {z} * (f z - f x) := by
      refine (hsp.mul_left (-d)).tsum_le_tsum (fun z ↦ ?_) hs_diff
      by_cases hp : 0 < (κ x).real {z}
      · have habs := (abs_le.mp (hjump x z hp)).1; nlinarith
      · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
        simp [hp0]
    rwa [tsum_mul_left, hp1, mul_one] at hlow

/-! ### 3. Transience via kernel agreement and invariant-region escape -/

/-- **Transience from kernel agreement on an invariant escape set:** if `κ` and `κ_dom` agree on
`B : Set α`, `x₀ ∉ B`, `y ∈ B` communicates with `x₀` under `κ`, and `κ_dom` started at `y` stays
forever inside `B` with positive probability, then `x₀` is transient for `κ`. -/
theorem isTransient_of_stay_mem_pos_of_eqOn
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ κ_dom : Kernel α α) [IsMarkovKernel κ] [IsMarkovKernel κ_dom]
    {B : Set α} (hagree : ∀ x ∈ B, κ x = κ_dom x)
    {x₀ y : α} (hx₀ : x₀ ∉ B) (hy : y ∈ B)
    (hreach_xy : κ.Reaches x₀ y) (hreach_yx : κ.Reaches y x₀)
    (hstay_pos : 0 < (markovChainLaw (Measure.dirac y) κ_dom) {ω | ∀ k : ℕ, ω k ∈ B}) :
    κ.IsTransient x₀ := by
  have hstay_κ : 0 < (markovChainLaw (Measure.dirac y) κ) {ω | ∀ k : ℕ, ω k ∈ B} := by
    rwa [markovChainLaw_stay_mem_eq_of_eqOn κ κ_dom hagree y]
  have hy_ne_x₀ : y ≠ x₀ := fun h ↦ hx₀ (h ▸ hy)
  rw [ProbabilityTheory.Kernel.isTransient_iff]
  intro hrec_x₀
  have hcomm : κ.Communicates x₀ y :=
    (ProbabilityTheory.Kernel.communicates_def x₀ y).mpr ⟨hreach_xy, hreach_yx⟩
  have hrec_y : κ.IsRecurrent y := hcomm.isRecurrent_iff.mp hrec_x₀
  have hae_hit1 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) κ,
      hittingAfter (fun n ω ↦ ω n) {x₀} 1 ω ≠ ⊤ := by
    filter_upwards [hrec_y.ae_hittingAfter_ne_top hreach_yx,
      markovChainLaw_dirac_ae_apply_zero κ y] with ω h0 hinit htop
    apply h0
    rw [hittingAfter_eq_top_iff] at htop ⊢
    intro j _ hmem
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hy_ne_x₀ (hinit ▸ Set.mem_singleton_iff.mp hmem)
    · exact htop j hjpos hmem
  have hcompl_one : (markovChainLaw (Measure.dirac y) κ)
      {ω : ℕ → α | hittingAfter (fun n ω ↦ ω n) {x₀} 1 ω ≠ ⊤} = 1 :=
    (ae_iff.mp hae_hit1) |> fun h0 ↦ by
      have hmeas := TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top
        (measurableSet_singleton x₀) 1
      have hsum := measure_add_measure_compl hmeas (μ := markovChainLaw (Measure.dirac y) κ)
      have hc0 : (markovChainLaw (Measure.dirac y) κ)
          {ω : ℕ → α | hittingAfter (fun n ω ↦ ω n) {x₀} 1 ω ≠ ⊤}ᶜ = 0 := h0
      rw [hc0, add_zero, measure_univ] at hsum
      exact hsum
  have hnull : (markovChainLaw (Measure.dirac y) κ)
      {ω | hittingAfter (fun n ω ↦ ω n) {x₀} 1 ω = ⊤} = 0 := by
    have hmeas := TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top
      (measurableSet_singleton x₀) 1
    have hsum := measure_add_measure_compl hmeas (μ := markovChainLaw (Measure.dirac y) κ)
    rw [hcompl_one, measure_univ] at hsum
    have htop_ne : (1 : ℝ≥0∞) ≠ ∞ := ENNReal.one_ne_top
    have hc_eq : {ω : ℕ → α | hittingAfter (fun n ω ↦ ω n) {x₀} 1 ω ≠ ⊤}ᶜ =
        {ω | hittingAfter (fun n ω ↦ ω n) {x₀} 1 ω = ⊤} := by ext ω; simp
    rw [hc_eq] at hsum
    exact (ENNReal.add_right_inj htop_ne).mp (hsum.trans (add_zero 1).symm)
  have hsub : {ω : ℕ → α | ∀ k : ℕ, ω k ∈ B} ⊆
      {ω | hittingAfter (fun n ω ↦ ω n) {x₀} 1 ω = ⊤} := by
    intro ω hω
    rw [mem_ofPred_eq, hittingAfter_eq_top_iff]
    intro j _ hmem
    exact hx₀ ((Set.mem_singleton_iff.mp hmem) ▸ hω j)
  exact hstay_κ.ne' (measure_mono_null hsub hnull)

/-- **Two-queue transience from dominant-system indistinguishability:** whenever `λ₁, λ₂ ∈ (0, 1)`,
`0 < p₁, p₂ ≤ 1`, `origKernel` agrees with `κ_dom` on `B` (`initTwoQueueState ∉ B`), and some
reachable state `y ∈ B` remains inside `B` forever under `κ_dom` with positive probability,
`initTwoQueueState` is transient for `origKernel`. -/
theorem isTransient_initTwoQueueState_origKernel_of_stay_mem_pos
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (κ_dom : Kernel TwoQueueState TwoQueueState) [IsMarkovKernel κ_dom]
    {B : Set TwoQueueState} (hinit : initTwoQueueState ∉ B)
    (hagree : ∀ x ∈ B, origKernel lam1 lam2 p1 p2 x = κ_dom x)
    {y : TwoQueueState} (hy : y ∈ B)
    (hreach : (origKernel lam1 lam2 p1 p2).Reaches initTwoQueueState y)
    (hstay : 0 <
      (markovChainLaw (Measure.dirac y) κ_dom) {ω | ∀ k : ℕ, ω k ∈ B}) :
    (origKernel lam1 lam2 p1 p2).IsTransient initTwoQueueState :=
  isTransient_of_stay_mem_pos_of_eqOn (origKernel lam1 lam2 p1 p2) κ_dom hagree hinit hy
    hreach (reaches_initTwoQueueState_origKernel hl1 hl2 hp1 hp2 y) hstay

/-! ### 4. Concrete application: supercritical Dominant System 3 implies transience -/

/-- Phase-adjusted backlog potential for `Q₁` in Dominant System 3. -/
noncomputable def dom3Potential1 (p1 p2 : ℝ) (s : TwoQueueState) : ℝ :=
  (s.q1 : ℝ) + ((p1 * (1 - p2) - 1) / (1 + p1 * p2)) *
    (if s.phase = .retransmit then 1 else 0)

/-- Phase-adjusted backlog potential for `Q₂` in Dominant System 3. -/
noncomputable def dom3Potential2 (p1 p2 : ℝ) (s : TwoQueueState) : ℝ :=
  (s.q2 : ℝ) + (p2 * (1 - p1) / (1 + p1 * p2)) *
    (if s.phase = .retransmit then 1 else 0)

private lemma exists_dom3SlotStep_of_pos {lam1 lam2 p1 p2 : unitInterval}
    {s t : TwoQueueState} (hp : 0 < (dom3Kernel lam1 lam2 p1 p2 s).real {t}) :
    ∃ a : SlotInnovation, dom3SlotStep s a = t := by
  by_contra hno
  push Not at hno
  rw [dom3Kernel_real_singleton, dom3Transition_def, innovationTransition_eq_sum_ite] at hp
  have hzero : (∑ a : SlotInnovation,
      if dom3SlotStep s a = t then slotWeight lam1 lam2 p1 p2 a else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hno a)
  linarith

private lemma nat_sub_one_cast_abs_le (q : ℕ) (b : Bool) :
    |(((q + if b then 1 else 0) - 1 : ℕ) : ℝ) - (q : ℝ)| ≤ 1 := by
  cases q <;> cases b <;> simp

private lemma nat_add_cast_abs_le (q : ℕ) (b : Bool) :
    |(((q + if b then 1 else 0) : ℕ) : ℝ) - (q : ℝ)| ≤ 1 := by
  cases b <;> simp

private lemma dom3Potential_jump_le_two {c : ℝ} (hc : |c| ≤ 1)
    {q_s q_t : ℕ} (hq : |(q_t : ℝ) - (q_s : ℝ)| ≤ 1) (ph_s ph_t : QueuePhase) :
    |((q_t : ℝ) + c * (if ph_t = .retransmit then 1 else 0)) -
      ((q_s : ℝ) + c * (if ph_s = .retransmit then 1 else 0))| ≤ 2 := by
  have hph : |(if ph_t = .retransmit then (1 : ℝ) else 0) -
      (if ph_s = .retransmit then 1 else 0)| ≤ 1 := by
    cases ph_t <;> cases ph_s <;> norm_num
  calc |((q_t : ℝ) + c * (if ph_t = .retransmit then 1 else 0)) -
        ((q_s : ℝ) + c * (if ph_s = .retransmit then 1 else 0))|
      = |((q_t : ℝ) - (q_s : ℝ)) +
          c * ((if ph_t = .retransmit then 1 else 0) -
            (if ph_s = .retransmit then 1 else 0))| := by ring_nf
    _ ≤ |(q_t : ℝ) - (q_s : ℝ)| +
          |c * ((if ph_t = .retransmit then 1 else 0) -
            (if ph_s = .retransmit then 1 else 0))| := abs_add_le _ _
    _ ≤ 1 + 1 * 1 := by
        rw [abs_mul]
        exact add_le_add hq (mul_le_mul hc hph (abs_nonneg _) zero_le_one)
    _ = 2 := by norm_num

private lemma dom3Potential1_jump_le_two {lam1 lam2 p1 p2 : unitInterval}
    (s t : TwoQueueState) (hp : 0 < (dom3Kernel lam1 lam2 p1 p2 s).real {t}) :
    |dom3Potential1 p1 p2 t - dom3Potential1 p1 p2 s| ≤ 2 := by
  obtain ⟨a, rfl⟩ := exists_dom3SlotStep_of_pos hp
  have hden : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
  have hc1 : |((p1 : ℝ) * (1 - (p2 : ℝ)) - 1) / (1 + (p1 : ℝ) * (p2 : ℝ))| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
    constructor <;> nlinarith [p1.2.1, p1.2.2, p2.2.1, p2.2.2]
  have hq1 : |((dom3SlotStep s a).q1 : ℝ) - (s.q1 : ℝ)| ≤ 1 := by
    rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
    cases ph <;> cases t1 <;> cases t2 <;> simp only [dom3SlotStep_def]
    · exact nat_add_cast_abs_le q1 a1
    · exact nat_add_cast_abs_le q1 a1
    · exact nat_sub_one_cast_abs_le q1 a1
    · exact nat_add_cast_abs_le q1 a1
    · exact nat_sub_one_cast_abs_le q1 a1
    · exact nat_sub_one_cast_abs_le q1 a1
    · exact nat_sub_one_cast_abs_le q1 a1
    · exact nat_sub_one_cast_abs_le q1 a1
  exact dom3Potential_jump_le_two hc1 hq1 _ _

private lemma dom3Potential2_jump_le_two {lam1 lam2 p1 p2 : unitInterval}
    (s t : TwoQueueState) (hp : 0 < (dom3Kernel lam1 lam2 p1 p2 s).real {t}) :
    |dom3Potential2 p1 p2 t - dom3Potential2 p1 p2 s| ≤ 2 := by
  obtain ⟨a, rfl⟩ := exists_dom3SlotStep_of_pos hp
  have hden : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
  have hc2 : |(p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ))| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
    constructor <;> nlinarith [p1.2.1, p1.2.2, p2.2.1, p2.2.2]
  have hq2 : |((dom3SlotStep s a).q2 : ℝ) - (s.q2 : ℝ)| ≤ 1 := by
    rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
    cases ph <;> cases t1 <;> cases t2 <;> simp only [dom3SlotStep_def]
    · exact nat_add_cast_abs_le q2 a2
    · exact nat_sub_one_cast_abs_le q2 a2
    · exact nat_add_cast_abs_le q2 a2
    · exact nat_add_cast_abs_le q2 a2
    · exact nat_add_cast_abs_le q2 a2
    · exact nat_add_cast_abs_le q2 a2
    · exact nat_add_cast_abs_le q2 a2
    · exact nat_add_cast_abs_le q2 a2
  exact dom3Potential_jump_le_two hc2 hq2 _ _

private lemma tsum_dom3Kernel_eq_sum_slotWeight {lam1 lam2 p1 p2 : unitInterval}
    (s : TwoQueueState) (g : TwoQueueState → ℝ) :
    ∑' t : TwoQueueState, (dom3Kernel lam1 lam2 p1 p2 s).real {t} * (g t - g s) =
      ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * (g (dom3SlotStep s a) - g s) := by
  simp_rw [dom3Kernel_real_singleton, dom3Transition_def, innovationTransition_eq_sum_ite]
  rw [tsum_eq_sum (s := Finset.image (dom3SlotStep s) Finset.univ) fun t ht ↦ ?_]
  · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (dom3SlotStep s a)]
    · simp
    · intro t _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hnot
  · have hzero : (∑ a : SlotInnovation,
        if dom3SlotStep s a = t then slotWeight lam1 lam2 p1 p2 a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun heq ↦
        False.elim (ht (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq⟩))
    rw [hzero, zero_mul]

private lemma dom3Potential1_drift_of_pos {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} (hq1 : 1 ≤ s.q1) :
    ∑' t : TwoQueueState, (dom3Kernel lam1 lam2 p1 p2 s).real {t} *
      (dom3Potential1 p1 p2 t - dom3Potential1 p1 p2 s) =
      (lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
  rw [tsum_dom3Kernel_eq_sum_slotWeight]
  rcases s with ⟨_ | q, q2, ph⟩
  · simp at hq1
  · have hden : 1 + (p1 : ℝ) * (p2 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
    cases ph <;>
      (simp only [Fintype.sum_prod_type, Fintype.sum_bool, slotWeight_def, bernoulliWeight_true,
        bernoulliWeight_false, dom3SlotStep_def, dom3Potential1, ↓reduceIte, Nat.add_sub_cancel];
       push_cast; field_simp [hden]; ring)

private lemma dom3Potential2_drift_of_pos {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} (hq2 : 1 ≤ s.q2) :
    ∑' t : TwoQueueState, (dom3Kernel lam1 lam2 p1 p2 s).real {t} *
      (dom3Potential2 p1 p2 t - dom3Potential2 p1 p2 s) =
      (lam2 : ℝ) - (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
  rw [tsum_dom3Kernel_eq_sum_slotWeight]
  rcases s with ⟨q1, _ | q, ph⟩
  · simp at hq2
  · have hden : 1 + (p1 : ℝ) * (p2 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
    cases ph <;>
      (simp only [Fintype.sum_prod_type, Fintype.sum_bool, slotWeight_def, bernoulliWeight_true,
        bernoulliWeight_false, dom3SlotStep_def, dom3Potential2, ↓reduceIte, Nat.add_sub_cancel];
       push_cast; field_simp [hden]; ring)

private lemma tendsto_exp_sub_div_atTop_zero {θ c r : ℝ} (hθ : 0 < θ) :
    Tendsto (fun K : ℕ ↦ Real.exp (-θ * ((K : ℝ) - c)) / r) atTop (nhds 0) := by
  have hlin : Tendsto (fun K : ℕ ↦ -θ * ((K : ℝ) - c)) atTop atBot := by
    simp_rw [neg_mul]
    exact Filter.tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := -c))).const_mul_atTop hθ)
  simpa using (Real.tendsto_exp_atBot.comp hlin).div_const r

/-- **Supercritical Dominant System 3 necessity witness (Lemma 3.3):** when `λ₁, λ₂ ∈ (0, 1)`,
`0 < p₁, p₂ ≤ 1`, $\lambda_1 > \frac{p_1}{1 + p_1 p_2}$, and
$\lambda_2 > \frac{p_2 (1 - p_1)}{1 + p_1 p_2}$, `initTwoQueueState` is transient for
`origKernel`. -/
theorem isTransient_initTwoQueueState_of_dom3_supercritical
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hcrit1 : (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam1 : ℝ))
    (hcrit2 : (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ)) :
    (origKernel lam1 lam2 p1 p2).IsTransient initTwoQueueState := by
  set ε1 : ℝ := (lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ))
  set ε2 : ℝ := (lam2 : ℝ) - (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ))
  have hε1 : 0 < ε1 := sub_pos.mpr hcrit1
  have hε2 : 0 < ε2 := sub_pos.mpr hcrit2
  have hθ1 : 0 < expTiltTheta ε1 2 := expTiltTheta_pos hε1 (by norm_num)
  have hθ2 : 0 < expTiltTheta ε2 2 := expTiltTheta_pos hε2 (by norm_num)
  have hden1 : 0 < 1 - Real.exp (-expTiltDelta ε1 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (by linarith [expTiltDelta_pos hε1 (by norm_num : (0 : ℝ) < 2)]))
  have hden2 : 0 < 1 - Real.exp (-expTiltDelta ε2 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (by linarith [expTiltDelta_pos hε2 (by norm_num : (0 : ℝ) < 2)]))
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (tendsto_exp_sub_div_atTop_zero
      (c := 0) (r := 1 - Real.exp (-expTiltDelta ε1 2)) hθ1)).2 (1 / 4) (by norm_num))
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (tendsto_exp_sub_div_atTop_zero
      (c := 1) (r := 1 - Real.exp (-expTiltDelta ε2 2)) hθ2)).2 (1 / 4) (by norm_num))
  let K : ℕ := max (max K1 K2) 1
  let y : TwoQueueState := ⟨K, K, .firstTx⟩
  let B : Set TwoQueueState := {s | 1 ≤ s.q1 ∧ 1 ≤ s.q2}
  have hyB : y ∈ B := ⟨le_max_right _ _, le_max_right _ _⟩
  have hinitB : initTwoQueueState ∉ B := by simp [initTwoQueueState_def, B]
  have hbound1 : (markovChainLaw (Measure.dirac y) (dom3Kernel lam1 lam2 p1 p2))
      {ω | ∃ k : ℕ, ω k ∈ {s : TwoQueueState | s.q1 = 0}} < ENNReal.ofReal (1 / 4) := by
    refine (markovChainLaw_exists_mem_boundary_le_of_subset (dom3Kernel lam1 lam2 p1 p2)
      (Z := {s : TwoQueueState | s.q1 = 0}) (f := dom3Potential1 p1 p2) (M := 0)
      hε1 (by norm_num) dom3Potential1_jump_le_two
      (fun x hx ↦ by rw [dom3Potential1_drift_of_pos (Nat.one_le_iff_ne_zero.mpr hx)])
      (fun x hx ↦ by
        have hq0 : (x.q1 : ℝ) = 0 := Nat.cast_eq_zero.mpr hx
        dsimp only [dom3Potential1]; rw [hq0, zero_add]
        have hden : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
        have hnum : (p1 : ℝ) * (1 - (p2 : ℝ)) - 1 ≤ 0 := by nlinarith [p1.2.2, p2.2.1]
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
          (by split_ifs <;> norm_num))
      y).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hfy : dom3Potential1 p1 p2 y = (K : ℝ) := by simp [y, dom3Potential1]
    rw [hfy]
    exact hK1 K ((le_max_left _ _).trans (le_max_left _ _))
  have hbound2 : (markovChainLaw (Measure.dirac y) (dom3Kernel lam1 lam2 p1 p2))
      {ω | ∃ k : ℕ, ω k ∈ {s : TwoQueueState | s.q2 = 0}} < ENNReal.ofReal (1 / 4) := by
    refine (markovChainLaw_exists_mem_boundary_le_of_subset (dom3Kernel lam1 lam2 p1 p2)
      (Z := {s : TwoQueueState | s.q2 = 0}) (f := dom3Potential2 p1 p2) (M := 1)
      hε2 (by norm_num) dom3Potential2_jump_le_two
      (fun x hx ↦ by rw [dom3Potential2_drift_of_pos (Nat.one_le_iff_ne_zero.mpr hx)])
      (fun x hx ↦ by
        have hq0 : (x.q2 : ℝ) = 0 := Nat.cast_eq_zero.mpr hx
        dsimp only [dom3Potential2]; rw [hq0, zero_add]
        have hden : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
        have hfrac : (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) ≤ 1 :=
          (div_le_one hden).mpr (by nlinarith [p1.2.1, p2.2.2])
        split_ifs <;> linarith)
      y).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hfy : dom3Potential2 p1 p2 y = (K : ℝ) := by simp [y, dom3Potential2]
    rw [hfy]
    exact hK2 K ((le_max_right _ _).trans (le_max_left _ _))
  set μ := markovChainLaw (Measure.dirac y) (dom3Kernel lam1 lam2 p1 p2)
  have hcompl_eq : {ω : ℕ → TwoQueueState | ∀ k : ℕ, ω k ∈ B}ᶜ =
      {ω | ∃ k : ℕ, ω k ∈ {s : TwoQueueState | s.q1 = 0}} ∪
        {ω | ∃ k : ℕ, ω k ∈ {s : TwoQueueState | s.q2 = 0}} := by
    ext ω
    simp only [B, mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or, mem_union]
    exact ⟨fun ⟨k, hk⟩ ↦ hk.elim (fun h ↦ Or.inl ⟨k, by omega⟩) (fun h ↦ Or.inr ⟨k, by omega⟩),
      fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ ⟨k, Or.inl (by omega)⟩)
        (fun ⟨k, hk⟩ ↦ ⟨k, Or.inr (by omega)⟩)⟩
  have hmeas_stay : MeasurableSet {ω : ℕ → TwoQueueState | ∀ k : ℕ, ω k ∈ B} := by
    have heq : {ω : ℕ → TwoQueueState | ∀ k : ℕ, ω k ∈ B} =
        ⋂ k : ℕ, (fun ω : ℕ → TwoQueueState ↦ ω k) ⁻¹' B := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply k) (measurableSet_of_countable B)
  have hcompl_lt : μ {ω : ℕ → TwoQueueState | ∀ k : ℕ, ω k ∈ B}ᶜ < 1 / 2 := by
    rw [hcompl_eq]
    calc μ ({ω | ∃ k : ℕ, ω k ∈ {s : TwoQueueState | s.q1 = 0}} ∪
          {ω | ∃ k : ℕ, ω k ∈ {s : TwoQueueState | s.q2 = 0}})
        ≤ μ {ω | ∃ k : ℕ, ω k ∈ {s : TwoQueueState | s.q1 = 0}} +
            μ {ω | ∃ k : ℕ, ω k ∈ {s : TwoQueueState | s.q2 = 0}} := measure_union_le _ _
      _ < ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := ENNReal.add_lt_add hbound1 hbound2
      _ = 1 / 2 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, one_div,
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  have hstay_gt : (1 / 2 : ℝ≥0∞) < μ {ω : ℕ → TwoQueueState | ∀ k : ℕ, ω k ∈ B} := by
    have hsum : μ {ω : ℕ → TwoQueueState | ∀ k : ℕ, ω k ∈ B} +
        μ {ω : ℕ → TwoQueueState | ∀ k : ℕ, ω k ∈ B}ᶜ = 1 := by
      rw [measure_add_measure_compl hmeas_stay, measure_univ]
    have h1 : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
    by_contra hle
    push Not at hle
    have hlt := ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hle hcompl_lt
    rw [hsum, ← h1] at hlt
    exact lt_irrefl _ hlt
  exact isTransient_initTwoQueueState_origKernel_of_stay_mem_pos hl1 hl2 hp1 hp2
    (dom3Kernel lam1 lam2 p1 p2) hinitB
    (fun s hs ↦ origKernel_eq_dom3Kernel_of_pos lam1 lam2 p1 p2 hs.1 hs.2)
    hyB (reaches_diag_origKernel hl1 hl2 hp1 hp2 K)
    ((by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans hstay_gt)

end Papers.arxiv_1401_1513
