module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fern Y. Hunt, "Optimal Spread in Network
   Consensus Models", arXiv:1401.6963, https://arxiv.org/abs/1401.6963. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Probability.MarkovChain.HittingTime
public import CslibFrontier.Probability.MarkovChain.RandomWalk
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Core Definitions for Optimal Spread in Network Consensus Models

This module introduces the mathematical objects of Fern Y. Hunt's paper
*Optimal Spread in Network Consensus Models* (`arXiv:1401.6963`) on top of
`Cslib.Probability.MarkovChain`, `TauCeti.Probability.markovChainLaw`,
`MeasureTheory.hittingAfter`, and `Mathlib.LinearAlgebra.Matrix.Stochastic`:

* **Markov chain transition matrices and irreducibility**: `IsIrreducible`,
  `IsSupportedOn`, `transitionMatrix`, and the principal submatrix `subTransitionMatrix`
  corresponding to `\mathbb{P}_A` in eq. (`E:lineq`).
* **Path-space realization and first-arrival events**: `pathLaw`, `setHittingTimeRV` (`T_S`),
  `avoidEvent` (`E_{ij}^l(S)`), and `avoidHitEvent` (`F_{ij}^l(S, u)`) from Sections 1 and 3.
* **Set survival, expected hitting times, and the spread objective**: `setSurvival`,
  `setHittingTime`, `meanHittingTime` (`h(i, A)`), `spreadObjectiveENN`, and `spreadObjective`
  (`F(A) = \sum_{i \notin A} h(i, A)`, eq. (`E:hitnumber`)).
* **Greedoids and paving complements**: `HasGreedoidG1`, `HasGreedoidG2`, `HasGreedoidG3`,
  `Greedoid` (Definition 1, `\label{D:greedoid}`), and `IsPavingComplement` (Lemma 2–3).

All results rely solely on standard Lean axioms.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open Cslib.Probability Cslib.Probability.MarkovChain
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_1401_6963

/-! ### 1. Markov Chain Irreducibility, Graph Support, and Transition Matrices -/

section ChainBasics

variable {V : Type*}

/-- A discrete Markov chain `P` on `V` is **irreducible** if every state can reach every other
state along a finite sequence of positive-probability transitions. -/
@[expose] def IsIrreducible (P : MarkovChain V) : Prop :=
  ∀ x y : V, Relation.ReflTransGen (fun a b ↦ P a b ≠ 0) x y

/-- A Markov chain `P` on `V` is **supported on** a simple graph `G` if every positive-probability
transition traverses an edge of `G` (eq. `E:probtrans`). -/
@[expose] def IsSupportedOn (P : MarkovChain V) (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y : V⦄, P x y ≠ 0 → G.Adj x y

private theorem step_le_one (P : MarkovChain V) (x y : V) : P x y ≤ 1 :=
  PMF.coe_le_one (P x) y

/-- Every entry of a Markov chain transition kernel is finite (`≠ ⊤`). -/
theorem step_ne_top (P : MarkovChain V) (x y : V) : P x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (step_le_one P x y)

/-- The real-valued transition matrix `\mathbb{P}` of a Markov chain `P`. -/
noncomputable def transitionMatrix (P : MarkovChain V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (P i j).toReal

/-- Entrywise evaluation of `transitionMatrix`. -/
@[simp]
theorem transitionMatrix_apply (P : MarkovChain V) (i j : V) :
    transitionMatrix P i j = (P i j).toReal := by
  rfl

/-- Every entry of `transitionMatrix P` is nonnegative. -/
theorem transitionMatrix_nonneg (P : MarkovChain V) (i j : V) :
    0 ≤ transitionMatrix P i j :=
  ENNReal.toReal_nonneg

/-- On a finite state space, `transitionMatrix P` is row-stochastic. -/
theorem transitionMatrix_mem_rowStochastic [Fintype V] [DecidableEq V] (P : MarkovChain V) :
    transitionMatrix P ∈ Matrix.rowStochastic ℝ V := by
  refine ⟨fun i j ↦ transitionMatrix_nonneg P i j, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, transitionMatrix_apply]
  rw [← ENNReal.toReal_sum (fun j _ ↦ step_ne_top P i j), sum_apply P i, ENNReal.toReal_one]

/-- The principal submatrix `\mathbb{P}_A` of `transitionMatrix P` obtained by deleting the rows
and columns indexed by `A : Finset V` (eq. `E:lineq`). -/
noncomputable def subTransitionMatrix (P : MarkovChain V) (A : Finset V) :
    Matrix {i : V // i ∉ A} {i : V // i ∉ A} ℝ :=
  Matrix.of fun i j ↦ (P i.1 j.1).toReal

/-- Entrywise evaluation of `subTransitionMatrix`. -/
@[simp]
theorem subTransitionMatrix_apply (P : MarkovChain V) (A : Finset V)
    (i j : {x : V // x ∉ A}) :
    subTransitionMatrix P A i j = (P i.1 j.1).toReal := by
  rfl

/-- Every entry of `subTransitionMatrix P A` is nonnegative. -/
theorem subTransitionMatrix_nonneg (P : MarkovChain V) (A : Finset V)
    (i j : {x : V // x ∉ A}) :
    0 ≤ subTransitionMatrix P A i j :=
  ENNReal.toReal_nonneg

/-- The simple random walk on a connected finite simple graph is irreducible. -/
theorem isIrreducible_randomWalk_of_connected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    IsIrreducible (randomWalk G) := fun x y ↦
  Relation.ReflTransGen.mono (fun _ _ h ↦ randomWalk_ne_zero_of_adj h) _ _
    ((SimpleGraph.reachable_iff_reflTransGen x y).mp (hG x y))

/-- On a finite simple graph with no isolated vertices, the simple random walk is supported on
`G`. -/
theorem isSupportedOn_randomWalk [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    IsSupportedOn (randomWalk G) G := by
  intro x y hxy
  by_contra hnot
  exact hxy (randomWalk_apply_of_not_adj (hdeg x) hnot)

/-- Every vertex in a connected nontrivial finite simple graph has positive degree. -/
theorem degree_pos_of_connected_nontrivial [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    0 < G.degree v := by
  obtain ⟨w, hne⟩ := exists_ne v
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact hadj.degree_pos_left

end ChainBasics

/-! ### 2. Path-Space Law, Hitting-Time Random Variable, and Avoidance Events -/

section PathSpace

variable {V : Type*}

/-- Canonical path-space probability measure of the Markov chain `P` started at `i : V`,
via `TauCeti.Probability.markovChainLaw` and `ProbabilityTheory.Kernel.ofPMF`. -/
noncomputable def pathLaw [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    (P : MarkovChain V) (i : V) : Measure (ℕ → V) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac i) (Kernel.ofPMF fun x ↦ P x)

/-- Finite-prefix cylinder mass under `pathLaw P i`. -/
theorem pathLaw_map_prefix_apply_singleton [MeasurableSpace V] [MeasurableSingletonClass V]
    [Countable V] (P : MarkovChain V) (i : V) (l : ℕ) (w : Fin (l + 1) → V) :
    ((pathLaw P i).map fun ω (k : Fin (l + 1)) ↦ ω k.1) {w} =
      Measure.dirac i {w 0} * ∏ k : Fin l, P (w k.castSucc) (w k.succ) := by
  rw [pathLaw, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  simp_rw [Kernel.ofPMF_apply_singleton]

/-- The first hitting time `T_S = \min \{n \ge 0 : X_n \in S\}` of a target set `S : Finset V`
on trajectory space `ℕ → V` (which equals `\min \{n > 0 : X_n \in S\}` for `X_0 \notin S`). -/
noncomputable def setHittingTimeRV (S : Finset V) : (ℕ → V) → ℕ∞ :=
  MeasureTheory.hittingAfter (fun n (ω : ℕ → V) ↦ ω n) (S : Set V) 0

/-- The event `E_{ij}^l(S)` of paths starting at `i`, located at `j \notin S` at time `l`, and
avoiding `S` throughout `[0, l]` (Section 3, Proof of Lemma 1). -/
def avoidEvent (S : Finset V) (l : ℕ) (i j : V) : Set (ℕ → V) :=
  {ω : ℕ → V | ω 0 = i ∧ ω l = j ∧ j ∉ S ∧ ∀ r ≤ l, ω r ∉ S}

/-- Membership characterization of `avoidEvent`. -/
theorem mem_avoidEvent {S : Finset V} {l : ℕ} {i j : V} {ω : ℕ → V} :
    ω ∈ avoidEvent S l i j ↔ ω 0 = i ∧ ω l = j ∧ j ∉ S ∧ ∀ r ≤ l, ω r ∉ S :=
  Iff.rfl

/-- The event `F_{ij}^l(S, u) = E_{ij}^l(S) \cap \bigcup_{m=0}^l \{X_m = u\}` of paths in
`E_{ij}^l(S)` that visit `u` at some time in `[0, l]` (Section 3, Proof of Lemma 1). -/
def avoidHitEvent (S : Finset V) (u : V) (l : ℕ) (i j : V) : Set (ℕ → V) :=
  avoidEvent S l i j ∩ ⋃ m ≤ l, {ω : ℕ → V | ω m = u}

/-- Membership characterization of `avoidHitEvent`. -/
theorem mem_avoidHitEvent {S : Finset V} {u : V} {l : ℕ} {i j : V} {ω : ℕ → V} :
    ω ∈ avoidHitEvent S u l i j ↔ ω ∈ avoidEvent S l i j ∧ ∃ m ≤ l, ω m = u := by
  simp [avoidHitEvent]

/-- A trajectory satisfies `l < T_S(ω)` if and only if it avoids `S` at all times `0, …, l`. -/
theorem lt_setHittingTimeRV_iff (S : Finset V) (l : ℕ) (ω : ℕ → V) :
    (l : ℕ∞) < setHittingTimeRV S ω ↔ ∀ r ≤ l, ω r ∉ S := by
  classical
  simp only [setHittingTimeRV, MeasureTheory.hittingAfter_def, Finset.mem_coe, Nat.zero_le,
    true_and]
  split_ifs with h
  · constructor
    · intro hlt r hrl hmem
      have hlt' : l < sInf {n : ℕ | ω n ∈ S} := Nat.cast_lt.mp hlt
      have hle : sInf {n : ℕ | ω n ∈ S} ≤ r := Nat.sInf_le hmem
      exact (lt_of_le_of_lt hrl hlt').not_ge hle
    · intro havoid
      have hmem : sInf {n : ℕ | ω n ∈ S} ∈ {n : ℕ | ω n ∈ S} := Nat.sInf_mem h
      have hlt' : l < sInf {n : ℕ | ω n ∈ S} := by
        by_contra hnot
        exact havoid _ (not_lt.mp hnot) hmem
      exact Nat.cast_lt.mpr hlt'
  · push Not at h
    exact ⟨fun _ r _ ↦ h r, fun _ ↦ ENat.natCast_lt_top l⟩

/-- For a path starting outside `S`, `T_S` coincides with `\min \{n > 0 : ω n ∈ S\}`:
it is strictly positive (`0 < T_S`). -/
theorem setHittingTimeRV_pos_of_notMem {S : Finset V} {ω : ℕ → V} (h0 : ω 0 ∉ S) :
    (0 : ℕ∞) < setHittingTimeRV S ω :=
  (lt_setHittingTimeRV_iff S 0 ω).mpr fun r hr ↦ by
    have : r = 0 := Nat.eq_zero_of_le_zero hr
    rwa [this]

/-- For a path starting in `S`, `T_S(ω) = 0`. -/
theorem setHittingTimeRV_eq_zero_of_mem {S : Finset V} {ω : ℕ → V} (h0 : ω 0 ∈ S) :
    setHittingTimeRV S ω = 0 := by
  classical
  simp only [setHittingTimeRV, MeasureTheory.hittingAfter_def, Finset.mem_coe, Nat.zero_le,
    true_and]
  have hex : ∃ j, ω j ∈ S := ⟨0, h0⟩
  rw [ite_eq_left hex]
  exact congrArg ((↑) : ℕ → WithTop ℕ) (Nat.eq_zero_of_le_zero (Nat.sInf_le h0))

end PathSpace

/-! ### 3. Set Survival, Mean First Arrival Times, and the Spread Objective `F` -/

section SetHitting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `setSurvival P S l x` is the survival probability `\mathbb{P}_x(T_S > l)` that the Markov
chain `P` started at `x` avoids `S` at all times `0, …, l`. -/
noncomputable def setSurvival (P : MarkovChain V) (S : Finset V) : ℕ → V → ℝ≥0∞
  | 0, x => if x ∈ S then 0 else 1
  | l + 1, x => if x ∈ S then 0 else ∑ y, P x y * setSurvival P S l y

/-- Survival probability vanishes on the target set `S`. -/
@[simp]
theorem setSurvival_of_mem (P : MarkovChain V) {S : Finset V} {x : V} (hx : x ∈ S) (l : ℕ) :
    setSurvival P S l x = 0 := by
  cases l <;> simp [setSurvival, hx]

/-- At time `0`, a state outside `S` survives with probability `1`. -/
theorem setSurvival_zero_of_notMem (P : MarkovChain V) {S : Finset V} {x : V} (hx : x ∉ S) :
    setSurvival P S 0 x = 1 := by
  simp [setSurvival, hx]

/-- One-step recursion for `setSurvival` outside `S`. -/
theorem setSurvival_succ_of_notMem (P : MarkovChain V) {S : Finset V} {x : V} (hx : x ∉ S)
    (l : ℕ) :
    setSurvival P S (l + 1) x = ∑ y, P x y * setSurvival P S l y := by
  simp [setSurvival, hx]

/-- On a singleton target `{v}`, `setSurvival` agrees identically with
`Cslib.Probability.MarkovChain.survival`. -/
theorem setSurvival_singleton (P : MarkovChain V) (v : V) :
    ∀ (l : ℕ) (x : V), setSurvival P {v} l x = survival P v l x
  | 0, x => by
    by_cases h : x = v
    · subst h
      rw [setSurvival_of_mem P (mem_singleton_self x), survival_self]
    · rw [setSurvival_zero_of_notMem P (notMem_singleton.mpr h), survival_zero_of_ne h]
  | l + 1, x => by
    by_cases h : x = v
    · subst h
      rw [setSurvival_of_mem P (mem_singleton_self x), survival_self]
    · rw [setSurvival_succ_of_notMem P (notMem_singleton.mpr h), survival_succ_of_ne h]
      exact sum_congr rfl fun y _ ↦ by rw [setSurvival_singleton P v l y]

/-- Set survival probabilities are at most `1`. -/
theorem setSurvival_le_one (P : MarkovChain V) (S : Finset V) :
    ∀ (l : ℕ) (x : V), setSurvival P S l x ≤ 1
  | 0, x => by
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [setSurvival_zero_of_notMem P hx]
  | l + 1, x => by
    by_cases hx : x ∈ S
    · simp [hx]
    · rw [setSurvival_succ_of_notMem P hx]
      calc ∑ y, P x y * setSurvival P S l y
          ≤ ∑ y, P x y * 1 :=
            sum_le_sum fun y _ ↦ mul_le_mul_right (setSurvival_le_one P S l y) _
        _ = 1 := by simp [sum_apply P x]

/-- Set survival probabilities are antitone in the target set `S`. -/
theorem setSurvival_anti (P : MarkovChain V) {S T : Finset V} (hST : S ⊆ T) :
    ∀ (l : ℕ) (x : V), setSurvival P T l x ≤ setSurvival P S l x
  | 0, x => by
    by_cases hxT : x ∈ T
    · simp [hxT]
    · have hxS : x ∉ S := fun h ↦ hxT (hST h)
      simp [setSurvival_zero_of_notMem P hxT, setSurvival_zero_of_notMem P hxS]
  | l + 1, x => by
    by_cases hxT : x ∈ T
    · simp [hxT]
    · have hxS : x ∉ S := fun h ↦ hxT (hST h)
      rw [setSurvival_succ_of_notMem P hxT, setSurvival_succ_of_notMem P hxS]
      exact sum_le_sum fun y _ ↦ mul_le_mul_right (setSurvival_anti P hST l y) _

/-- The `ℝ≥0∞`-valued expected first hitting time `\mathbb{E}_x[T_S] = \sum_{l=0}^\infty
\mathbb{P}_x(T_S > l)` of a target set `S : Finset V`. -/
noncomputable def setHittingTime (P : MarkovChain V) (S : Finset V) (x : V) : ℝ≥0∞ :=
  ∑' l : ℕ, setSurvival P S l x

/-- Tail-sum expansion of `setHittingTime`. -/
theorem setHittingTime_eq_tsum (P : MarkovChain V) (S : Finset V) (x : V) :
    setHittingTime P S x = ∑' l : ℕ, setSurvival P S l x := by
  rfl

/-- Expected hitting time is `0` starting inside the target set `S`. -/
@[simp]
theorem setHittingTime_of_mem (P : MarkovChain V) {S : Finset V} {x : V} (hx : x ∈ S) :
    setHittingTime P S x = 0 := by
  simp [setHittingTime, hx]

/-- On a singleton target `{v}`, `setHittingTime` is bounded above by
`Cslib.Probability.MarkovChain.hittingTime`. -/
theorem setHittingTime_singleton_le_hittingTime (P : MarkovChain V) (v x : V) :
    setHittingTime P {v} x ≤ hittingTime P v x := by
  rw [setHittingTime_eq_tsum]
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    by_cases h : x = v
    · subst h
      simp [hittingTime_self]
    · rw [Finset.sum_range_succ', setSurvival_zero_of_notMem P (notMem_singleton.mpr h),
        hittingTime_eq_of_ne h, add_comm]
      have hsucc : ∑ k ∈ Finset.range n, setSurvival P {v} (k + 1) x =
          ∑ y, P x y * ∑ k ∈ Finset.range n, setSurvival P {v} k y := by
        simp_rw [setSurvival_succ_of_notMem P (notMem_singleton.mpr h), Finset.mul_sum]
        exact Finset.sum_comm
      rw [hsucc]
      exact add_le_add_right (Finset.sum_le_sum fun y _ ↦ mul_le_mul_right (ih y) _) 1

/-- First-step equation in `ℝ≥0∞` for `setHittingTime` outside `S`. -/
theorem setHittingTime_eq_of_notMem (P : MarkovChain V) {S : Finset V} {x : V} (hx : x ∉ S) :
    setHittingTime P S x = 1 + ∑ y, P x y * setHittingTime P S y := by
  rw [setHittingTime, tsum_eq_zero_add' CompleteLattice.summable, setSurvival_zero_of_notMem P hx]
  simp_rw [setSurvival_succ_of_notMem P hx, setHittingTime, ← ENNReal.tsum_mul_left]
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]

/-- Expected hitting time of a nonempty set is antitone in the target set. -/
theorem setHittingTime_anti (P : MarkovChain V) {S T : Finset V} (hST : S ⊆ T) (x : V) :
    setHittingTime P T x ≤ setHittingTime P S x :=
  tsum_le_tsum fun l ↦ setSurvival_anti P hST l x

/-- Starting outside `S`, the expected hitting time is at least `1`. -/
theorem one_le_setHittingTime_of_notMem (P : MarkovChain V) {S : Finset V} {x : V} (hx : x ∉ S) :
    1 ≤ setHittingTime P S x := by
  rw [setHittingTime_eq_of_notMem P hx]
  exact le_self_add

/-- The expected hitting time of the empty set from any state is `⊤`. -/
theorem setHittingTime_empty (P : MarkovChain V) (x : V) :
    setHittingTime P ∅ x = ⊤ := by
  have h1 : ∀ (l : ℕ) (y : V), setSurvival P ∅ l y = 1 := by
    intro l
    induction l with
    | zero => intro y; simp [setSurvival]
    | succ l ih => intro y; simp [setSurvival, ih, sum_apply P y]
  simp only [setHittingTime, h1]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- The real-valued mean first arrival time `h(i, A) = \mathbb{E}_i[T_A]` for a target set `A`
(finite for every nonempty `A` under irreducibility). -/
noncomputable def meanHittingTime (P : MarkovChain V) (A : Finset V) (i : V) : ℝ :=
  (setHittingTime P A i).toReal

/-- Real conversion formula for `meanHittingTime`. -/
theorem meanHittingTime_eq_toReal (P : MarkovChain V) (A : Finset V) (i : V) :
    meanHittingTime P A i = (setHittingTime P A i).toReal := by
  rfl

/-- `meanHittingTime` is nonnegative. -/
theorem meanHittingTime_nonneg (P : MarkovChain V) (A : Finset V) (i : V) :
    0 ≤ meanHittingTime P A i :=
  ENNReal.toReal_nonneg

/-- `meanHittingTime` vanishes on `A`. -/
@[simp]
theorem meanHittingTime_of_mem (P : MarkovChain V) {A : Finset V} {i : V} (hi : i ∈ A) :
    meanHittingTime P A i = 0 := by
  simp [meanHittingTime, hi]

/-- The `ℝ≥0∞`-valued spread objective `F(A) = \sum_{i \notin A} \mathbb{E}_i[T_A]`,
retaining the exact extended value `⊤` when `A = ∅` on a nonempty state space. -/
noncomputable def spreadObjectiveENN (P : MarkovChain V) (A : Finset V) : ℝ≥0∞ :=
  ∑ i ∈ univ \ A, setHittingTime P A i

/-- Formula for `spreadObjectiveENN` as a sum over `univ \ A`. -/
theorem spreadObjectiveENN_eq_sum_sdiff (P : MarkovChain V) (A : Finset V) :
    spreadObjectiveENN P A = ∑ i ∈ univ \ A, setHittingTime P A i := by
  rfl

/-- Since `setHittingTime P A i = 0` for `i ∈ A`, summing over `V \ A` equals summing over `V`. -/
theorem spreadObjectiveENN_eq_sum_univ (P : MarkovChain V) (A : Finset V) :
    spreadObjectiveENN P A = ∑ i : V, setHittingTime P A i := by
  rw [spreadObjectiveENN, ← sum_subset (subset_univ (univ \ A))]
  intro i _ hi
  have hiA : i ∈ A := by
    by_contra h
    exact hi (mem_sdiff.mpr ⟨mem_univ i, h⟩)
  exact setHittingTime_of_mem P hiA

/-- `spreadObjectiveENN P univ = 0`. -/
@[simp]
theorem spreadObjectiveENN_univ (P : MarkovChain V) : spreadObjectiveENN P univ = 0 := by
  simp [spreadObjectiveENN]

/-- On a nonempty state space, `spreadObjectiveENN P ∅ = ⊤`. -/
theorem spreadObjectiveENN_empty [Nonempty V] (P : MarkovChain V) :
    spreadObjectiveENN P ∅ = ⊤ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [spreadObjectiveENN_eq_sum_univ]
  exact eq_top_iff.mpr ((setHittingTime_empty P v).ge.trans
    (single_le_sum (f := fun i ↦ setHittingTime P ∅ i) (fun _ _ ↦ zero_le) (mem_univ v)))

/-- The real-valued spread objective `F(A) = \sum_{i \notin A} h(i, A)` (eq. `E:hitnumber`). -/
noncomputable def spreadObjective (P : MarkovChain V) (A : Finset V) : ℝ :=
  ∑ i ∈ univ \ A, meanHittingTime P A i

/-- Formula for `spreadObjective` as a sum over `univ \ A`. -/
theorem spreadObjective_eq_sum_sdiff (P : MarkovChain V) (A : Finset V) :
    spreadObjective P A = ∑ i ∈ univ \ A, meanHittingTime P A i := by
  rfl

/-- Since `meanHittingTime P A i = 0` for `i ∈ A`, `spreadObjective P A` equals the sum over
all vertices `V`. -/
theorem spreadObjective_eq_sum_univ (P : MarkovChain V) (A : Finset V) :
    spreadObjective P A = ∑ i : V, meanHittingTime P A i := by
  rw [spreadObjective, ← sum_subset (subset_univ (univ \ A))]
  intro i _ hi
  have hiA : i ∈ A := by
    by_contra h
    exact hi (mem_sdiff.mpr ⟨mem_univ i, h⟩)
  exact meanHittingTime_of_mem P hiA

/-- `spreadObjective P A` is nonnegative. -/
theorem spreadObjective_nonneg (P : MarkovChain V) (A : Finset V) :
    0 ≤ spreadObjective P A :=
  sum_nonneg fun i _ ↦ meanHittingTime_nonneg P A i

/-- `spreadObjective P univ = 0`. -/
@[simp]
theorem spreadObjective_univ (P : MarkovChain V) : spreadObjective P univ = 0 := by
  simp [spreadObjective]

/-- The vector `\mathsf{H}` of mean hitting times on `V \ A` (eq. `E:lineq`). -/
noncomputable def hittingVec (P : MarkovChain V) (A : Finset V) : {i : V // i ∉ A} → ℝ :=
  fun i ↦ meanHittingTime P A i.1

/-- Entrywise evaluation of `hittingVec`. -/
@[simp]
theorem hittingVec_apply (P : MarkovChain V) (A : Finset V) (i : {x : V // x ∉ A}) :
    hittingVec P A i = meanHittingTime P A i.1 := by
  rfl

end SetHitting

/-! ### 4. Greedoids and Paving Closure (Definition 1 and Section 3) -/

section Greedoids

variable {E : Type*}

/-- Greedoid axiom **G1** (`\label{null}`): the empty set belongs to `ℱ`. -/
def HasGreedoidG1 (ℱ : Set (Finset E)) : Prop :=
  ∅ ∈ ℱ

/-- Characterization of `HasGreedoidG1`. -/
theorem hasGreedoidG1_iff {ℱ : Set (Finset E)} : HasGreedoidG1 ℱ ↔ ∅ ∈ ℱ :=
  Iff.rfl

/-- Greedoid axiom **G2** (`\label{access}`, accessibility): every nonempty set in `ℱ` has an
element whose removal stays in `ℱ`. -/
@[expose] def HasGreedoidG2 [DecidableEq E] (ℱ : Set (Finset E)) : Prop :=
  ∀ ⦃A : Finset E⦄, A ∈ ℱ → A.Nonempty → ∃ a ∈ A, A.erase a ∈ ℱ

/-- Greedoid axiom **G3** (`\label{augment}`, augmentation): whenever `X, Y ∈ ℱ` satisfy
`|Y| < |X|`, some `x ∈ X \ Y` satisfies `insert x Y ∈ ℱ`. -/
@[expose] def HasGreedoidG3 [DecidableEq E] (ℱ : Set (Finset E)) : Prop :=
  ∀ ⦃X Y : Finset E⦄, X ∈ ℱ → Y ∈ ℱ → Y.card < X.card → ∃ x ∈ X \ Y, insert x Y ∈ ℱ

/-- **Definition 1** (`\label{D:greedoid}`): a **greedoid** `(E, ℱ)` is a collection of finite
subsets of `E` satisfying **G1** (empty set), **G2** (accessibility), and **G3** (augmentation). -/
@[ext]
structure Greedoid (E : Type*) [DecidableEq E] where
  /-- The family of feasible subsets of the ground set `E`. -/
  feasible : Set (Finset E)
  /-- Axiom **G1** (`\label{null}`): `∅` is feasible. -/
  empty_mem : HasGreedoidG1 feasible
  /-- Axiom **G2** (`\label{access}`): every nonempty feasible set can shed one element. -/
  accessible : HasGreedoidG2 feasible
  /-- Axiom **G3** (`\label{augment}`): smaller feasible sets can be augmented from larger ones. -/
  augment : HasGreedoidG3 feasible

/-- The paving-closure property of Lemma 2 (`\label{L:paving}`) and Lemma 3 (`\label{L:upextend}`):
if `A, B ∈ PSet` have equal cardinality and `|A ∩ B| = |A| - 1`, then `A ∩ B ∈ PSet`. -/
@[expose] def IsPavingComplement [DecidableEq E] (PSet : Set (Finset E)) : Prop :=
  ∀ ⦃A B : Finset E⦄, A ∈ PSet → B ∈ PSet → A.card = B.card → (A ∩ B).card = A.card - 1 →
    A ∩ B ∈ PSet

end Greedoids

end Papers.arxiv_1401_6963
