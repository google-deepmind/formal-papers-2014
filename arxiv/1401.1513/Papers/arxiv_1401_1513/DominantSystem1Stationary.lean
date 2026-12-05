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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Invariance

/-!
# Dominant System 1: Marginal Queue-1 Chain, Stationary Law, and Queue-2 Service Rate

This module formalizes the marginal `Q₁` Markov chain, its communicating-class irreducibility
and aperiodicity, the Appendix A balance equations (Eqs. (17)–(30)), and the marginal `Q₂`
service rate (Eqs. (31)–(33)) in Section III-A of Seddik (2014), `arXiv:1401.1513v1`.

In Dominant System 1, `Q₂` transmits dummy packets whenever empty during normal random-access
slots (`firstTx`), decoupling the backlog and phase evolution of `Q₁` into an autonomous
two-row discrete-time Markov chain (`dom1Q1Kernel`, Fig. 2). Solving its balance equations yields
a closed-form geometric stationary distribution whenever $\lambda_1 < p_1 / (1 + p_1 p_2)$, which
determines the exact marginal service rate $\mu_2 = p_2(1 - \lambda_1 - \lambda_1 p_2)$ of `Q₂`.

## Main declarations

* `Papers.«arxiv-1401.1513».dom1Q1SlotStep`, `dom1Q1Transition`, `dom1Q1Kernel`,
  `dom1Kernel_map_toOneQueueState`: one-slot dynamics, Markov kernel, and projection from
  `dom1Kernel` onto the marginal `Q₁` chain.
* `Papers.«arxiv-1401.1513».isClosedSet_dom1Q1CommunicatingClass`,
  `isIrreducible_dom1Q1Kernel_communicatingClass`,
  `isAperiodic_dom1Q1Kernel_communicatingClass`: closed communicating class, irreducibility, and
  aperiodicity of `dom1Q1Kernel`.
* `Papers.«arxiv-1401.1513».dom1Rho`, `dom1Pi0`, `dom1Q1StationaryWeight`,
  `dom1Q1StationaryMeasure`, `hasSum_dom1Q1StationaryWeight`, `invariant_dom1Q1Kernel`:
  geometric stationary law and global balance of `dom1Q1Kernel`.
* `Papers.«arxiv-1401.1513».dom1Q2ServiceStep`,
  `sum_dom1SlotStep_q2_departure_eq_dom1Q2ServiceStep`,
  `hasSum_dom1Q1StationaryWeight_mul_dom1Q2ServiceStep`: bridge from `dom1SlotStep` `Q₂`
  departures to `dom1Q2ServiceStep` and exact marginal `Q₂` service rate.
* `Papers.«arxiv-1401.1513».exists_nontrivial_dom1Q1Stationary`: unconditional non-degenerate
  parameter witness for irreducibility, aperiodicity, invariance, and the `Q₂` service rate.

## Source correspondence

In `paper.tex` (`arXiv:1401.1513v1`):
* Section III-A, Fig. 2: `dom1Q1SlotStep`, `dom1Q1Transition`, `dom1Q1Kernel`,
  `dom1Q1Transition_zero_firstTx`, `dom1Q1Transition_succ_firstTx`,
  `dom1Q1Transition_succ_retransmit`.
* Appendix A, Eqs. (17)–(30): `dom1Rho`, `dom1Pi0`, `dom1Q1StationaryWeight`,
  `dom1Q1StationaryWeight_zero_firstTx_balance`, `dom1Q1StationaryWeight_firstTx_balance`,
  `dom1Q1StationaryWeight_retransmit_balance`, `hasSum_dom1Q1StationaryWeight`,
  `invariant_dom1Q1Kernel`.
* Appendix A, Eqs. (31)–(33): `dom1Q2ServiceStep`,
  `sum_dom1SlotStep_q2_departure_eq_dom1Q2ServiceStep`,
  `hasSum_dom1Q1StationaryWeight_mul_dom1Q2ServiceStep`.

## Formalization notes

* In `paper.tex:376-380` (`arXiv:1401.1513v1`, Appendix A, Eq. (21)), the incoming rate from $0_F$
  to $1_F$ is printed as $\lambda_1 \pi_0$ rather than $\lambda_1(1 - p_1)\pi_0$ (matching
  Section II and Fig. 2). `dom1Q1StationaryWeight_firstTx_printed_counterexample` shows that the
  printed form does not hold at $(\lambda_1, p_1, p_2) = (1/4, 1/2, 1/2)$, while
  `dom1Q1StationaryWeight_firstTx_balance` and `dom1Q1StationaryWeight_global_balance` verify
  global balance with incoming rate $\lambda_1(1 - p_1)\pi_0$, yielding Eq. (23)
  ($\pi_2 = \rho \pi_1$) and all downstream Appendix A formulas verbatim.
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal unitInterval

/-! ### 1. Marginal Markov chain of `Q₁` in Dominant System 1 (Fig. 2) -/

/-- Slot innovation `(a₁, t₁, t₂)` affecting queue `Q₁` in Dominant System 1. -/
abbrev Q1Innovation : Type := Bool × Bool × Bool

/-- Product Bernoulli probability weight of `(a₁, t₁, t₂) : Q1Innovation`. -/
def q1Weight (lam1 p1 p2 : ℝ) (a : Q1Innovation) : ℝ :=
  bernoulliWeight lam1 a.1 * bernoulliWeight p1 a.2.1 * bernoulliWeight p2 a.2.2

lemma q1Weight_def (lam1 p1 p2 : ℝ) (a : Q1Innovation) :
    q1Weight lam1 p1 p2 a =
      bernoulliWeight lam1 a.1 * bernoulliWeight p1 a.2.1 * bernoulliWeight p2 a.2.2 := rfl

theorem q1Weight_nonneg {lam1 p1 p2 : ℝ} (h1 : lam1 ∈ Set.Icc (0 : ℝ) 1)
    (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1) (a : Q1Innovation) :
    0 ≤ q1Weight lam1 p1 p2 a :=
  mul_nonneg (mul_nonneg (bernoulliWeight_nonneg h1 a.1)
    (bernoulliWeight_nonneg hp1 a.2.1)) (bernoulliWeight_nonneg hp2 a.2.2)

@[simp]
theorem sum_q1Weight (lam1 p1 p2 : ℝ) : ∑ a : Q1Innovation, q1Weight lam1 p1 p2 a = 1 := by
  simp_rw [q1Weight_def, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum,
    sum_bernoulliWeight, mul_one, ← Finset.sum_mul, sum_bernoulliWeight, one_mul]

lemma q1Weight_unitInterval_hyps (lam1 p1 p2 : unitInterval) :
    (∀ a : Q1Innovation, 0 ≤ q1Weight lam1 p1 p2 a) ∧
      ∑ a : Q1Innovation, q1Weight lam1 p1 p2 a = 1 :=
  ⟨q1Weight_nonneg lam1.2 p1.2 p2.2, sum_q1Weight _ _ _⟩

/-- One-slot deterministic update of `Q₁` and the channel phase in Dominant System 1 (Fig. 2). -/
def dom1Q1SlotStep (s : OneQueueState) (a : Q1Innovation) : OneQueueState :=
  let q1' := s.len + if a.1 then 1 else 0
  match s.phase with
  | .retransmit => ⟨q1' - 1, .firstTx⟩
  | .firstTx =>
    match decide (0 < q1') && a.2.1, a.2.2 with
    | true, true => ⟨q1', .retransmit⟩
    | true, false => ⟨q1' - 1, .firstTx⟩
    | false, _ => ⟨q1', .firstTx⟩

lemma dom1Q1SlotStep_def (s : OneQueueState) (a : Q1Innovation) :
    dom1Q1SlotStep s a =
      let q1' := s.len + if a.1 then 1 else 0
      match s.phase with
      | .retransmit => ⟨q1' - 1, .firstTx⟩
      | .firstTx =>
        match decide (0 < q1') && a.2.1, a.2.2 with
        | true, true => ⟨q1', .retransmit⟩
        | true, false => ⟨q1' - 1, .firstTx⟩
        | false, _ => ⟨q1', .firstTx⟩ := rfl

/-- Transition matrix of the marginal `Q₁` Markov chain in Dominant System 1 (Fig. 2). -/
noncomputable def dom1Q1Transition (lam1 p1 p2 : ℝ) : OneQueueState → OneQueueState → ℝ :=
  innovationTransition dom1Q1SlotStep (q1Weight lam1 p1 p2)

lemma dom1Q1Transition_def (lam1 p1 p2 : ℝ) :
    dom1Q1Transition lam1 p1 p2 =
      innovationTransition dom1Q1SlotStep (q1Weight lam1 p1 p2) := rfl

/-- Markov kernel of the marginal `Q₁` Markov chain in Dominant System 1 (Fig. 2). -/
noncomputable def dom1Q1Kernel (lam1 p1 p2 : unitInterval) :
    Kernel OneQueueState OneQueueState :=
  innovationKernel dom1Q1SlotStep (q1Weight lam1 p1 p2)
    (q1Weight_unitInterval_hyps lam1 p1 p2)

lemma dom1Q1Kernel_def (lam1 p1 p2 : unitInterval) :
    dom1Q1Kernel lam1 p1 p2 =
      innovationKernel dom1Q1SlotStep (q1Weight lam1 p1 p2)
        (q1Weight_unitInterval_hyps lam1 p1 p2) := rfl

instance instIsMarkovKernelDom1Q1Kernel (lam1 p1 p2 : unitInterval) :
    IsMarkovKernel (dom1Q1Kernel lam1 p1 p2) := by
  rw [dom1Q1Kernel_def]; infer_instance

@[simp]
theorem dom1Q1Kernel_apply_singleton (lam1 p1 p2 : unitInterval) (s t : OneQueueState) :
    dom1Q1Kernel lam1 p1 p2 s {t} = ENNReal.ofReal (dom1Q1Transition lam1 p1 p2 s t) := by
  rw [dom1Q1Kernel_def, dom1Q1Transition_def, innovationKernel_apply_singleton]

@[simp]
theorem dom1Q1Kernel_real_singleton (lam1 p1 p2 : unitInterval) (s t : OneQueueState) :
    (dom1Q1Kernel lam1 p1 p2 s).real {t} = dom1Q1Transition lam1 p1 p2 s t := by
  rw [dom1Q1Kernel_def, dom1Q1Transition_def, innovationKernel_real_singleton]

/-- Exact transition probabilities out of $0_F = \langle 0, \mathrm{firstTx}\rangle$ in Fig. 2. -/
theorem dom1Q1Transition_zero_firstTx (lam1 p1 p2 : ℝ) (t : OneQueueState) :
    dom1Q1Transition lam1 p1 p2 ⟨0, .firstTx⟩ t =
      if t = ⟨0, .firstTx⟩ then (1 - lam1) + lam1 * p1 * (1 - p2)
      else if t = ⟨1, .firstTx⟩ then lam1 * (1 - p1)
      else if t = ⟨1, .retransmit⟩ then lam1 * p1 * p2
      else 0 := by
  rw [dom1Q1Transition_def, innovationTransition_eq_sum_ite]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dom1Q1SlotStep_def, q1Weight_def, bernoulliWeight_true,
    bernoulliWeight_false]
  rcases t with ⟨_ | _ | n, _ | _⟩ <;> simp <;> ring

/-- Exact transition probabilities out of $(k+1)_F = \langle k + 1, \mathrm{firstTx}\rangle$
in Fig. 2. -/
theorem dom1Q1Transition_succ_firstTx (lam1 p1 p2 : ℝ) (k : ℕ) (t : OneQueueState) :
    dom1Q1Transition lam1 p1 p2 ⟨k + 1, .firstTx⟩ t =
      if t = ⟨k, .firstTx⟩ then (1 - lam1) * p1 * (1 - p2)
      else if t = ⟨k + 1, .firstTx⟩ then lam1 * p1 * (1 - p2) + (1 - lam1) * (1 - p1)
      else if t = ⟨k + 2, .firstTx⟩ then lam1 * (1 - p1)
      else if t = ⟨k + 1, .retransmit⟩ then (1 - lam1) * p1 * p2
      else if t = ⟨k + 2, .retransmit⟩ then lam1 * p1 * p2
      else 0 := by
  rw [dom1Q1Transition_def, innovationTransition_eq_sum_ite]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dom1Q1SlotStep_def, q1Weight_def, bernoulliWeight_true,
    bernoulliWeight_false]
  rcases t with ⟨n, _ | _⟩
  · by_cases h0 : n = k
    · simp [h0, show k + 2 ≠ k by omega]
    · by_cases h1 : n = k + 1
      · simp [h1]; ring
      · by_cases h2 : n = k + 2
        · simp [h2]; ring
        · simp [h0, h1, h2, show k ≠ n by omega, show k + 1 ≠ n by omega, show k + 2 ≠ n by omega]
  · by_cases h1 : n = k + 1
    · simp [h1]
    · by_cases h2 : n = k + 2
      · simp [h2]
      · simp [h1, h2, show k + 1 ≠ n by omega, show k + 2 ≠ n by omega]

/-- Exact transition probabilities out of $(k+1)_R = \langle k + 1, \mathrm{retransmit}\rangle$
in Fig. 2. -/
theorem dom1Q1Transition_succ_retransmit (lam1 p1 p2 : ℝ) (k : ℕ) (t : OneQueueState) :
    dom1Q1Transition lam1 p1 p2 ⟨k + 1, .retransmit⟩ t =
      if t = ⟨k, .firstTx⟩ then 1 - lam1
      else if t = ⟨k + 1, .firstTx⟩ then lam1
      else 0 := by
  rw [dom1Q1Transition_def, innovationTransition_eq_sum_ite]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dom1Q1SlotStep_def, q1Weight_def, bernoulliWeight_true,
    bernoulliWeight_false]
  rcases t with ⟨n, _ | _⟩
  · by_cases h0 : n = k
    · simp [h0]; ring
    · by_cases h1 : n = k + 1
      · simp [h1]; ring
      · simp [h0, h1, show k ≠ n by omega, show k + 1 ≠ n by omega]
  · simp

/-- Exact transition probabilities out of $0_R = \langle 0, \mathrm{retransmit}\rangle$. -/
theorem dom1Q1Transition_zero_retransmit (lam1 p1 p2 : ℝ) (t : OneQueueState) :
    dom1Q1Transition lam1 p1 p2 ⟨0, .retransmit⟩ t = if t = ⟨0, .firstTx⟩ then 1 else 0 := by
  rw [dom1Q1Transition_def, innovationTransition_eq_sum_ite]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dom1Q1SlotStep_def, q1Weight_def, bernoulliWeight_true,
    bernoulliWeight_false]
  rcases t with ⟨_ | n, _ | _⟩ <;> simp; ring

/-- Every state has zero transition probability into $0_R$. -/
@[simp]
theorem dom1Q1Transition_apply_zero_retransmit (lam1 p1 p2 : ℝ) (s : OneQueueState) :
    dom1Q1Transition lam1 p1 p2 s ⟨0, .retransmit⟩ = 0 := by
  rcases s with ⟨_ | k, _ | _⟩
  · simp [dom1Q1Transition_zero_firstTx]
  · simp [dom1Q1Transition_zero_retransmit]
  · simp [dom1Q1Transition_succ_firstTx]
  · simp [dom1Q1Transition_succ_retransmit]

/-- Project a two-queue state `(q1, q2, phase)` onto the marginal `Q₁` state `(q1, phase)`. -/
def TwoQueueState.toOneQueueState (s : TwoQueueState) : OneQueueState := ⟨s.q1, s.phase⟩

@[simp]
lemma TwoQueueState.toOneQueueState_len (s : TwoQueueState) : s.toOneQueueState.len = s.q1 := rfl

@[simp]
lemma TwoQueueState.toOneQueueState_phase (s : TwoQueueState) :
    s.toOneQueueState.phase = s.phase := rfl

theorem dom1SlotStep_toOneQueueState (s : TwoQueueState) (a : SlotInnovation) :
    (dom1SlotStep s a).toOneQueueState =
      dom1Q1SlotStep s.toOneQueueState (a.1, a.2.2.1, a.2.2.2) := by
  rcases s with ⟨q1, q2, _ | _⟩
  · simp only [TwoQueueState.toOneQueueState, dom1SlotStep_def, dom1Q1SlotStep_def]
    rcases (decide (0 < q1 + if a.1 then 1 else 0) && a.2.2.1) with _ | _ <;>
      cases a.2.2.2 <;> rfl
  · rfl

/-- Pushing `dom1Kernel lam1 lam2 p1 p2 s` forward along `(q1, q2, ph) ↦ (q1, ph)` yields
`dom1Q1Kernel lam1 p1 p2 ⟨s.q1, s.phase⟩`. -/
theorem dom1Kernel_map_toOneQueueState (lam1 lam2 p1 p2 : unitInterval) (s : TwoQueueState) :
    (dom1Kernel lam1 lam2 p1 p2 s).map TwoQueueState.toOneQueueState =
      dom1Q1Kernel lam1 p1 p2 s.toOneQueueState := by
  refine Measure.ext_of_singleton fun t ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton t),
    ← Measure.tsum_indicator_apply_singleton (dom1Kernel lam1 lam2 p1 p2 s) _ trivial,
    dom1Q1Kernel_apply_singleton]
  obtain ⟨S, hS⟩ : ∃ S : Finset TwoQueueState, ∀ a : SlotInnovation, dom1SlotStep s a ∈ S :=
    ⟨univ.image (dom1SlotStep s), fun a ↦ mem_image.mpr ⟨a, mem_univ a, rfl⟩⟩
  have htsum : (∑' x : TwoQueueState,
      (TwoQueueState.toOneQueueState ⁻¹' {t}).indicator
        (fun z ↦ dom1Kernel lam1 lam2 p1 p2 s {z}) x) =
      ∑ x ∈ S, (TwoQueueState.toOneQueueState ⁻¹' {t}).indicator
        (fun z ↦ dom1Kernel lam1 lam2 p1 p2 s {z}) x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    by_cases hmem : x ∈ TwoQueueState.toOneQueueState ⁻¹' {t}
    · rw [Set.indicator_of_mem hmem, dom1Kernel_apply_singleton, dom1Transition_def,
        innovationTransition_eq_sum_ite]
      have h0 : (∑ a : SlotInnovation,
          if dom1SlotStep s a = x then slotWeight lam1 lam2 p1 p2 a else 0) = 0 :=
        sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦
          False.elim (hx (h ▸ hS a))
      rw [h0, ENNReal.ofReal_zero]
    · exact Set.indicator_of_notMem hmem _
  rw [htsum]
  have hterm (x : TwoQueueState) :
      (TwoQueueState.toOneQueueState ⁻¹' {t}).indicator
        (fun z ↦ dom1Kernel lam1 lam2 p1 p2 s {z}) x =
      ENNReal.ofReal (∑ a : SlotInnovation,
        if x.toOneQueueState = t ∧ dom1SlotStep s a = x then
          slotWeight lam1 lam2 p1 p2 a else 0) := by
    by_cases hxt : x.toOneQueueState = t
    · have hmem : x ∈ TwoQueueState.toOneQueueState ⁻¹' {t} := hxt
      rw [Set.indicator_of_mem hmem, dom1Kernel_apply_singleton, dom1Transition_def,
        innovationTransition_eq_sum_ite]
      exact congrArg ENNReal.ofReal (sum_congr rfl fun a _ ↦ by simp [hxt])
    · have hnot : x ∉ TwoQueueState.toOneQueueState ⁻¹' {t} := hxt
      rw [Set.indicator_of_notMem hnot]; simp [hxt]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ sum_nonneg fun a _ ↦ by
    split_ifs; exacts [slotWeight_nonneg lam1.2 lam2.2 p1.2 p2.2 a, le_rfl]]
  refine congrArg ENNReal.ofReal ?_
  rw [sum_comm]
  have hinner (a : SlotInnovation) :
      (∑ x ∈ S, if x.toOneQueueState = t ∧ dom1SlotStep s a = x then
        slotWeight lam1 lam2 p1 p2 a else 0) =
      if dom1Q1SlotStep s.toOneQueueState (a.1, a.2.2.1, a.2.2.2) = t then
        slotWeight lam1 lam2 p1 p2 a else 0 := by
    rw [sum_eq_single (dom1SlotStep s a)
      (fun x _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne.symm)
      (fun hnot ↦ absurd (hS a) hnot)]
    simp [dom1SlotStep_toOneQueueState]
  rw [sum_congr rfl fun a _ ↦ hinner a, dom1Q1Transition_def, innovationTransition_eq_sum_ite]
  simp_rw [Fintype.sum_prod_type, slotWeight_def, q1Weight_def]
  refine sum_congr rfl fun a1 _ ↦ ?_
  rw [sum_comm]; refine sum_congr rfl fun t1 _ ↦ ?_
  rw [sum_comm]; refine sum_congr rfl fun t2 _ ↦ ?_
  by_cases heq : dom1Q1SlotStep s.toOneQueueState (a1, t1, t2) = t
  · simp only [heq, ↓reduceIte, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_bernoulliWeight, one_mul]
  · simp [heq]

private lemma dom1Q1Kernel_reaches_of_transition_pos {lam1 p1 p2 : unitInterval}
    {s t : OneQueueState} (h : 0 < dom1Q1Transition lam1 p1 p2 s t) :
    (dom1Q1Kernel lam1 p1 p2).Reaches s t := by
  refine Kernel.reaches_of_pos ?_
  rw [dom1Q1Kernel_apply_singleton, ENNReal.ofReal_pos]
  exact h

/-- Every state of `dom1Q1Kernel` reaches `initOneQueueState = (0, firstTx)` whenever
`λ₁ ∈ (0, 1)`, `0 < p₁ ≤ 1`, and `p₂ ∈ [0, 1]`. -/
theorem reaches_initOneQueueState_dom1Q1Kernel {lam1 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hp1 : 0 < (p1 : ℝ)) (s : OneQueueState) :
    (dom1Q1Kernel lam1 p1 p2).Reaches s initOneQueueState := by
  have h1l : 0 < 1 - (lam1 : ℝ) := sub_pos.mpr hl1.2
  have hretrans_zero :
      (dom1Q1Kernel lam1 p1 p2).Reaches ⟨0, .retransmit⟩ ⟨0, .firstTx⟩ := by
    refine dom1Q1Kernel_reaches_of_transition_pos ?_
    simp [dom1Q1Transition_zero_retransmit]
  have hretrans_succ (k : ℕ) :
      (dom1Q1Kernel lam1 p1 p2).Reaches ⟨k + 1, .retransmit⟩ ⟨k, .firstTx⟩ := by
    refine dom1Q1Kernel_reaches_of_transition_pos ?_
    simpa [dom1Q1Transition_succ_retransmit] using h1l
  have hfirst_dec (k : ℕ) :
      (dom1Q1Kernel lam1 p1 p2).Reaches ⟨k + 1, .firstTx⟩ ⟨k, .firstTx⟩ := by
    by_cases hp2_lt : (p2 : ℝ) < 1
    · refine dom1Q1Kernel_reaches_of_transition_pos ?_
      rw [dom1Q1Transition_succ_firstTx]
      simp only [↓reduceIte]
      exact mul_pos (mul_pos h1l hp1) (sub_pos.mpr hp2_lt)
    · have hp2_pos : 0 < (p2 : ℝ) := by linarith
      have hstep1 :
          (dom1Q1Kernel lam1 p1 p2).Reaches ⟨k + 1, .firstTx⟩ ⟨k + 1, .retransmit⟩ := by
        refine dom1Q1Kernel_reaches_of_transition_pos ?_
        rw [dom1Q1Transition_succ_firstTx]
        simp only [OneQueueState.mk.injEq, reduceCtorEq, and_false, ↓reduceIte]
        exact mul_pos (mul_pos h1l hp1) hp2_pos
      exact hstep1.trans (hretrans_succ k)
  have hfirst_zero : ∀ k : ℕ,
      (dom1Q1Kernel lam1 p1 p2).Reaches ⟨k, .firstTx⟩ initOneQueueState := by
    intro k
    induction k with
    | zero => exact Kernel.Reaches.refl _
    | succ k ih => exact (hfirst_dec k).trans ih
  rcases s with ⟨_ | k, _ | _⟩
  · exact Kernel.Reaches.refl _
  · exact hretrans_zero
  · exact hfirst_zero (k + 1)
  · exact (hretrans_succ k).trans (hfirst_zero k)

/-- The communicating class of `initOneQueueState = (0, firstTx)` under `dom1Q1Kernel` is closed
whenever `λ₁ ∈ (0, 1)` and `0 < p₁ ≤ 1`. -/
theorem isClosedSet_dom1Q1CommunicatingClass {lam1 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hp1 : 0 < (p1 : ℝ)) :
    (dom1Q1Kernel lam1 p1 p2).IsClosedSet
      ((dom1Q1Kernel lam1 p1 p2).communicatingClass initOneQueueState) := by
  rw [Kernel.isClosedSet_communicatingClass_iff]
  intro y _
  exact reaches_initOneQueueState_dom1Q1Kernel hl1 hp1 y

/-- The restriction of `dom1Q1Kernel` to `communicatingClass initOneQueueState` is a Markov
kernel whenever `λ₁ ∈ (0, 1)` and `0 < p₁ ≤ 1`. -/
theorem isMarkovKernel_dom1Q1CommunicatingClass {lam1 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hp1 : 0 < (p1 : ℝ)) :
    IsMarkovKernel ((dom1Q1Kernel lam1 p1 p2).subtype
      ((dom1Q1Kernel lam1 p1 p2).measurableSet_communicatingClass initOneQueueState)) :=
  (Kernel.isMarkovKernel_subtype_communicatingClass_iff initOneQueueState).mpr
    fun y _ ↦ reaches_initOneQueueState_dom1Q1Kernel hl1 hp1 y

/-- The restricted `dom1Q1Kernel` on `communicatingClass initOneQueueState` is irreducible. -/
theorem isIrreducible_dom1Q1Kernel_communicatingClass (lam1 p1 p2 : unitInterval) :
    Kernel.IsIrreducible Measure.count
      ((dom1Q1Kernel lam1 p1 p2).subtype
        ((dom1Q1Kernel lam1 p1 p2).measurableSet_communicatingClass initOneQueueState)) :=
  Kernel.isIrreducible_subtype_communicatingClass initOneQueueState

/-- `initOneQueueState` has a strictly positive self-transition probability (at least `1 - λ₁`)
under `dom1Q1Kernel` whenever `λ₁ ∈ (0, 1)`. -/
theorem dom1Q1Kernel_initOneQueueState_self_pos {lam1 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    0 < dom1Q1Kernel lam1 p1 p2 initOneQueueState {initOneQueueState} := by
  rw [initOneQueueState_def, dom1Q1Kernel_apply_singleton, ENNReal.ofReal_pos,
    dom1Q1Transition_zero_firstTx]
  simp only [↓reduceIte]
  have h1 : 0 < 1 - (lam1 : ℝ) := sub_pos.mpr hl1.2
  have h2 : 0 ≤ (lam1 : ℝ) * (p1 : ℝ) * (1 - (p2 : ℝ)) :=
    mul_nonneg (mul_nonneg hl1.1.le p1.2.1) (sub_nonneg.mpr p2.2.2)
  linarith

/-- The restricted `dom1Q1Kernel` on `communicatingClass initOneQueueState` is aperiodic whenever
`λ₁ ∈ (0, 1)` and `0 < p₁ ≤ 1`. -/
theorem isAperiodic_dom1Q1Kernel_communicatingClass {lam1 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hp1 : 0 < (p1 : ℝ)) :
    ((dom1Q1Kernel lam1 p1 p2).subtype
      ((dom1Q1Kernel lam1 p1 p2).measurableSet_communicatingClass
        initOneQueueState)).IsAperiodic := by
  have := isIrreducible_dom1Q1Kernel_communicatingClass lam1 p1 p2
  rw [Kernel.isAperiodic_iff_period_eq_one
    ⟨initOneQueueState, (Kernel.mem_communicatingClass_iff _ _).mpr (Kernel.Communicates.refl _)⟩]
  rw [Kernel.period_subtype _ (isClosedSet_dom1Q1CommunicatingClass hl1 hp1)]
  exact Kernel.period_eq_one_of_pos_apply (dom1Q1Kernel_initOneQueueState_self_pos hl1)

/-! ### 2. Appendix A balance equations and geometric stationary law (Eqs. (17)–(30)) -/

/-- Geometric decay ratio $\rho$ of `Q₁` in Dominant System 1 (Appendix A):
$\rho = \frac{\lambda_1(1 - p_1 + \lambda_1 p_1 p_2)}{p_1(1 - \lambda_1)(1 - \lambda_1 p_2)}$. -/
noncomputable def dom1Rho (lam1 p1 p2 : ℝ) : ℝ :=
  lam1 * (1 - p1 + lam1 * p1 * p2) / (p1 * (1 - lam1) * (1 - lam1 * p2))

lemma dom1Rho_def (lam1 p1 p2 : ℝ) :
    dom1Rho lam1 p1 p2 =
      lam1 * (1 - p1 + lam1 * p1 * p2) / (p1 * (1 - lam1) * (1 - lam1 * p2)) := rfl

/-- Empty-queue first-transmission stationary probability $\pi_0$ of `Q₁` (Eq. (30)):
$\pi_0 = \frac{p_1 - \lambda_1(1 + p_1 p_2)}{p_1(1 - \lambda_1)}$. -/
noncomputable def dom1Pi0 (lam1 p1 p2 : ℝ) : ℝ :=
  (p1 - lam1 * (1 + p1 * p2)) / (p1 * (1 - lam1))

lemma dom1Pi0_def (lam1 p1 p2 : ℝ) :
    dom1Pi0 lam1 p1 p2 = (p1 - lam1 * (1 + p1 * p2)) / (p1 * (1 - lam1)) := rfl

/-- Stationary weights $\pi_k, \epsilon_k$ on `OneQueueState` for `Q₁` in Dominant System 1
(Appendix A): $\pi_k = \rho^k \pi_0$ at $k_F$, $\epsilon_0 = 0$ at $0_R$, and
$\epsilon_{k+1} = \rho^k \frac{\lambda_1 p_2}{1 - \lambda_1 p_2}\pi_0$ at $(k+1)_R$. -/
noncomputable def dom1Q1StationaryWeight (lam1 p1 p2 : ℝ) (s : OneQueueState) : ℝ :=
  match s.phase, s.len with
  | .firstTx, 0 => dom1Pi0 lam1 p1 p2
  | .retransmit, 0 => 0
  | .firstTx, k + 1 => dom1Rho lam1 p1 p2 ^ (k + 1) * dom1Pi0 lam1 p1 p2
  | .retransmit, k + 1 =>
      dom1Rho lam1 p1 p2 ^ k * (lam1 * p2 / (1 - lam1 * p2) * dom1Pi0 lam1 p1 p2)

@[simp]
lemma dom1Q1StationaryWeight_zero_firstTx (lam1 p1 p2 : ℝ) :
    dom1Q1StationaryWeight lam1 p1 p2 ⟨0, .firstTx⟩ = dom1Pi0 lam1 p1 p2 := rfl

@[simp]
lemma dom1Q1StationaryWeight_zero_retransmit (lam1 p1 p2 : ℝ) :
    dom1Q1StationaryWeight lam1 p1 p2 ⟨0, .retransmit⟩ = 0 := rfl

@[simp]
lemma dom1Q1StationaryWeight_succ_firstTx (lam1 p1 p2 : ℝ) (k : ℕ) :
    dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .firstTx⟩ =
      dom1Rho lam1 p1 p2 ^ (k + 1) * dom1Pi0 lam1 p1 p2 := rfl

@[simp]
lemma dom1Q1StationaryWeight_succ_retransmit (lam1 p1 p2 : ℝ) (k : ℕ) :
    dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .retransmit⟩ =
      dom1Rho lam1 p1 p2 ^ k * (lam1 * p2 / (1 - lam1 * p2) * dom1Pi0 lam1 p1 p2) := rfl

@[simp]
theorem dom1Q1StationaryWeight_firstTx (lam1 p1 p2 : ℝ) (k : ℕ) :
    dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .firstTx⟩ =
      dom1Rho lam1 p1 p2 ^ k * dom1Pi0 lam1 p1 p2 := by
  cases k <;> simp

theorem dom1Rho_nonneg {lam1 p1 p2 : ℝ} (hl1 : lam1 ∈ Set.Ioo (0 : ℝ) 1)
    (hp1_pos : 0 < p1) (hp1_le : p1 ≤ 1) (hp2_nonneg : 0 ≤ p2) (hp2_le : p2 ≤ 1) :
    0 ≤ dom1Rho lam1 p1 p2 := by
  have h1l : 0 < 1 - lam1 := sub_pos.mpr hl1.2
  have h1lp : 0 < 1 - lam1 * p2 := by nlinarith [hl1.1, hl1.2]
  have hnum : 0 ≤ lam1 * (1 - p1 + lam1 * p1 * p2) := by
    have : 0 ≤ 1 - p1 + lam1 * p1 * p2 := by nlinarith [hl1.1]
    exact mul_nonneg hl1.1.le this
  exact div_nonneg hnum (mul_nonneg (mul_nonneg hp1_pos.le h1l.le) h1lp.le)

theorem one_sub_dom1Rho_eq {lam1 p1 p2 : ℝ} (hp1 : p1 ≠ 0) (hl1 : 1 - lam1 ≠ 0)
    (hlp : 1 - lam1 * p2 ≠ 0) :
    1 - dom1Rho lam1 p1 p2 = dom1Pi0 lam1 p1 p2 / (1 - lam1 * p2) := by
  rw [dom1Rho_def, dom1Pi0_def]; field_simp; ring

/-- Stability equivalence for `Q₁` (Eq. (29)):
$\rho < 1 \iff \lambda_1 < p_1 / (1 + p_1 p_2)$. -/
theorem dom1Rho_lt_one_iff {lam1 p1 p2 : ℝ} (hl1 : lam1 ∈ Set.Ioo (0 : ℝ) 1)
    (hp1_pos : 0 < p1) (hp2_nonneg : 0 ≤ p2) (hp2_le : p2 ≤ 1) :
    dom1Rho lam1 p1 p2 < 1 ↔ lam1 < p1 / (1 + p1 * p2) := by
  have h1l : 0 < 1 - lam1 := sub_pos.mpr hl1.2
  have h1lp : 0 < 1 - lam1 * p2 := by nlinarith [hl1.1, hl1.2]
  have hden : 0 < p1 * (1 - lam1) * (1 - lam1 * p2) := mul_pos (mul_pos hp1_pos h1l) h1lp
  have h1pp : 0 < 1 + p1 * p2 := by nlinarith
  rw [dom1Rho, div_lt_one hden, lt_div_iff₀ h1pp]
  constructor <;> intro h <;> nlinarith

/-- Positivity equivalence for $\pi_0$ (Eq. (30)):
$\pi_0 > 0 \iff \lambda_1 < p_1 / (1 + p_1 p_2)$. -/
theorem dom1Pi0_pos_iff {lam1 p1 p2 : ℝ} (hl1 : lam1 ∈ Set.Ioo (0 : ℝ) 1)
    (hp1_pos : 0 < p1) (hp2_nonneg : 0 ≤ p2) :
    0 < dom1Pi0 lam1 p1 p2 ↔ lam1 < p1 / (1 + p1 * p2) := by
  have hden : 0 < p1 * (1 - lam1) := mul_pos hp1_pos (sub_pos.mpr hl1.2)
  have h1pp : 0 < 1 + p1 * p2 := by nlinarith
  rw [dom1Pi0, div_pos_iff_of_pos_right hden, lt_div_iff₀ h1pp]
  constructor <;> intro h <;> linarith

/-- Appendix A Eq. (22) and general $k_R$ ($k \ge 1$) balance equation. -/
theorem dom1Q1StationaryWeight_retransmit_balance {lam1 p1 p2 : ℝ}
    (hp1 : p1 ≠ 0) (hl1 : 1 - lam1 ≠ 0) (hlp : 1 - lam1 * p2 ≠ 0) (k : ℕ) :
    dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .retransmit⟩ =
      lam1 * p1 * p2 * dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .firstTx⟩ +
        (1 - lam1) * p1 * p2 * dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .firstTx⟩ := by
  simp only [dom1Q1StationaryWeight_succ_retransmit, dom1Q1StationaryWeight_firstTx, pow_succ]
  have hbase : lam1 * p2 / (1 - lam1 * p2) =
      lam1 * p1 * p2 + (1 - lam1) * p1 * p2 * dom1Rho lam1 p1 p2 := by
    rw [dom1Rho]
    set D : ℝ := p1 * (1 - lam1) * (1 - lam1 * p2)
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hp1 hl1) hlp
    set N : ℝ := lam1 * (1 - p1 + lam1 * p1 * p2)
    refine mul_right_cancel₀ hD ?_
    have h1 : lam1 * p2 / (1 - lam1 * p2) * (1 - lam1 * p2) = lam1 * p2 :=
      div_mul_cancel₀ _ hlp
    have h2 : N / D * D = N := div_mul_cancel₀ _ hD
    calc lam1 * p2 / (1 - lam1 * p2) * D
        = lam1 * p2 / (1 - lam1 * p2) * (1 - lam1 * p2) * (p1 * (1 - lam1)) := by
          dsimp [D]; ring
      _ = lam1 * p2 * (p1 * (1 - lam1)) := by rw [h1]
      _ = lam1 * p1 * p2 * D + (1 - lam1) * p1 * p2 * N := by dsimp [D, N]; ring
      _ = lam1 * p1 * p2 * D + (1 - lam1) * p1 * p2 * (N / D * D) := by rw [h2]
      _ = _ := by ring
  calc dom1Rho lam1 p1 p2 ^ k * (lam1 * p2 / (1 - lam1 * p2) * dom1Pi0 lam1 p1 p2)
      = dom1Rho lam1 p1 p2 ^ k *
          ((lam1 * p1 * p2 + (1 - lam1) * p1 * p2 * dom1Rho lam1 p1 p2) * dom1Pi0 lam1 p1 p2) := by
        rw [hbase]
    _ = _ := by ring

/-- Appendix A Eq. (17): balance equation at $1_R$. -/
theorem dom1Q1StationaryWeight_one_retransmit_balance {lam1 p1 p2 : ℝ}
    (hp1 : p1 ≠ 0) (hl1 : 1 - lam1 ≠ 0) (hlp : 1 - lam1 * p2 ≠ 0) :
    dom1Q1StationaryWeight lam1 p1 p2 ⟨1, .retransmit⟩ =
      lam1 * p1 * p2 * dom1Q1StationaryWeight lam1 p1 p2 ⟨0, .firstTx⟩ +
        (1 - lam1) * p1 * p2 * dom1Q1StationaryWeight lam1 p1 p2 ⟨1, .firstTx⟩ :=
  dom1Q1StationaryWeight_retransmit_balance hp1 hl1 hlp 0

/-- Appendix A Eq. (18): balance equation at $0_F$. -/
theorem dom1Q1StationaryWeight_zero_firstTx_balance {lam1 p1 p2 : ℝ}
    (hp1 : p1 ≠ 0) (hl1 : 1 - lam1 ≠ 0) (hlp : 1 - lam1 * p2 ≠ 0) :
    (lam1 * p1 * p2 + lam1 * (1 - p1)) * dom1Q1StationaryWeight lam1 p1 p2 ⟨0, .firstTx⟩ =
      (1 - lam1) * dom1Q1StationaryWeight lam1 p1 p2 ⟨1, .retransmit⟩ +
        (1 - lam1) * p1 * (1 - p2) * dom1Q1StationaryWeight lam1 p1 p2 ⟨1, .firstTx⟩ := by
  simp only [dom1Q1StationaryWeight_zero_firstTx, dom1Q1StationaryWeight_succ_retransmit,
    pow_zero, one_mul, dom1Q1StationaryWeight_succ_firstTx, Nat.zero_add, pow_one, dom1Rho]
  set D : ℝ := p1 * (1 - lam1) * (1 - lam1 * p2)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hp1 hl1) hlp
  set N : ℝ := lam1 * (1 - p1 + lam1 * p1 * p2)
  refine mul_right_cancel₀ (mul_ne_zero hD hlp) ?_
  have h1 : lam1 * p2 / (1 - lam1 * p2) * (1 - lam1 * p2) = lam1 * p2 :=
    div_mul_cancel₀ _ hlp
  have h2 : N / D * D = N := div_mul_cancel₀ _ hD
  calc (lam1 * p1 * p2 + lam1 * (1 - p1)) * dom1Pi0 lam1 p1 p2 * (D * (1 - lam1 * p2))
      = ((1 - lam1) * (lam1 * p2) * D +
          (1 - lam1) * p1 * (1 - p2) * N * (1 - lam1 * p2)) * dom1Pi0 lam1 p1 p2 := by
        dsimp [D, N]; ring
    _ = ((1 - lam1) * (lam1 * p2 / (1 - lam1 * p2) * (1 - lam1 * p2)) * D +
          (1 - lam1) * p1 * (1 - p2) * (N / D * D) * (1 - lam1 * p2)) *
          dom1Pi0 lam1 p1 p2 := by
        rw [h1, h2]
    _ = _ := by ring

/-- Appendix A Eq. (21) (corrected incoming rate $\lambda_1(1 - p_1)\pi_0$) and general
$k_F$ ($k \ge 1$) balance equation. -/
theorem dom1Q1StationaryWeight_firstTx_balance {lam1 p1 p2 : ℝ}
    (hp1 : p1 ≠ 0) (hl1 : 1 - lam1 ≠ 0) (hlp : 1 - lam1 * p2 ≠ 0) (k : ℕ) :
    (1 - lam1 * p1 * (1 - p2) - (1 - lam1) * (1 - p1)) *
        dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .firstTx⟩ =
      lam1 * (1 - p1) * dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .firstTx⟩ +
        lam1 * dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .retransmit⟩ +
        (1 - lam1) * dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 2, .retransmit⟩ +
        (1 - lam1) * p1 * (1 - p2) * dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 2, .firstTx⟩ := by
  have hid : (1 - lam1 * p1 * (1 - p2) - (1 - lam1) * (1 - p1)) * dom1Rho lam1 p1 p2 =
      lam1 * (1 - p1) + lam1 * (lam1 * p2 / (1 - lam1 * p2)) +
        (1 - lam1) * (dom1Rho lam1 p1 p2 * (lam1 * p2 / (1 - lam1 * p2))) +
        (1 - lam1) * p1 * (1 - p2) * (dom1Rho lam1 p1 p2 * dom1Rho lam1 p1 p2) := by
    rw [dom1Rho]
    set D : ℝ := p1 * (1 - lam1) * (1 - lam1 * p2)
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hp1 hl1) hlp
    set N : ℝ := lam1 * (1 - p1 + lam1 * p1 * p2)
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hD) hlp) ?_
    have h1 : lam1 * p2 / (1 - lam1 * p2) * (1 - lam1 * p2) = lam1 * p2 :=
      div_mul_cancel₀ _ hlp
    have h2 : N / D * D = N := div_mul_cancel₀ _ hD
    have hL : (1 - lam1 * p1 * (1 - p2) - (1 - lam1) * (1 - p1)) * (N / D) *
        (D ^ 2 * (1 - lam1 * p2)) =
        (1 - lam1 * p1 * (1 - p2) - (1 - lam1) * (1 - p1)) * N * D * (1 - lam1 * p2) := by
      calc _ = (1 - lam1 * p1 * (1 - p2) - (1 - lam1) * (1 - p1)) * (N / D * D) *
              D * (1 - lam1 * p2) := by ring
        _ = _ := by rw [h2]
    have hR : (lam1 * (1 - p1) + lam1 * (lam1 * p2 / (1 - lam1 * p2)) +
          (1 - lam1) * (N / D * (lam1 * p2 / (1 - lam1 * p2))) +
          (1 - lam1) * p1 * (1 - p2) * (N / D * (N / D))) *
        (D ^ 2 * (1 - lam1 * p2)) =
        lam1 * (1 - p1) * D ^ 2 * (1 - lam1 * p2) +
          lam1 * (lam1 * p2) * D ^ 2 +
          (1 - lam1) * (N * (lam1 * p2)) * D +
          (1 - lam1) * p1 * (1 - p2) * (N * N) * (1 - lam1 * p2) := by
      calc _ = lam1 * (1 - p1) * D ^ 2 * (1 - lam1 * p2) +
              lam1 * (lam1 * p2 / (1 - lam1 * p2) * (1 - lam1 * p2)) * D ^ 2 +
              (1 - lam1) * ((N / D * D) * (lam1 * p2 / (1 - lam1 * p2) * (1 - lam1 * p2))) * D +
              (1 - lam1) * p1 * (1 - p2) * ((N / D * D) * (N / D * D)) * (1 - lam1 * p2) := by
            ring
        _ = _ := by rw [h1, h2]
    rw [hL, hR]; dsimp [D, N]; ring
  simp only [dom1Q1StationaryWeight_firstTx, dom1Q1StationaryWeight_succ_retransmit]
  rw [pow_succ _ k, pow_succ _ (k + 1), pow_succ _ k]
  calc (1 - lam1 * p1 * (1 - p2) - (1 - lam1) * (1 - p1)) *
          (dom1Rho lam1 p1 p2 ^ k * dom1Rho lam1 p1 p2 * dom1Pi0 lam1 p1 p2)
      = dom1Rho lam1 p1 p2 ^ k * dom1Pi0 lam1 p1 p2 *
          ((1 - lam1 * p1 * (1 - p2) - (1 - lam1) * (1 - p1)) * dom1Rho lam1 p1 p2) := by ring
    _ = _ := by rw [hid]; ring

/-- Counterexample showing the printed Eq. (21) in `paper.tex:376-380` (with incoming term
$\lambda_1 \pi_0$ instead of $\lambda_1(1 - p_1)\pi_0$) fails at $k = 0$ for valid parameters
$(\lambda_1, p_1, p_2) = (1/4, 1/2, 1/2)$. -/
theorem dom1Q1StationaryWeight_firstTx_printed_counterexample :
    (1 - (1 / 4 : ℝ) * (1 / 2) * (1 - 1 / 2) - (1 - 1 / 4) * (1 - 1 / 2)) *
        dom1Q1StationaryWeight (1 / 4) (1 / 2) (1 / 2) ⟨1, .firstTx⟩ ≠
      (1 / 4 : ℝ) * dom1Q1StationaryWeight (1 / 4) (1 / 2) (1 / 2) ⟨0, .firstTx⟩ +
        (1 / 4 : ℝ) * dom1Q1StationaryWeight (1 / 4) (1 / 2) (1 / 2) ⟨1, .retransmit⟩ +
        (1 - 1 / 4 : ℝ) * dom1Q1StationaryWeight (1 / 4) (1 / 2) (1 / 2) ⟨2, .retransmit⟩ +
        (1 - 1 / 4 : ℝ) * (1 / 2) * (1 - 1 / 2) *
          dom1Q1StationaryWeight (1 / 4) (1 / 2) (1 / 2) ⟨2, .firstTx⟩ := by
  have hbal := dom1Q1StationaryWeight_firstTx_balance
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (1 - 1 / 4 : ℝ) ≠ 0)
    (by norm_num : (1 - (1 / 4 : ℝ) * (1 / 2) ≠ 0)) 0
  have hpi0 : dom1Q1StationaryWeight (1 / 4 : ℝ) (1 / 2) (1 / 2) ⟨0, .firstTx⟩ ≠ 0 := by
    simp [dom1Pi0]; norm_num
  intro hbad
  have hdiff : (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ)) *
      dom1Q1StationaryWeight (1 / 4 : ℝ) (1 / 2) (1 / 2) ⟨0, .firstTx⟩ =
      (1 / 4 : ℝ) * dom1Q1StationaryWeight (1 / 4 : ℝ) (1 / 2) (1 / 2) ⟨0, .firstTx⟩ := by
    linarith [hbal, hbad]
  exact hpi0 (by linarith [hdiff])

/-- Appendix A Eqs. (25)–(27): geometric step recurrences. -/
theorem dom1Q1StationaryWeight_geometric_ratios (lam1 p1 p2 : ℝ) (k : ℕ) :
    dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .firstTx⟩ =
      dom1Rho lam1 p1 p2 * dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .firstTx⟩ ∧
    dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 2, .retransmit⟩ =
      dom1Rho lam1 p1 p2 * dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .retransmit⟩ := by
  simp only [dom1Q1StationaryWeight_firstTx, dom1Q1StationaryWeight_succ_retransmit]
  exact ⟨by ring, by ring⟩

/-- Global balance $\sum_{s'} w(s') P(s', t) = w(t)$ at every state `t` of `dom1Q1Transition`. -/
theorem dom1Q1StationaryWeight_global_balance {lam1 p1 p2 : ℝ}
    (hp1 : p1 ≠ 0) (hl1 : 1 - lam1 ≠ 0) (hlp : 1 - lam1 * p2 ≠ 0) (t : OneQueueState) :
    HasSum (fun s : OneQueueState ↦
      dom1Q1StationaryWeight lam1 p1 p2 s * dom1Q1Transition lam1 p1 p2 s t)
      (dom1Q1StationaryWeight lam1 p1 p2 t) := by
  rcases t with ⟨_ | k, _ | _⟩
  · let F : Finset OneQueueState := {⟨0, .firstTx⟩, ⟨1, .firstTx⟩, ⟨1, .retransmit⟩}
    have hsum : (∑ s ∈ F, dom1Q1StationaryWeight lam1 p1 p2 s *
        dom1Q1Transition lam1 p1 p2 s ⟨0, .firstTx⟩) =
        dom1Q1StationaryWeight lam1 p1 p2 ⟨0, .firstTx⟩ := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [dom1Q1Transition_zero_firstTx, dom1Q1Transition_succ_firstTx,
        dom1Q1Transition_succ_retransmit, ↓reduceIte]
      linarith [dom1Q1StationaryWeight_zero_firstTx_balance hp1 hl1 hlp]
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun s hs ↦ ?_
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases s with ⟨_ | _ | m, _ | _⟩
    · exact absurd rfl hs.1
    · simp
    · exact absurd rfl hs.2.1
    · exact absurd rfl hs.2.2
    · simp [dom1Q1Transition_succ_firstTx]
    · simp [dom1Q1Transition_succ_retransmit]
  · simp [dom1Q1Transition_apply_zero_retransmit]
  · let F : Finset OneQueueState :=
      {⟨k, .firstTx⟩, ⟨k + 1, .firstTx⟩, ⟨k + 2, .firstTx⟩,
        ⟨k + 1, .retransmit⟩, ⟨k + 2, .retransmit⟩}
    have hsum : (∑ s ∈ F, dom1Q1StationaryWeight lam1 p1 p2 s *
        dom1Q1Transition lam1 p1 p2 s ⟨k + 1, .firstTx⟩) =
        dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .firstTx⟩ := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton]
      have hstep_k : dom1Q1Transition lam1 p1 p2 ⟨k, .firstTx⟩ ⟨k + 1, .firstTx⟩ =
          lam1 * (1 - p1) := by
        cases k with
        | zero => simp [dom1Q1Transition_zero_firstTx]
        | succ m => simp [dom1Q1Transition_succ_firstTx, show m + 2 ≠ m by omega]
      simp only [hstep_k, dom1Q1Transition_succ_firstTx, dom1Q1Transition_succ_retransmit,
        ↓reduceIte, show (⟨k + 1, .firstTx⟩ : OneQueueState) ≠ ⟨k, .firstTx⟩ by simp]
      linarith [dom1Q1StationaryWeight_firstTx_balance hp1 hl1 hlp k]
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun s hs ↦ ?_
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases s with ⟨_ | m, _ | _⟩
    · by_cases hk0 : k = 0
      · subst hk0; exact absurd rfl hs.1
      · simp [dom1Q1Transition_zero_firstTx, hk0]
    · simp
    · have hmk : m + 1 ≠ k := fun h ↦ hs.1 (by simp [h])
      have hmk1 : m + 1 ≠ k + 1 := fun h ↦ hs.2.1 (by simp [h])
      have hmk2 : m + 1 ≠ k + 2 := fun h ↦ hs.2.2.1 (by simp [h])
      simp [dom1Q1Transition_succ_firstTx, show k + 1 ≠ m by omega, show k ≠ m by omega,
        show k ≠ m + 1 by omega]
    · have hmk1 : m + 1 ≠ k + 1 := fun h ↦ hs.2.2.2.1 (by simp [h])
      have hmk2 : m + 1 ≠ k + 2 := fun h ↦ hs.2.2.2.2 (by simp [h])
      simp [dom1Q1Transition_succ_retransmit, show k + 1 ≠ m by omega, show k ≠ m by omega]
  · let F : Finset OneQueueState := {⟨k, .firstTx⟩, ⟨k + 1, .firstTx⟩}
    have hsum : (∑ s ∈ F, dom1Q1StationaryWeight lam1 p1 p2 s *
        dom1Q1Transition lam1 p1 p2 s ⟨k + 1, .retransmit⟩) =
        dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .retransmit⟩ := by
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      have hstep_k : dom1Q1Transition lam1 p1 p2 ⟨k, .firstTx⟩ ⟨k + 1, .retransmit⟩ =
          lam1 * p1 * p2 := by
        cases k with
        | zero => simp [dom1Q1Transition_zero_firstTx]
        | succ m => simp [dom1Q1Transition_succ_firstTx]
      simp only [hstep_k, dom1Q1Transition_succ_firstTx, OneQueueState.mk.injEq, reduceCtorEq,
        and_false, ↓reduceIte]
      linarith [dom1Q1StationaryWeight_retransmit_balance hp1 hl1 hlp k]
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun s hs ↦ ?_
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases s with ⟨_ | m, _ | _⟩
    · by_cases hk0 : k = 0
      · subst hk0; exact absurd rfl hs.1
      · simp [dom1Q1Transition_zero_firstTx, hk0]
    · simp
    · have hmk : m + 1 ≠ k := fun h ↦ hs.1 (by simp [h])
      have hmk1 : m + 1 ≠ k + 1 := fun h ↦ hs.2 (by simp [h])
      simp [dom1Q1Transition_succ_firstTx, show k ≠ m by omega, show k ≠ m + 1 by omega]
    · simp [dom1Q1Transition_succ_retransmit]

private def oneQueueStateEquivSum : OneQueueState ≃ ℕ ⊕ ℕ where
  toFun | ⟨k, .firstTx⟩ => Sum.inl k | ⟨k, .retransmit⟩ => Sum.inr k
  invFun | Sum.inl k => ⟨k, .firstTx⟩ | Sum.inr k => ⟨k, .retransmit⟩
  left_inv | ⟨_, .firstTx⟩ => rfl | ⟨_, .retransmit⟩ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

private lemma hasSum_oneQueueState_iff {f : OneQueueState → ℝ} {a b : ℝ}
    (ha : HasSum (fun k : ℕ ↦ f ⟨k, .firstTx⟩) a)
    (hb : HasSum (fun k : ℕ ↦ f ⟨k, .retransmit⟩) b) : HasSum f (a + b) :=
  oneQueueStateEquivSum.symm.hasSum_iff.mp (HasSum.sum ha hb)

/-- Normalization identity (Eq. (28)): $\sum_{k=0}^{\infty} (\pi_k + \epsilon_k) = 1$. -/
theorem hasSum_dom1Q1StationaryWeight {lam1 p1 p2 : ℝ} (hl1 : lam1 ∈ Set.Ioo (0 : ℝ) 1)
    (hp1_pos : 0 < p1) (hp1_le : p1 ≤ 1) (hp2_nonneg : 0 ≤ p2) (hp2_le : p2 ≤ 1)
    (hstab : lam1 < p1 / (1 + p1 * p2)) :
    HasSum (dom1Q1StationaryWeight lam1 p1 p2) 1 := by
  have hrho0 : 0 ≤ dom1Rho lam1 p1 p2 := dom1Rho_nonneg hl1 hp1_pos hp1_le hp2_nonneg hp2_le
  have hrho1 : dom1Rho lam1 p1 p2 < 1 :=
    (dom1Rho_lt_one_iff hl1 hp1_pos hp2_nonneg hp2_le).mpr hstab
  have h1l : 1 - lam1 ≠ 0 := (sub_pos.mpr hl1.2).ne'
  have hlp : 1 - lam1 * p2 ≠ 0 := by nlinarith [hl1.1, hl1.2]
  have h1rho : 1 - dom1Rho lam1 p1 p2 = dom1Pi0 lam1 p1 p2 / (1 - lam1 * p2) :=
    one_sub_dom1Rho_eq hp1_pos.ne' h1l hlp
  have h1rho_ne : 1 - dom1Rho lam1 p1 p2 ≠ 0 := (sub_pos.mpr hrho1).ne'
  have hgeom := hasSum_geometric_of_lt_one hrho0 hrho1
  have hF : HasSum (fun k : ℕ ↦ dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .firstTx⟩)
      ((1 - dom1Rho lam1 p1 p2)⁻¹ * dom1Pi0 lam1 p1 p2) := by
    simpa only [dom1Q1StationaryWeight_firstTx] using hgeom.mul_right (dom1Pi0 lam1 p1 p2)
  have hR : HasSum (fun k : ℕ ↦ dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .retransmit⟩)
      ((1 - dom1Rho lam1 p1 p2)⁻¹ * (lam1 * p2 / (1 - lam1 * p2) * dom1Pi0 lam1 p1 p2)) := by
    have hR1 : HasSum (fun k : ℕ ↦ dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .retransmit⟩)
        ((1 - dom1Rho lam1 p1 p2)⁻¹ * (lam1 * p2 / (1 - lam1 * p2) * dom1Pi0 lam1 p1 p2)) := by
      simpa only [dom1Q1StationaryWeight_succ_retransmit] using
        hgeom.mul_right (lam1 * p2 / (1 - lam1 * p2) * dom1Pi0 lam1 p1 p2)
    have hR2 := (hasSum_nat_add_iff
      (f := fun k : ℕ ↦ dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .retransmit⟩) 1).mp hR1
    simp only [Finset.sum_range_one, dom1Q1StationaryWeight_zero_retransmit, add_zero] at hR2
    exact hR2
  set r : ℝ := dom1Rho lam1 p1 p2
  set π₀ : ℝ := dom1Pi0 lam1 p1 p2
  have hpi : π₀ = (1 - r) * (1 - lam1 * p2) := by
    dsimp only [r, π₀]; rw [h1rho, div_mul_cancel₀ _ hlp]
  have hinv : (1 - r)⁻¹ * π₀ = 1 - lam1 * p2 := by
    rw [hpi, ← mul_assoc, inv_mul_cancel₀ h1rho_ne, one_mul]
  have htot : (1 - r)⁻¹ * π₀ + (1 - r)⁻¹ * (lam1 * p2 / (1 - lam1 * p2) * π₀) = 1 := by
    calc (1 - r)⁻¹ * π₀ + (1 - r)⁻¹ * (lam1 * p2 / (1 - lam1 * p2) * π₀)
        = ((1 - r)⁻¹ * π₀) * (1 + lam1 * p2 / (1 - lam1 * p2)) := by ring
      _ = (1 - lam1 * p2) * (1 + lam1 * p2 / (1 - lam1 * p2)) := by rw [hinv]
      _ = (1 - lam1 * p2) + lam1 * p2 / (1 - lam1 * p2) * (1 - lam1 * p2) := by ring
      _ = 1 := by rw [div_mul_cancel₀ _ hlp]; ring
  rw [← htot]
  exact hasSum_oneQueueState_iff hF hR

theorem dom1Q1StationaryWeight_nonneg {lam1 p1 p2 : ℝ} (hl1 : lam1 ∈ Set.Ioo (0 : ℝ) 1)
    (hp1_pos : 0 < p1) (hp1_le : p1 ≤ 1) (hp2_nonneg : 0 ≤ p2) (hp2_le : p2 ≤ 1)
    (hstab : lam1 < p1 / (1 + p1 * p2)) (s : OneQueueState) :
    0 ≤ dom1Q1StationaryWeight lam1 p1 p2 s := by
  have hrho0 : 0 ≤ dom1Rho lam1 p1 p2 := dom1Rho_nonneg hl1 hp1_pos hp1_le hp2_nonneg hp2_le
  have hpi0 : 0 < dom1Pi0 lam1 p1 p2 := (dom1Pi0_pos_iff hl1 hp1_pos hp2_nonneg).mpr hstab
  have hlp : 0 < 1 - lam1 * p2 := by nlinarith [hl1.1, hl1.2]
  rcases s with ⟨_ | k, _ | _⟩
  · exact hpi0.le
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg hrho0 _) hpi0.le
  · exact mul_nonneg (pow_nonneg hrho0 _)
      (mul_nonneg (div_nonneg (mul_nonneg hl1.1.le hp2_nonneg) hlp.le) hpi0.le)

/-- Stationary probability measure $\pi_{Q_1}$ of `dom1Q1Kernel` in Dominant System 1. -/
noncomputable def dom1Q1StationaryMeasure (lam1 p1 p2 : ℝ) : Measure OneQueueState :=
  Measure.sum fun s : OneQueueState ↦
    ENNReal.ofReal (dom1Q1StationaryWeight lam1 p1 p2 s) • Measure.dirac s

theorem dom1Q1StationaryMeasure_apply_singleton (lam1 p1 p2 : ℝ) (s : OneQueueState) :
    dom1Q1StationaryMeasure lam1 p1 p2 {s} =
      ENNReal.ofReal (dom1Q1StationaryWeight lam1 p1 p2 s) := by
  rw [dom1Q1StationaryMeasure, Measure.sum_apply _ (measurableSet_singleton s), tsum_eq_single s]
  · simp
  · intro t ht; simp [Measure.dirac_apply' _ (measurableSet_singleton s), ht.symm]

theorem isProbabilityMeasure_dom1Q1StationaryMeasure {lam1 p1 p2 : ℝ}
    (hl1 : lam1 ∈ Set.Ioo (0 : ℝ) 1) (hp1_pos : 0 < p1) (hp1_le : p1 ≤ 1)
    (hp2_nonneg : 0 ≤ p2) (hp2_le : p2 ≤ 1) (hstab : lam1 < p1 / (1 + p1 * p2)) :
    IsProbabilityMeasure (dom1Q1StationaryMeasure lam1 p1 p2) := by
  refine ⟨?_⟩
  rw [dom1Q1StationaryMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  have hs := hasSum_dom1Q1StationaryWeight hl1 hp1_pos hp1_le hp2_nonneg hp2_le hstab
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := dom1Q1StationaryWeight lam1 p1 p2)
    (dom1Q1StationaryWeight_nonneg hl1 hp1_pos hp1_le hp2_nonneg hp2_le hstab) hs.summable,
    hs.tsum_eq, ENNReal.ofReal_one]

/-- `dom1Q1StationaryMeasure` is an invariant probability measure of `dom1Q1Kernel`. -/
theorem invariant_dom1Q1Kernel {lam1 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hp1_pos : 0 < (p1 : ℝ))
    (hstab : (lam1 : ℝ) < (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ))) :
    (dom1Q1Kernel lam1 p1 p2).Invariant (dom1Q1StationaryMeasure lam1 p1 p2) := by
  have : IsProbabilityMeasure (dom1Q1StationaryMeasure lam1 p1 p2) :=
    isProbabilityMeasure_dom1Q1StationaryMeasure hl1 hp1_pos p1.2.2 p2.2.1 p2.2.2 hstab
  rw [Kernel.invariant_iff_singleton]
  intro t
  simp_rw [dom1Q1StationaryMeasure_apply_singleton, dom1Q1Kernel_apply_singleton]
  have h1l : (1 : ℝ) - (lam1 : ℝ) ≠ 0 := (sub_pos.mpr hl1.2).ne'
  have hlp : (1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ) ≠ 0 := by nlinarith [hl1.1, hl1.2, p2.2.1, p2.2.2]
  have hbal := dom1Q1StationaryWeight_global_balance hp1_pos.ne' h1l hlp t
  have hnonneg (s : OneQueueState) :
      0 ≤ dom1Q1StationaryWeight lam1 p1 p2 s * dom1Q1Transition lam1 p1 p2 s t :=
    mul_nonneg (dom1Q1StationaryWeight_nonneg hl1 hp1_pos p1.2.2 p2.2.1 p2.2.2 hstab s)
      (innovationTransition_nonneg (q1Weight_unitInterval_hyps lam1 p1 p2).1 s t)
  simp_rw [← ENNReal.ofReal_mul
    (dom1Q1StationaryWeight_nonneg hl1 hp1_pos p1.2.2 p2.2.1 p2.2.2 hstab _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (f := fun s ↦ dom1Q1StationaryWeight lam1 p1 p2 s * dom1Q1Transition lam1 p1 p2 s t)
    hnonneg hbal.summable, hbal.tsum_eq]

/-! ### 3. Service rate of `Q₂` in Dominant System 1 (Eqs. (31)–(32)) -/

/-- State-dependent one-slot service probability of `Q₂` in Dominant System 1 (Eq. (31)). -/
def dom1Q2ServiceStep (lam1 p1 p2 : ℝ) (s : OneQueueState) : ℝ :=
  match s.phase, s.len with
  | .firstTx, 0 => p2 * (1 - lam1 * p1)
  | .firstTx, _ + 1 => p2 * (1 - p1)
  | .retransmit, _ => 0

@[simp]
lemma dom1Q2ServiceStep_zero_firstTx (lam1 p1 p2 : ℝ) :
    dom1Q2ServiceStep lam1 p1 p2 ⟨0, .firstTx⟩ = p2 * (1 - lam1 * p1) := rfl

@[simp]
lemma dom1Q2ServiceStep_succ_firstTx (lam1 p1 p2 : ℝ) (k : ℕ) :
    dom1Q2ServiceStep lam1 p1 p2 ⟨k + 1, .firstTx⟩ = p2 * (1 - p1) := rfl

@[simp]
lemma dom1Q2ServiceStep_retransmit (lam1 p1 p2 : ℝ) (k : ℕ) :
    dom1Q2ServiceStep lam1 p1 p2 ⟨k, .retransmit⟩ = 0 := rfl

/-- Bridge from the coupled two-queue dynamics `dom1SlotStep` to `dom1Q2ServiceStep`:
whenever `1 ≤ s.q2`, the one-slot expected `Q₂` departure indicator under `slotWeight` equals
`dom1Q2ServiceStep lam1 p1 p2 s.toOneQueueState`. -/
theorem sum_dom1SlotStep_q2_departure_eq_dom1Q2ServiceStep (lam1 lam2 p1 p2 : ℝ)
    {s : TwoQueueState} (hq2 : 1 ≤ s.q2) :
    (∑ a : SlotInnovation,
      if (dom1SlotStep s a).q2 + 1 = s.q2 + (if a.2.1 then 1 else 0) then
        slotWeight lam1 lam2 p1 p2 a
      else 0) = dom1Q2ServiceStep lam1 p1 p2 s.toOneQueueState := by
  rcases s with ⟨q1, q2, ph⟩
  dsimp only at hq2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q2 ≠ 0)
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dom1SlotStep_def, slotWeight_def, bernoulliWeight_true,
    bernoulliWeight_false, TwoQueueState.toOneQueueState]
  cases ph with
  | retransmit => simp
  | firstTx =>
    cases q1 with
    | zero => simp; ring
    | succ k => simp; ring

/-- Exact marginal service rate of `Q₂` in Dominant System 1 (Eq. (32)):
$\mu_2 = \sum_{s} \pi_{Q_1}(s)\,\mu_2(s) = p_2(1 - \lambda_1 - \lambda_1 p_2)$. -/
theorem hasSum_dom1Q1StationaryWeight_mul_dom1Q2ServiceStep {lam1 p1 p2 : ℝ}
    (hl1 : lam1 ∈ Set.Ioo (0 : ℝ) 1) (hp1_pos : 0 < p1) (hp1_le : p1 ≤ 1)
    (hp2_nonneg : 0 ≤ p2) (hp2_le : p2 ≤ 1) (hstab : lam1 < p1 / (1 + p1 * p2)) :
    HasSum (fun s : OneQueueState ↦
      dom1Q1StationaryWeight lam1 p1 p2 s * dom1Q2ServiceStep lam1 p1 p2 s)
      (p2 * (1 - lam1 - lam1 * p2)) := by
  have hrho0 : 0 ≤ dom1Rho lam1 p1 p2 := dom1Rho_nonneg hl1 hp1_pos hp1_le hp2_nonneg hp2_le
  have hrho1 : dom1Rho lam1 p1 p2 < 1 :=
    (dom1Rho_lt_one_iff hl1 hp1_pos hp2_nonneg hp2_le).mpr hstab
  have h1l : 1 - lam1 ≠ 0 := (sub_pos.mpr hl1.2).ne'
  have hlp : 1 - lam1 * p2 ≠ 0 := by nlinarith [hl1.1, hl1.2]
  have h1rho : 1 - dom1Rho lam1 p1 p2 = dom1Pi0 lam1 p1 p2 / (1 - lam1 * p2) :=
    one_sub_dom1Rho_eq hp1_pos.ne' h1l hlp
  have h1rho_ne : 1 - dom1Rho lam1 p1 p2 ≠ 0 := (sub_pos.mpr hrho1).ne'
  have hgeom := hasSum_geometric_of_lt_one hrho0 hrho1
  have hF : HasSum (fun k : ℕ ↦
      dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .firstTx⟩ *
        dom1Q2ServiceStep lam1 p1 p2 ⟨k, .firstTx⟩)
      ((1 - dom1Rho lam1 p1 p2)⁻¹ *
          (dom1Rho lam1 p1 p2 * dom1Pi0 lam1 p1 p2 * (p2 * (1 - p1))) +
        dom1Pi0 lam1 p1 p2 * (p2 * (1 - lam1 * p1))) := by
    have hF1 : HasSum (fun k : ℕ ↦
        dom1Q1StationaryWeight lam1 p1 p2 ⟨k + 1, .firstTx⟩ *
          dom1Q2ServiceStep lam1 p1 p2 ⟨k + 1, .firstTx⟩)
        ((1 - dom1Rho lam1 p1 p2)⁻¹ *
          (dom1Rho lam1 p1 p2 * dom1Pi0 lam1 p1 p2 * (p2 * (1 - p1)))) := by
      simp only [dom1Q1StationaryWeight_succ_firstTx, dom1Q2ServiceStep_succ_firstTx, pow_succ']
      have hshift : (fun k : ℕ ↦
          dom1Rho lam1 p1 p2 * dom1Rho lam1 p1 p2 ^ k * dom1Pi0 lam1 p1 p2 * (p2 * (1 - p1))) =
          fun k : ℕ ↦ dom1Rho lam1 p1 p2 ^ k *
            (dom1Rho lam1 p1 p2 * dom1Pi0 lam1 p1 p2 * (p2 * (1 - p1))) := by
        ext k; ring
      rw [hshift]
      exact hgeom.mul_right _
    have hF2 := (hasSum_nat_add_iff
      (f := fun k : ℕ ↦ dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .firstTx⟩ *
        dom1Q2ServiceStep lam1 p1 p2 ⟨k, .firstTx⟩) 1).mp hF1
    simp only [Finset.sum_range_one, dom1Q1StationaryWeight_zero_firstTx,
      dom1Q2ServiceStep_zero_firstTx] at hF2
    exact hF2
  have hR : HasSum (fun k : ℕ ↦
      dom1Q1StationaryWeight lam1 p1 p2 ⟨k, .retransmit⟩ *
        dom1Q2ServiceStep lam1 p1 p2 ⟨k, .retransmit⟩) 0 := by simp
  have hpi : dom1Pi0 lam1 p1 p2 = (1 - dom1Rho lam1 p1 p2) * (1 - lam1 * p2) := by
    rw [h1rho, div_mul_cancel₀ _ hlp]
  have hinv : (1 - dom1Rho lam1 p1 p2)⁻¹ * dom1Pi0 lam1 p1 p2 = 1 - lam1 * p2 := by
    rw [hpi, ← mul_assoc, inv_mul_cancel₀ h1rho_ne, one_mul]
  have htot : ((1 - dom1Rho lam1 p1 p2)⁻¹ *
        (dom1Rho lam1 p1 p2 * dom1Pi0 lam1 p1 p2 * (p2 * (1 - p1))) +
      dom1Pi0 lam1 p1 p2 * (p2 * (1 - lam1 * p1))) + 0 = p2 * (1 - lam1 - lam1 * p2) := by
    have h1 : ((1 - dom1Rho lam1 p1 p2)⁻¹ *
          (dom1Rho lam1 p1 p2 * dom1Pi0 lam1 p1 p2 * (p2 * (1 - p1))) +
        dom1Pi0 lam1 p1 p2 * (p2 * (1 - lam1 * p1))) + 0 =
        (1 - lam1 * p2) * (dom1Rho lam1 p1 p2 * (p2 * (1 - p1))) +
          dom1Pi0 lam1 p1 p2 * (p2 * (1 - lam1 * p1)) := by
      calc ((1 - dom1Rho lam1 p1 p2)⁻¹ *
              (dom1Rho lam1 p1 p2 * dom1Pi0 lam1 p1 p2 * (p2 * (1 - p1))) +
            dom1Pi0 lam1 p1 p2 * (p2 * (1 - lam1 * p1))) + 0
          = ((1 - dom1Rho lam1 p1 p2)⁻¹ * dom1Pi0 lam1 p1 p2) *
              (dom1Rho lam1 p1 p2 * (p2 * (1 - p1))) +
            dom1Pi0 lam1 p1 p2 * (p2 * (1 - lam1 * p1)) := by ring
        _ = _ := by rw [hinv]
    rw [h1, dom1Rho, dom1Pi0]
    set D : ℝ := p1 * (1 - lam1) * (1 - lam1 * p2)
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hp1_pos.ne' h1l) hlp
    set N : ℝ := lam1 * (1 - p1 + lam1 * p1 * p2)
    refine mul_right_cancel₀ hD ?_
    have hdiv1 : N / D * D = N := div_mul_cancel₀ _ hD
    have hdiv2 : (p1 - lam1 * (1 + p1 * p2)) / (p1 * (1 - lam1)) * (p1 * (1 - lam1)) =
        p1 - lam1 * (1 + p1 * p2) :=
      div_mul_cancel₀ _ (mul_ne_zero hp1_pos.ne' h1l)
    calc ((1 - lam1 * p2) * (N / D * (p2 * (1 - p1))) +
            (p1 - lam1 * (1 + p1 * p2)) / (p1 * (1 - lam1)) * (p2 * (1 - lam1 * p1))) * D
        = (1 - lam1 * p2) * (N / D * D) * (p2 * (1 - p1)) +
            ((p1 - lam1 * (1 + p1 * p2)) / (p1 * (1 - lam1)) * (p1 * (1 - lam1))) *
              (1 - lam1 * p2) * (p2 * (1 - lam1 * p1)) := by dsimp [D]; ring
      _ = (1 - lam1 * p2) * N * (p2 * (1 - p1)) +
            (p1 - lam1 * (1 + p1 * p2)) * (1 - lam1 * p2) * (p2 * (1 - lam1 * p1)) := by
          rw [hdiv1, hdiv2]
      _ = p2 * (1 - lam1 - lam1 * p2) * D := by dsimp [D, N]; ring
  rw [← htot]
  exact hasSum_oneQueueState_iff hF hR

/-! ### 4. Non-degenerate parameter witness -/

/-- Unconditional non-degenerate witness at $(\lambda_1, p_1, p_2) = (1/4, 1/2, 1/2)$ showing
joint satisfiability of the marginal `Q₁` irreducibility, aperiodicity, stationary invariance,
and `Q₂` service-rate theorems in Dominant System 1. -/
theorem exists_nontrivial_dom1Q1Stationary :
    ∃ lam1 p1 p2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam1 : ℝ) < (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) ∧
      Kernel.IsIrreducible Measure.count
        ((dom1Q1Kernel lam1 p1 p2).subtype
          ((dom1Q1Kernel lam1 p1 p2).measurableSet_communicatingClass initOneQueueState)) ∧
      ((dom1Q1Kernel lam1 p1 p2).subtype
        ((dom1Q1Kernel lam1 p1 p2).measurableSet_communicatingClass
          initOneQueueState)).IsAperiodic ∧
      IsProbabilityMeasure (dom1Q1StationaryMeasure lam1 p1 p2) ∧
      (dom1Q1Kernel lam1 p1 p2).Invariant (dom1Q1StationaryMeasure lam1 p1 p2) ∧
      HasSum (fun s : OneQueueState ↦
        dom1Q1StationaryWeight lam1 p1 p2 s * dom1Q2ServiceStep lam1 p1 p2 s)
        ((p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ))) := by
  let lam1 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by simp [lam1]; norm_num
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by simp [p1]; norm_num
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by simp [p2]; norm_num
  have hstab : (lam1 : ℝ) < (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
    simp [lam1, p1, p2]; norm_num
  refine ⟨lam1, p1, p2, hl1, hp1, hp2, hstab,
    isIrreducible_dom1Q1Kernel_communicatingClass lam1 p1 p2,
    isAperiodic_dom1Q1Kernel_communicatingClass hl1 hp1.1,
    isProbabilityMeasure_dom1Q1StationaryMeasure hl1 hp1.1 p1.2.2 p2.2.1 p2.2.2 hstab,
    invariant_dom1Q1Kernel hl1 hp1.1 hstab,
    hasSum_dom1Q1StationaryWeight_mul_dom1Q2ServiceStep hl1 hp1.1 p1.2.2 p2.2.1 p2.2.2 hstab⟩

end Papers.arxiv_1401_1513
