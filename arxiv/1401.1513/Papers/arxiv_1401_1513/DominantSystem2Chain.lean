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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Invariance

/-!
# Dominant Systems 2 and 3: Marginal `Q₂` Chain and Two-State Phase Chain

This module formalizes the decoupled marginal `Q₂` Markov chain in Dominant System 2
(Section III-B, Fig. 3) and the two-state phase Markov chains in Dominant System 3
(Section III-B, Eqs. (3)–(5), Fig. 5) of Seddik (2014), `arXiv:1401.1513v1`.

In Dominant System 2, queue `Q₁` transmits dummy packets whenever empty in the normal access
phase (`firstTx`), decoupling the marginal evolution of `Q₂` from `Q₁`'s backlog (`dom2Q2Kernel`).
In Dominant System 3, both queues transmit dummy packets whenever empty, collapsing the channel
phase evolution to a two-state Markov chain (`dom3PhaseKernel`) whose stationary distribution
determines the service rates `μ''₁` and `μ''₂` and inner stability rectangle.

## Main declarations

* `Papers.«arxiv-1401.1513».dom2Q2Kernel`, `dom2Q2Transition`, `Dom2State.toOneQueueState`,
  `map_toOneQueueState_dom2Kernel`, `isClosedSet_dom2Q2CommunicatingClass`,
  `isIrreducible_dom2Q2Kernel_communicatingClass`, `isAperiodic_dom2Q2Kernel_communicatingClass`:
  marginal `Q₂` Markov chain in Dominant System 2 (Fig. 3), projection from `dom2Kernel`, and
  closed communicating-class irreducibility and aperiodicity.
* `Papers.«arxiv-1401.1513».dom3PhaseKernel`, `dom3PhaseTransition`, `map_phase_dom3Kernel`,
  `isIrreducible_dom3PhaseKernel`, `isAperiodic_dom3PhaseKernel`, `period_dom3PhaseKernel_one_one`:
  two-state phase Markov chain in Dominant System 3 (Fig. 5), projection from `dom3Kernel`,
  irreducibility, aperiodicity, and period-2 boundary behavior.
* `Papers.«arxiv-1401.1513».dom3PiF`, `dom3PiR`, `dom3PhaseStationaryMeasure`,
  `invariant_dom3PhaseKernel`, `dom3ServiceRate1`, `dom3ServiceRate2`,
  `dom3_box_subset_dom1_inter_dom2`, `dom3_box_iff_dom1_inter_dom2`: stationary distribution
  (Eq. (3)), service rates (Eqs. (4)–(5)), and stability rectangle characterization.
* `Papers.«arxiv-1401.1513».exists_nontrivial_dom2Q2CommunicatingClass`,
  `exists_nontrivial_dom3PhaseKernel`: unconditional non-degenerate parameter witnesses.

## Source correspondence

In `paper.tex` (`arXiv:1401.1513v1`):
* Section III-B, Fig. 3: `dom2Q2SlotStep`, `dom2Q2Transition`, `dom2Q2Kernel`,
  `map_toOneQueueState_dom2Kernel`, `isClosedSet_dom2Q2CommunicatingClass`,
  `isIrreducible_dom2Q2Kernel_communicatingClass`, `isAperiodic_dom2Q2Kernel_communicatingClass`.
* Section III-B, Eqs. (3)–(5), Fig. 5: `dom3PhaseKernel`,
  `isIrreducible_dom3PhaseKernel`, `isAperiodic_dom3PhaseKernel`, `period_dom3PhaseKernel_one_one`,
  `dom3PiF`, `dom3PiR`, `invariant_dom3PhaseKernel`, `dom3ServiceRate1`, `dom3ServiceRate2`,
  `dom3_box_subset_dom1_inter_dom2`, `dom3_box_iff_dom1_inter_dom2`.
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal unitInterval

/-! ### 1. Marginal `Q₂` Markov chain in Dominant System 2 (Fig. 3) -/

/-- Three-Bernoulli slot innovation `(a₂, t₁, t₂)` driving `Q₂` in Dominant System 2. -/
abbrev Dom2Q2Innovation : Type := Bool × Bool × Bool

/-- Product probability weight of `(a₂, t₁, t₂)` in Dominant System 2. -/
def dom2Q2Weight (lam2 p1 p2 : ℝ) (a : Dom2Q2Innovation) : ℝ :=
  bernoulliWeight lam2 a.1 * bernoulliWeight p1 a.2.1 * bernoulliWeight p2 a.2.2

lemma dom2Q2Weight_def (lam2 p1 p2 : ℝ) (a : Dom2Q2Innovation) :
    dom2Q2Weight lam2 p1 p2 a =
      bernoulliWeight lam2 a.1 * bernoulliWeight p1 a.2.1 * bernoulliWeight p2 a.2.2 := rfl

theorem dom2Q2Weight_nonneg {lam2 p1 p2 : ℝ}
    (h2 : lam2 ∈ Set.Icc (0 : ℝ) 1) (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    (a : Dom2Q2Innovation) : 0 ≤ dom2Q2Weight lam2 p1 p2 a :=
  mul_nonneg (mul_nonneg (bernoulliWeight_nonneg h2 a.1)
    (bernoulliWeight_nonneg hp1 a.2.1)) (bernoulliWeight_nonneg hp2 a.2.2)

@[simp]
theorem sum_dom2Q2Weight (lam2 p1 p2 : ℝ) :
    ∑ a : Dom2Q2Innovation, dom2Q2Weight lam2 p1 p2 a = 1 := by
  simp_rw [dom2Q2Weight_def, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum,
    sum_bernoulliWeight, mul_one, ← Finset.sum_mul, sum_bernoulliWeight, one_mul]

lemma dom2Q2Weight_unitInterval_hyps (lam2 p1 p2 : unitInterval) :
    (∀ a : Dom2Q2Innovation, 0 ≤ dom2Q2Weight lam2 p1 p2 a) ∧
      ∑ a : Dom2Q2Innovation, dom2Q2Weight lam2 p1 p2 a = 1 :=
  ⟨dom2Q2Weight_nonneg lam2.2 p1.2 p2.2, sum_dom2Q2Weight _ _ _⟩

/-- One-slot deterministic update of `Q₂` in Dominant System 2 (`firstTx` = ON,
`retransmit` = OFF), matching Section III-B and Fig. 3. -/
def dom2Q2SlotStep (s : OneQueueState) (a : Dom2Q2Innovation) : OneQueueState :=
  let q2' := s.len + if a.1 then 1 else 0
  match s.phase with
  | .retransmit => ⟨q2', .firstTx⟩
  | .firstTx =>
    let tx2 := decide (0 < q2') && a.2.2
    match a.2.1, tx2 with
    | true, true => ⟨q2', .retransmit⟩
    | true, false => ⟨q2', .firstTx⟩
    | false, true => ⟨q2' - 1, .firstTx⟩
    | false, false => ⟨q2', .firstTx⟩

lemma dom2Q2SlotStep_def (s : OneQueueState) (a : Dom2Q2Innovation) :
    dom2Q2SlotStep s a =
      let q2' := s.len + if a.1 then 1 else 0
      match s.phase with
      | .retransmit => ⟨q2', .firstTx⟩
      | .firstTx =>
        let tx2 := decide (0 < q2') && a.2.2
        match a.2.1, tx2 with
        | true, true => ⟨q2', .retransmit⟩
        | true, false => ⟨q2', .firstTx⟩
        | false, true => ⟨q2' - 1, .firstTx⟩
        | false, false => ⟨q2', .firstTx⟩ := rfl

/-- Transition matrix of the marginal `Q₂` Markov chain in Dominant System 2 (Fig. 3). -/
noncomputable def dom2Q2Transition (lam2 p1 p2 : ℝ) : OneQueueState → OneQueueState → ℝ :=
  innovationTransition dom2Q2SlotStep (dom2Q2Weight lam2 p1 p2)

/-- Markov kernel of the marginal `Q₂` chain in Dominant System 2. -/
noncomputable def dom2Q2Kernel (lam2 p1 p2 : unitInterval) : Kernel OneQueueState OneQueueState :=
  innovationKernel dom2Q2SlotStep (dom2Q2Weight lam2 p1 p2)
    (dom2Q2Weight_unitInterval_hyps lam2 p1 p2)

lemma dom2Q2Transition_def (lam2 p1 p2 : ℝ) :
    dom2Q2Transition lam2 p1 p2 =
      innovationTransition dom2Q2SlotStep (dom2Q2Weight lam2 p1 p2) := rfl

lemma dom2Q2Kernel_def (lam2 p1 p2 : unitInterval) :
    dom2Q2Kernel lam2 p1 p2 =
      innovationKernel dom2Q2SlotStep (dom2Q2Weight lam2 p1 p2)
        (dom2Q2Weight_unitInterval_hyps lam2 p1 p2) := rfl

instance instIsMarkovKernelDom2Q2Kernel (lam2 p1 p2 : unitInterval) :
    IsMarkovKernel (dom2Q2Kernel lam2 p1 p2) := by
  rw [dom2Q2Kernel_def]; infer_instance

@[simp]
theorem dom2Q2Kernel_apply_singleton (lam2 p1 p2 : unitInterval) (s t : OneQueueState) :
    dom2Q2Kernel lam2 p1 p2 s {t} = ENNReal.ofReal (dom2Q2Transition lam2 p1 p2 s t) := by
  rw [dom2Q2Kernel_def, dom2Q2Transition_def, innovationKernel_apply_singleton]

@[simp]
theorem dom2Q2Kernel_real_singleton (lam2 p1 p2 : unitInterval) (s t : OneQueueState) :
    (dom2Q2Kernel lam2 p1 p2 s).real {t} = dom2Q2Transition lam2 p1 p2 s t := by
  rw [dom2Q2Kernel_def, dom2Q2Transition_def, innovationKernel_real_singleton]

/-- Closed-form transition probabilities from `0_ON` (`⟨0, .firstTx⟩`) in Fig. 3. -/
theorem dom2Q2Transition_zero_firstTx (lam2 p1 p2 : ℝ) (t : OneQueueState) :
    dom2Q2Transition lam2 p1 p2 ⟨0, .firstTx⟩ t =
      if t = ⟨0, .firstTx⟩ then (1 - lam2) + lam2 * (1 - p1) * p2
      else if t = ⟨1, .firstTx⟩ then lam2 * (1 - p2)
      else if t = ⟨1, .retransmit⟩ then lam2 * p1 * p2
      else 0 := by
  rw [dom2Q2Transition_def, innovationTransition_eq_sum_ite]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, dom2Q2SlotStep_def, dom2Q2Weight_def,
    bernoulliWeight_true, bernoulliWeight_false]
  rcases t with ⟨n, ph⟩; rcases n with _ | _ | n <;> cases ph <;> simp <;> ring

/-- Closed-form transition probabilities from `k_ON` (`⟨m + 1, .firstTx⟩`, `k ≥ 1`) in Fig. 3. -/
theorem dom2Q2Transition_succ_firstTx (lam2 p1 p2 : ℝ) (m : ℕ) (t : OneQueueState) :
    dom2Q2Transition lam2 p1 p2 ⟨m + 1, .firstTx⟩ t =
      if t = ⟨m, .firstTx⟩ then (1 - lam2) * (1 - p1) * p2
      else if t = ⟨m + 1, .firstTx⟩ then lam2 * p2 * (1 - p1) + (1 - lam2) * (1 - p2)
      else if t = ⟨m + 2, .firstTx⟩ then lam2 * (1 - p2)
      else if t = ⟨m + 1, .retransmit⟩ then (1 - lam2) * p1 * p2
      else if t = ⟨m + 2, .retransmit⟩ then lam2 * p1 * p2
      else 0 := by
  rw [dom2Q2Transition_def, innovationTransition_eq_sum_ite]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, dom2Q2SlotStep_def, dom2Q2Weight_def,
    bernoulliWeight_true, bernoulliWeight_false]
  rcases t with ⟨n, ph⟩
  cases ph
  · simp only [Nat.add_sub_cancel, show 0 < m + 1 by omega, show 0 < m + 1 + 1 by omega,
      decide_true, Bool.true_and, OneQueueState.mk.injEq, and_true, reduceCtorEq, and_false,
      ↓reduceIte]
    by_cases h0 : m = n
    · subst h0; split_ifs <;> first | omega | ring
    · by_cases h1 : m + 1 = n
      · subst h1; simp; ring
      · by_cases h2 : m + 1 + 1 = n
        · subst h2; split_ifs <;> first | omega | ring
        · simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]
  · simp only [Nat.add_sub_cancel, show 0 < m + 1 by omega, show 0 < m + 1 + 1 by omega,
      decide_true, Bool.true_and, OneQueueState.mk.injEq, and_true, reduceCtorEq, and_false,
      ↓reduceIte]
    by_cases h1 : m + 1 = n
    · subst h1; simp
    · by_cases h2 : m + 1 + 1 = n
      · subst h2; simp
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Closed-form transition probabilities from `k_OFF` (`⟨k, .retransmit⟩`) in Fig. 3. -/
theorem dom2Q2Transition_retransmit (lam2 p1 p2 : ℝ) (k : ℕ) (t : OneQueueState) :
    dom2Q2Transition lam2 p1 p2 ⟨k, .retransmit⟩ t =
      if t = ⟨k, .firstTx⟩ then 1 - lam2
      else if t = ⟨k + 1, .firstTx⟩ then lam2
      else 0 := by
  rw [dom2Q2Transition_def, innovationTransition_eq_sum_ite]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, dom2Q2SlotStep_def, dom2Q2Weight_def,
    bernoulliWeight_true, bernoulliWeight_false]
  rcases t with ⟨n, ph⟩
  cases ph
  · simp only [OneQueueState.mk.injEq, and_true, ↓reduceIte]
    by_cases h0 : k = n
    · subst h0; simp; ring
    · by_cases h1 : k + 1 = n
      · subst h1; simp; ring
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  · simp

/-- Project a Dominant System 2 state `(q₁, q₂, phase)` onto `(q₂, phase.toQueuePhase)`. -/
def Dom2State.toOneQueueState (s : Dom2State) : OneQueueState :=
  ⟨s.q2, s.phase.toQueuePhase⟩

lemma Dom2State.toOneQueueState_def (s : Dom2State) :
    s.toOneQueueState = ⟨s.q2, s.phase.toQueuePhase⟩ := rfl

theorem dom2SlotStep_toOneQueueState (s : Dom2State) (a : SlotInnovation) :
    (dom2SlotStep s a).toOneQueueState =
      dom2Q2SlotStep s.toOneQueueState (a.2.1, a.2.2.1, a.2.2.2) := by
  rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  simp only [Dom2State.toOneQueueState_def, dom2SlotStep_def, dom2Q2SlotStep_def]
  cases ph with
  | retransmitReal | retransmitDummy => rfl
  | firstTx =>
    have h0 : Dom2Phase.firstTx.toQueuePhase = .firstTx := rfl
    rw [h0]
    cases t1 <;> cases (decide (0 < q2 + if a2 then 1 else 0) && t2)
    · rfl
    · rfl
    · rfl
    · dsimp only; split_ifs <;> rfl

/-- Pushing `dom2Kernel` forward along `Dom2State.toOneQueueState` yields `dom2Q2Kernel`. -/
theorem map_toOneQueueState_dom2Kernel (lam1 lam2 p1 p2 : unitInterval) (s : Dom2State) :
    (dom2Kernel lam1 lam2 p1 p2 s).map Dom2State.toOneQueueState =
      dom2Q2Kernel lam2 p1 p2 s.toOneQueueState := by
  refine Measure.ext_of_singleton fun t ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton t),
    dom2Q2Kernel_apply_singleton, dom2Kernel_def, innovationKernel_def, Kernel.ofPMF_apply,
    PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  have hpre : Dom2State.toOneQueueState ⁻¹' {t} =
      {u : Dom2State | u.toOneQueueState = t} := rfl
  rw [hpre, ← tsum_subtype {u : Dom2State | u.toOneQueueState = t}]
  simp_rw [innovationPMF_apply]
  change (∑' u : {u : Dom2State | u.toOneQueueState = t},
      ENNReal.ofReal (dom2Transition lam1 lam2 p1 p2 s u.1)) = _
  have hnonneg (u : {u : Dom2State | u.toOneQueueState = t}) :
      0 ≤ dom2Transition lam1 lam2 p1 p2 s u.1 :=
    innovationTransition_nonneg (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 s u.1
  have hsum : HasSum (fun u : {u : Dom2State | u.toOneQueueState = t} ↦
      dom2Transition lam1 lam2 p1 p2 s u.1)
      (dom2Q2Transition lam2 p1 p2 s.toOneQueueState t) := by
    have h1 := hasSum_innovationTransition_mul dom2SlotStep (slotWeight lam1 lam2 p1 p2)
      (fun u : Dom2State ↦ ({t} : Set OneQueueState).indicator (fun _ ↦ (1 : ℝ))
        u.toOneQueueState) s
    have h2 : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        ({t} : Set OneQueueState).indicator (fun _ ↦ (1 : ℝ))
          (dom2SlotStep s a).toOneQueueState) =
        dom2Q2Transition lam2 p1 p2 s.toOneQueueState t := by
      simp_rw [dom2SlotStep_toOneQueueState, dom2Q2Transition_def, innovationTransition_apply,
        Fintype.sum_prod_type, slotWeight_def]
      rw [sum_comm]; refine sum_congr rfl fun a2 _ ↦ ?_
      rw [sum_comm]; refine sum_congr rfl fun t1 _ ↦ ?_
      rw [sum_comm]; refine sum_congr rfl fun t2 _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.sum_mul, sum_bernoulliWeight, one_mul, dom2Q2Weight_def]
      by_cases hm : t ∈ ({dom2Q2SlotStep s.toOneQueueState (a2, t1, t2)} : Set OneQueueState)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (Set.mem_singleton_iff.mpr
          (Set.mem_singleton_iff.mp hm).symm), mul_one, mul_assoc]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h ↦ hm
          (Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp h).symm))]; simp only [mul_zero]
    rw [h2] at h1
    refine ((hasSum_subtype_iff_of_support_subset fun u hu ↦ ?_).mpr h1).congr_fun fun u ↦ ?_
    · simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hu
      exact Set.mem_singleton_iff.mp (Set.indicator_apply_ne_zero.mp hu.2).1
    · have hu : u.1.toOneQueueState = t := u.2
      dsimp only [Function.comp_apply]
      rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hu), mul_one, dom2Transition_def]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq]

private lemma dom2Q2Kernel_reaches_of_transition_pos {lam2 p1 p2 : unitInterval}
    {s t : OneQueueState} (h : 0 < dom2Q2Transition lam2 p1 p2 s t) :
    (dom2Q2Kernel lam2 p1 p2).Reaches s t := by
  refine Kernel.reaches_of_pos ?_
  rw [dom2Q2Kernel_apply_singleton, ENNReal.ofReal_pos]
  exact h

/-- Every state of `dom2Q2Kernel` reaches `initOneQueueState = (0, firstTx)` whenever
`λ₂ ∈ (0, 1)`, `p₁ ∈ [0, 1)`, and `p₂ ∈ (0, 1]`. -/
theorem reaches_initOneQueueState_dom2Q2Kernel {lam2 p1 p2 : unitInterval}
    (hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hp1_lt : (p1 : ℝ) < 1) (hp2 : 0 < (p2 : ℝ))
    (s : OneQueueState) :
    (dom2Q2Kernel lam2 p1 p2).Reaches s initOneQueueState := by
  have h1l : 0 < 1 - (lam2 : ℝ) := sub_pos.mpr hl2.2
  have h1p1 : 0 < 1 - (p1 : ℝ) := sub_pos.mpr hp1_lt
  have hretrans (k : ℕ) :
      (dom2Q2Kernel lam2 p1 p2).Reaches ⟨k, .retransmit⟩ ⟨k, .firstTx⟩ := by
    refine dom2Q2Kernel_reaches_of_transition_pos ?_
    simpa [dom2Q2Transition_retransmit] using h1l
  have hfirst_dec (k : ℕ) :
      (dom2Q2Kernel lam2 p1 p2).Reaches ⟨k + 1, .firstTx⟩ ⟨k, .firstTx⟩ := by
    refine dom2Q2Kernel_reaches_of_transition_pos ?_
    rw [dom2Q2Transition_succ_firstTx]
    simp only [↓reduceIte]
    exact mul_pos (mul_pos h1l h1p1) hp2
  have hfirst_zero : ∀ k : ℕ,
      (dom2Q2Kernel lam2 p1 p2).Reaches ⟨k, .firstTx⟩ initOneQueueState := by
    intro k
    induction k with
    | zero => exact Kernel.Reaches.refl _
    | succ k ih => exact (hfirst_dec k).trans ih
  rcases s with ⟨k, ph⟩
  cases ph with
  | firstTx => exact hfirst_zero k
  | retransmit => exact (hretrans k).trans (hfirst_zero k)

/-- The communicating class of `initOneQueueState = (0, firstTx)` under `dom2Q2Kernel` is closed
whenever `λ₂ ∈ (0, 1)`, `p₁ ∈ [0, 1)`, and `p₂ ∈ (0, 1]`. -/
theorem isClosedSet_dom2Q2CommunicatingClass {lam2 p1 p2 : unitInterval}
    (hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hp1_lt : (p1 : ℝ) < 1) (hp2 : 0 < (p2 : ℝ)) :
    (dom2Q2Kernel lam2 p1 p2).IsClosedSet
      ((dom2Q2Kernel lam2 p1 p2).communicatingClass initOneQueueState) := by
  rw [Kernel.isClosedSet_communicatingClass_iff]
  intro y _
  exact reaches_initOneQueueState_dom2Q2Kernel hl2 hp1_lt hp2 y

/-- The restriction of `dom2Q2Kernel` to `communicatingClass initOneQueueState` is a Markov
kernel whenever `λ₂ ∈ (0, 1)`, `p₁ ∈ [0, 1)`, and `p₂ ∈ (0, 1]`. -/
theorem isMarkovKernel_dom2Q2CommunicatingClass {lam2 p1 p2 : unitInterval}
    (hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hp1_lt : (p1 : ℝ) < 1) (hp2 : 0 < (p2 : ℝ)) :
    IsMarkovKernel ((dom2Q2Kernel lam2 p1 p2).subtype
      ((dom2Q2Kernel lam2 p1 p2).measurableSet_communicatingClass initOneQueueState)) :=
  (Kernel.isMarkovKernel_subtype_communicatingClass_iff initOneQueueState).mpr
    fun y _ ↦ reaches_initOneQueueState_dom2Q2Kernel hl2 hp1_lt hp2 y

/-- The restricted `dom2Q2Kernel` on `communicatingClass initOneQueueState` is irreducible. -/
theorem isIrreducible_dom2Q2Kernel_communicatingClass (lam2 p1 p2 : unitInterval) :
    Kernel.IsIrreducible Measure.count
      ((dom2Q2Kernel lam2 p1 p2).subtype
        ((dom2Q2Kernel lam2 p1 p2).measurableSet_communicatingClass initOneQueueState)) :=
  Kernel.isIrreducible_subtype_communicatingClass initOneQueueState

/-- `initOneQueueState` has a strictly positive self-transition probability (at least `1 - λ₂`)
under `dom2Q2Kernel` whenever `λ₂ ∈ (0, 1)`. -/
theorem dom2Q2Kernel_initOneQueueState_self_pos {lam2 p1 p2 : unitInterval}
    (hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    0 < dom2Q2Kernel lam2 p1 p2 initOneQueueState {initOneQueueState} := by
  rw [initOneQueueState_def, dom2Q2Kernel_apply_singleton, ENNReal.ofReal_pos,
    dom2Q2Transition_zero_firstTx]
  simp only [↓reduceIte]
  have h1 : 0 < 1 - (lam2 : ℝ) := sub_pos.mpr hl2.2
  have h2 : 0 ≤ (lam2 : ℝ) * (1 - (p1 : ℝ)) * (p2 : ℝ) :=
    mul_nonneg (mul_nonneg hl2.1.le (sub_nonneg.mpr p1.2.2)) p2.2.1
  linarith

/-- The restricted `dom2Q2Kernel` on `communicatingClass initOneQueueState` is aperiodic whenever
`λ₂ ∈ (0, 1)`, `p₁ ∈ [0, 1)`, and `p₂ ∈ (0, 1]`. -/
theorem isAperiodic_dom2Q2Kernel_communicatingClass {lam2 p1 p2 : unitInterval}
    (hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hp1_lt : (p1 : ℝ) < 1) (hp2 : 0 < (p2 : ℝ)) :
    ((dom2Q2Kernel lam2 p1 p2).subtype
      ((dom2Q2Kernel lam2 p1 p2).measurableSet_communicatingClass
        initOneQueueState)).IsAperiodic := by
  have := isIrreducible_dom2Q2Kernel_communicatingClass lam2 p1 p2
  rw [Kernel.isAperiodic_iff_period_eq_one
    ⟨initOneQueueState, (Kernel.mem_communicatingClass_iff _ _).mpr
      (Kernel.Communicates.refl _)⟩]
  rw [Kernel.period_subtype _ (isClosedSet_dom2Q2CommunicatingClass hl2 hp1_lt hp2)]
  exact Kernel.period_eq_one_of_pos_apply (dom2Q2Kernel_initOneQueueState_self_pos hl2)

/-! ### 2. Dominant System 3 two-state Markov chains (Eqs. (3)–(5), Fig. 5) -/

/-- One-slot phase transition map for Dominant System 3 (`firstTx` = $F$/ON,
`retransmit` = $R$/OFF), where both queues always transmit dummy packets when empty. -/
def dom3PhaseStep (ph : QueuePhase) (a : Bool × Bool) : QueuePhase :=
  match ph with
  | .retransmit => .firstTx
  | .firstTx => if a.1 && a.2 then .retransmit else .firstTx

lemma dom3PhaseStep_def (ph : QueuePhase) (a : Bool × Bool) :
    dom3PhaseStep ph a =
      match ph with
      | .retransmit => .firstTx
      | .firstTx => if a.1 && a.2 then .retransmit else .firstTx := rfl

/-- Product probability weight of transmission attempts `(t₁, t₂)` in Dominant System 3. -/
def dom3PhaseWeight (p1 p2 : ℝ) (a : Bool × Bool) : ℝ :=
  bernoulliWeight p1 a.1 * bernoulliWeight p2 a.2

lemma dom3PhaseWeight_def (p1 p2 : ℝ) (a : Bool × Bool) :
    dom3PhaseWeight p1 p2 a = bernoulliWeight p1 a.1 * bernoulliWeight p2 a.2 := rfl

theorem dom3PhaseWeight_nonneg {p1 p2 : ℝ}
    (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1) (a : Bool × Bool) :
    0 ≤ dom3PhaseWeight p1 p2 a :=
  mul_nonneg (bernoulliWeight_nonneg hp1 a.1) (bernoulliWeight_nonneg hp2 a.2)

@[simp]
theorem sum_dom3PhaseWeight (p1 p2 : ℝ) :
    ∑ a : Bool × Bool, dom3PhaseWeight p1 p2 a = 1 := by
  simp_rw [dom3PhaseWeight_def, Fintype.sum_prod_type, ← Finset.mul_sum,
    sum_bernoulliWeight, mul_one, sum_bernoulliWeight]

lemma dom3PhaseWeight_unitInterval_hyps (p1 p2 : unitInterval) :
    (∀ a : Bool × Bool, 0 ≤ dom3PhaseWeight p1 p2 a) ∧
      ∑ a : Bool × Bool, dom3PhaseWeight p1 p2 a = 1 :=
  ⟨dom3PhaseWeight_nonneg p1.2 p2.2, sum_dom3PhaseWeight _ _⟩

/-- Transition matrix of the two-state phase Markov chain in Dominant System 3 (Fig. 5). -/
noncomputable def dom3PhaseTransition (p1 p2 : ℝ) : QueuePhase → QueuePhase → ℝ :=
  innovationTransition dom3PhaseStep (dom3PhaseWeight p1 p2)

/-- Definitional equation for `dom3PhaseTransition`. -/
lemma dom3PhaseTransition_def (p1 p2 : ℝ) :
    dom3PhaseTransition p1 p2 = innovationTransition dom3PhaseStep (dom3PhaseWeight p1 p2) := rfl

/-- Two-state Markov kernel for Dominant System 3 (`firstTx` = $F$/ON, `retransmit` = $R$/OFF). -/
noncomputable def dom3PhaseKernel (p1 p2 : unitInterval) : Kernel QueuePhase QueuePhase :=
  innovationKernel dom3PhaseStep (dom3PhaseWeight p1 p2)
    (dom3PhaseWeight_unitInterval_hyps p1 p2)

/-- Definitional equation for `dom3PhaseKernel`. -/
lemma dom3PhaseKernel_def (p1 p2 : unitInterval) :
    dom3PhaseKernel p1 p2 =
      innovationKernel dom3PhaseStep (dom3PhaseWeight p1 p2)
        (dom3PhaseWeight_unitInterval_hyps p1 p2) := rfl

instance instIsMarkovKernelDom3PhaseKernel (p1 p2 : unitInterval) :
    IsMarkovKernel (dom3PhaseKernel p1 p2) := by
  rw [dom3PhaseKernel_def]; infer_instance

@[simp]
theorem dom3PhaseKernel_apply_singleton (p1 p2 : unitInterval) (x y : QueuePhase) :
    dom3PhaseKernel p1 p2 x {y} = ENNReal.ofReal (dom3PhaseTransition p1 p2 x y) := by
  rw [dom3PhaseKernel_def, dom3PhaseTransition_def, innovationKernel_apply_singleton]

@[simp]
theorem dom3PhaseTransition_firstTx_retransmit (p1 p2 : ℝ) :
    dom3PhaseTransition p1 p2 .firstTx .retransmit = p1 * p2 := by
  rw [dom3PhaseTransition, innovationTransition_eq_sum_ite]
  simp [Fintype.sum_prod_type, dom3PhaseStep_def, dom3PhaseWeight_def]

@[simp]
theorem dom3PhaseTransition_firstTx_firstTx (p1 p2 : ℝ) :
    dom3PhaseTransition p1 p2 .firstTx .firstTx = 1 - p1 * p2 := by
  rw [dom3PhaseTransition, innovationTransition_eq_sum_ite]
  simp [Fintype.sum_prod_type, dom3PhaseStep_def, dom3PhaseWeight_def]; ring

@[simp]
theorem dom3PhaseTransition_retransmit_firstTx (p1 p2 : ℝ) :
    dom3PhaseTransition p1 p2 .retransmit .firstTx = 1 := by
  rw [dom3PhaseTransition, innovationTransition_eq_sum_ite]
  simp [Fintype.sum_prod_type, dom3PhaseStep_def, dom3PhaseWeight_def]; ring

@[simp]
theorem dom3PhaseTransition_retransmit_retransmit (p1 p2 : ℝ) :
    dom3PhaseTransition p1 p2 .retransmit .retransmit = 0 := by
  rw [dom3PhaseTransition, innovationTransition_eq_sum_ite]
  simp [dom3PhaseStep_def]

/-- Projecting `dom3Kernel` onto `TwoQueueState.phase` yields the two-state `dom3PhaseKernel`. -/
theorem map_phase_dom3Kernel (lam1 lam2 p1 p2 : unitInterval) (s : TwoQueueState) :
    (dom3Kernel lam1 lam2 p1 p2 s).map TwoQueueState.phase = dom3PhaseKernel p1 p2 s.phase := by
  refine Measure.ext_of_singleton fun ph ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ph),
    dom3PhaseKernel_apply_singleton, dom3Kernel_def, innovationKernel_def, Kernel.ofPMF_apply,
    PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  have hpre : TwoQueueState.phase ⁻¹' {ph} = {u : TwoQueueState | u.phase = ph} := rfl
  rw [hpre, ← tsum_subtype {u : TwoQueueState | u.phase = ph}]
  simp_rw [innovationPMF_apply]
  change (∑' u : {u : TwoQueueState | u.phase = ph},
      ENNReal.ofReal (dom3Transition lam1 lam2 p1 p2 s u.1)) = _
  have hnonneg (u : {u : TwoQueueState | u.phase = ph}) :
      0 ≤ dom3Transition lam1 lam2 p1 p2 s u.1 :=
    innovationTransition_nonneg (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 s u.1
  have hsum : HasSum (fun u : {u : TwoQueueState | u.phase = ph} ↦
      dom3Transition lam1 lam2 p1 p2 s u.1) (dom3PhaseTransition p1 p2 s.phase ph) := by
    have h1 := hasSum_innovationTransition_mul dom3SlotStep (slotWeight lam1 lam2 p1 p2)
      (fun u : TwoQueueState ↦ ({ph} : Set QueuePhase).indicator (fun _ ↦ (1 : ℝ)) u.phase) s
    have hstep (a : SlotInnovation) : (dom3SlotStep s a).phase =
        dom3PhaseStep s.phase (a.2.2.1, a.2.2.2) := by
      rcases s with ⟨q1, q2, sph⟩; rcases a with ⟨a1, a2, t1, t2⟩
      simp only [dom3SlotStep_def, dom3PhaseStep_def]
      cases sph with
      | retransmit => rfl
      | firstTx => cases t1 <;> cases t2 <;> rfl
    have h2 : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        ({ph} : Set QueuePhase).indicator (fun _ ↦ (1 : ℝ)) (dom3SlotStep s a).phase) =
        dom3PhaseTransition p1 p2 s.phase ph := by
      simp only [hstep, dom3PhaseTransition, innovationTransition_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, slotWeight_def, dom3PhaseWeight_def, dom3PhaseStep_def,
        bernoulliWeight_true, bernoulliWeight_false]
      cases ph <;> cases s.phase <;> simp <;> ring
    rw [h2] at h1
    refine ((hasSum_subtype_iff_of_support_subset fun u hu ↦ ?_).mpr h1).congr_fun fun u ↦ ?_
    · simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hu
      exact Set.mem_singleton_iff.mp (Set.indicator_apply_ne_zero.mp hu.2).1
    · have hu : u.1.phase = ph := u.2
      dsimp only [Function.comp_apply]
      rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hu), mul_one, dom3Transition_def]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq]

/-- For `0 < p₁, p₂`, the two-state phase Markov kernel `dom3PhaseKernel p1 p2` is irreducible
with respect to counting measure on `QueuePhase`. -/
theorem isIrreducible_dom3PhaseKernel {p1 p2 : unitInterval}
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    Kernel.IsIrreducible Measure.count (dom3PhaseKernel p1 p2) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hfr : (dom3PhaseKernel p1 p2).Reaches .firstTx .retransmit := by
    refine Kernel.reaches_of_pos ?_
    rw [dom3PhaseKernel_apply_singleton, ENNReal.ofReal_pos,
      dom3PhaseTransition_firstTx_retransmit]
    exact mul_pos hp1 hp2
  have hrf : (dom3PhaseKernel p1 p2).Reaches .retransmit .firstTx := by
    refine Kernel.reaches_of_pos ?_
    rw [dom3PhaseKernel_apply_singleton, ENNReal.ofReal_pos,
      dom3PhaseTransition_retransmit_firstTx]
    exact one_pos
  intro x y
  cases x <;> cases y
  · exact Kernel.Reaches.refl _
  · exact hfr
  · exact hrf
  · exact Kernel.Reaches.refl _

/-- For `0 < p₁, p₂` and `p₁ * p₂ < 1`, `dom3PhaseKernel p1 p2` is aperiodic because `firstTx` has
strictly positive self-transition probability `1 - p₁ * p₂ > 0`. -/
theorem isAperiodic_dom3PhaseKernel {p1 p2 : unitInterval}
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) (hprod : (p1 : ℝ) * (p2 : ℝ) < 1) :
    (dom3PhaseKernel p1 p2).IsAperiodic := by
  have := isIrreducible_dom3PhaseKernel hp1 hp2
  rw [Kernel.isAperiodic_iff_period_eq_one .firstTx]
  refine Kernel.period_eq_one_of_pos_apply ?_
  rw [dom3PhaseKernel_apply_singleton, ENNReal.ofReal_pos, dom3PhaseTransition_firstTx_firstTx]
  exact sub_pos.mpr hprod

/-- Sharpness of `p₁ * p₂ < 1`: at `(p₁, p₂) = (1, 1)`, `dom3PhaseKernel 1 1` deterministically
alternates between `firstTx` and `retransmit`, so its period at `firstTx` is `2`. -/
theorem period_dom3PhaseKernel_one_one :
    (dom3PhaseKernel 1 1).period .firstTx = 2 := by
  let swap : QueuePhase → QueuePhase := fun
    | .firstTx => .retransmit
    | .retransmit => .firstTx
  have hdet : dom3PhaseKernel 1 1 = Kernel.deterministic swap Measurable.of_discrete := by
    refine Kernel.ext fun x ↦ Measure.ext_of_singleton fun y ↦ ?_
    rw [dom3PhaseKernel_apply_singleton, Kernel.deterministic_apply' Measurable.of_discrete x
      (measurableSet_singleton y)]
    cases x <;> cases y <;> simp [swap]
  rw [hdet, Kernel.period_deterministic]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine Function.minimalPeriod_eq_prime ?_ ?_
  · simp [Function.IsPeriodicPt, Function.IsFixedPt, swap]
  · simp [Function.IsFixedPt, swap]

/-- At `(p₁, p₂) = (1, 1)`, `dom3PhaseKernel 1 1` is irreducible yet not aperiodic. -/
theorem not_isAperiodic_dom3PhaseKernel_one_one :
    ¬ (dom3PhaseKernel 1 1).IsAperiodic := by
  intro h
  have hp := (Kernel.isAperiodic_iff.mp h) .firstTx
  rw [period_dom3PhaseKernel_one_one] at hp
  omega

/-- Steady-state probability $\pi_F = \pi_{\mathrm{ON}} = \frac{1}{1 + p_1 p_2}$ in Dominant
System 3 (Eq. (3), `paper.tex` line 155). -/
noncomputable def dom3PiF (p1 p2 : ℝ) : ℝ := 1 / (1 + p1 * p2)

/-- Steady-state probability $\pi_R = \pi_{\mathrm{OFF}} = \frac{p_1 p_2}{1 + p_1 p_2}$ in
Dominant System 3 (Eq. (3), `paper.tex` line 156). -/
noncomputable def dom3PiR (p1 p2 : ℝ) : ℝ := p1 * p2 / (1 + p1 * p2)

lemma dom3PiF_def (p1 p2 : ℝ) : dom3PiF p1 p2 = 1 / (1 + p1 * p2) := rfl
lemma dom3PiR_def (p1 p2 : ℝ) : dom3PiR p1 p2 = p1 * p2 / (1 + p1 * p2) := rfl

theorem dom3PiF_add_dom3PiR {p1 p2 : ℝ} (h : 1 + p1 * p2 ≠ 0) :
    dom3PiF p1 p2 + dom3PiR p1 p2 = 1 := by
  dsimp only [dom3PiF, dom3PiR]; field_simp [h]

/-- Stationary distribution weight on `QueuePhase` for Dominant System 3. -/
noncomputable def dom3PhaseStationary (p1 p2 : ℝ) : QueuePhase → ℝ
  | .firstTx => dom3PiF p1 p2
  | .retransmit => dom3PiR p1 p2

private lemma hasSum_queuePhase {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : QueuePhase → α) : HasSum f (f .firstTx + f .retransmit) := by
  let e : Bool ≃ QueuePhase :=
    ⟨fun | false => .firstTx | true => .retransmit,
     fun | .firstTx => false | .retransmit => true,
     fun | false => rfl | true => rfl, fun | .firstTx => rfl | .retransmit => rfl⟩
  rw [← e.hasSum_iff]
  simpa [e, Fintype.sum_bool, add_comm] using hasSum_fintype (f ∘ e)

/-- Stationary `PMF QueuePhase` of `dom3PhaseKernel` for `p₁, p₂ ∈ [0, 1]`. -/
noncomputable def dom3PhaseStationaryPMF (p1 p2 : unitInterval) : PMF QueuePhase :=
  ⟨fun ph ↦ ENNReal.ofReal (dom3PhaseStationary p1 p2 ph),
    CompleteLattice.summable.hasSum_iff.mpr (by
      have hp1 : 0 ≤ (p1 : ℝ) := p1.2.1; have hp2 : 0 ≤ (p2 : ℝ) := p2.2.1
      have hpos : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by positivity
      have hnn1 : 0 ≤ dom3PiF p1 p2 := by dsimp only [dom3PiF]; positivity
      have hnn2 : 0 ≤ dom3PiR p1 p2 := by dsimp only [dom3PiR]; positivity
      rw [(hasSum_queuePhase _).tsum_eq]
      dsimp only [dom3PhaseStationary]
      rw [← ENNReal.ofReal_add hnn1 hnn2, dom3PiF_add_dom3PiR hpos.ne', ENNReal.ofReal_one])⟩

/-- Stationary `Measure QueuePhase` of `dom3PhaseKernel`. -/
noncomputable def dom3PhaseStationaryMeasure (p1 p2 : unitInterval) : Measure QueuePhase :=
  (dom3PhaseStationaryPMF p1 p2).toMeasure

/-- Stationarity (`Kernel.Invariant`) of `dom3PhaseStationaryMeasure` under `dom3PhaseKernel`. -/
theorem invariant_dom3PhaseKernel (p1 p2 : unitInterval) :
    (dom3PhaseKernel p1 p2).Invariant (dom3PhaseStationaryMeasure p1 p2) := by
  rw [dom3PhaseKernel_def, innovationKernel_def, dom3PhaseStationaryMeasure,
    Kernel.invariant_ofPMF_toMeasure_iff]
  intro ph
  have hp1 : 0 ≤ (p1 : ℝ) := p1.2.1; have hp2 : 0 ≤ (p2 : ℝ) := p2.2.1
  have hpos : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by positivity
  rw [(hasSum_queuePhase _).tsum_eq]
  change ENNReal.ofReal (dom3PiF p1 p2) *
        ENNReal.ofReal (dom3PhaseTransition p1 p2 .firstTx ph) +
      ENNReal.ofReal (dom3PiR p1 p2) *
        ENNReal.ofReal (dom3PhaseTransition p1 p2 .retransmit ph) =
    ENNReal.ofReal (dom3PhaseStationary p1 p2 ph)
  have hnn1 : 0 ≤ dom3PiF p1 p2 := by dsimp only [dom3PiF]; positivity
  have hnn2 : 0 ≤ dom3PiR p1 p2 := by dsimp only [dom3PiR]; positivity
  have htr (x y : QueuePhase) : 0 ≤ dom3PhaseTransition p1 p2 x y :=
    innovationTransition_nonneg (dom3PhaseWeight_unitInterval_hyps p1 p2).1 x y
  rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2,
    ← ENNReal.ofReal_add (mul_nonneg hnn1 (htr .firstTx ph))
      (mul_nonneg hnn2 (htr .retransmit ph))]
  congr 1
  cases ph with
  | firstTx =>
    simp only [dom3PhaseTransition_firstTx_firstTx, dom3PhaseTransition_retransmit_firstTx,
      dom3PhaseStationary, dom3PiF_def, dom3PiR_def]
    field_simp [hpos.ne']; ring
  | retransmit =>
    simp only [dom3PhaseTransition_firstTx_retransmit, dom3PhaseTransition_retransmit_retransmit,
      dom3PhaseStationary, dom3PiF_def, dom3PiR_def]
    field_simp [hpos.ne']; ring

/-- Stationary service rate $\mu''_1 = p_1 (1 - p_2) \pi_F + \pi_R = \frac{p_1}{1 + p_1 p_2}$ of
`Q₁` in Dominant System 3 (Eq. (4), `paper.tex` line 170). -/
noncomputable def dom3ServiceRate1 (p1 p2 : ℝ) : ℝ :=
  p1 * (1 - p2) * dom3PiF p1 p2 + dom3PiR p1 p2

lemma dom3ServiceRate1_def (p1 p2 : ℝ) :
    dom3ServiceRate1 p1 p2 = p1 * (1 - p2) * dom3PiF p1 p2 + dom3PiR p1 p2 := rfl

theorem dom3ServiceRate1_eq {p1 p2 : ℝ} (h : 1 + p1 * p2 ≠ 0) :
    dom3ServiceRate1 p1 p2 = p1 / (1 + p1 * p2) := by
  dsimp only [dom3ServiceRate1, dom3PiF, dom3PiR]; field_simp [h]; ring

/-- Stationary service rate $\mu''_2 = p_2 (1 - p_1) \pi_{\mathrm{ON}} + 0 \cdot
\pi_{\mathrm{OFF}} = \frac{p_2 (1 - p_1)}{1 + p_1 p_2}$ of `Q₂` in Dominant System 3 (Eq. (5),
`paper.tex` line 178). -/
noncomputable def dom3ServiceRate2 (p1 p2 : ℝ) : ℝ :=
  p2 * (1 - p1) * dom3PiF p1 p2 + 0 * dom3PiR p1 p2

lemma dom3ServiceRate2_def (p1 p2 : ℝ) :
    dom3ServiceRate2 p1 p2 = p2 * (1 - p1) * dom3PiF p1 p2 + 0 * dom3PiR p1 p2 := rfl

theorem dom3ServiceRate2_eq (p1 p2 : ℝ) :
    dom3ServiceRate2 p1 p2 = p2 * (1 - p1) / (1 + p1 * p2) := by
  dsimp only [dom3ServiceRate2, dom3PiF]; ring

/-- **Geometric inclusion (Section III-B, `paper.tex:152`)**: the Dominant System 3 stability
rectangle $\{\lambda_1 < \mu''_1,\ \lambda_2 < \mu''_2\}$ is contained in the intersection of
the Lemma 3.1 and Lemma 3.2 stability regions (`dom1StableParams` and `dom2StableParams`). -/
theorem dom3_box_subset_dom1_inter_dom2 {p1 p2 lam1 lam2 : ℝ}
    (hp1_0 : 0 ≤ p1) (hp1_1 : p1 < 1) (hp2_0 : 0 ≤ p2)
    (h1 : lam1 < dom3ServiceRate1 p1 p2) (h2 : lam2 < dom3ServiceRate2 p1 p2) :
    dom1StableParams p1 p2 lam1 lam2 ∧ dom2StableParams p1 p2 lam1 lam2 := by
  have h1p1p2 : 0 < 1 + p1 * p2 := by positivity
  have h1p1 : 0 < 1 - p1 := sub_pos.mpr hp1_1
  rw [dom3ServiceRate1_eq h1p1p2.ne'] at h1
  rw [dom3ServiceRate2_eq] at h2
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
  · have hmul := (lt_div_iff₀ h1p1p2).mp h1
    have hmul2 := (lt_div_iff₀ h1p1p2).mp h2
    have hdiff : 0 < p2 * (1 - lam1 - lam1 * p2) - lam2 := by
      have : p2 * (1 - lam1 - lam1 * p2) * (1 + p1 * p2) - lam2 * (1 + p1 * p2) =
          (p2 * (1 - p1) - lam2 * (1 + p1 * p2)) +
            p2 * (1 + p2) * (p1 - lam1 * (1 + p1 * p2)) := by ring
      have ht1 : 0 < p2 * (1 - p1) - lam2 * (1 + p1 * p2) := sub_pos.mpr hmul2
      have ht2 : 0 ≤ p2 * (1 + p2) * (p1 - lam1 * (1 + p1 * p2)) := by
        have : 0 < p1 - lam1 * (1 + p1 * p2) := sub_pos.mpr hmul; positivity
      exact pos_of_mul_pos_left (by linarith) h1p1p2.le
    linarith
  · have hmul := (lt_div_iff₀ h1p1p2).mp h1
    have hmul2 := (lt_div_iff₀ h1p1p2).mp h2
    rw [lt_div_iff₀ h1p1]
    have hdiff : 0 < p1 * (1 - p1 - lam2 * p1) - lam1 * (1 - p1) := by
      have : (p1 * (1 - p1 - lam2 * p1) - lam1 * (1 - p1)) * (1 + p1 * p2) =
          (1 - p1) * (p1 - lam1 * (1 + p1 * p2)) +
            p1 ^ 2 * (p2 * (1 - p1) - lam2 * (1 + p1 * p2)) := by ring
      have ht1 : 0 < (1 - p1) * (p1 - lam1 * (1 + p1 * p2)) :=
        mul_pos h1p1 (sub_pos.mpr hmul)
      have ht2 : 0 ≤ p1 ^ 2 * (p2 * (1 - p1) - lam2 * (1 + p1 * p2)) := by
        have : 0 < p2 * (1 - p1) - lam2 * (1 + p1 * p2) := sub_pos.mpr hmul2; positivity
      exact pos_of_mul_pos_left (by linarith) h1p1p2.le
    linarith

/-- **Exact rectangle characterization (Section III-B, `paper.tex:152`)**: for `0 ≤ p₁ < 1`
and `0 ≤ p₂`, the Dominant System 3 stability rectangle
$\{\lambda_1 < \mu''_1,\ \lambda_2 < \mu''_2\}$ coincides exactly with the intersection of the
Lemma 3.1 and Lemma 3.2 stability regions (`dom1StableParams` and `dom2StableParams`). -/
theorem dom3_box_iff_dom1_inter_dom2 {p1 p2 lam1 lam2 : ℝ}
    (hp1_0 : 0 ≤ p1) (hp1_1 : p1 < 1) (hp2_0 : 0 ≤ p2) :
    (lam1 < dom3ServiceRate1 p1 p2 ∧ lam2 < dom3ServiceRate2 p1 p2) ↔
      dom1StableParams p1 p2 lam1 lam2 ∧ dom2StableParams p1 p2 lam1 lam2 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ dom3_box_subset_dom1_inter_dom2 hp1_0 hp1_1 hp2_0 h1 h2, ?_⟩
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  have hpos : 0 < 1 + p1 * p2 := by positivity
  rw [dom3ServiceRate1_eq hpos.ne', dom3ServiceRate2_eq]
  exact ⟨h1, h2⟩

/-! ### 3. Unconditional non-degenerate witnesses -/

/-- Unconditional non-degenerate witness at `(λ₂, p₁, p₂) = (1/4, 1/2, 1/2)` showing that
`communicatingClass initOneQueueState` under `dom2Q2Kernel` is closed, irreducible, aperiodic,
and contains a non-initial state `⟨1, .firstTx⟩`. -/
theorem exists_nontrivial_dom2Q2CommunicatingClass :
    ∃ lam2 p1 p2 : unitInterval,
      (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (dom2Q2Kernel lam2 p1 p2).IsClosedSet
        ((dom2Q2Kernel lam2 p1 p2).communicatingClass initOneQueueState) ∧
      Kernel.IsIrreducible Measure.count
        ((dom2Q2Kernel lam2 p1 p2).subtype
          ((dom2Q2Kernel lam2 p1 p2).measurableSet_communicatingClass initOneQueueState)) ∧
      ((dom2Q2Kernel lam2 p1 p2).subtype
        ((dom2Q2Kernel lam2 p1 p2).measurableSet_communicatingClass
          initOneQueueState)).IsAperiodic ∧
      ∃ s : OneQueueState, s ≠ initOneQueueState ∧
        s ∈ (dom2Q2Kernel lam2 p1 p2).communicatingClass initOneQueueState := by
  let lam2 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p2], by norm_num [p2]⟩
  have hstep : (dom2Q2Kernel lam2 p1 p2).Reaches initOneQueueState ⟨1, .firstTx⟩ := by
    refine dom2Q2Kernel_reaches_of_transition_pos ?_
    rw [initOneQueueState_def, dom2Q2Transition_zero_firstTx]
    simp [lam2, p2]; norm_num
  refine ⟨lam2, p1, p2, hl2, hp1, hp2,
    isClosedSet_dom2Q2CommunicatingClass hl2 hp1.2 hp2.1,
    isIrreducible_dom2Q2Kernel_communicatingClass lam2 p1 p2,
    isAperiodic_dom2Q2Kernel_communicatingClass hl2 hp1.2 hp2.1,
    ⟨1, .firstTx⟩, by decide, ?_⟩
  rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
  exact ⟨hstep, reaches_initOneQueueState_dom2Q2Kernel hl2 hp1.2 hp2.1 ⟨1, .firstTx⟩⟩

/-- Unconditional non-degenerate witness at `(p₁, p₂) = (1/2, 1/2)` and `(λ₁, λ₂) = (1/5, 1/10)`
showing joint satisfiability of `dom3PhaseKernel` irreducibility, aperiodicity, stationary
invariance, `dom3ServiceRate1`, `dom3ServiceRate2`, and `dom3_box_iff_dom1_inter_dom2`. -/
theorem exists_nontrivial_dom3PhaseKernel :
    ∃ p1 p2 : unitInterval, ∃ lam1 lam2 : ℝ,
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      lam1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      lam2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      Kernel.IsIrreducible Measure.count (dom3PhaseKernel p1 p2) ∧
      (dom3PhaseKernel p1 p2).IsAperiodic ∧
      IsProbabilityMeasure (dom3PhaseStationaryMeasure p1 p2) ∧
      (dom3PhaseKernel p1 p2).Invariant (dom3PhaseStationaryMeasure p1 p2) ∧
      lam1 < dom3ServiceRate1 p1 p2 ∧
      lam2 < dom3ServiceRate2 p1 p2 ∧
      dom1StableParams p1 p2 lam1 lam2 ∧
      dom2StableParams p1 p2 lam1 lam2 := by
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p2], by norm_num [p2]⟩
  have hprod : (p1 : ℝ) * (p2 : ℝ) < 1 := by norm_num [p1, p2]
  have hpos : (1 : ℝ) + (p1 : ℝ) * (p2 : ℝ) ≠ 0 := by norm_num [p1, p2]
  have hr1 : (1 / 5 : ℝ) < dom3ServiceRate1 p1 p2 := by
    rw [dom3ServiceRate1_eq hpos]; norm_num [p1, p2]
  have hr2 : (1 / 10 : ℝ) < dom3ServiceRate2 p1 p2 := by
    rw [dom3ServiceRate2_eq]; norm_num [p1, p2]
  have hbox := (dom3_box_iff_dom1_inter_dom2 p1.2.1 hp1.2 p2.2.1).mp ⟨hr1, hr2⟩
  refine ⟨p1, p2, 1 / 5, 1 / 10, hp1, hp2, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    isIrreducible_dom3PhaseKernel hp1.1 hp2.1,
    isAperiodic_dom3PhaseKernel hp1.1 hp2.1 hprod,
    PMF.toMeasure.isProbabilityMeasure _,
    invariant_dom3PhaseKernel p1 p2,
    hr1, hr2, hbox.1, hbox.2⟩

end Papers.arxiv_1401_1513
