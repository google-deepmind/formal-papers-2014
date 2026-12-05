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

public import PaperLib.Probability.Queueing.SlottedBernoulli
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.MarkovChain.ClosedClass
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Tactic.NormNum

/-!
# Two-Queue Random Access System Model with Feedback Priority

This module formalizes the discrete-time slotted multiple-access system model of Section II
and the stability region predicates of Section III of Seddik (2014), `arXiv:1401.1513v1`.

Two packet queues `Q₁` and `Q₂` with infinite buffers share a slotted collision channel under
independent Bernoulli arrivals (`λ₁, λ₂ ∈ (0, 1)`) occurring at the start of each slot, random
access probabilities `p₁, p₂ ∈ [0, 1]`, and single-slot collision feedback where `Q₁` retransmits
with probability `1` while `Q₂` backs off.

## Main declarations

* `Papers.«arxiv-1401.1513».QueuePhase`, `TwoQueueState`, `OneQueueState`, `Dom2Phase`, `Dom2State`:
  discrete state spaces for the two-queue coupled system and its single-queue projections.
* `Papers.«arxiv-1401.1513».origKernel`, `dom1Kernel`, `dom2Kernel`, `dom3Kernel`:
  canonical Markov transition kernels (`ProbabilityTheory.Kernel`) for the original system and
  Dominant Systems 1, 2, and 3.
* `Papers.«arxiv-1401.1513».origKernel_eq_dom1Kernel_of_pos`,
  `origKernel_eq_dom3Kernel_of_pos`: kernel agreement outside queue-emptiness boundaries.
* `Papers.«arxiv-1401.1513».isClosedSet_origCommunicatingClass`,
  `isIrreducible_origKernel_communicatingClass`, `isAperiodic_origKernel_communicatingClass`:
  closed communicating class, irreducibility, and aperiodicity of `origKernel`.
* `Papers.«arxiv-1401.1513».dom1StableParams`, `dom2StableParams`, `priorityStabilityRegion`,
  `overallBoundary`, `overallStabilityRegion`, `conventionalRARegion`, `tdmaStabilityRegion`:
  analytical stability regions and boundaries.

## Source correspondence

In `paper.tex` (`arXiv:1401.1513v1`):
* Section II (Fig. 1): `QueuePhase`, `TwoQueueState`, `SlotInnovation`, `origSlotStep`,
  `origKernel`.
* Section III-A–III-B (Dominant Systems 1–3): `dom1Kernel`, `dom2Kernel`, `dom3Kernel`,
  `OneQueueState`, `Dom2State`.
* Lemma 3.1, Lemma 3.2, Lemma 3.3, Theorem 3.4: `dom1StableParams`, `dom2StableParams`,
  `priorityStabilityRegion`, `overallBoundary`, `overallStabilityRegion`.
* Section III-C, Eqs. (15)–(16) (Fig. 6): `conventionalRARegion`, `tdmaStabilityRegion`.
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal unitInterval

/-! ### 1. State spaces and basic measurable / countable instances -/

/-- Transmission phase of the channel: normal random-access phase (`firstTx`, denoted $F$/ON) or
feedback-triggered priority retransmission phase (`retransmit`, denoted $R$/OFF). -/
inductive QueuePhase : Type
  | firstTx
  | retransmit
  deriving DecidableEq, Repr

instance instCountableQueuePhase : Countable QueuePhase :=
  Countable.of_equiv Bool
    ⟨fun | false => .firstTx | true => .retransmit,
     fun | .firstTx => false | .retransmit => true,
     fun | false => rfl | true => rfl,
     fun | .firstTx => rfl | .retransmit => rfl⟩

instance instMeasurableSpaceQueuePhase : MeasurableSpace QueuePhase := ⊤
instance instMeasurableSingletonClassQueuePhase : MeasurableSingletonClass QueuePhase :=
  ⟨fun _ ↦ trivial⟩

/-- State `(q1, q2, phase)` of the two-queue system at the beginning of a time slot (prior to
slot arrivals). -/
@[ext]
structure TwoQueueState : Type where
  /-- Backlog of queue `Q₁`. -/
  q1 : ℕ
  /-- Backlog of queue `Q₂`. -/
  q2 : ℕ
  /-- Channel access phase (`firstTx` or `retransmit`). -/
  phase : QueuePhase
  deriving DecidableEq, Repr

instance instCountableTwoQueueState : Countable TwoQueueState :=
  Countable.of_equiv (ℕ × ℕ × QueuePhase)
    ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

instance instMeasurableSpaceTwoQueueState : MeasurableSpace TwoQueueState := ⊤
instance instMeasurableSingletonClassTwoQueueState : MeasurableSingletonClass TwoQueueState :=
  ⟨fun _ ↦ trivial⟩

/-- Empty-queue initial state `(0, 0, firstTx)`. -/
def initTwoQueueState : TwoQueueState := ⟨0, 0, .firstTx⟩

/-- Definitional equation for `initTwoQueueState`. -/
lemma initTwoQueueState_def : initTwoQueueState = ⟨0, 0, .firstTx⟩ := rfl

/-- Single-queue Markov chain state `(len, phase)`, representing $k_F, k_R$ in Dominant System 1
(Fig. 2) and $k_{\mathrm{ON}}, k_{\mathrm{OFF}}$ in Dominant System 2 (Fig. 3). -/
@[ext]
structure OneQueueState : Type where
  /-- Queue length `k : ℕ`. -/
  len : ℕ
  /-- Current slot phase (`firstTx` or `retransmit`). -/
  phase : QueuePhase
  deriving DecidableEq, Repr

instance instCountableOneQueueState : Countable OneQueueState :=
  Countable.of_equiv (ℕ × QueuePhase)
    ⟨fun ⟨a, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

instance instMeasurableSpaceOneQueueState : MeasurableSpace OneQueueState := ⊤
instance instMeasurableSingletonClassOneQueueState : MeasurableSingletonClass OneQueueState :=
  ⟨fun _ ↦ trivial⟩

/-- Empty-queue initial state `(0, firstTx)` for a single-queue chain. -/
def initOneQueueState : OneQueueState := ⟨0, .firstTx⟩

/-- Definitional equation for `initOneQueueState`. -/
lemma initOneQueueState_def : initOneQueueState = ⟨0, .firstTx⟩ := rfl

/-- Phase for Dominant System 2 distinguishing whether a collided packet at `Q₁` is a real
packet (`retransmitReal`) or a dummy packet (`retransmitDummy`). -/
inductive Dom2Phase : Type
  | firstTx
  | retransmitReal
  | retransmitDummy
  deriving DecidableEq, Repr

instance instCountableDom2Phase : Countable Dom2Phase :=
  Countable.of_equiv (Option Bool)
    ⟨fun | none => .firstTx | some false => .retransmitReal | some true => .retransmitDummy,
     fun | .firstTx => none | .retransmitReal => some false | .retransmitDummy => some true,
     fun | none => rfl | some false => rfl | some true => rfl,
     fun | .firstTx => rfl | .retransmitReal => rfl | .retransmitDummy => rfl⟩

/-- Collapse `Dom2Phase` to the two-phase indicator (`firstTx` vs `retransmit`). -/
def Dom2Phase.toQueuePhase : Dom2Phase → QueuePhase
  | .firstTx => .firstTx
  | .retransmitReal => .retransmit
  | .retransmitDummy => .retransmit

/-- State `(q1, q2, phase)` for Dominant System 2. -/
@[ext]
structure Dom2State : Type where
  /-- Real packet backlog of queue `Q₁`. -/
  q1 : ℕ
  /-- Backlog of queue `Q₂`. -/
  q2 : ℕ
  /-- Dominant System 2 channel phase. -/
  phase : Dom2Phase
  deriving DecidableEq, Repr

instance instCountableDom2State : Countable Dom2State :=
  Countable.of_equiv (ℕ × ℕ × Dom2Phase)
    ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

instance instMeasurableSpaceDom2State : MeasurableSpace Dom2State := ⊤
instance instMeasurableSingletonClassDom2State : MeasurableSingletonClass Dom2State :=
  ⟨fun _ ↦ trivial⟩

/-- Project a `Dom2State` to `TwoQueueState`. -/
def Dom2State.toTwoQueueState (s : Dom2State) : TwoQueueState :=
  ⟨s.q1, s.q2, s.phase.toQueuePhase⟩

/-- Embed a `TwoQueueState` into `Dom2State` using `retransmitReal`. -/
def TwoQueueState.toDom2State (s : TwoQueueState) : Dom2State :=
  ⟨s.q1, s.q2, match s.phase with | .firstTx => .firstTx | .retransmit => .retransmitReal⟩

@[simp]
lemma Dom2State.toTwoQueueState_toDom2State (s : TwoQueueState) :
    s.toDom2State.toTwoQueueState = s := by
  rcases s with ⟨q1, q2, ph⟩
  cases ph <;> rfl

@[simp]
lemma Dom2State.toDom2State_toTwoQueueState {s : Dom2State} (hs : s.phase ≠ .retransmitDummy) :
    s.toTwoQueueState.toDom2State = s := by
  rcases s with ⟨q1, q2, ph⟩
  cases ph with
  | firstTx => rfl
  | retransmitReal => rfl
  | retransmitDummy => exact absurd rfl hs

/-! ### 2. Slot Bernoulli innovations and transition probabilities -/

/-- Independent Bernoulli slot innovation `(a₁, a₂, t₁, t₂)`: packet arrivals at `Q₁` and `Q₂`
followed by random-access transmission attempts for `Q₁` and `Q₂`. -/
abbrev SlotInnovation : Type := Bool × Bool × Bool × Bool

/-- Bernoulli outcome weight `r` if `true` and `1 - r` if `false`. -/
def bernoulliWeight (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

/-- Definitional equation for `bernoulliWeight`. -/
lemma bernoulliWeight_def (r : ℝ) (b : Bool) :
    bernoulliWeight r b = if b then r else 1 - r := rfl

@[simp] lemma bernoulliWeight_true (r : ℝ) : bernoulliWeight r true = r := rfl
@[simp] lemma bernoulliWeight_false (r : ℝ) : bernoulliWeight r false = 1 - r := rfl

theorem bernoulliWeight_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ bernoulliWeight r b := by
  cases b <;> simp only [bernoulliWeight_true, bernoulliWeight_false]
  · linarith [hr.2]
  · exact hr.1

theorem sum_bernoulliWeight (r : ℝ) : ∑ b : Bool, bernoulliWeight r b = 1 := by
  simp

/-- Product probability weight of a slot innovation `(a₁, a₂, t₁, t₂)`. -/
def slotWeight (lam1 lam2 p1 p2 : ℝ) (a : SlotInnovation) : ℝ :=
  bernoulliWeight lam1 a.1 * bernoulliWeight lam2 a.2.1 *
    bernoulliWeight p1 a.2.2.1 * bernoulliWeight p2 a.2.2.2

/-- Definitional equation for `slotWeight`. -/
lemma slotWeight_def (lam1 lam2 p1 p2 : ℝ) (a : SlotInnovation) :
    slotWeight lam1 lam2 p1 p2 a =
      bernoulliWeight lam1 a.1 * bernoulliWeight lam2 a.2.1 *
        bernoulliWeight p1 a.2.2.1 * bernoulliWeight p2 a.2.2.2 := rfl

theorem slotWeight_nonneg {lam1 lam2 p1 p2 : ℝ}
    (h1 : lam1 ∈ Set.Icc (0 : ℝ) 1) (h2 : lam2 ∈ Set.Icc (0 : ℝ) 1)
    (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    (a : SlotInnovation) : 0 ≤ slotWeight lam1 lam2 p1 p2 a := by
  rw [slotWeight_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (bernoulliWeight_nonneg h1 a.1)
    (bernoulliWeight_nonneg h2 a.2.1)) (bernoulliWeight_nonneg hp1 a.2.2.1))
    (bernoulliWeight_nonneg hp2 a.2.2.2)

@[simp]
theorem sum_slotWeight (lam1 lam2 p1 p2 : ℝ) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a = 1 := by
  simp_rw [slotWeight_def, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum,
    sum_bernoulliWeight, mul_one, ← Finset.sum_mul, sum_bernoulliWeight, one_mul]

lemma slotWeight_unitInterval_hyps (lam1 lam2 p1 p2 : unitInterval) :
    (∀ a : SlotInnovation, 0 ≤ slotWeight lam1 lam2 p1 p2 a) ∧
      ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a = 1 :=
  ⟨slotWeight_nonneg lam1.2 lam2.2 p1.2 p2.2, sum_slotWeight _ _ _ _⟩

/-! ### 3. Slot evolution maps and Markov kernels (Original and Dominant Systems 1–3) -/

/-- One-slot deterministic update for the original feedback-based random access system with
priority to `Q₁`. Arrivals occur at the start of the slot; in `firstTx`, nonempty queues attempt
with their random-access coins; in `retransmit`, `Q₂` backs off and `Q₁` retransmits w.p. 1. -/
def origSlotStep (s : TwoQueueState) (a : SlotInnovation) : TwoQueueState :=
  let q1' := s.q1 + if a.1 then 1 else 0
  let q2' := s.q2 + if a.2.1 then 1 else 0
  match s.phase with
  | .retransmit => ⟨q1' - 1, q2', .firstTx⟩
  | .firstTx =>
    let tx1 := decide (0 < q1') && a.2.2.1
    let tx2 := decide (0 < q2') && a.2.2.2
    match tx1, tx2 with
    | true, true => ⟨q1', q2', .retransmit⟩
    | true, false => ⟨q1' - 1, q2', .firstTx⟩
    | false, true => ⟨q1', q2' - 1, .firstTx⟩
    | false, false => ⟨q1', q2', .firstTx⟩

/-- Definitional equation for `origSlotStep`. -/
lemma origSlotStep_def (s : TwoQueueState) (a : SlotInnovation) :
    origSlotStep s a =
      let q1' := s.q1 + if a.1 then 1 else 0
      let q2' := s.q2 + if a.2.1 then 1 else 0
      match s.phase with
      | .retransmit => ⟨q1' - 1, q2', .firstTx⟩
      | .firstTx =>
        let tx1 := decide (0 < q1') && a.2.2.1
        let tx2 := decide (0 < q2') && a.2.2.2
        match tx1, tx2 with
        | true, true => ⟨q1', q2', .retransmit⟩
        | true, false => ⟨q1' - 1, q2', .firstTx⟩
        | false, true => ⟨q1', q2' - 1, .firstTx⟩
        | false, false => ⟨q1', q2', .firstTx⟩ := rfl

/-- One-slot update for Dominant System 1: `Q₂` transmits dummy packets when empty in `firstTx`. -/
def dom1SlotStep (s : TwoQueueState) (a : SlotInnovation) : TwoQueueState :=
  let q1' := s.q1 + if a.1 then 1 else 0
  let q2' := s.q2 + if a.2.1 then 1 else 0
  match s.phase with
  | .retransmit => ⟨q1' - 1, q2', .firstTx⟩
  | .firstTx =>
    let tx1 := decide (0 < q1') && a.2.2.1
    let tx2 := a.2.2.2
    match tx1, tx2 with
    | true, true => ⟨q1', q2', .retransmit⟩
    | true, false => ⟨q1' - 1, q2', .firstTx⟩
    | false, true => ⟨q1', q2' - 1, .firstTx⟩
    | false, false => ⟨q1', q2', .firstTx⟩

/-- Definitional equation for `dom1SlotStep`. -/
lemma dom1SlotStep_def (s : TwoQueueState) (a : SlotInnovation) :
    dom1SlotStep s a =
      let q1' := s.q1 + if a.1 then 1 else 0
      let q2' := s.q2 + if a.2.1 then 1 else 0
      match s.phase with
      | .retransmit => ⟨q1' - 1, q2', .firstTx⟩
      | .firstTx =>
        let tx1 := decide (0 < q1') && a.2.2.1
        let tx2 := a.2.2.2
        match tx1, tx2 with
        | true, true => ⟨q1', q2', .retransmit⟩
        | true, false => ⟨q1' - 1, q2', .firstTx⟩
        | false, true => ⟨q1', q2' - 1, .firstTx⟩
        | false, false => ⟨q1', q2', .firstTx⟩ := rfl

/-- One-slot update for Dominant System 2: `Q₁` transmits dummy packets when empty in `firstTx`,
and dummy collisions are retransmitted as dummy packets without draining real packets at `Q₁`. -/
def dom2SlotStep (s : Dom2State) (a : SlotInnovation) : Dom2State :=
  let q1' := s.q1 + if a.1 then 1 else 0
  let q2' := s.q2 + if a.2.1 then 1 else 0
  match s.phase with
  | .retransmitReal => ⟨q1' - 1, q2', .firstTx⟩
  | .retransmitDummy => ⟨q1', q2', .firstTx⟩
  | .firstTx =>
    let tx1 := a.2.2.1
    let tx2 := decide (0 < q2') && a.2.2.2
    match tx1, tx2 with
    | true, true => ⟨q1', q2', if 0 < q1' then .retransmitReal else .retransmitDummy⟩
    | true, false => ⟨q1' - 1, q2', .firstTx⟩
    | false, true => ⟨q1', q2' - 1, .firstTx⟩
    | false, false => ⟨q1', q2', .firstTx⟩

/-- Definitional equation for `dom2SlotStep`. -/
lemma dom2SlotStep_def (s : Dom2State) (a : SlotInnovation) :
    dom2SlotStep s a =
      let q1' := s.q1 + if a.1 then 1 else 0
      let q2' := s.q2 + if a.2.1 then 1 else 0
      match s.phase with
      | .retransmitReal => ⟨q1' - 1, q2', .firstTx⟩
      | .retransmitDummy => ⟨q1', q2', .firstTx⟩
      | .firstTx =>
        let tx1 := a.2.2.1
        let tx2 := decide (0 < q2') && a.2.2.2
        match tx1, tx2 with
        | true, true => ⟨q1', q2', if 0 < q1' then .retransmitReal else .retransmitDummy⟩
        | true, false => ⟨q1' - 1, q2', .firstTx⟩
        | false, true => ⟨q1', q2' - 1, .firstTx⟩
        | false, false => ⟨q1', q2', .firstTx⟩ := rfl

/-- One-slot update for Dominant System 3: both queues send dummy packets whenever empty. -/
def dom3SlotStep (s : TwoQueueState) (a : SlotInnovation) : TwoQueueState :=
  let q1' := s.q1 + if a.1 then 1 else 0
  let q2' := s.q2 + if a.2.1 then 1 else 0
  match s.phase with
  | .retransmit => ⟨q1' - 1, q2', .firstTx⟩
  | .firstTx =>
    match a.2.2.1, a.2.2.2 with
    | true, true => ⟨q1', q2', .retransmit⟩
    | true, false => ⟨q1' - 1, q2', .firstTx⟩
    | false, true => ⟨q1', q2' - 1, .firstTx⟩
    | false, false => ⟨q1', q2', .firstTx⟩

/-- Definitional equation for `dom3SlotStep`. -/
lemma dom3SlotStep_def (s : TwoQueueState) (a : SlotInnovation) :
    dom3SlotStep s a =
      let q1' := s.q1 + if a.1 then 1 else 0
      let q2' := s.q2 + if a.2.1 then 1 else 0
      match s.phase with
      | .retransmit => ⟨q1' - 1, q2', .firstTx⟩
      | .firstTx =>
        match a.2.2.1, a.2.2.2 with
        | true, true => ⟨q1', q2', .retransmit⟩
        | true, false => ⟨q1' - 1, q2', .firstTx⟩
        | false, true => ⟨q1', q2' - 1, .firstTx⟩
        | false, false => ⟨q1', q2', .firstTx⟩ := rfl

/-- Transition matrix of the original two-queue system. -/
noncomputable def origTransition (lam1 lam2 p1 p2 : ℝ) :
    TwoQueueState → TwoQueueState → ℝ :=
  innovationTransition origSlotStep (slotWeight lam1 lam2 p1 p2)

/-- Markov kernel of the original two-queue system. -/
noncomputable def origKernel (lam1 lam2 p1 p2 : unitInterval) :
    Kernel TwoQueueState TwoQueueState :=
  innovationKernel origSlotStep (slotWeight lam1 lam2 p1 p2)
    (slotWeight_unitInterval_hyps lam1 lam2 p1 p2)

lemma origTransition_def (lam1 lam2 p1 p2 : ℝ) :
    origTransition lam1 lam2 p1 p2 =
      innovationTransition origSlotStep (slotWeight lam1 lam2 p1 p2) := rfl

lemma origKernel_def (lam1 lam2 p1 p2 : unitInterval) :
    origKernel lam1 lam2 p1 p2 =
      innovationKernel origSlotStep (slotWeight lam1 lam2 p1 p2)
        (slotWeight_unitInterval_hyps lam1 lam2 p1 p2) := rfl

instance instIsMarkovKernelOrigKernel (lam1 lam2 p1 p2 : unitInterval) :
    IsMarkovKernel (origKernel lam1 lam2 p1 p2) := by
  rw [origKernel_def]; infer_instance

@[simp]
theorem origKernel_apply_singleton (lam1 lam2 p1 p2 : unitInterval) (s t : TwoQueueState) :
    origKernel lam1 lam2 p1 p2 s {t} = ENNReal.ofReal (origTransition lam1 lam2 p1 p2 s t) := by
  rw [origKernel_def, origTransition_def, innovationKernel_apply_singleton]

@[simp]
theorem origKernel_real_singleton (lam1 lam2 p1 p2 : unitInterval) (s t : TwoQueueState) :
    (origKernel lam1 lam2 p1 p2 s).real {t} = origTransition lam1 lam2 p1 p2 s t := by
  rw [origKernel_def, origTransition_def, innovationKernel_real_singleton]

/-- Transition matrix of Dominant System 1. -/
noncomputable def dom1Transition (lam1 lam2 p1 p2 : ℝ) :
    TwoQueueState → TwoQueueState → ℝ :=
  innovationTransition dom1SlotStep (slotWeight lam1 lam2 p1 p2)

/-- Markov kernel of Dominant System 1. -/
noncomputable def dom1Kernel (lam1 lam2 p1 p2 : unitInterval) :
    Kernel TwoQueueState TwoQueueState :=
  innovationKernel dom1SlotStep (slotWeight lam1 lam2 p1 p2)
    (slotWeight_unitInterval_hyps lam1 lam2 p1 p2)

lemma dom1Transition_def (lam1 lam2 p1 p2 : ℝ) :
    dom1Transition lam1 lam2 p1 p2 =
      innovationTransition dom1SlotStep (slotWeight lam1 lam2 p1 p2) := rfl

lemma dom1Kernel_def (lam1 lam2 p1 p2 : unitInterval) :
    dom1Kernel lam1 lam2 p1 p2 =
      innovationKernel dom1SlotStep (slotWeight lam1 lam2 p1 p2)
        (slotWeight_unitInterval_hyps lam1 lam2 p1 p2) := rfl

instance instIsMarkovKernelDom1Kernel (lam1 lam2 p1 p2 : unitInterval) :
    IsMarkovKernel (dom1Kernel lam1 lam2 p1 p2) := by
  rw [dom1Kernel_def]; infer_instance

@[simp]
theorem dom1Kernel_apply_singleton (lam1 lam2 p1 p2 : unitInterval) (s t : TwoQueueState) :
    dom1Kernel lam1 lam2 p1 p2 s {t} = ENNReal.ofReal (dom1Transition lam1 lam2 p1 p2 s t) := by
  rw [dom1Kernel_def, dom1Transition_def, innovationKernel_apply_singleton]

@[simp]
theorem dom1Kernel_real_singleton (lam1 lam2 p1 p2 : unitInterval) (s t : TwoQueueState) :
    (dom1Kernel lam1 lam2 p1 p2 s).real {t} = dom1Transition lam1 lam2 p1 p2 s t := by
  rw [dom1Kernel_def, dom1Transition_def, innovationKernel_real_singleton]

/-- Transition matrix of Dominant System 2 on `Dom2State`. -/
noncomputable def dom2Transition (lam1 lam2 p1 p2 : ℝ) : Dom2State → Dom2State → ℝ :=
  innovationTransition dom2SlotStep (slotWeight lam1 lam2 p1 p2)

/-- Markov kernel of Dominant System 2 on `Dom2State`. -/
noncomputable def dom2Kernel (lam1 lam2 p1 p2 : unitInterval) : Kernel Dom2State Dom2State :=
  innovationKernel dom2SlotStep (slotWeight lam1 lam2 p1 p2)
    (slotWeight_unitInterval_hyps lam1 lam2 p1 p2)

lemma dom2Transition_def (lam1 lam2 p1 p2 : ℝ) :
    dom2Transition lam1 lam2 p1 p2 =
      innovationTransition dom2SlotStep (slotWeight lam1 lam2 p1 p2) := rfl

lemma dom2Kernel_def (lam1 lam2 p1 p2 : unitInterval) :
    dom2Kernel lam1 lam2 p1 p2 =
      innovationKernel dom2SlotStep (slotWeight lam1 lam2 p1 p2)
        (slotWeight_unitInterval_hyps lam1 lam2 p1 p2) := rfl

instance instIsMarkovKernelDom2Kernel (lam1 lam2 p1 p2 : unitInterval) :
    IsMarkovKernel (dom2Kernel lam1 lam2 p1 p2) := by
  rw [dom2Kernel_def]; infer_instance

@[simp]
theorem dom2Kernel_apply_singleton (lam1 lam2 p1 p2 : unitInterval) (s t : Dom2State) :
    dom2Kernel lam1 lam2 p1 p2 s {t} = ENNReal.ofReal (dom2Transition lam1 lam2 p1 p2 s t) := by
  rw [dom2Kernel_def, dom2Transition_def, innovationKernel_apply_singleton]

@[simp]
theorem dom2Kernel_real_singleton (lam1 lam2 p1 p2 : unitInterval) (s t : Dom2State) :
    (dom2Kernel lam1 lam2 p1 p2 s).real {t} = dom2Transition lam1 lam2 p1 p2 s t := by
  rw [dom2Kernel_def, dom2Transition_def, innovationKernel_real_singleton]

/-- Transition matrix of Dominant System 3. -/
noncomputable def dom3Transition (lam1 lam2 p1 p2 : ℝ) :
    TwoQueueState → TwoQueueState → ℝ :=
  innovationTransition dom3SlotStep (slotWeight lam1 lam2 p1 p2)

/-- Markov kernel of Dominant System 3. -/
noncomputable def dom3Kernel (lam1 lam2 p1 p2 : unitInterval) :
    Kernel TwoQueueState TwoQueueState :=
  innovationKernel dom3SlotStep (slotWeight lam1 lam2 p1 p2)
    (slotWeight_unitInterval_hyps lam1 lam2 p1 p2)

lemma dom3Transition_def (lam1 lam2 p1 p2 : ℝ) :
    dom3Transition lam1 lam2 p1 p2 =
      innovationTransition dom3SlotStep (slotWeight lam1 lam2 p1 p2) := rfl

lemma dom3Kernel_def (lam1 lam2 p1 p2 : unitInterval) :
    dom3Kernel lam1 lam2 p1 p2 =
      innovationKernel dom3SlotStep (slotWeight lam1 lam2 p1 p2)
        (slotWeight_unitInterval_hyps lam1 lam2 p1 p2) := rfl

instance instIsMarkovKernelDom3Kernel (lam1 lam2 p1 p2 : unitInterval) :
    IsMarkovKernel (dom3Kernel lam1 lam2 p1 p2) := by
  rw [dom3Kernel_def]; infer_instance

@[simp]
theorem dom3Kernel_apply_singleton (lam1 lam2 p1 p2 : unitInterval) (s t : TwoQueueState) :
    dom3Kernel lam1 lam2 p1 p2 s {t} = ENNReal.ofReal (dom3Transition lam1 lam2 p1 p2 s t) := by
  rw [dom3Kernel_def, dom3Transition_def, innovationKernel_apply_singleton]

@[simp]
theorem dom3Kernel_real_singleton (lam1 lam2 p1 p2 : unitInterval) (s t : TwoQueueState) :
    (dom3Kernel lam1 lam2 p1 p2 s).real {t} = dom3Transition lam1 lam2 p1 p2 s t := by
  rw [dom3Kernel_def, dom3Transition_def, innovationKernel_real_singleton]

/-! ### 4. Step agreement and kernel indistinguishability lemmas -/

theorem origSlotStep_eq_dom1SlotStep_of_pos {s : TwoQueueState} (hs : 1 ≤ s.q2)
    (a : SlotInnovation) : origSlotStep s a = dom1SlotStep s a := by
  rcases s with ⟨q1, q2, ph⟩; dsimp only at hs
  rcases a with ⟨a1, a2, t1, t2⟩
  simp only [origSlotStep_def, dom1SlotStep_def]
  have hq2 : 0 < q2 + if a2 then 1 else 0 := by omega
  cases ph <;> simp [hq2]

theorem origKernel_eq_dom1Kernel_of_pos (lam1 lam2 p1 p2 : unitInterval) {s : TwoQueueState}
    (hs : 1 ≤ s.q2) : origKernel lam1 lam2 p1 p2 s = dom1Kernel lam1 lam2 p1 p2 s := by
  refine Measure.ext_of_singleton fun t ↦ ?_
  simp only [origKernel_apply_singleton, dom1Kernel_apply_singleton, origTransition_def,
    dom1Transition_def, innovationTransition_apply]
  congr 1; refine sum_congr rfl fun a _ ↦ ?_
  rw [origSlotStep_eq_dom1SlotStep_of_pos hs a]

theorem origSlotStep_eq_dom3SlotStep_of_pos {s : TwoQueueState} (hq1 : 1 ≤ s.q1) (hq2 : 1 ≤ s.q2)
    (a : SlotInnovation) : origSlotStep s a = dom3SlotStep s a := by
  rcases s with ⟨q1, q2, ph⟩; dsimp only at hq1 hq2
  rcases a with ⟨a1, a2, t1, t2⟩
  simp only [origSlotStep_def, dom3SlotStep_def]
  have h1 : 0 < q1 + if a1 then 1 else 0 := by omega
  have h2 : 0 < q2 + if a2 then 1 else 0 := by omega
  cases ph <;> simp [h1, h2]

theorem origKernel_eq_dom3Kernel_of_pos (lam1 lam2 p1 p2 : unitInterval) {s : TwoQueueState}
    (hq1 : 1 ≤ s.q1) (hq2 : 1 ≤ s.q2) :
    origKernel lam1 lam2 p1 p2 s = dom3Kernel lam1 lam2 p1 p2 s := by
  refine Measure.ext_of_singleton fun t ↦ ?_
  simp only [origKernel_apply_singleton, dom3Kernel_apply_singleton, origTransition_def,
    dom3Transition_def, innovationTransition_apply]
  congr 1; refine sum_congr rfl fun a _ ↦ ?_
  rw [origSlotStep_eq_dom3SlotStep_of_pos hq1 hq2 a]

theorem dom2SlotStep_toDom2State_of_pos {s : TwoQueueState} (hq1 : 1 ≤ s.q1)
    (a : SlotInnovation) :
    dom2SlotStep s.toDom2State a = (origSlotStep s a).toDom2State := by
  rcases s with ⟨q1, q2, ph⟩; dsimp only at hq1
  rcases a with ⟨a1, a2, t1, t2⟩
  simp only [TwoQueueState.toDom2State, dom2SlotStep_def, origSlotStep_def]
  have h1 : 0 < q1 + if a1 then 1 else 0 := by omega
  cases ph with
  | retransmit => rfl
  | firstTx =>
    simp only [h1, decide_true, Bool.true_and]
    cases t1 <;> cases (decide (0 < q2 + if a2 then 1 else 0) && t2) <;> rfl

theorem dom2Kernel_toDom2State_eq_map_origKernel_of_pos (lam1 lam2 p1 p2 : unitInterval)
    {s : TwoQueueState} (hq1 : 1 ≤ s.q1) :
    dom2Kernel lam1 lam2 p1 p2 s.toDom2State =
      (origKernel lam1 lam2 p1 p2 s).map TwoQueueState.toDom2State := by
  refine Measure.ext_of_singleton fun t ↦ ?_
  have hinj : Function.Injective TwoQueueState.toDom2State := fun x y h ↦ by
    have := congrArg Dom2State.toTwoQueueState h
    simpa only [Dom2State.toTwoQueueState_toDom2State] using this
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton t),
    dom2Kernel_apply_singleton, dom2Transition_def, innovationTransition_apply]
  rcases eq_or_ne t.phase .retransmitDummy with hdummy | hndummy
  · have hpre : TwoQueueState.toDom2State ⁻¹' {t} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hph := congrArg Dom2State.phase hx
      rw [hdummy] at hph
      cases hxph : x.phase <;> simp [TwoQueueState.toDom2State, hxph] at hph
    rw [hpre, measure_empty, ENNReal.ofReal_eq_zero]
    refine sum_nonpos fun a _ ↦ ?_
    have hnd : (dom2SlotStep s.toDom2State a).phase ≠ .retransmitDummy := by
      rw [dom2SlotStep_toDom2State_of_pos hq1 a]
      cases hph2 : (origSlotStep s a).phase <;> simp [TwoQueueState.toDom2State, hph2]
    have hne : t ∉ ({dom2SlotStep s.toDom2State a} : Set Dom2State) := by
      intro hmem; rw [Set.mem_singleton_iff] at hmem; exact hnd (hmem ▸ hdummy)
    rw [Set.indicator_of_notMem hne]
  · obtain ⟨u, rfl⟩ : ∃ u : TwoQueueState, u.toDom2State = t :=
      ⟨t.toTwoQueueState, Dom2State.toDom2State_toTwoQueueState hndummy⟩
    rw [← Set.image_singleton, hinj.preimage_image, origKernel_apply_singleton, origTransition_def,
      innovationTransition_apply]
    congr 1; refine sum_congr rfl fun a _ ↦ ?_
    rw [dom2SlotStep_toDom2State_of_pos hq1 a]
    by_cases hmem : origSlotStep s a = u
    · simp [hmem]
    · have hne : u.toDom2State ≠ (origSlotStep s a).toDom2State := fun h ↦ hmem (hinj h).symm
      simp [hmem, hne]

/-! ### 5. Communicating class and irreducibility of `origKernel` -/

private lemma origKernel_step_pos {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} {a : SlotInnovation} (ha : 0 < slotWeight lam1 lam2 p1 p2 a) :
    (origKernel lam1 lam2 p1 p2).Reaches s (origSlotStep s a) := by
  refine Kernel.reaches_of_pos ?_
  rw [origKernel_apply_singleton, origTransition_def, innovationTransition_apply,
    ENNReal.ofReal_pos]
  refine lt_of_lt_of_le (by simp [ha]) (single_le_sum (fun b _ ↦ ?_) (mem_univ a))
  exact Set.indicator_nonneg (fun _ _ ↦ (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 b) _

private lemma bernoulliWeight_pos_of_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (b : Bool) :
    0 < bernoulliWeight r b := by
  cases b <;> simp [bernoulliWeight_def] <;> linarith

private lemma slotWeight_pos_of_mem_Ioo {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    {a : SlotInnovation} (ht1 : a.2.2.1 = true → 0 < (p1 : ℝ))
    (hf1 : a.2.2.1 = false → (p1 : ℝ) < 1)
    (ht2 : a.2.2.2 = true → 0 < (p2 : ℝ))
    (hf2 : a.2.2.2 = false → (p2 : ℝ) < 1) :
    0 < slotWeight lam1 lam2 p1 p2 a := by
  rw [slotWeight_def]
  have hw1 : 0 < bernoulliWeight lam1 a.1 := bernoulliWeight_pos_of_mem_Ioo hl1.1 hl1.2 a.1
  have hw2 : 0 < bernoulliWeight lam2 a.2.1 := bernoulliWeight_pos_of_mem_Ioo hl2.1 hl2.2 a.2.1
  have hw3 : 0 < bernoulliWeight p1 a.2.2.1 := by
    cases h : a.2.2.1
    · simpa [bernoulliWeight_def, h] using sub_pos.mpr (hf1 h)
    · simpa [bernoulliWeight_def, h] using ht1 h
  have hw4 : 0 < bernoulliWeight p2 a.2.2.2 := by
    cases h : a.2.2.2
    · simpa [bernoulliWeight_def, h] using sub_pos.mpr (hf2 h)
    · simpa [bernoulliWeight_def, h] using ht2 h
  exact mul_pos (mul_pos (mul_pos hw1 hw2) hw3) hw4

/-- Every state of `origKernel` reaches `initTwoQueueState = (0, 0, firstTx)` whenever
`λ₁, λ₂ ∈ (0, 1)` and `0 < p₁, p₂ ≤ 1`. -/
theorem reaches_initTwoQueueState_origKernel {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) (s : TwoQueueState) :
    (origKernel lam1 lam2 p1 p2).Reaches s initTwoQueueState := by
  have hweight_00tt : 0 < slotWeight lam1 lam2 p1 p2 (false, false, true, true) := by
    rw [slotWeight_def]
    simp only [bernoulliWeight_false, bernoulliWeight_true]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2)) hp1) hp2
  have hretrans_step (q1 q2 : ℕ) :
      (origKernel lam1 lam2 p1 p2).Reaches ⟨q1, q2, .retransmit⟩ ⟨q1 - 1, q2, .firstTx⟩ := by
    simpa [origSlotStep_def] using origKernel_step_pos (s := ⟨q1, q2, .retransmit⟩) hweight_00tt
  have hq1_dec : ∀ q1 q2 : ℕ,
      (origKernel lam1 lam2 p1 p2).Reaches ⟨q1 + 1, q2, .firstTx⟩ ⟨q1, q2, .firstTx⟩ := by
    intro q1 q2
    by_cases hq2 : q2 = 0
    · subst hq2
      have hstep := origKernel_step_pos (s := ⟨q1 + 1, 0, .firstTx⟩) hweight_00tt
      simpa [origSlotStep_def] using hstep
    · by_cases hp2_lt : (p2 : ℝ) < 1
      · have hw : 0 < slotWeight lam1 lam2 p1 p2 (false, false, true, false) := by
          rw [slotWeight_def]
          simp only [bernoulliWeight_false, bernoulliWeight_true]
          exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2)) hp1)
            (sub_pos.mpr hp2_lt)
        have hstep := origKernel_step_pos (s := ⟨q1 + 1, q2, .firstTx⟩) hw
        simpa [origSlotStep_def] using hstep
      · have hstep1 := origKernel_step_pos (s := ⟨q1 + 1, q2, .firstTx⟩) hweight_00tt
        have hpos2 : 0 < q2 := Nat.pos_of_ne_zero hq2
        have h1' : origSlotStep ⟨q1 + 1, q2, .firstTx⟩ (false, false, true, true) =
            ⟨q1 + 1, q2, .retransmit⟩ := by
          simp [origSlotStep_def, hpos2]
        rw [h1'] at hstep1
        exact hstep1.trans (by simpa using hretrans_step (q1 + 1) q2)
  have hq1_zero : ∀ q1 q2 : ℕ,
      (origKernel lam1 lam2 p1 p2).Reaches ⟨q1, q2, .firstTx⟩ ⟨0, q2, .firstTx⟩ := by
    intro q1 q2
    induction q1 with
    | zero => exact Kernel.Reaches.refl _
    | succ q1 ih => exact (hq1_dec q1 q2).trans ih
  have hq2_dec : ∀ q2 : ℕ,
      (origKernel lam1 lam2 p1 p2).Reaches ⟨0, q2 + 1, .firstTx⟩ ⟨0, q2, .firstTx⟩ := by
    intro q2
    have hstep := origKernel_step_pos (s := ⟨0, q2 + 1, .firstTx⟩) hweight_00tt
    simpa [origSlotStep_def] using hstep
  have hq2_zero : ∀ q2 : ℕ,
      (origKernel lam1 lam2 p1 p2).Reaches ⟨0, q2, .firstTx⟩ initTwoQueueState := by
    intro q2
    induction q2 with
    | zero => exact Kernel.Reaches.refl _
    | succ q2 ih => exact (hq2_dec q2).trans ih
  rcases s with ⟨q1, q2, ph⟩
  cases ph with
  | firstTx => exact (hq1_zero q1 q2).trans (hq2_zero q2)
  | retransmit => exact (hretrans_step q1 q2).trans ((hq1_zero (q1 - 1) q2).trans (hq2_zero q2))

/-- The communicating class of `initTwoQueueState = (0, 0, firstTx)` under `origKernel` is closed
and supports an irreducible Markov kernel whenever `λ₁, λ₂ ∈ (0, 1)` and `0 < p₁, p₂ ≤ 1`. -/
theorem isClosedSet_origCommunicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    (origKernel lam1 lam2 p1 p2).IsClosedSet
      ((origKernel lam1 lam2 p1 p2).communicatingClass initTwoQueueState) := by
  rw [Kernel.isClosedSet_communicatingClass_iff]
  intro y _
  exact reaches_initTwoQueueState_origKernel hl1 hl2 hp1 hp2 y

/-- The restriction of `origKernel` to `communicatingClass initTwoQueueState` is a Markov kernel. -/
theorem isMarkovKernel_origCommunicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    IsMarkovKernel ((origKernel lam1 lam2 p1 p2).subtype
      ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) :=
  (Kernel.isMarkovKernel_subtype_communicatingClass_iff initTwoQueueState).mpr
    fun y _ ↦ reaches_initTwoQueueState_origKernel hl1 hl2 hp1 hp2 y

/-- The restricted `origKernel` on `communicatingClass initTwoQueueState` is irreducible. -/
theorem isIrreducible_origKernel_communicatingClass (lam1 lam2 p1 p2 : unitInterval) :
    Kernel.IsIrreducible Measure.count
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) :=
  Kernel.isIrreducible_subtype_communicatingClass initTwoQueueState

/-- `initTwoQueueState` has a strictly positive self-transition probability under `origKernel`
whenever `λ₁, λ₂ ∈ (0, 1)` and `0 < p₁, p₂ ≤ 1`. -/
theorem origKernel_initTwoQueueState_self_pos {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    0 < origKernel lam1 lam2 p1 p2 initTwoQueueState {initTwoQueueState} := by
  have hw : 0 < slotWeight lam1 lam2 p1 p2 (false, false, true, true) := by
    rw [slotWeight_def]
    simp only [bernoulliWeight_false, bernoulliWeight_true]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2)) hp1) hp2
  rw [origKernel_apply_singleton, origTransition_def, innovationTransition_apply,
    ENNReal.ofReal_pos]
  have hstep : origSlotStep initTwoQueueState (false, false, true, true) = initTwoQueueState := by
    simp [initTwoQueueState_def, origSlotStep_def]
  refine lt_of_lt_of_le (by simp [hstep, hw])
    (single_le_sum (fun b _ ↦ ?_) (mem_univ (false, false, true, true)))
  exact Set.indicator_nonneg (fun _ _ ↦ (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 b) _

/-- The restricted `origKernel` on `communicatingClass initTwoQueueState` is aperiodic whenever
`λ₁, λ₂ ∈ (0, 1)` and `0 < p₁, p₂ ≤ 1` (Section III, `paper.tex`). -/
theorem isAperiodic_origKernel_communicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    ((origKernel lam1 lam2 p1 p2).subtype
      ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
        initTwoQueueState)).IsAperiodic := by
  have := isIrreducible_origKernel_communicatingClass lam1 lam2 p1 p2
  rw [Kernel.isAperiodic_iff_period_eq_one
    ⟨initTwoQueueState, (Kernel.mem_communicatingClass_iff _ _).mpr (Kernel.Communicates.refl _)⟩]
  rw [Kernel.period_subtype _ (isClosedSet_origCommunicatingClass hl1 hl2 hp1 hp2)]
  exact Kernel.period_eq_one_of_pos_apply (origKernel_initTwoQueueState_self_pos hl1 hl2 hp1 hp2)

/-- `initTwoQueueState` reaches `(0, K, firstTx)` whenever `0 < λ₁, λ₂ < 1` and `0 < p₁, p₂ ≤ 1`. -/
theorem reaches_zero_q2_origKernel {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) (K : ℕ) :
    (origKernel lam1 lam2 p1 p2).Reaches initTwoQueueState ⟨0, K, .firstTx⟩ := by
  by_cases hp2_lt : (p2 : ℝ) < 1
  · have hw : 0 < slotWeight lam1 lam2 p1 p2 (false, true, true, false) := by
      rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
      exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) hl2.1) hp1) (sub_pos.mpr hp2_lt)
    induction K with
    | zero => exact Kernel.Reaches.refl _
    | succ k ih =>
      refine ih.trans ?_
      simpa [origSlotStep_def] using origKernel_step_pos (s := ⟨0, k, .firstTx⟩) hw
  · have hw11 : 0 < slotWeight lam1 lam2 p1 p2 (true, true, true, true) := by
      rw [slotWeight_def]; simp only [bernoulliWeight_true]
      exact mul_pos (mul_pos (mul_pos hl1.1 hl2.1) hp1) hp2
    have hw00 : 0 < slotWeight lam1 lam2 p1 p2 (false, false, true, true) := by
      rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
      exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2)) hp1) hp2
    induction K with
    | zero => exact Kernel.Reaches.refl _
    | succ k ih =>
      refine ih.trans ?_
      have hs1 := origKernel_step_pos (s := ⟨0, k, .firstTx⟩) hw11
      have h1' : origSlotStep ⟨0, k, .firstTx⟩ (true, true, true, true) =
          ⟨1, k + 1, .retransmit⟩ := by
        simp [origSlotStep_def]
      rw [h1'] at hs1
      have hs2 := origKernel_step_pos (s := ⟨1, k + 1, .retransmit⟩) hw00
      have h2' : origSlotStep ⟨1, k + 1, .retransmit⟩ (false, false, true, true) =
          ⟨0, k + 1, .firstTx⟩ := by
        simp [origSlotStep_def]
      rw [h2'] at hs2
      exact hs1.trans hs2

/-- `initTwoQueueState` reaches `(K, 0, firstTx)` whenever `0 < λ₁, λ₂ < 1`, `0 < p₁ < 1`,
`0 < p₂ ≤ 1`. -/
theorem reaches_q1_zero_origKernel {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_lt : (p1 : ℝ) < 1) (hp2 : 0 < (p2 : ℝ)) (K : ℕ) :
    (origKernel lam1 lam2 p1 p2).Reaches initTwoQueueState ⟨K, 0, .firstTx⟩ := by
  have hw : 0 < slotWeight lam1 lam2 p1 p2 (true, false, false, true) := by
    rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
    exact mul_pos (mul_pos (mul_pos hl1.1 (sub_pos.mpr hl2.2)) (sub_pos.mpr hp1_lt)) hp2
  induction K with
  | zero => exact Kernel.Reaches.refl _
  | succ k ih =>
    refine ih.trans ?_
    simpa [origSlotStep_def] using origKernel_step_pos (s := ⟨k, 0, .firstTx⟩) hw

/-- `initTwoQueueState` reaches `(K, K, firstTx)` whenever `0 < λ₁, λ₂ < 1`, `0 < p₁, p₂ ≤ 1`. -/
theorem reaches_diag_origKernel {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) (K : ℕ) :
    (origKernel lam1 lam2 p1 p2).Reaches initTwoQueueState ⟨K, K, .firstTx⟩ := by
  have hw11 : 0 < slotWeight lam1 lam2 p1 p2 (true, true, true, true) := by
    rw [slotWeight_def]; simp only [bernoulliWeight_true]
    exact mul_pos (mul_pos (mul_pos hl1.1 hl2.1) hp1) hp2
  have hw10 : 0 < slotWeight lam1 lam2 p1 p2 (true, false, true, true) := by
    rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
    exact mul_pos (mul_pos (mul_pos hl1.1 (sub_pos.mpr hl2.2)) hp1) hp2
  induction K with
  | zero => exact Kernel.Reaches.refl _
  | succ k ih =>
    refine ih.trans ?_
    have hs1 := origKernel_step_pos (s := ⟨k, k, .firstTx⟩) hw11
    have h1' : origSlotStep ⟨k, k, .firstTx⟩ (true, true, true, true) =
        ⟨k + 1, k + 1, .retransmit⟩ := by
      simp [origSlotStep_def]
    rw [h1'] at hs1
    have hs2 := origKernel_step_pos (s := ⟨k + 1, k + 1, .retransmit⟩) hw10
    have h2' : origSlotStep ⟨k + 1, k + 1, .retransmit⟩ (true, false, true, true) =
        ⟨k + 1, k + 1, .firstTx⟩ := by
      simp [origSlotStep_def]
    rw [h2'] at hs2
    exact hs1.trans hs2

/-! ### 6. Stability region predicates and closed-form boundaries -/

/-- Stability inequalities of Dominant System 1 (Lemma 3.1, Eq. (1)):
$\lambda_1 < \frac{p_1}{1 + p_1 p_2}$ and $\lambda_2 < p_2 (1 - \lambda_1 - \lambda_1 p_2)$. -/
def dom1StableParams (p1 p2 lam1 lam2 : ℝ) : Prop :=
  lam1 < p1 / (1 + p1 * p2) ∧ lam2 < p2 * (1 - lam1 - lam1 * p2)

/-- Definitional expansion of `dom1StableParams`. -/
lemma dom1StableParams_iff {p1 p2 lam1 lam2 : ℝ} :
    dom1StableParams p1 p2 lam1 lam2 ↔
      lam1 < p1 / (1 + p1 * p2) ∧ lam2 < p2 * (1 - lam1 - lam1 * p2) := Iff.rfl

/-- Stability inequalities of Dominant System 2 (Lemma 3.2, Eq. (2)):
$\lambda_2 < \frac{p_2 (1 - p_1)}{1 + p_1 p_2}$ and
$\lambda_1 < \frac{p_1 (1 - p_1 - \lambda_2 p_1)}{1 - p_1}$. -/
def dom2StableParams (p1 p2 lam1 lam2 : ℝ) : Prop :=
  lam2 < p2 * (1 - p1) / (1 + p1 * p2) ∧
    lam1 < p1 * (1 - p1 - lam2 * p1) / (1 - p1)

/-- Definitional expansion of `dom2StableParams`. -/
lemma dom2StableParams_iff {p1 p2 lam1 lam2 : ℝ} :
    dom2StableParams p1 p2 lam1 lam2 ↔
      lam2 < p2 * (1 - p1) / (1 + p1 * p2) ∧
        lam1 < p1 * (1 - p1 - lam2 * p1) / (1 - p1) := Iff.rfl

/-- Stability region $\mathcal{R}(\mathbf{p})$ for fixed random-access probabilities
$(p_1, p_2)$ (Lemma 3.3, Eqs. (6)–(9)), restricted to valid arrival rates $(\lambda_1, \lambda_2)
\in (0, 1)^2$. -/
def priorityStabilityRegion (p1 p2 : ℝ) : Set (ℝ × ℝ) :=
  {lam ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 |
    dom1StableParams p1 p2 lam.1 lam.2 ∨ dom2StableParams p1 p2 lam.1 lam.2}

/-- Membership characterization for `priorityStabilityRegion`. -/
@[simp]
lemma mem_priorityStabilityRegion_iff {p1 p2 lam1 lam2 : ℝ} :
    (lam1, lam2) ∈ priorityStabilityRegion p1 p2 ↔
      lam1 ∈ Set.Ioo (0 : ℝ) 1 ∧ lam2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        (dom1StableParams p1 p2 lam1 lam2 ∨ dom2StableParams p1 p2 lam1 lam2) := by
  simp [priorityStabilityRegion, and_assoc]

/-- Boundary curve $\lambda_2 = \lambda_2^*(\lambda_1)$ of the overall stability region
$\mathcal{R}$ (Theorem 3.4, Eq. (11)): $1 - 2\lambda_1$ for $\lambda_1 \le 1/3$, and
$(1 - \lambda_1)^2 / (4\lambda_1)$ for $\lambda_1 > 1/3$. -/
noncomputable def overallBoundary (lam1 : ℝ) : ℝ :=
  if lam1 ≤ 1 / 3 then 1 - 2 * lam1 else (1 - lam1) ^ 2 / (4 * lam1)

lemma overallBoundary_def (lam1 : ℝ) :
    overallBoundary lam1 =
      if lam1 ≤ 1 / 3 then 1 - 2 * lam1 else (1 - lam1) ^ 2 / (4 * lam1) := rfl

lemma overallBoundary_of_le {lam1 : ℝ} (h : lam1 ≤ 1 / 3) :
    overallBoundary lam1 = 1 - 2 * lam1 := by
  dsimp only [overallBoundary_def]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

lemma overallBoundary_of_gt {lam1 : ℝ} (h : 1 / 3 < lam1) :
    overallBoundary lam1 = (1 - lam1) ^ 2 / (4 * lam1) := by
  dsimp only [overallBoundary_def]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)

/-- Overall stability region $\mathcal{R} = \bigcup_{\mathbf{p} \in [0, 1]^2}
\mathcal{R}(\mathbf{p})$ (Theorem 3.4, Eq. (10)). -/
def overallStabilityRegion : Set (ℝ × ℝ) :=
  ⋃ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, priorityStabilityRegion p.1 p.2

/-- Membership characterization for `overallStabilityRegion`. -/
lemma mem_overallStabilityRegion_iff {lam1 lam2 : ℝ} :
    (lam1, lam2) ∈ overallStabilityRegion ↔
      ∃ p1 ∈ Set.Icc (0 : ℝ) 1, ∃ p2 ∈ Set.Icc (0 : ℝ) 1,
        (lam1, lam2) ∈ priorityStabilityRegion p1 p2 := by
  simp only [overallStabilityRegion, mem_iUnion, mem_prod, mem_priorityStabilityRegion_iff,
    Prod.exists, exists_prop]
  constructor
  · rintro ⟨p1, p2, ⟨hp1, hp2⟩, hl1, hl2, hreg⟩
    exact ⟨p1, hp1, p2, hp2, hl1, hl2, hreg⟩
  · rintro ⟨p1, hp1, p2, hp2, hl1, hl2, hreg⟩
    exact ⟨p1, p2, ⟨hp1, hp2⟩, hl1, hl2, hreg⟩

/-- Stability region of conventional random access (ALOHA) without feedback exploitation:
$\sqrt{\lambda_1} + \sqrt{\lambda_2} < 1$ on $(0, 1)^2$. -/
def conventionalRARegion : Set (ℝ × ℝ) :=
  {lam ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 |
    Real.sqrt lam.1 + Real.sqrt lam.2 < 1}

@[simp]
lemma mem_conventionalRARegion_iff {lam1 lam2 : ℝ} :
    (lam1, lam2) ∈ conventionalRARegion ↔
      lam1 ∈ Set.Ioo (0 : ℝ) 1 ∧ lam2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        Real.sqrt lam1 + Real.sqrt lam2 < 1 := by
  simp [conventionalRARegion, and_assoc]

/-- Stability region of genie-aided time division (TDMA): $\lambda_1 + \lambda_2 < 1$ on
$(0, 1)^2$. -/
def tdmaStabilityRegion : Set (ℝ × ℝ) :=
  {lam ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 | lam.1 + lam.2 < 1}

@[simp]
lemma mem_tdmaStabilityRegion_iff {lam1 lam2 : ℝ} :
    (lam1, lam2) ∈ tdmaStabilityRegion ↔
      lam1 ∈ Set.Ioo (0 : ℝ) 1 ∧ lam2 ∈ Set.Ioo (0 : ℝ) 1 ∧ lam1 + lam2 < 1 := by
  simp [tdmaStabilityRegion, and_assoc]

/-! ### 7. Unconditional non-vacuity witnesses -/

/-- Unconditional non-degenerate witness showing `dom1StableParams`, `priorityStabilityRegion`,
and `overallStabilityRegion` are jointly inhabited on the open unit hypercube `(0, 1)^4`. -/
theorem exists_nontrivial_dom1StableParams :
    ∃ p1 p2 lam1 lam2 : ℝ,
      p1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      lam1 ∈ Set.Ioo (0 : ℝ) 1 ∧ lam2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      dom1StableParams p1 p2 lam1 lam2 ∧
      (lam1, lam2) ∈ priorityStabilityRegion p1 p2 ∧
      (lam1, lam2) ∈ overallStabilityRegion := by
  refine ⟨1 / 2, 1 / 2, 1 / 8, 1 / 8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · rw [dom1StableParams_iff]; constructor <;> norm_num
  · rw [mem_priorityStabilityRegion_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
    rw [dom1StableParams_iff]; constructor <;> norm_num
  · rw [mem_overallStabilityRegion_iff]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [mem_priorityStabilityRegion_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
    rw [dom1StableParams_iff]; constructor <;> norm_num

/-- Unconditional non-degenerate witness showing `dom2StableParams` is inhabited outside
`dom1StableParams` on `(0, 1)^4`, and hence lies in `priorityStabilityRegion` and
`overallStabilityRegion`. -/
theorem exists_nontrivial_dom2StableParams :
    ∃ p1 p2 lam1 lam2 : ℝ,
      p1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      lam1 ∈ Set.Ioo (0 : ℝ) 1 ∧ lam2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      dom2StableParams p1 p2 lam1 lam2 ∧
      ¬ dom1StableParams p1 p2 lam1 lam2 ∧
      (lam1, lam2) ∈ priorityStabilityRegion p1 p2 ∧
      (lam1, lam2) ∈ overallStabilityRegion := by
  refine ⟨1 / 2, 1 / 2, 7 / 16, 1 / 16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · rw [dom2StableParams_iff]; constructor <;> norm_num
  · rw [dom1StableParams_iff]; rintro ⟨h1, _⟩; norm_num at h1
  · rw [mem_priorityStabilityRegion_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, Or.inr ?_⟩
    rw [dom2StableParams_iff]; constructor <;> norm_num
  · rw [mem_overallStabilityRegion_iff]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [mem_priorityStabilityRegion_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, Or.inr ?_⟩
    rw [dom2StableParams_iff]; constructor <;> norm_num

/-- Unconditional non-degenerate witness of a non-initial state belonging to the communicating
class of `initTwoQueueState` under `origKernel` for interior parameters in `(0, 1)^4`. -/
theorem exists_nontrivial_origCommunicatingClass_mem :
    ∃ lam1 lam2 p1 p2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ s : TwoQueueState, s ≠ initTwoQueueState ∧
        s ∈ (origKernel lam1 lam2 p1 p2).communicatingClass initTwoQueueState := by
  let q : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [q], by norm_num [q]⟩
  have hr : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [r], by norm_num [r]⟩
  refine ⟨q, q, r, r, hq, hq, hr, hr, ⟨1, 1, .firstTx⟩, by decide, ?_⟩
  rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
  exact ⟨reaches_diag_origKernel hq hq hr.1 hr.1 1,
    reaches_initTwoQueueState_origKernel hq hq hr.1 hr.1 ⟨1, 1, .firstTx⟩⟩

end Papers.arxiv_1401_1513

