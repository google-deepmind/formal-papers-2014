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

public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.MarkovChain.LyapunovTransience
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Papers.arxiv_1401_1513.DominantSystem1Stationary

import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Recurrence

/-!
# Dominant System 1: Communicating Class and Lemma 3.1 Stability Analysis

This module formalizes Lemma 3.1 in Section III-A of Seddik (2014), `arXiv:1401.1513v1`.

For Dominant System 1 (`dom1Kernel`), we establish that every state reaches the empty state
`initTwoQueueState = (0, 0, firstTx)` whenever $\lambda_1, \lambda_2 \in (0, 1)$ and
$p_1, p_2 \in (0, 1]$, so its communicating class `dom1CommunicatingClass` is closed and supports
an irreducible, aperiodic Markov kernel. Using the linear-quadratic Foster–Lyapunov functions
$L_1, L_2$ and $V_1 = L_1^2 + M L_2^2$, we prove ambient positive recurrence on
`dom1CommunicatingClass` when `dom1StableParams p1 p2 lam1 lam2` holds and transience on the
entire communicating class whenever $\lambda_1 > p_1 / (1 + p_1 p_2)$ or
$\lambda_2 > p_2(1 - \lambda_1 - \lambda_1 p_2)$.

## Main declarations

* `Papers.«arxiv-1401.1513».dom1CommunicatingClass`,
  `reaches_initTwoQueueState_dom1Kernel`, `isClosedSet_dom1CommunicatingClass`,
  `isMarkovKernel_dom1CommunicatingClass`, `isIrreducible_dom1Kernel_communicatingClass`,
  `dom1Kernel_initTwoQueueState_self_pos`, `isAperiodic_dom1Kernel_communicatingClass`:
  communicating-class closure, irreducibility, and aperiodicity of `dom1Kernel`.
* `Papers.«arxiv-1401.1513».isPositiveRecurrent_dom1CommunicatingClass`,
  `isPositiveRecurrent_dom1Kernel_of_dom1StableParams`: Foster–Lyapunov positive recurrence on the
  restricted and ambient Markov chain.
* `Papers.«arxiv-1401.1513».isTransient_initTwoQueueState_dom1Kernel_of_q1_unstable`,
  `isTransient_initTwoQueueState_dom1Kernel_of_q2_unstable`,
  `isTransient_initTwoQueueState_dom1Kernel`: Fayolle–Lyapunov transience for overloaded `Q₁` or
  `Q₂`.
* `Papers.«arxiv-1401.1513».lemma1_dom1Kernel_stability_and_instability`: unified Lemma 3.1
  characterization bundling irreducibility, aperiodicity, positive recurrence, and transience.
* `Papers.«arxiv-1401.1513».exists_nontrivial_lemma1_positiveRecurrent`,
  `exists_nontrivial_lemma1_transient`: unconditional non-degenerate parameter witnesses.

## Source correspondence

In `paper.tex` (`arXiv:1401.1513v1`):
* Section III-A, Lemma 3.1 (Eq. (1), `paper.tex:111-120`):
  `isPositiveRecurrent_dom1Kernel_of_dom1StableParams`, `isTransient_initTwoQueueState_dom1Kernel`,
  `lemma1_dom1Kernel_stability_and_instability`.
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal unitInterval

/-! ### 1. Communicating class and Lemma 3.1 stability & instability -/

private lemma dom1Kernel_step_pos {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} {a : SlotInnovation} (ha : 0 < slotWeight lam1 lam2 p1 p2 a) :
    (dom1Kernel lam1 lam2 p1 p2).Reaches s (dom1SlotStep s a) := by
  refine Kernel.reaches_of_pos ?_
  rw [dom1Kernel_apply_singleton, dom1Transition_def, innovationTransition_apply,
    ENNReal.ofReal_pos]
  refine lt_of_lt_of_le (by simp [ha]) (single_le_sum (fun b _ ↦ ?_) (mem_univ a))
  exact Set.indicator_nonneg (fun _ _ ↦ (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 b) _

/-- Every state of `dom1Kernel` reaches `initTwoQueueState = (0, 0, firstTx)` whenever
$\lambda_1, \lambda_2 \in (0, 1)$ and $0 < p_1, p_2 \le 1$. -/
theorem reaches_initTwoQueueState_dom1Kernel {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) (s : TwoQueueState) :
    (dom1Kernel lam1 lam2 p1 p2).Reaches s initTwoQueueState := by
  have hw_00tt : 0 < slotWeight lam1 lam2 p1 p2 (false, false, true, true) := by
    rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2)) hp1) hp2
  have hretrans (q1 q2 : ℕ) :
      (dom1Kernel lam1 lam2 p1 p2).Reaches ⟨q1, q2, .retransmit⟩ ⟨q1 - 1, q2, .firstTx⟩ := by
    simpa [dom1SlotStep_def] using dom1Kernel_step_pos (s := ⟨q1, q2, .retransmit⟩) hw_00tt
  have hq1_dec : ∀ q1 q2 : ℕ,
      (dom1Kernel lam1 lam2 p1 p2).Reaches ⟨q1 + 1, q2, .firstTx⟩ ⟨q1, q2, .firstTx⟩ := by
    intro q1 q2
    by_cases hp2_lt : (p2 : ℝ) < 1
    · have hw_00tf : 0 < slotWeight lam1 lam2 p1 p2 (false, false, true, false) := by
        rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
        exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2)) hp1)
          (sub_pos.mpr hp2_lt)
      simpa [dom1SlotStep_def] using dom1Kernel_step_pos (s := ⟨q1 + 1, q2, .firstTx⟩) hw_00tf
    · have hs1 := dom1Kernel_step_pos (s := ⟨q1 + 1, q2, .firstTx⟩) hw_00tt
      rw [show dom1SlotStep ⟨q1 + 1, q2, .firstTx⟩ (false, false, true, true) =
        ⟨q1 + 1, q2, .retransmit⟩ by simp [dom1SlotStep_def]] at hs1
      exact hs1.trans (by simpa using hretrans (q1 + 1) q2)
  have hq1_zero : ∀ q1 q2 : ℕ,
      (dom1Kernel lam1 lam2 p1 p2).Reaches ⟨q1, q2, .firstTx⟩ ⟨0, q2, .firstTx⟩ := by
    intro q1 q2; induction q1 with
    | zero => exact Kernel.Reaches.refl _
    | succ q1 ih => exact (hq1_dec q1 q2).trans ih
  have hq2_zero : ∀ q2 : ℕ,
      (dom1Kernel lam1 lam2 p1 p2).Reaches ⟨0, q2, .firstTx⟩ initTwoQueueState := by
    intro q2; induction q2 with
    | zero => exact Kernel.Reaches.refl _
    | succ q2 ih =>
      have hstep :
          (dom1Kernel lam1 lam2 p1 p2).Reaches ⟨0, q2 + 1, .firstTx⟩ ⟨0, q2, .firstTx⟩ := by
        simpa [dom1SlotStep_def] using dom1Kernel_step_pos (s := ⟨0, q2 + 1, .firstTx⟩) hw_00tt
      exact hstep.trans ih
  rcases s with ⟨q1, q2, _ | _⟩
  · exact (hq1_zero q1 q2).trans (hq2_zero q2)
  · exact (hretrans q1 q2).trans ((hq1_zero (q1 - 1) q2).trans (hq2_zero q2))

/-- Communicating class of `initTwoQueueState = (0, 0, firstTx)` under `dom1Kernel`. -/
noncomputable abbrev dom1CommunicatingClass (lam1 lam2 p1 p2 : unitInterval) : Set TwoQueueState :=
  (dom1Kernel lam1 lam2 p1 p2).communicatingClass initTwoQueueState

private lemma mem_dom1CommunicatingClass_self (lam1 lam2 p1 p2 : unitInterval) :
    initTwoQueueState ∈ dom1CommunicatingClass lam1 lam2 p1 p2 :=
  (Kernel.mem_communicatingClass_iff _ _).mpr (Kernel.Communicates.refl _)

theorem isClosedSet_dom1CommunicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    (dom1Kernel lam1 lam2 p1 p2).IsClosedSet (dom1CommunicatingClass lam1 lam2 p1 p2) := by
  rw [dom1CommunicatingClass, Kernel.isClosedSet_communicatingClass_iff]
  exact fun y _ ↦ reaches_initTwoQueueState_dom1Kernel hl1 hl2 hp1 hp2 y

theorem isMarkovKernel_dom1CommunicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    IsMarkovKernel ((dom1Kernel lam1 lam2 p1 p2).subtype
      ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) :=
  (Kernel.isMarkovKernel_subtype_communicatingClass_iff initTwoQueueState).mpr
    fun y _ ↦ reaches_initTwoQueueState_dom1Kernel hl1 hl2 hp1 hp2 y

theorem isIrreducible_dom1Kernel_communicatingClass (lam1 lam2 p1 p2 : unitInterval) :
    Kernel.IsIrreducible Measure.count ((dom1Kernel lam1 lam2 p1 p2).subtype
      ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) :=
  Kernel.isIrreducible_subtype_communicatingClass initTwoQueueState

/-- `initTwoQueueState` has a strictly positive self-transition probability under `dom1Kernel`
whenever $\lambda_1, \lambda_2 \in (0, 1)$ and $p_1, p_2 \in [0, 1]$. -/
theorem dom1Kernel_initTwoQueueState_self_pos {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1) :
    0 < dom1Kernel lam1 lam2 p1 p2 initTwoQueueState {initTwoQueueState} := by
  let b1 : Bool := decide (0 < (p1 : ℝ))
  let b2 : Bool := decide (0 < (p2 : ℝ))
  have hb1 : 0 < bernoulliWeight (p1 : ℝ) b1 := by
    by_cases hp1 : 0 < (p1 : ℝ)
    · simp [b1, hp1]
    · have hp1_0 : (p1 : ℝ) = 0 := le_antisymm (not_lt.mp hp1) p1.2.1
      simp [b1, hp1_0]
  have hb2 : 0 < bernoulliWeight (p2 : ℝ) b2 := by
    by_cases hp2 : 0 < (p2 : ℝ)
    · simp [b2, hp2]
    · have hp2_0 : (p2 : ℝ) = 0 := le_antisymm (not_lt.mp hp2) p2.2.1
      simp [b2, hp2_0]
  have hw : 0 < slotWeight lam1 lam2 p1 p2 (false, false, b1, b2) := by
    rw [slotWeight_def]
    simp only [bernoulliWeight_false]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2)) hb1) hb2
  have hstep : dom1SlotStep initTwoQueueState (false, false, b1, b2) = initTwoQueueState := by
    cases b1 <;> cases b2 <;> simp [initTwoQueueState_def, dom1SlotStep_def]
  rw [dom1Kernel_apply_singleton, dom1Transition_def, innovationTransition_apply,
    ENNReal.ofReal_pos]
  refine lt_of_lt_of_le (by simp [hstep, hw])
    (single_le_sum (fun b _ ↦ ?_) (mem_univ (false, false, b1, b2)))
  exact Set.indicator_nonneg (fun _ _ ↦ (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 b) _

/-- The restricted `dom1Kernel` on `dom1CommunicatingClass` is aperiodic whenever
$\lambda_1, \lambda_2 \in (0, 1)$ and $p_1, p_2 \in (0, 1]$. -/
theorem isAperiodic_dom1Kernel_communicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    ((dom1Kernel lam1 lam2 p1 p2).subtype
      ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass
        initTwoQueueState)).IsAperiodic := by
  have := isIrreducible_dom1Kernel_communicatingClass lam1 lam2 p1 p2
  rw [Kernel.isAperiodic_iff_period_eq_one
    ⟨initTwoQueueState, mem_dom1CommunicatingClass_self _ _ _ _⟩]
  rw [Kernel.period_subtype _ (isClosedSet_dom1CommunicatingClass hl1 hl2 hp1 hp2)]
  exact Kernel.period_eq_one_of_pos_apply (dom1Kernel_initTwoQueueState_self_pos hl1 hl2)

private lemma dom1SlotStep_valid_retransmit {s : TwoQueueState} (a : SlotInnovation) :
    (dom1SlotStep s a).phase = .retransmit → 1 ≤ (dom1SlotStep s a).q1 := by
  rcases s with ⟨q1, q2, _ | _⟩
  · simp only [dom1SlotStep_def]
    cases hq1 : decide (0 < q1 + if a.1 then 1 else 0)
    · cases a.2.2.1 <;> cases a.2.2.2 <;> simp
    · have hpos : 0 < q1 + if a.1 then 1 else 0 := of_decide_eq_true hq1
      cases a.2.2.1 <;> cases a.2.2.2 <;> simp; omega
  · simp [dom1SlotStep_def]

private lemma one_le_q1_of_mem_dom1CommunicatingClass_retransmit
    {lam1 lam2 p1 p2 : unitInterval} {s : TwoQueueState}
    (hs : s ∈ dom1CommunicatingClass lam1 lam2 p1 p2) (hph : s.phase = .retransmit) :
    1 ≤ s.q1 := by
  have hreach : (dom1Kernel lam1 lam2 p1 p2).Reaches initTwoQueueState s :=
    ((Kernel.communicates_def _ _).mp ((Kernel.mem_communicatingClass_iff _ _).mp hs)).1
  obtain ⟨n, hn⟩ := (Kernel.reaches_def _ _).mp hreach
  suffices h : ∀ n : ℕ, ∀ t : TwoQueueState,
      0 < ((dom1Kernel lam1 lam2 p1 p2) ^ n) initTwoQueueState {t} →
      t.phase = .retransmit → 1 ≤ t.q1 from h n s hn hph
  intro n; induction n with
  | zero =>
    intro t ht htph
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton t)] at ht
    by_cases heq : t = initTwoQueueState
    · subst heq; rw [initTwoQueueState_def] at htph; cases htph
    · simp [Set.notMem_singleton_iff.mpr (Ne.symm heq)] at ht
  | succ n _ =>
    intro t ht htph
    rw [Kernel.pow_add_apply_eq_lintegral (dom1Kernel lam1 lam2 p1 p2) n 1
      initTwoQueueState (measurableSet_singleton t), pow_one, lintegral_countable'] at ht
    have hex : ∃ u : TwoQueueState,
        0 < (dom1Kernel lam1 lam2 p1 p2) u {t} *
          ((dom1Kernel lam1 lam2 p1 p2) ^ n) initTwoQueueState {u} := by
      by_contra hall; push Not at hall
      have h0 : (∑' u : TwoQueueState, (dom1Kernel lam1 lam2 p1 p2) u {t} *
          ((dom1Kernel lam1 lam2 p1 p2) ^ n) initTwoQueueState {u}) = 0 :=
        tsum_eq_zero_iff.mpr fun u ↦ nonpos_iff_eq_zero.mp (hall u)
      rw [h0] at ht; exact lt_irrefl 0 ht
    obtain ⟨u, hu⟩ := hex
    have hu1 : 0 < (dom1Kernel lam1 lam2 p1 p2) u {t} :=
      pos_iff_ne_zero.mpr (left_ne_zero_of_mul hu.ne')
    rw [dom1Kernel_apply_singleton, ENNReal.ofReal_pos] at hu1
    obtain ⟨a, _, rfl⟩ := exists_eq_of_innovationTransition_pos hu1
      (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
    exact dom1SlotStep_valid_retransmit a htph

private lemma summable_and_tsum_dom1Subtype_mul {lam1 lam2 p1 p2 : unitInterval}
    (hclosed : (dom1Kernel lam1 lam2 p1 p2).IsClosedSet (dom1CommunicatingClass lam1 lam2 p1 p2))
    (hC : MeasurableSet ((dom1Kernel lam1 lam2 p1 p2).communicatingClass initTwoQueueState))
    (x : dom1CommunicatingClass lam1 lam2 p1 p2) (g : TwoQueueState → ℝ) :
    Summable (fun y : dom1CommunicatingClass lam1 lam2 p1 p2 ↦
      (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x).real {y} * g y.1) ∧
    (∑' y : dom1CommunicatingClass lam1 lam2 p1 p2,
      (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x).real {y} * g y.1) =
      ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * g (dom1SlotStep x.1 a) := by
  have hreal (y : dom1CommunicatingClass lam1 lam2 p1 p2) :
      (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x).real {y} =
        dom1Transition lam1 lam2 p1 p2 x.1 y.1 := by
    rw [measureReal_def, Kernel.subtype_apply_singleton, dom1Kernel_apply_singleton,
      dom1Transition_def, ENNReal.toReal_ofReal (innovationTransition_nonneg
        (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 x.1 y.1)]
  simp_rw [hreal]
  let fStep : {a : SlotInnovation // 0 < slotWeight lam1 lam2 p1 p2 a} →
      dom1CommunicatingClass lam1 lam2 p1 p2 := fun a ↦
    ⟨dom1SlotStep x.1 a.1, hclosed.mem_of_reaches hC x.2 (dom1Kernel_step_pos a.2)⟩
  let S : Finset (dom1CommunicatingClass lam1 lam2 p1 p2) := univ.image fStep
  have hzero : ∀ y ∉ S, dom1Transition lam1 lam2 p1 p2 x.1 y.1 * g y.1 = 0 := by
    intro y hy
    rw [dom1Transition_def, innovationTransition_eq_sum_ite]
    have h0 : (∑ a : SlotInnovation,
        if dom1SlotStep x.1 a = y.1 then slotWeight lam1 lam2 p1 p2 a else 0) = 0 := by
      refine sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      by_contra hwa
      have hpos : 0 < slotWeight lam1 lam2 p1 p2 a :=
        lt_of_le_of_ne (slotWeight_nonneg lam1.2 lam2.2 p1.2 p2.2 a) (Ne.symm hwa)
      exact hy (mem_image.mpr ⟨⟨a, hpos⟩, mem_univ _, Subtype.ext h⟩)
    rw [h0, zero_mul]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  simp_rw [dom1Transition_def, innovationTransition_eq_sum_ite, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases hwa : slotWeight lam1 lam2 p1 p2 a = 0
  · simp [hwa]
  · have hpos : 0 < slotWeight lam1 lam2 p1 p2 a :=
      lt_of_le_of_ne (slotWeight_nonneg lam1.2 lam2.2 p1.2 p2.2 a) (Ne.symm hwa)
    let ya : dom1CommunicatingClass lam1 lam2 p1 p2 := fStep ⟨a, hpos⟩
    have hyaS : ya ∈ S := mem_image.mpr ⟨⟨a, hpos⟩, mem_univ _, rfl⟩
    rw [sum_eq_single ya
      (fun y _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne.symm)
      (fun hnot ↦ absurd hyaS hnot)]
    simp [ya, fStep]

private lemma tsum_dom1Subtype_mul_sub {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hC : MeasurableSet ((dom1Kernel lam1 lam2 p1 p2).communicatingClass initTwoQueueState))
    (x : dom1CommunicatingClass lam1 lam2 p1 p2) (g : TwoQueueState → ℝ) :
    (∑' y : dom1CommunicatingClass lam1 lam2 p1 p2,
      (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x).real {y} * (g y.1 - g x.1)) =
      ∑ a : SlotInnovation,
        slotWeight lam1 lam2 p1 p2 a * (g (dom1SlotStep x.1 a) - g x.1) := by
  have : IsMarkovKernel ((dom1Kernel lam1 lam2 p1 p2).subtype hC) :=
    isMarkovKernel_dom1CommunicatingClass hl1 hl2 hp1 hp2
  have hclosed := isClosedSet_dom1CommunicatingClass hl1 hl2 hp1 hp2
  obtain ⟨hs_g, htsum_g⟩ := summable_and_tsum_dom1Subtype_mul hclosed hC x g
  have hprob : Summable (fun y : dom1CommunicatingClass lam1 lam2 p1 p2 ↦
        (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x).real {y}) ∧
      (∑' y : dom1CommunicatingClass lam1 lam2 p1 p2,
        (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x).real {y}) = 1 := by
    have h1 : ∑' y : dom1CommunicatingClass lam1 lam2 p1 p2,
        ((dom1Kernel lam1 lam2 p1 p2).subtype hC) x {y} = 1 := by
      simpa only [Set.indicator_univ, measure_univ] using
        Measure.tsum_indicator_apply_singleton (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x)
          Set.univ MeasurableSet.univ
    have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
    refine ⟨hs, ENNReal.ofReal_eq_one.mp <| by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (f := fun y ↦ (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x).real {y})
        (fun _ ↦ ENNReal.toReal_nonneg) hs]
      exact (tsum_congr fun y ↦ by
        rw [Measure.real_def,
          ENNReal.ofReal_toReal (measure_ne_top (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x)
            {y})]).trans h1⟩
  simp_rw [mul_sub]
  rw [hs_g.tsum_sub (hprob.1.mul_right (g x.1)), tsum_mul_right, hprob.2, one_mul, htsum_g]
  have hgx : g x.1 = ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * g x.1 := by
    rw [← sum_mul, (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).2, one_mul]
  conv_lhs => rw [hgx]
  exact (sum_sub_distrib _ _).symm

private lemma dom1Subtype_real_eq_zero_of_step_le {lam1 lam2 p1 p2 : unitInterval}
    {g : TwoQueueState → ℝ} {d : ℝ} (hstep : ∀ s a, |g (dom1SlotStep s a) - g s| ≤ d)
    (hC : MeasurableSet ((dom1Kernel lam1 lam2 p1 p2).communicatingClass initTwoQueueState))
    (x y : dom1CommunicatingClass lam1 lam2 p1 p2) (hgt : d < |g x.1 - g y.1|) :
    (((dom1Kernel lam1 lam2 p1 p2).subtype hC) x).real {y} = 0 := by
  by_contra hne
  rw [measureReal_def, Kernel.subtype_apply_singleton, dom1Kernel_apply_singleton,
    dom1Transition_def, ENNReal.toReal_ofReal (innovationTransition_nonneg
      (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 x.1 y.1)] at hne
  have hpos : 0 < dom1Transition lam1 lam2 p1 p2 x.1 y.1 :=
    lt_of_le_of_ne (innovationTransition_nonneg
      (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 x.1 y.1) (Ne.symm hne)
  obtain ⟨a, _, hy⟩ := exists_eq_of_innovationTransition_pos hpos
    (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
  have hb := hstep x.1 a; rw [hy, abs_sub_comm] at hb; linarith

private noncomputable def dom1LyapunovL1 (p2 : ℝ) (s : TwoQueueState) : ℝ :=
  p2 * (1 + p2) * (s.q1 : ℝ) + (s.q2 : ℝ) -
    p2 ^ 2 * (if s.phase = .retransmit then 1 else 0) + 1

private noncomputable def dom1LyapunovL2 (p1 p2 : ℝ) (s : TwoQueueState) : ℝ :=
  (s.q1 : ℝ) - ((1 - p1 * (1 - p2)) / (1 + p1 * p2)) *
    (if s.phase = .retransmit then 1 else 0) + 1

private noncomputable def dom1LyapunovV1 (p1 p2 M : ℝ) (s : TwoQueueState) : ℝ :=
  dom1LyapunovL1 p2 s ^ 2 + M * dom1LyapunovL2 p1 p2 s ^ 2

private lemma dom1LyapunovL1_nonneg {p2 : ℝ} (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1) (s : TwoQueueState) :
    0 ≤ dom1LyapunovL1 p2 s := by
  dsimp only [dom1LyapunovL1]
  have h1 : 0 ≤ p2 * (1 + p2) * (s.q1 : ℝ) :=
    mul_nonneg (mul_nonneg hp2.1 (by linarith [hp2.1])) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (s.q2 : ℝ) := Nat.cast_nonneg _
  have h3 : p2 ^ 2 * (if s.phase = .retransmit then (1 : ℝ) else 0) ≤ 1 := by
    cases s.phase <;> simp only [↓reduceIte, reduceCtorEq, mul_zero, mul_one] <;>
      nlinarith [hp2.1, hp2.2]
  linarith

private lemma dom1LyapunovL2_nonneg {p1 p2 : ℝ} (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1)
    (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1) (s : TwoQueueState) :
    0 ≤ dom1LyapunovL2 p1 p2 s := by
  dsimp only [dom1LyapunovL2]
  have h1 : 0 ≤ (s.q1 : ℝ) := Nat.cast_nonneg _
  have hden : 0 < 1 + p1 * p2 := by nlinarith [hp1.1, hp2.1]
  have hgam : (1 - p1 * (1 - p2)) / (1 + p1 * p2) ≤ 1 := by
    rw [div_le_one hden]; nlinarith [hp1.1, hp2.1]
  have h2 : ((1 - p1 * (1 - p2)) / (1 + p1 * p2)) *
      (if s.phase = .retransmit then (1 : ℝ) else 0) ≤ 1 := by
    cases s.phase <;> simp [hgam]
  linarith

private lemma dom1SlotStep_coord_abs_le (s : TwoQueueState) (a : SlotInnovation) :
    |((dom1SlotStep s a).q1 : ℝ) - (s.q1 : ℝ)| ≤ 1 ∧
      |((dom1SlotStep s a).q2 : ℝ) - (s.q2 : ℝ)| ≤ 1 ∧
      |((if (dom1SlotStep s a).phase = .retransmit then (1 : ℝ) else 0) -
        (if s.phase = .retransmit then 1 else 0))| ≤ 1 := by
  rcases s with ⟨q1, q2, _ | _⟩
  · rcases a with ⟨a1, a2, t1, t2⟩
    have hq1_sub : |((q1 + (if a1 then 1 else 0) - 1 : ℕ) : ℝ) - (q1 : ℝ)| ≤ 1 := by
      cases q1 <;> cases a1 <;> simp
    have hq1_add : |((q1 + (if a1 then 1 else 0) : ℕ) : ℝ) - (q1 : ℝ)| ≤ 1 := by
      cases a1 <;> simp
    have hq2_sub : |((q2 + (if a2 then 1 else 0) - 1 : ℕ) : ℝ) - (q2 : ℝ)| ≤ 1 := by
      cases q2 <;> cases a2 <;> simp
    have hq2_add : |((q2 + (if a2 then 1 else 0) : ℕ) : ℝ) - (q2 : ℝ)| ≤ 1 := by
      cases a2 <;> simp
    simp only [dom1SlotStep_def]
    cases t1 <;> cases t2
    · simp only [Bool.and_false]
      exact ⟨hq1_add, hq2_add, by norm_num⟩
    · simp only [Bool.and_false]
      exact ⟨hq1_add, hq2_sub, by norm_num⟩
    · by_cases hpos : 0 < q1 + if a1 then 1 else 0
      · simp only [hpos, decide_true, Bool.true_and]
        exact ⟨hq1_sub, hq2_add, by norm_num⟩
      · simp only [hpos, decide_false, Bool.false_and]
        exact ⟨hq1_add, hq2_add, by norm_num⟩
    · by_cases hpos : 0 < q1 + if a1 then 1 else 0
      · simp only [hpos, decide_true, Bool.true_and]
        exact ⟨hq1_add, hq2_add, by norm_num⟩
      · simp only [hpos, decide_false, Bool.false_and]
        exact ⟨hq1_add, hq2_sub, by norm_num⟩
  · have hq1_sub : |((q1 + (if a.1 then 1 else 0) - 1 : ℕ) : ℝ) - (q1 : ℝ)| ≤ 1 := by
      cases q1 <;> cases a.1 <;> simp
    have hq2_add : |((q2 + (if a.2.1 then 1 else 0) : ℕ) : ℝ) - (q2 : ℝ)| ≤ 1 := by
      cases a.2.1 <;> simp
    simp only [dom1SlotStep_def]
    exact ⟨hq1_sub, hq2_add, by norm_num⟩

private lemma dom1LyapunovL1_step_abs_le {p2 : ℝ} (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    (s : TwoQueueState) (a : SlotInnovation) :
    |dom1LyapunovL1 p2 (dom1SlotStep s a) - dom1LyapunovL1 p2 s| ≤ 4 := by
  obtain ⟨hq1, hq2, hph⟩ := dom1SlotStep_coord_abs_le s a
  have hα : 0 ≤ p2 * (1 + p2) ∧ p2 * (1 + p2) ≤ 2 :=
    ⟨mul_nonneg hp2.1 (by linarith [hp2.1]), by nlinarith [hp2.1, hp2.2]⟩
  have hβ : 0 ≤ p2 ^ 2 ∧ p2 ^ 2 ≤ 1 := ⟨sq_nonneg p2, by nlinarith [hp2.1, hp2.2]⟩
  have heq : dom1LyapunovL1 p2 (dom1SlotStep s a) - dom1LyapunovL1 p2 s =
      p2 * (1 + p2) * (((dom1SlotStep s a).q1 : ℝ) - s.q1) + (((dom1SlotStep s a).q2 : ℝ) - s.q2) -
        p2 ^ 2 * ((if (dom1SlotStep s a).phase = .retransmit then (1 : ℝ) else 0) -
          (if s.phase = .retransmit then 1 else 0)) := by dsimp only [dom1LyapunovL1]; ring
  rw [heq, sub_eq_add_neg]
  have h1 := abs_add_le
    (p2 * (1 + p2) * (((dom1SlotStep s a).q1 : ℝ) - s.q1) + (((dom1SlotStep s a).q2 : ℝ) - s.q2))
    (-(p2 ^ 2 * ((if (dom1SlotStep s a).phase = .retransmit then (1 : ℝ) else 0) -
      (if s.phase = .retransmit then 1 else 0))))
  have h2 := abs_add_le
    (p2 * (1 + p2) * (((dom1SlotStep s a).q1 : ℝ) - s.q1)) (((dom1SlotStep s a).q2 : ℝ) - s.q2)
  rw [abs_neg, abs_mul, abs_of_nonneg hβ.1] at h1
  rw [abs_mul, abs_of_nonneg hα.1] at h2
  nlinarith

private lemma dom1LyapunovL2_step_abs_le {p1 p2 : ℝ} (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1)
    (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1) (s : TwoQueueState) (a : SlotInnovation) :
    |dom1LyapunovL2 p1 p2 (dom1SlotStep s a) - dom1LyapunovL2 p1 p2 s| ≤ 2 := by
  obtain ⟨hq1, _, hph⟩ := dom1SlotStep_coord_abs_le s a
  have hden : 0 < 1 + p1 * p2 := by nlinarith [hp1.1, hp2.1]
  have hγ0 : 0 ≤ (1 - p1 * (1 - p2)) / (1 + p1 * p2) :=
    div_nonneg (by nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]) hden.le
  have hγ1 : (1 - p1 * (1 - p2)) / (1 + p1 * p2) ≤ 1 := by
    rw [div_le_one hden]; nlinarith [hp1.1, hp2.1]
  have heq : dom1LyapunovL2 p1 p2 (dom1SlotStep s a) - dom1LyapunovL2 p1 p2 s =
      (((dom1SlotStep s a).q1 : ℝ) - s.q1) - ((1 - p1 * (1 - p2)) / (1 + p1 * p2)) *
        ((if (dom1SlotStep s a).phase = .retransmit then (1 : ℝ) else 0) -
          (if s.phase = .retransmit then 1 else 0)) := by dsimp only [dom1LyapunovL2]; ring
  rw [heq]
  have h1 := abs_sub (((dom1SlotStep s a).q1 : ℝ) - s.q1)
    (((1 - p1 * (1 - p2)) / (1 + p1 * p2)) *
      ((if (dom1SlotStep s a).phase = .retransmit then (1 : ℝ) else 0) -
        (if s.phase = .retransmit then 1 else 0)))
  rw [abs_mul, abs_of_nonneg hγ0] at h1
  nlinarith

private lemma sum_slotWeight_mul_dom1LyapunovL1_sub_of_pos (lam1 lam2 p1 p2 : ℝ)
    {s : TwoQueueState} (hs : s.phase = .retransmit → 1 ≤ s.q1) (hq2 : 1 ≤ s.q2) :
    ∑ a : SlotInnovation,
      slotWeight lam1 lam2 p1 p2 a *
        (dom1LyapunovL1 p2 (dom1SlotStep s a) - dom1LyapunovL1 p2 s) =
      lam2 - p2 * (1 - lam1 - lam1 * p2) := by
  rcases s with ⟨q1, q2, _ | _⟩
  · dsimp at hq2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q2 ≠ 0)
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, slotWeight_def, bernoulliWeight_true, bernoulliWeight_false,
      dom1LyapunovL1, dom1SlotStep_def]
    cases q1 <;> simp <;> ring
  · dsimp at hs hq2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q2 ≠ 0)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hs rfl; omega : q1 ≠ 0)
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, slotWeight_def, bernoulliWeight_true, bernoulliWeight_false,
      dom1LyapunovL1, dom1SlotStep_def]
    simp; ring

private lemma sum_slotWeight_mul_dom1LyapunovL1_sub_ge {lam1 lam2 p1 p2 : ℝ}
    (hl1 : lam1 ∈ Set.Icc (0 : ℝ) 1) (hl2 : lam2 ∈ Set.Icc (0 : ℝ) 1)
    (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    {s : TwoQueueState} (hs : s.phase = .retransmit → 1 ≤ s.q1) :
    lam2 - p2 * (1 - lam1 - lam1 * p2) ≤
      ∑ a : SlotInnovation,
        slotWeight lam1 lam2 p1 p2 a *
          (dom1LyapunovL1 p2 (dom1SlotStep s a) - dom1LyapunovL1 p2 s) := by
  by_cases hq2 : 1 ≤ s.q2
  · exact (sum_slotWeight_mul_dom1LyapunovL1_sub_of_pos lam1 lam2 p1 p2 hs hq2).ge
  · have hq2_0 : s.q2 = 0 := by omega
    rw [← sum_slotWeight_mul_dom1LyapunovL1_sub_of_pos lam1 lam2 p1 p2
      (s := ⟨s.q1, 1, s.phase⟩) hs le_rfl]
    refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_
      (slotWeight_nonneg hl1 hl2 hp1 hp2 a)
    rcases s with ⟨q1, q2, _ | _⟩
    · dsimp at hq2_0; subst hq2_0
      dsimp only [dom1LyapunovL1, dom1SlotStep_def]
      rcases (decide (0 < q1 + if a.1 then 1 else 0) && a.2.2.1) with _ | _ <;>
        cases a.2.2.2 <;> cases a.2.1 <;> simp <;> split_ifs <;> linarith
    · dsimp at hq2_0; subst hq2_0; simp [dom1LyapunovL1, dom1SlotStep_def]; linarith

private lemma sum_slotWeight_mul_dom1LyapunovL2_sub_of_pos {lam1 lam2 p1 p2 : ℝ}
    (hpp : 1 + p1 * p2 ≠ 0) {s : TwoQueueState} (hq1 : 1 ≤ s.q1) :
    ∑ a : SlotInnovation,
      slotWeight lam1 lam2 p1 p2 a *
        (dom1LyapunovL2 p1 p2 (dom1SlotStep s a) - dom1LyapunovL2 p1 p2 s) =
      lam1 - p1 / (1 + p1 * p2) := by
  rcases s with ⟨q1, q2, ph⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by dsimp at hq1; omega : q1 ≠ 0)
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, slotWeight_def, bernoulliWeight_true, bernoulliWeight_false,
    dom1LyapunovL2, dom1SlotStep_def]
  cases ph <;> simp <;> field_simp <;> ring

private instance instFiniteQueuePhase : Finite QueuePhase :=
  Finite.of_equiv Bool
    ⟨fun | false => .firstTx | true => .retransmit,
     fun | .firstTx => false | .retransmit => true,
     fun | false => rfl | true => rfl,
     fun | .firstTx => rfl | .retransmit => rfl⟩

/-- **Lemma 3.1 (positive recurrence):** if $\lambda_1, \lambda_2 \in (0, 1)$,
$p_1, p_2 \in (0, 1]$, and `dom1StableParams p1 p2 lam1 lam2` holds, every state in the closed
communicating class of `initTwoQueueState` under `dom1Kernel` is positive recurrent. -/
theorem isPositiveRecurrent_dom1CommunicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hstab : dom1StableParams p1 p2 lam1 lam2)
    (x₀ : dom1CommunicatingClass lam1 lam2 p1 p2) :
    @Kernel.IsPositiveRecurrent _ _
      ((dom1Kernel lam1 lam2 p1 p2).subtype
        ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState))
      (isMarkovKernel_dom1CommunicatingClass hl1 hl2 hp1 hp2) x₀ := by
  have : IsMarkovKernel ((dom1Kernel lam1 lam2 p1 p2).subtype
      ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) :=
    isMarkovKernel_dom1CommunicatingClass hl1 hl2 hp1 hp2
  have : Kernel.IsIrreducible Measure.count ((dom1Kernel lam1 lam2 p1 p2).subtype
      ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) :=
    isIrreducible_dom1Kernel_communicatingClass lam1 lam2 p1 p2
  have hclosed := isClosedSet_dom1CommunicatingClass hl1 hl2 hp1 hp2
  let hC := (dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState
  let K := (dom1Kernel lam1 lam2 p1 p2).subtype hC
  obtain ⟨hstab1, hstab2⟩ := dom1StableParams_iff.mp hstab
  set δ1 : ℝ := (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) - (lam1 : ℝ)
  set δ2 : ℝ := (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) - (lam2 : ℝ)
  have hδ1 : 0 < δ1 := sub_pos.mpr hstab1
  have hδ2 : 0 < δ2 := sub_pos.mpr hstab2
  let M : ℝ := (Nat.ceil (9 / δ1) + 1 : ℕ)
  have hM_pos : 0 < M := by positivity
  have hMδ1 : 9 ≤ M * δ1 := by
    have h1 : 9 / δ1 ≤ M := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_succ _))
    have := (div_le_iff₀ hδ1).mp h1
    linarith
  let N : ℕ := Nat.ceil ((25 + 8 * M) / (2 * min δ1 δ2))
  let A : Set (dom1CommunicatingClass lam1 lam2 p1 p2) := {x | x.1.q1 ≤ N ∧ x.1.q2 ≤ N}
  have hA_fin : A.Finite := by
    let φ : dom1CommunicatingClass lam1 lam2 p1 p2 → Fin (N + 1) × Fin (N + 1) × QueuePhase :=
      fun x ↦ (⟨min x.1.q1 N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
        ⟨min x.1.q2 N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, x.1.phase)
    refine Set.Finite.of_injOn (s := A) (t := Set.univ) (f := φ) (fun _ _ ↦ Set.mem_univ _)
      (fun x hx y hy hxy ↦ ?_) Set.finite_univ
    have hq1 : x.1.q1 = y.1.q1 := by
      have hx1 : x.1.q1 ≤ N := hx.1
      have hy1 : y.1.q1 ≤ N := hy.1
      have h1 := congrArg (fun z ↦ z.1.1) hxy; dsimp only [φ] at h1; omega
    have hq2 : x.1.q2 = y.1.q2 := by
      have hx2 : x.1.q2 ≤ N := hx.2
      have hy2 : y.1.q2 ≤ N := hy.2
      have h2 := congrArg (fun z ↦ z.2.1.1) hxy; dsimp only [φ] at h2; omega
    exact Subtype.ext (TwoQueueState.ext hq1 hq2 (congrArg (fun z ↦ z.2.2) hxy))
  have hA_ne : A.Nonempty :=
    ⟨⟨initTwoQueueState, mem_dom1CommunicatingClass_self _ _ _ _⟩,
      by simp [A, initTwoQueueState_def]⟩
  let V : dom1CommunicatingClass lam1 lam2 p1 p2 → ℝ := fun x ↦ dom1LyapunovV1 p1 p2 M x.1
  have hV_nonneg : ∀ x, 0 ≤ V x := fun x ↦ by
    dsimp only [V, dom1LyapunovV1]
    nlinarith [sq_nonneg (dom1LyapunovL1 p2 x.1), sq_nonneg (dom1LyapunovL2 p1 p2 x.1)]
  refine Kernel.isPositiveRecurrent_of_foster_real K A hA_fin hA_ne 1 zero_lt_one V hV_nonneg
    (fun x hx ↦ ?_)
    (fun a _ ↦ (summable_and_tsum_dom1Subtype_mul hclosed hC a (dom1LyapunovV1 p1 p2 M)).1) x₀
  obtain ⟨hs_V, htsum_V⟩ := summable_and_tsum_dom1Subtype_mul hclosed hC x (dom1LyapunovV1 p1 p2 M)
  refine ⟨hs_V, ?_⟩
  rw [htsum_V]
  have hw_hyps := slotWeight_unitInterval_hyps lam1 lam2 p1 p2
  have hV_expand : (∑ a : SlotInnovation,
      slotWeight lam1 lam2 p1 p2 a * dom1LyapunovV1 p1 p2 M (dom1SlotStep x.1 a)) - V x =
      (2 * dom1LyapunovL1 p2 x.1 *
        (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (dom1LyapunovL1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL1 p2 x.1)) +
        ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (dom1LyapunovL1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL1 p2 x.1) ^ 2) +
      M * (2 * dom1LyapunovL2 p1 p2 x.1 *
        (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL2 p1 p2 x.1)) +
        ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL2 p1 p2 x.1) ^ 2) := by
    have h1 : V x = ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * V x := by
      rw [← sum_mul, hw_hyps.2, one_mul]
    have hterm_eq (a : SlotInnovation) :
        slotWeight lam1 lam2 p1 p2 a * dom1LyapunovV1 p1 p2 M (dom1SlotStep x.1 a) -
          slotWeight lam1 lam2 p1 p2 a * V x =
        (2 * dom1LyapunovL1 p2 x.1 *
          (slotWeight lam1 lam2 p1 p2 a *
            (dom1LyapunovL1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL1 p2 x.1)) +
          slotWeight lam1 lam2 p1 p2 a *
            (dom1LyapunovL1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL1 p2 x.1) ^ 2) +
        M * (2 * dom1LyapunovL2 p1 p2 x.1 *
          (slotWeight lam1 lam2 p1 p2 a *
            (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL2 p1 p2 x.1)) +
          slotWeight lam1 lam2 p1 p2 a *
            (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL2 p1 p2 x.1) ^ 2) := by
      dsimp only [V, dom1LyapunovV1]; ring
    rw [h1, ← sum_sub_distrib, sum_congr rfl fun a _ ↦ hterm_eq a]
    simp only [sum_add_distrib, Finset.mul_sum, mul_add]
  have hsq1 : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
      (dom1LyapunovL1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL1 p2 x.1) ^ 2) ≤ 16 := by
    calc _ ≤ ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * 16 :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
            have hb := dom1LyapunovL1_step_abs_le p2.2 x.1 a
            nlinarith [abs_nonneg (dom1LyapunovL1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL1 p2 x.1),
              sq_abs (dom1LyapunovL1 p2 (dom1SlotStep x.1 a) -
                dom1LyapunovL1 p2 x.1)]) (hw_hyps.1 a)
      _ = 16 := by rw [← sum_mul, hw_hyps.2, one_mul]
  have hsq2 : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
      (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL2 p1 p2 x.1) ^ 2) ≤ 4 := by
    calc _ ≤ ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * 4 :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
            have hb := dom1LyapunovL2_step_abs_le p1.2 p2.2 x.1 a
            nlinarith [abs_nonneg (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) -
              dom1LyapunovL2 p1 p2 x.1),
              sq_abs (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) -
                dom1LyapunovL2 p1 p2 x.1)]) (hw_hyps.1 a)
      _ = 4 := by rw [← sum_mul, hw_hyps.2, one_mul]
  have hvalid := one_le_q1_of_mem_dom1CommunicatingClass_retransmit x.2
  have hL1_nn := dom1LyapunovL1_nonneg p2.2 x.1
  have hL2_nn := dom1LyapunovL2_nonneg p1.2 p2.2 x.1
  have hL1_ge_q2 : (x.1.q2 : ℝ) ≤ dom1LyapunovL1 p2 x.1 := by
    dsimp only [dom1LyapunovL1]
    have h1 : 0 ≤ (p2 : ℝ) * (1 + (p2 : ℝ)) * (x.1.q1 : ℝ) :=
      mul_nonneg (mul_nonneg p2.2.1 (by linarith [p2.2.1])) (Nat.cast_nonneg _)
    have h2 : (p2 : ℝ) ^ 2 * (if x.1.phase = .retransmit then (1 : ℝ) else 0) ≤ 1 := by
      cases x.1.phase <;> simp only [↓reduceIte, reduceCtorEq, mul_zero, mul_one] <;>
        nlinarith [p2.2.1, p2.2.2]
    linarith
  have hL2_ge_q1 : (x.1.q1 : ℝ) ≤ dom1LyapunovL2 p1 p2 x.1 := by
    dsimp only [dom1LyapunovL2]
    have hden : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
    have hgam : (1 - (p1 : ℝ) * (1 - (p2 : ℝ))) / (1 + (p1 : ℝ) * (p2 : ℝ)) ≤ 1 := by
      rw [div_le_one hden]; nlinarith [p1.2.1, p2.2.1]
    have h2 : ((1 - (p1 : ℝ) * (1 - (p2 : ℝ))) / (1 + (p1 : ℝ) * (p2 : ℝ))) *
        (if x.1.phase = .retransmit then (1 : ℝ) else 0) ≤ 1 := by
      cases x.1.phase <;> simp [hgam]
    linarith
  have hx_not : ¬ (x.1.q1 ≤ N ∧ x.1.q2 ≤ N) := hx
  have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  have hN_mul : 25 + 8 * M ≤ 2 * min δ1 δ2 * (N : ℝ) := by
    have := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil ((25 + 8 * M) / (2 * min δ1 δ2)))
    linarith
  by_cases hq1_zero : x.1.q1 = 0
  · have hph_F : x.1.phase = .firstTx := by
      cases hph : x.1.phase
      · rfl
      · exfalso; have := hvalid hph; omega
    have hq2_gt : N < x.1.q2 := by omega
    have hdrift1 := sum_slotWeight_mul_dom1LyapunovL1_sub_of_pos lam1 lam2 p1 p2 hvalid (by omega)
    have hdrift2_le : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL2 p1 p2 x.1)) ≤ 2 := by
      calc _ ≤ ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * 2 :=
            sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (dom1LyapunovL2_step_abs_le p1.2 p2.2 x.1 a)) (hw_hyps.1 a)
        _ = 2 := by rw [← sum_mul, hw_hyps.2, one_mul]
    have hL2_eq1 : dom1LyapunovL2 p1 p2 x.1 = 1 := by
      rcases x with ⟨⟨q1, q2, ph⟩, _⟩; dsimp at hq1_zero hph_F; subst hq1_zero; subst hph_F
      simp [dom1LyapunovL2]
    have hq2_r : (N : ℝ) ≤ (x.1.q2 : ℝ) := by exact_mod_cast hq2_gt.le
    have hmin2 : min δ1 δ2 ≤ δ2 := min_le_right _ _
    have hterm1 : 2 * dom1LyapunovL1 p2 x.1 *
        ((lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ))) ≤
        -2 * δ2 * (x.1.q2 : ℝ) := by
      rw [show (lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) = -δ2 by
        dsimp [δ2]; ring]; nlinarith
    rw [hL2_eq1] at hdrift2_le hsq2
    rw [← sub_nonpos, add_sub_assoc, hV_expand, hdrift1, hL2_eq1]; nlinarith
  · have hq1_pos : 1 ≤ x.1.q1 := Nat.one_le_iff_ne_zero.mpr hq1_zero
    have hpp : 1 + (p1 : ℝ) * (p2 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
    have hdrift2 := sum_slotWeight_mul_dom1LyapunovL2_sub_of_pos (lam1 := lam1) (lam2 := lam2)
      hpp hq1_pos
    have hterm2 : 2 * dom1LyapunovL2 p1 p2 x.1 *
        ((lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ))) ≤ -2 * δ1 * (x.1.q1 : ℝ) := by
      rw [show (lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) = -δ1 by dsimp [δ1]; ring]
      nlinarith
    by_cases hq2_zero : x.1.q2 = 0
    · have hq1_gt : N < x.1.q1 := by omega
      have hq1_r : (N : ℝ) ≤ (x.1.q1 : ℝ) := by exact_mod_cast hq1_gt.le
      have hmin1 : min δ1 δ2 ≤ δ1 := min_le_left _ _
      have hdrift1_le : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (dom1LyapunovL1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL1 p2 x.1)) ≤ 4 := by
        calc _ ≤ ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * 4 :=
              sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans (dom1LyapunovL1_step_abs_le p2.2 x.1 a)) (hw_hyps.1 a)
          _ = 4 := by rw [← sum_mul, hw_hyps.2, one_mul]
      have hL1_le : dom1LyapunovL1 p2 x.1 ≤ 2 * (x.1.q1 : ℝ) + 1 := by
        dsimp only [dom1LyapunovL1]
        have hp2_le : (p2 : ℝ) * (1 + (p2 : ℝ)) ≤ 2 := by nlinarith only [p2.2.1, p2.2.2]
        have h1 : (p2 : ℝ) * (1 + (p2 : ℝ)) * (x.1.q1 : ℝ) ≤ 2 * (x.1.q1 : ℝ) :=
          mul_le_mul_of_nonneg_right hp2_le (Nat.cast_nonneg _)
        have h3 : 0 ≤ (p2 : ℝ) ^ 2 * (if x.1.phase = .retransmit then (1 : ℝ) else 0) := by
          cases x.1.phase <;> simp only [↓reduceIte, reduceCtorEq, mul_zero, mul_one] <;>
            positivity
        rw [hq2_zero]; simp only [Nat.cast_zero, add_zero]; linarith only [h1, h3]
      have hterm1_le : 2 * dom1LyapunovL1 p2 x.1 *
          (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            (dom1LyapunovL1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL1 p2 x.1)) ≤
          16 * (x.1.q1 : ℝ) + 8 := by
        calc _ ≤ 2 * dom1LyapunovL1 p2 x.1 * 4 :=
              mul_le_mul_of_nonneg_left hdrift1_le (by linarith only [hL1_nn])
          _ ≤ 2 * (2 * (x.1.q1 : ℝ) + 1) * 4 := by linarith only [hL1_le]
          _ = 16 * (x.1.q1 : ℝ) + 8 := by ring
      have hM2 : (M : ℝ) * (2 * dom1LyapunovL2 p1 p2 x.1 *
          ((lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ))) +
          ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL2 p1 p2 x.1) ^ 2) ≤
          -2 * (M : ℝ) * δ1 * (x.1.q1 : ℝ) + 4 * (M : ℝ) := by
        calc _ ≤ (M : ℝ) * (-2 * δ1 * (x.1.q1 : ℝ) + 4) :=
              mul_le_mul_of_nonneg_left (by linarith only [hterm2, hsq2]) (Nat.cast_nonneg _)
          _ = -2 * (M : ℝ) * δ1 * (x.1.q1 : ℝ) + 4 * (M : ℝ) := by ring
      have hMδ1_q1 : 18 * (x.1.q1 : ℝ) ≤ 2 * (M : ℝ) * δ1 * (x.1.q1 : ℝ) := by
        have h18 : (18 : ℝ) ≤ 2 * (M : ℝ) * δ1 := by linarith only [hMδ1]
        exact mul_le_mul_of_nonneg_right h18 (Nat.cast_nonneg _)
      have hδ1_le_one : δ1 ≤ 1 := by
        dsimp only [δ1]
        have hden1 : 1 ≤ 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith only [p1.2.1, p2.2.1]
        have hdiv1 : (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) ≤ 1 := by
          rw [div_le_one (by linarith only [hden1])]; linarith only [p1.2.2, hden1]
        linarith only [hdiv1, lam1.2.1]
      have h2q1 : 25 + 8 * (M : ℝ) ≤ 2 * (x.1.q1 : ℝ) := by
        have hmin1_le1 : min δ1 δ2 ≤ 1 := hmin1.trans hδ1_le_one
        have hmul1 : 2 * min δ1 δ2 * (N : ℝ) ≤ 2 * 1 * (x.1.q1 : ℝ) :=
          mul_le_mul (by linarith only [hmin1_le1]) hq1_r (Nat.cast_nonneg _) (by positivity)
        linarith only [hN_mul, hmul1]
      rw [← sub_nonpos, add_sub_assoc, hV_expand, hdrift2]
      linarith only [hterm1_le, hsq1, hM2, hMδ1_q1, h2q1, hM_pos]
    · have hdrift1 := sum_slotWeight_mul_dom1LyapunovL1_sub_of_pos lam1 lam2 p1 p2 hvalid
        (Nat.one_le_iff_ne_zero.mpr hq2_zero)
      have hterm1 : 2 * dom1LyapunovL1 p2 x.1 *
          ((lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ))) ≤
          -2 * δ2 * (x.1.q2 : ℝ) := by
        have hcoef1 : (lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) = -δ2 := by
          dsimp [δ2]; ring
        rw [hcoef1]
        have hq2_le : -2 * δ2 * dom1LyapunovL1 p2 x.1 ≤ -2 * δ2 * (x.1.q2 : ℝ) := by nlinarith
        linarith
      have hbig : 25 + 8 * (M : ℝ) ≤ 2 * δ1 * (x.1.q1 : ℝ) + 2 * δ2 * (x.1.q2 : ℝ) := by
        by_cases h1 : N < x.1.q1
        · have hq1_r : (N : ℝ) ≤ (x.1.q1 : ℝ) := by exact_mod_cast h1.le
          have hmin1 : min δ1 δ2 ≤ δ1 := min_le_left _ _
          have hle1 : 2 * min δ1 δ2 * (N : ℝ) ≤ 2 * δ1 * (x.1.q1 : ℝ) :=
            mul_le_mul (by linarith) hq1_r (Nat.cast_nonneg _) (by positivity)
          have hnn2 : 0 ≤ 2 * δ2 * (x.1.q2 : ℝ) := by positivity
          linarith
        · have h2 : N < x.1.q2 := by omega
          have hq2_r : (N : ℝ) ≤ (x.1.q2 : ℝ) := by exact_mod_cast h2.le
          have hmin2 : min δ1 δ2 ≤ δ2 := min_le_right _ _
          have hle2 : 2 * min δ1 δ2 * (N : ℝ) ≤ 2 * δ2 * (x.1.q2 : ℝ) :=
            mul_le_mul (by linarith) hq2_r (Nat.cast_nonneg _) (by positivity)
          have hnn1 : 0 ≤ 2 * δ1 * (x.1.q1 : ℝ) := by positivity
          linarith
      have h1_le_M : (1 : ℝ) ≤ (M : ℝ) := by dsimp [M]; exact_mod_cast Nat.le_add_left 1 _
      have hM2 : (M : ℝ) * (2 * dom1LyapunovL2 p1 p2 x.1 *
          ((lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ))) +
          ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            (dom1LyapunovL2 p1 p2 (dom1SlotStep x.1 a) - dom1LyapunovL2 p1 p2 x.1) ^ 2) ≤
          -2 * (M : ℝ) * δ1 * (x.1.q1 : ℝ) + 4 * (M : ℝ) := by
        calc _ ≤ (M : ℝ) * (-2 * δ1 * (x.1.q1 : ℝ) + 4) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          _ = -2 * (M : ℝ) * δ1 * (x.1.q1 : ℝ) + 4 * (M : ℝ) := by ring
      have hMδ1_q1 : 2 * δ1 * (x.1.q1 : ℝ) ≤ 2 * (M : ℝ) * δ1 * (x.1.q1 : ℝ) := by
        have hmul : 1 * (2 * δ1 * (x.1.q1 : ℝ)) ≤ (M : ℝ) * (2 * δ1 * (x.1.q1 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1_le_M (by positivity)
        linarith
      rw [← sub_nonpos, add_sub_assoc, hV_expand, hdrift1, hdrift2]; linarith

/-- **Lemma 3.1 (ambient positive recurrence):** if $\lambda_1, \lambda_2 \in
(0, 1)$, $p_1, p_2 \in (0, 1]$, and `dom1StableParams p1 p2 lam1 lam2` holds, every state in
`dom1CommunicatingClass` is positive recurrent for the ambient Markov kernel `dom1Kernel`. -/
theorem isPositiveRecurrent_dom1Kernel_of_dom1StableParams {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hstab : dom1StableParams p1 p2 lam1 lam2) :
    ∀ s ∈ dom1CommunicatingClass lam1 lam2 p1 p2,
      (dom1Kernel lam1 lam2 p1 p2).IsPositiveRecurrent s := by
  intro s hs
  let hmeas := (dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState
  let S₀ := dom1CommunicatingClass lam1 lam2 p1 p2
  let κ₀ := (dom1Kernel lam1 lam2 p1 p2).subtype hmeas
  have : IsMarkovKernel κ₀ := isMarkovKernel_dom1CommunicatingClass hl1 hl2 hp1 hp2
  have hpos_sub : κ₀.IsPositiveRecurrent ⟨s, hs⟩ :=
    isPositiveRecurrent_dom1CommunicatingClass hl1 hl2 hp1 hp2 hstab ⟨s, hs⟩
  have hmean_eq : κ₀.meanReturnTime ⟨s, hs⟩ = (dom1Kernel lam1 lam2 p1 p2).meanReturnTime s := by
    rw [Kernel.meanReturnTime_def, Kernel.meanReturnTime_def]
    have hlint := Kernel.lintegral_hittingAfter_markovChainLaw_subtype
      (dom1Kernel lam1 lam2 p1 p2) hmeas (Measure.dirac (⟨s, hs⟩ : S₀))
      (measurableSet_singleton s) 1
    have hpre : (Subtype.val ⁻¹' ({s} : Set TwoQueueState) : Set S₀) = {(⟨s, hs⟩ : S₀)} := by
      ext x; simp [Subtype.ext_iff]
    have hmap : Measure.map Subtype.val (Measure.dirac (⟨s, hs⟩ : S₀)) = Measure.dirac s :=
      Measure.map_dirac (⟨s, hs⟩ : S₀)
    rw [hpre, hmap] at hlint
    refine (lintegral_congr fun ω ↦ ?_).trans (hlint.trans (lintegral_congr fun ω ↦ ?_))
    · induction hittingAfter (fun n ω ↦ ω n) {(⟨s, hs⟩ : S₀)} 1 ω using WithTop.recTopCoe <;> rfl
    · induction hittingAfter (fun n ω ↦ ω n) {s} 1 ω using WithTop.recTopCoe <;> rfl
  rw [Kernel.isPositiveRecurrent_iff, ← hmean_eq]
  exact (Kernel.isPositiveRecurrent_iff _ _).mp hpos_sub

/-- **Lemma 3.1 (`Q₁` instability):** if $\lambda_1, \lambda_2 \in (0, 1)$,
$p_1, p_2 \in (0, 1]$, and $p_1 / (1 + p_1 p_2) < \lambda_1$, then `initTwoQueueState` is
transient under `dom1Kernel`. -/
theorem isTransient_initTwoQueueState_dom1Kernel_of_q1_unstable {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hunstab : (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam1 : ℝ)) :
    (dom1Kernel lam1 lam2 p1 p2).IsTransient initTwoQueueState := by
  have hC : MeasurableSet ((dom1Kernel lam1 lam2 p1 p2).communicatingClass initTwoQueueState) :=
    (dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState
  have : IsMarkovKernel ((dom1Kernel lam1 lam2 p1 p2).subtype hC) :=
    isMarkovKernel_dom1CommunicatingClass hl1 hl2 hp1 hp2
  have : Kernel.IsIrreducible Measure.count ((dom1Kernel lam1 lam2 p1 p2).subtype hC) :=
    isIrreducible_dom1Kernel_communicatingClass lam1 lam2 p1 p2
  have hclosed := isClosedSet_dom1CommunicatingClass hl1 hl2 hp1 hp2
  let x₀ : dom1CommunicatingClass lam1 lam2 p1 p2 :=
    ⟨initTwoQueueState, mem_dom1CommunicatingClass_self _ _ _ _⟩
  refine (Kernel.isTransient_subtype_iff
    (κ := dom1Kernel lam1 lam2 p1 p2) (hs := hC) (x := x₀)).mp ?_
  let f : dom1CommunicatingClass lam1 lam2 p1 p2 → ℝ := fun x ↦ dom1LyapunovL2 p1 p2 x.1
  let A : Set (dom1CommunicatingClass lam1 lam2 p1 p2) := {x | x.1.q1 = 0}
  have hden : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
  have hgam_lt1 : (1 - (p1 : ℝ) * (1 - (p2 : ℝ))) / (1 + (p1 : ℝ) * (p2 : ℝ)) < 1 := by
    rw [div_lt_one hden]; nlinarith
  have hk_ex : ∃ k : dom1CommunicatingClass lam1 lam2 p1 p2, 1 < f k := by
    by_cases hp1_lt : (p1 : ℝ) < 1
    · have hw : 0 < slotWeight lam1 lam2 p1 p2 (true, false, false, true) := by
        rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
        exact mul_pos (mul_pos (mul_pos hl1.1 (sub_pos.mpr hl2.2)) (sub_pos.mpr hp1_lt)) hp2
      refine ⟨⟨dom1SlotStep initTwoQueueState (true, false, false, true),
        hclosed.mem_of_reaches hC x₀.2 (dom1Kernel_step_pos hw)⟩, ?_⟩
      simp [f, dom1LyapunovL2, dom1SlotStep_def, initTwoQueueState_def]
    · have hw : 0 < slotWeight lam1 lam2 p1 p2 (true, false, true, true) := by
        rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
        exact mul_pos (mul_pos (mul_pos hl1.1 (sub_pos.mpr hl2.2)) hp1) hp2
      refine ⟨⟨dom1SlotStep initTwoQueueState (true, false, true, true),
        hclosed.mem_of_reaches hC x₀.2 (dom1Kernel_step_pos hw)⟩, ?_⟩
      simp only [f, dom1LyapunovL2, dom1SlotStep_def, initTwoQueueState_def, Nat.zero_add,
        Nat.lt_add_one, decide_true, Bool.true_and, Nat.cast_one, ↓reduceIte, mul_one]
      linarith
  obtain ⟨k, hk⟩ := hk_ex
  refine Kernel.isTransient_of_fayolle_lyapunov
    ((dom1Kernel lam1 lam2 p1 p2).subtype hC) (A := A) ⟨x₀, rfl⟩
    (sub_pos.mpr hunstab) (d := 2) (by norm_num)
    (fun x ↦ dom1LyapunovL2_nonneg p1.2 p2.2 x.1)
    (fun x hx ↦ (tsum_dom1Subtype_mul_sub hl1 hl2 hp1 hp2 hC x (dom1LyapunovL2 p1 p2)).symm ▸
      (sum_slotWeight_mul_dom1LyapunovL2_sub_of_pos hden.ne'
        (Nat.one_le_iff_ne_zero.mpr (by simpa [A] using hx))).ge)
    (fun x _ y hgt ↦
      dom1Subtype_real_eq_zero_of_step_le (dom1LyapunovL2_step_abs_le p1.2 p2.2) hC x y hgt)
    (k := k) (M := 1) (fun a ha ↦ ?_) hk x₀
  have hq1_0 : a.1.q1 = 0 := ha
  have hph_F : a.1.phase = .firstTx := by
    cases hph : a.1.phase
    · rfl
    · exfalso; have := one_le_q1_of_mem_dom1CommunicatingClass_retransmit a.2 hph; omega
  rcases a with ⟨⟨q1, q2, ph⟩, _⟩; dsimp at hq1_0 hph_F; subst hq1_0; subst hph_F
  simp [dom1LyapunovL2]

/-- **Lemma 3.1 (`Q₂` instability):** if $\lambda_1, \lambda_2 \in (0, 1)$,
$p_1, p_2 \in (0, 1]$, and $p_2(1 - \lambda_1 - \lambda_1 p_2) < \lambda_2$, then
`initTwoQueueState` is transient under `dom1Kernel`. -/
theorem isTransient_initTwoQueueState_dom1Kernel_of_q2_unstable {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hunstab : (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ)) :
    (dom1Kernel lam1 lam2 p1 p2).IsTransient initTwoQueueState := by
  have hC : MeasurableSet ((dom1Kernel lam1 lam2 p1 p2).communicatingClass initTwoQueueState) :=
    (dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState
  have : IsMarkovKernel ((dom1Kernel lam1 lam2 p1 p2).subtype hC) :=
    isMarkovKernel_dom1CommunicatingClass hl1 hl2 hp1 hp2
  have : Kernel.IsIrreducible Measure.count ((dom1Kernel lam1 lam2 p1 p2).subtype hC) :=
    isIrreducible_dom1Kernel_communicatingClass lam1 lam2 p1 p2
  have hclosed := isClosedSet_dom1CommunicatingClass hl1 hl2 hp1 hp2
  let x₀ : dom1CommunicatingClass lam1 lam2 p1 p2 :=
    ⟨initTwoQueueState, mem_dom1CommunicatingClass_self _ _ _ _⟩
  refine (Kernel.isTransient_subtype_iff
    (κ := dom1Kernel lam1 lam2 p1 p2) (hs := hC) (x := x₀)).mp ?_
  let f : dom1CommunicatingClass lam1 lam2 p1 p2 → ℝ := fun x ↦ dom1LyapunovL1 p2 x.1
  have hk_ex : ∃ k : dom1CommunicatingClass lam1 lam2 p1 p2, 1 < f k := by
    by_cases hp2_lt : (p2 : ℝ) < 1
    · have hw : 0 < slotWeight lam1 lam2 p1 p2 (false, true, true, false) := by
        rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
        exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) hl2.1) hp1) (sub_pos.mpr hp2_lt)
      refine ⟨⟨dom1SlotStep initTwoQueueState (false, true, true, false),
        hclosed.mem_of_reaches hC x₀.2 (dom1Kernel_step_pos hw)⟩, ?_⟩
      simp [f, dom1LyapunovL1, dom1SlotStep_def, initTwoQueueState_def]
    · have hp2_eq : (p2 : ℝ) = 1 := le_antisymm p2.2.2 (not_lt.mp hp2_lt)
      have hw : 0 < slotWeight lam1 lam2 p1 p2 (true, true, true, true) := by
        rw [slotWeight_def]; simp only [bernoulliWeight_true]
        exact mul_pos (mul_pos (mul_pos hl1.1 hl2.1) hp1) hp2
      refine ⟨⟨dom1SlotStep initTwoQueueState (true, true, true, true),
        hclosed.mem_of_reaches hC x₀.2 (dom1Kernel_step_pos hw)⟩, ?_⟩
      simp only [f, dom1LyapunovL1, dom1SlotStep_def, initTwoQueueState_def, Nat.zero_add,
        Nat.lt_add_one, decide_true, Bool.true_and, Nat.cast_one, ↓reduceIte, mul_one, hp2_eq]
      norm_num
  obtain ⟨k, hk⟩ := hk_ex
  refine Kernel.isTransient_of_fayolle_lyapunov
    ((dom1Kernel lam1 lam2 p1 p2).subtype hC) (A := {x₀}) ⟨x₀, rfl⟩
    (sub_pos.mpr hunstab) (d := 4) (by norm_num)
    (fun x ↦ dom1LyapunovL1_nonneg p2.2 x.1)
    (fun x _ ↦ (tsum_dom1Subtype_mul_sub hl1 hl2 hp1 hp2 hC x (dom1LyapunovL1 p2)).symm ▸
      sum_slotWeight_mul_dom1LyapunovL1_sub_ge lam1.2 lam2.2 p1.2 p2.2
        (one_le_q1_of_mem_dom1CommunicatingClass_retransmit x.2))
    (fun x _ y hgt ↦
      dom1Subtype_real_eq_zero_of_step_le (dom1LyapunovL1_step_abs_le p2.2) hC x y hgt)
    (k := k) (M := 1) (fun a ha ↦ by
      rw [Set.mem_singleton_iff.mp ha]; simp [x₀, dom1LyapunovL1, initTwoQueueState_def])
    hk x₀

/-- **Lemma 3.1 (complete transience):** if $\lambda_1, \lambda_2 \in (0, 1)$,
$p_1, p_2 \in (0, 1]$, and either $\lambda_1 > p_1 / (1 + p_1 p_2)$ or
$\lambda_2 > p_2(1 - \lambda_1 - \lambda_1 p_2)$, then `initTwoQueueState` is transient under
`dom1Kernel`. -/
theorem isTransient_initTwoQueueState_dom1Kernel {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hunstab : (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam1 : ℝ) ∨
      (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ)) :
    (dom1Kernel lam1 lam2 p1 p2).IsTransient initTwoQueueState :=
  hunstab.elim
    (isTransient_initTwoQueueState_dom1Kernel_of_q1_unstable hl1 hl2 hp1 hp2)
    (isTransient_initTwoQueueState_dom1Kernel_of_q2_unstable hl1 hl2 hp1 hp2)

/-- **Combined Lemma 3.1 (Eq. (1), `paper.tex:111-120`):** for $\lambda_1, \lambda_2 \in
(0, 1)$ and $0 < p_1, p_2 \le 1$:
1. The restricted `dom1Kernel` on `dom1CommunicatingClass` is irreducible and aperiodic.
2. Whenever `dom1StableParams p1 p2 lam1 lam2` holds, every state in `dom1CommunicatingClass` is
   positive recurrent for `dom1Kernel`.
3. Whenever $\lambda_1 > p_1 / (1 + p_1 p_2)$ or $\lambda_2 > p_2(1 - \lambda_1 - \lambda_1 p_2)$,
   every state in `dom1CommunicatingClass` is transient for `dom1Kernel`. -/
theorem lemma1_dom1Kernel_stability_and_instability {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    Kernel.IsIrreducible Measure.count ((dom1Kernel lam1 lam2 p1 p2).subtype
      ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) ∧
    ((dom1Kernel lam1 lam2 p1 p2).subtype
      ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass
        initTwoQueueState)).IsAperiodic ∧
    (dom1StableParams p1 p2 lam1 lam2 →
      ∀ s ∈ dom1CommunicatingClass lam1 lam2 p1 p2,
        (dom1Kernel lam1 lam2 p1 p2).IsPositiveRecurrent s) ∧
    (((p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam1 : ℝ) ∨
      (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ)) →
      ∀ s ∈ dom1CommunicatingClass lam1 lam2 p1 p2,
        (dom1Kernel lam1 lam2 p1 p2).IsTransient s) := by
  refine ⟨isIrreducible_dom1Kernel_communicatingClass lam1 lam2 p1 p2,
    isAperiodic_dom1Kernel_communicatingClass hl1 hl2 hp1 hp2,
    fun hstab s hs ↦ isPositiveRecurrent_dom1Kernel_of_dom1StableParams hl1 hl2 hp1 hp2 hstab s hs,
    fun hunstab s hs ↦ ?_⟩
  have hcomm : (dom1Kernel lam1 lam2 p1 p2).Communicates initTwoQueueState s :=
    (Kernel.mem_communicatingClass_iff _ _).mp hs
  exact hcomm.isTransient_iff.mp (isTransient_initTwoQueueState_dom1Kernel hl1 hl2 hp1 hp2 hunstab)

/-! ### 2. Unconditional non-degenerate witnesses -/

/-- Unconditional non-degenerate witness at $(p_1, p_2, \lambda_1, \lambda_2) =
(1/2, 1/2, 1/8, 1/8)$ showing joint satisfiability of `dom1StableParams`, irreducibility,
aperiodicity, and ambient positive recurrence on `dom1CommunicatingClass` (including the
non-initial state `⟨1, 1, .firstTx⟩`). -/
theorem exists_nontrivial_lemma1_positiveRecurrent :
    ∃ lam1 lam2 p1 p2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      dom1StableParams p1 p2 lam1 lam2 ∧
      Kernel.IsIrreducible Measure.count ((dom1Kernel lam1 lam2 p1 p2).subtype
        ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) ∧
      ((dom1Kernel lam1 lam2 p1 p2).subtype
        ((dom1Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass
          initTwoQueueState)).IsAperiodic ∧
      (∀ s ∈ dom1CommunicatingClass lam1 lam2 p1 p2,
        (dom1Kernel lam1 lam2 p1 p2).IsPositiveRecurrent s) ∧
      ∃ s : TwoQueueState, s ≠ initTwoQueueState ∧
        s ∈ dom1CommunicatingClass lam1 lam2 p1 p2 ∧
        (dom1Kernel lam1 lam2 p1 p2).IsPositiveRecurrent s := by
  let lam1 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let lam2 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam1], by norm_num [lam1]⟩
  have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p2], by norm_num [p2]⟩
  have hstab : dom1StableParams p1 p2 lam1 lam2 := by
    rw [dom1StableParams_iff]; constructor <;> norm_num [lam1, lam2, p1, p2]
  obtain ⟨hirr, haper, hpos, _⟩ :=
    lemma1_dom1Kernel_stability_and_instability hl1 hl2 hp1.1 hp2.1
  have hpos_all := hpos hstab
  have h11_mem : (⟨1, 1, .firstTx⟩ : TwoQueueState) ∈ dom1CommunicatingClass lam1 lam2 p1 p2 := by
    have hw : 0 < slotWeight lam1 lam2 p1 p2 (true, true, false, false) := by
      rw [slotWeight_def]; simp only [bernoulliWeight_true, bernoulliWeight_false]
      exact mul_pos (mul_pos (mul_pos hl1.1 hl2.1) (sub_pos.mpr hp1.2)) (sub_pos.mpr hp2.2)
    have hr1 := dom1Kernel_step_pos (s := initTwoQueueState) hw
    rw [show dom1SlotStep initTwoQueueState (true, true, false, false) = ⟨1, 1, .firstTx⟩ by
      simp [initTwoQueueState_def, dom1SlotStep_def]] at hr1
    rw [dom1CommunicatingClass, Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
    exact ⟨hr1, reaches_initTwoQueueState_dom1Kernel hl1 hl2 hp1.1 hp2.1 ⟨1, 1, .firstTx⟩⟩
  exact ⟨lam1, lam2, p1, p2, hl1, hl2, hp1, hp2, hstab, hirr, haper, hpos_all,
    ⟨1, 1, .firstTx⟩, by decide, h11_mem, hpos_all _ h11_mem⟩

/-- Unconditional non-degenerate witnesses for both instability branches of Lemma 3.1:
(1) `Q₁` unstable at $(p_1, p_2, \lambda_1, \lambda_2) = (1/2, 1/2, 3/4, 1/8)$, and
(2) `Q₂` unstable (with `Q₁` below threshold) at $(1/2, 1/2, 1/8, 3/4)$. -/
theorem exists_nontrivial_lemma1_transient :
    (∃ lam1 lam2 p1 p2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam1 : ℝ) ∧
      ∀ s ∈ dom1CommunicatingClass lam1 lam2 p1 p2,
        (dom1Kernel lam1 lam2 p1 p2).IsTransient s) ∧
    (∃ lam1 lam2 p1 p2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam1 : ℝ) < (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) ∧
      (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ) ∧
      ∀ s ∈ dom1CommunicatingClass lam1 lam2 p1 p2,
        (dom1Kernel lam1 lam2 p1 p2).IsTransient s) := by
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p2], by norm_num [p2]⟩
  constructor
  · let lam1 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let lam2 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam1], by norm_num [lam1]⟩
    have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
    have hcrit1 : (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam1 : ℝ) := by
      norm_num [lam1, p1, p2]
    exact ⟨lam1, lam2, p1, p2, hl1, hl2, hp1, hp2, hcrit1,
      (lemma1_dom1Kernel_stability_and_instability hl1 hl2 hp1.1 hp2.1).2.2.2
        (Or.inl hcrit1)⟩
  · let lam1 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    let lam2 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam1], by norm_num [lam1]⟩
    have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
    have hq1_sub : (lam1 : ℝ) < (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
      norm_num [lam1, p1, p2]
    have hcrit2 : (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ) := by
      norm_num [lam1, lam2, p2]
    exact ⟨lam1, lam2, p1, p2, hl1, hl2, hp1, hp2, hq1_sub, hcrit2,
      (lemma1_dom1Kernel_stability_and_instability hl1 hl2 hp1.1 hp2.1).2.2.2
        (Or.inr hcrit2)⟩

end Papers.arxiv_1401_1513
