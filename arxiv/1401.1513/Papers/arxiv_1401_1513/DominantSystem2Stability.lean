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
public import Papers.arxiv_1401_1513.SystemModel
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominant System 2: Communicating Class and Lemma 3.2 Stability Analysis

This module formalizes Lemma 3.2 in Section III-B of Seddik (2014), `arXiv:1401.1513v1`.

For Dominant System 2 (`dom2Kernel`), we establish that every state reaches the empty state
`initDom2State = ⟨0, 0, .firstTx⟩` whenever $\lambda_1, \lambda_2 \in (0, 1)$, $p_1 \in (0, 1)$,
and $p_2 \in (0, 1]$, characterize its closed irreducible aperiodic communicating class
`Dom2ValidState`, prove boundary transience at $p_1 = 1$, and construct phase-corrected Lyapunov
coordinates `dom2LyapunovW1` and `dom2LyapunovW2` to prove positive recurrence under
`dom2StableParams` (via quadratic Foster–Lyapunov drift) and transience whenever
$\lambda_2 > p_2(1 - p_1)/(1 + p_1 p_2)$ or $\lambda_1 > p_1(1 - p_1 - \lambda_2 p_1)/(1 - p_1)$
(via Fayolle and bounded exponential Lyapunov criteria).

## Main declarations

* `Papers.«arxiv-1401.1513».initDom2State`, `Dom2ValidState`, `reaches_initDom2State_dom2Kernel`,
  `mem_communicatingClass_initDom2State_iff`, `isClosedSet_dom2CommunicatingClass`,
  `isMarkovKernel_dom2CommunicatingClass`, `isIrreducible_dom2Kernel_communicatingClass`,
  `dom2Kernel_initDom2State_self_pos`, `isAperiodic_dom2Kernel_communicatingClass`:
  communicating-class closure, irreducibility, and aperiodicity of `dom2Kernel`.
* `Papers.«arxiv-1401.1513».isTransient_dom2Kernel_of_p1_eq_one`: boundary transience at $p_1 = 1$.
* `Papers.«arxiv-1401.1513».dom2LyapunovW1`, `dom2LyapunovW2`: phase-corrected linear Lyapunov
  coordinates for `Q₁` and `Q₂`.
* `Papers.«arxiv-1401.1513».isPositiveRecurrent_dom2Kernel_of_dom2StableParams`,
  `isTransient_dom2Kernel_of_q2_supercritical`, `isTransient_dom2Kernel_of_q1_supercritical`,
  `lemma2_dom2Kernel_stability_and_instability`: Lemma 3.2 irreducibility,
  aperiodicity, positive recurrence, and transience characterization.
* `Papers.«arxiv-1401.1513».exists_nontrivial_lemma2_positiveRecurrent`,
  `exists_nontrivial_lemma2_transient`: unconditional non-degenerate parameter witnesses.

## Source correspondence

In `paper.tex` (`arXiv:1401.1513v1`):
* Section III-B, Lemma 3.2 (Eq. (2), `paper.tex:133-142`):
  `isPositiveRecurrent_dom2Kernel_of_dom2StableParams`,
  `isTransient_dom2Kernel_of_q2_supercritical`, `isTransient_dom2Kernel_of_q1_supercritical`,
  `isTransient_dom2Kernel_of_p1_eq_one`, `lemma2_dom2Kernel_stability_and_instability`.
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal unitInterval

/-! ### 1. Communicating class of `initDom2State` under `dom2Kernel` -/

/-- Empty-queue initial state `⟨0, 0, .firstTx⟩` for Dominant System 2. -/
def initDom2State : Dom2State := ⟨0, 0, .firstTx⟩

/-- Reachable state invariant of Dominant System 2 from `initDom2State`. -/
def Dom2ValidState (s : Dom2State) : Prop :=
  match s.phase with
  | .firstTx => True
  | .retransmitReal => 1 ≤ s.q1 ∧ 1 ≤ s.q2
  | .retransmitDummy => s.q1 = 0 ∧ 1 ≤ s.q2

private lemma dom2ValidState_step {s : Dom2State} (hs : Dom2ValidState s) (a : SlotInnovation) :
    Dom2ValidState (dom2SlotStep s a) := by
  rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  simp only [Dom2ValidState, dom2SlotStep_def]
  cases ph with
  | retransmitReal | retransmitDummy => trivial
  | firstTx =>
    cases t1 <;> cases htx2 : decide (0 < q2 + if a2 then 1 else 0) && t2 with
    | false => trivial
    | true =>
      have hq2 : 1 ≤ q2 + if a2 then 1 else 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htx2; omega
      cases a1 <;> cases a2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hq2 ⊢ <;>
        split_ifs with hq1
      all_goals first | exact ⟨hq1, hq2⟩ | exact ⟨by omega, hq2⟩

private lemma dom2Kernel_step_pos {lam1 lam2 p1 p2 : unitInterval}
    {s : Dom2State} {a : SlotInnovation} (ha : 0 < slotWeight lam1 lam2 p1 p2 a) :
    (dom2Kernel lam1 lam2 p1 p2).Reaches s (dom2SlotStep s a) := by
  refine Kernel.reaches_of_pos ?_
  rw [dom2Kernel_apply_singleton, dom2Transition_def, innovationTransition_apply,
    ENNReal.ofReal_pos]
  refine lt_of_lt_of_le (by simp [ha]) (single_le_sum (fun b _ ↦ ?_) (mem_univ a))
  exact Set.indicator_nonneg (fun _ _ ↦ (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 b) _

/-- Every state of `dom2Kernel` reaches `initDom2State = ⟨0, 0, .firstTx⟩`. -/
theorem reaches_initDom2State_dom2Kernel {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1) (hp2_0 : 0 < (p2 : ℝ))
    (s : Dom2State) :
    (dom2Kernel lam1 lam2 p1 p2).Reaches s initDom2State := by
  have hw00tt : 0 < slotWeight lam1 lam2 p1 p2 (false, false, true, true) := by
    rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2)) hp1_0) hp2_0
  have hw00ft : 0 < slotWeight lam1 lam2 p1 p2 (false, false, false, true) := by
    rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2))
      (sub_pos.mpr hp1_1)) hp2_0
  have hretR (q1 q2 : ℕ) :
      (dom2Kernel lam1 lam2 p1 p2).Reaches ⟨q1, q2, .retransmitReal⟩ ⟨q1 - 1, q2, .firstTx⟩ := by
    simpa [dom2SlotStep_def] using dom2Kernel_step_pos (s := ⟨q1, q2, .retransmitReal⟩) hw00tt
  have hretD (q1 q2 : ℕ) :
      (dom2Kernel lam1 lam2 p1 p2).Reaches ⟨q1, q2, .retransmitDummy⟩ ⟨q1, q2, .firstTx⟩ := by
    simpa [dom2SlotStep_def] using dom2Kernel_step_pos (s := ⟨q1, q2, .retransmitDummy⟩) hw00tt
  have hq1_dec (q1 q2 : ℕ) :
      (dom2Kernel lam1 lam2 p1 p2).Reaches ⟨q1 + 1, q2, .firstTx⟩ ⟨q1, q2, .firstTx⟩ := by
    by_cases hq2 : q2 = 0
    · subst hq2
      simpa [dom2SlotStep_def] using dom2Kernel_step_pos (s := ⟨q1 + 1, 0, .firstTx⟩) hw00tt
    · have hs1 := dom2Kernel_step_pos (s := ⟨q1 + 1, q2, .firstTx⟩) hw00tt
      have h1' : dom2SlotStep ⟨q1 + 1, q2, .firstTx⟩ (false, false, true, true) =
          ⟨q1 + 1, q2, .retransmitReal⟩ := by simp [dom2SlotStep_def, Nat.pos_of_ne_zero hq2]
      rw [h1'] at hs1; exact hs1.trans (by simpa using hretR (q1 + 1) q2)
  have hq1_zero (q1 q2 : ℕ) :
      (dom2Kernel lam1 lam2 p1 p2).Reaches ⟨q1, q2, .firstTx⟩ ⟨0, q2, .firstTx⟩ := by
    induction q1 with
    | zero => exact Kernel.Reaches.refl _
    | succ q1 ih => exact (hq1_dec q1 q2).trans ih
  have hq2_zero (q2 : ℕ) :
      (dom2Kernel lam1 lam2 p1 p2).Reaches ⟨0, q2, .firstTx⟩ initDom2State := by
    induction q2 with
    | zero => exact Kernel.Reaches.refl _
    | succ q2 ih =>
      refine (?_ : (dom2Kernel lam1 lam2 p1 p2).Reaches
        ⟨0, q2 + 1, .firstTx⟩ ⟨0, q2, .firstTx⟩).trans ih
      simpa [dom2SlotStep_def] using dom2Kernel_step_pos (s := ⟨0, q2 + 1, .firstTx⟩) hw00ft
  rcases s with ⟨q1, q2, ph⟩
  cases ph with
  | firstTx => exact (hq1_zero q1 q2).trans (hq2_zero q2)
  | retransmitReal => exact (hretR q1 q2).trans ((hq1_zero (q1 - 1) q2).trans (hq2_zero q2))
  | retransmitDummy => exact (hretD q1 q2).trans ((hq1_zero q1 q2).trans (hq2_zero q2))

private lemma dom2Kernel_invariant_of_reaches {lam1 lam2 p1 p2 : unitInterval}
    {P : Dom2State → Prop}
    (hstep : ∀ u v, 0 < dom2Kernel lam1 lam2 p1 p2 u {v} → P u → P v)
    {s t : Dom2State} (hreach : (dom2Kernel lam1 lam2 p1 p2).Reaches s t) (hs : P s) : P t := by
  obtain ⟨n, hn⟩ := (Kernel.reaches_def s t).mp hreach
  clear hreach
  induction n generalizing t with
  | zero =>
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton t)] at hn
    by_cases heq : s = t
    · exact heq ▸ hs
    · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr heq)] at hn
      exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add _ 1 n, pow_one, Kernel.comp_apply,
      Measure.bind_apply (measurableSet_singleton t)
        (dom2Kernel lam1 lam2 p1 p2).aemeasurable] at hn
    have hex : ∃ v, 0 < ((dom2Kernel lam1 lam2 p1 p2) ^ n) s {v} ∧
        0 < dom2Kernel lam1 lam2 p1 p2 v {t} := by
      by_contra hall; push Not at hall
      have h0 : ∫⁻ v, dom2Kernel lam1 lam2 p1 p2 v {t} ∂
          ((dom2Kernel lam1 lam2 p1 p2) ^ n) s = 0 := by
        rw [lintegral_countable']; refine tsum_eq_zero_iff.mpr fun v ↦ ?_
        rcases eq_or_ne (((dom2Kernel lam1 lam2 p1 p2) ^ n) s {v}) 0 with hv0 | hvne
        · simp [hv0]
        · simp [nonpos_iff_eq_zero.mp (hall v (pos_iff_ne_zero.mpr hvne))]
      rw [h0] at hn; exact lt_irrefl 0 hn
    obtain ⟨v, hv, hvt⟩ := hex
    exact hstep v t hvt (ih hv)

/-- Exact characterization of the communicating class of `initDom2State` under `dom2Kernel`. -/
theorem mem_communicatingClass_initDom2State_iff {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1) (hp2_0 : 0 < (p2 : ℝ))
    (t : Dom2State) :
    t ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State ↔ Dom2ValidState t := by
  rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
  refine ⟨fun ⟨hreach, _⟩ ↦ ?_, fun ht ↦ ?_⟩
  · refine dom2Kernel_invariant_of_reaches (fun u v huv hu ↦ ?_) hreach trivial
    rw [dom2Kernel_apply_singleton, ENNReal.ofReal_pos, dom2Transition_def] at huv
    obtain ⟨a, _, rfl⟩ := exists_eq_of_innovationTransition_pos huv
      (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
    exact dom2ValidState_step hu a
  · refine ⟨?_, reaches_initDom2State_dom2Kernel hl1 hl2 hp1_0 hp1_1 hp2_0 t⟩
    have hw00tt : 0 < slotWeight lam1 lam2 p1 p2 (false, false, true, true) := by
      rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
      exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2)) hp1_0) hp2_0
    have hw01tt : 0 < slotWeight lam1 lam2 p1 p2 (false, true, true, true) := by
      rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
      exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) hl2.1) hp1_0) hp2_0
    have hw10ft : 0 < slotWeight lam1 lam2 p1 p2 (true, false, false, true) := by
      rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
      exact mul_pos (mul_pos (mul_pos hl1.1 (sub_pos.mpr hl2.2)) (sub_pos.mpr hp1_1)) hp2_0
    have hw10tt : 0 < slotWeight lam1 lam2 p1 p2 (true, false, true, true) := by
      rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
      exact mul_pos (mul_pos (mul_pos hl1.1 (sub_pos.mpr hl2.2)) hp1_0) hp2_0
    have hq2_reach (q2 : ℕ) :
        (dom2Kernel lam1 lam2 p1 p2).Reaches initDom2State ⟨0, q2, .firstTx⟩ := by
      induction q2 with
      | zero => exact Kernel.Reaches.refl _
      | succ q2 ih =>
        refine ih.trans ?_
        have hs1 := dom2Kernel_step_pos (s := ⟨0, q2, .firstTx⟩) hw01tt
        have h1' : dom2SlotStep ⟨0, q2, .firstTx⟩ (false, true, true, true) =
            ⟨0, q2 + 1, .retransmitDummy⟩ := by simp [dom2SlotStep_def]
        rw [h1'] at hs1
        have hs2 := dom2Kernel_step_pos (s := ⟨0, q2 + 1, .retransmitDummy⟩) hw00tt
        have h2' : dom2SlotStep ⟨0, q2 + 1, .retransmitDummy⟩ (false, false, true, true) =
            ⟨0, q2 + 1, .firstTx⟩ := by simp [dom2SlotStep_def]
        rw [h2'] at hs2; exact hs1.trans hs2
    have hfirst_reach (q1 q2 : ℕ) :
        (dom2Kernel lam1 lam2 p1 p2).Reaches initDom2State ⟨q1, q2, .firstTx⟩ := by
      refine (hq2_reach q2).trans ?_
      induction q1 with
      | zero => exact Kernel.Reaches.refl _
      | succ q1 ih =>
        refine ih.trans ?_
        by_cases hq2 : q2 = 0
        · subst hq2
          simpa [dom2SlotStep_def] using dom2Kernel_step_pos (s := ⟨q1, 0, .firstTx⟩) hw10ft
        · have hs1 := dom2Kernel_step_pos (s := ⟨q1, q2, .firstTx⟩) hw10tt
          have h1' : dom2SlotStep ⟨q1, q2, .firstTx⟩ (true, false, true, true) =
              ⟨q1 + 1, q2, .retransmitReal⟩ := by simp [dom2SlotStep_def, Nat.pos_of_ne_zero hq2]
          rw [h1'] at hs1
          have hs2 := dom2Kernel_step_pos (s := ⟨q1 + 1, q2, .retransmitReal⟩) hw10tt
          have h2' : dom2SlotStep ⟨q1 + 1, q2, .retransmitReal⟩ (true, false, true, true) =
              ⟨q1 + 1, q2, .firstTx⟩ := by simp [dom2SlotStep_def]
          rw [h2'] at hs2; exact hs1.trans hs2
    rcases t with ⟨q1, q2, ph⟩
    cases ph with
    | firstTx => exact hfirst_reach q1 q2
    | retransmitReal =>
      obtain ⟨hq1, hq2⟩ := ht; dsimp only at hq1 hq2
      refine (hfirst_reach q1 q2).trans ?_
      have hs := dom2Kernel_step_pos (s := ⟨q1, q2, .firstTx⟩) hw00tt
      have h1' : dom2SlotStep ⟨q1, q2, .firstTx⟩ (false, false, true, true) =
          ⟨q1, q2, .retransmitReal⟩ := by
        simp [dom2SlotStep_def, show 0 < q1 by omega, show 0 < q2 by omega]
      rwa [h1'] at hs
    | retransmitDummy =>
      obtain ⟨hq1, hq2⟩ := ht; dsimp only at hq1 hq2; subst hq1
      refine (hfirst_reach 0 q2).trans ?_
      have hs := dom2Kernel_step_pos (s := ⟨0, q2, .firstTx⟩) hw00tt
      have h1' : dom2SlotStep ⟨0, q2, .firstTx⟩ (false, false, true, true) =
          ⟨0, q2, .retransmitDummy⟩ := by simp [dom2SlotStep_def, show 0 < q2 by omega]
      rwa [h1'] at hs

/-- The communicating class of `initDom2State` is closed under `dom2Kernel`. -/
theorem isClosedSet_dom2CommunicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1) (hp2_0 : 0 < (p2 : ℝ)) :
    (dom2Kernel lam1 lam2 p1 p2).IsClosedSet
      ((dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State) := by
  rw [Kernel.isClosedSet_communicatingClass_iff]
  exact fun y _ ↦ reaches_initDom2State_dom2Kernel hl1 hl2 hp1_0 hp1_1 hp2_0 y

/-- Restricting `dom2Kernel` to the communicating class of `initDom2State` yields a Markov
kernel. -/
theorem isMarkovKernel_dom2CommunicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1) (hp2_0 : 0 < (p2 : ℝ)) :
    IsMarkovKernel ((dom2Kernel lam1 lam2 p1 p2).subtype
      ((dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initDom2State)) :=
  (Kernel.isMarkovKernel_subtype_communicatingClass_iff initDom2State).mpr
    fun y _ ↦ reaches_initDom2State_dom2Kernel hl1 hl2 hp1_0 hp1_1 hp2_0 y

/-- The restricted `dom2Kernel` on `communicatingClass initDom2State` is irreducible. -/
theorem isIrreducible_dom2Kernel_communicatingClass (lam1 lam2 p1 p2 : unitInterval) :
    Kernel.IsIrreducible Measure.count
      ((dom2Kernel lam1 lam2 p1 p2).subtype
        ((dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initDom2State)) :=
  Kernel.isIrreducible_subtype_communicatingClass initDom2State

/-- `initDom2State` has a strictly positive self-transition probability under `dom2Kernel`
whenever $\lambda_1, \lambda_2 \in (0, 1)$, $p_1 < 1$, and $0 < p_2 \le 1$. -/
theorem dom2Kernel_initDom2State_self_pos {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_1 : (p1 : ℝ) < 1) (hp2 : 0 < (p2 : ℝ)) :
    0 < dom2Kernel lam1 lam2 p1 p2 initDom2State {initDom2State} := by
  have hw : 0 < slotWeight lam1 lam2 p1 p2 (false, false, false, true) := by
    rw [slotWeight_def]; simp only [bernoulliWeight_false, bernoulliWeight_true]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl1.2) (sub_pos.mpr hl2.2))
      (sub_pos.mpr hp1_1)) hp2
  have hstep : dom2SlotStep initDom2State (false, false, false, true) = initDom2State := by
    simp [initDom2State, dom2SlotStep_def]
  rw [dom2Kernel_apply_singleton, dom2Transition_def, innovationTransition_apply,
    ENNReal.ofReal_pos]
  refine lt_of_lt_of_le (by simp [hstep, hw])
    (single_le_sum (fun b _ ↦ ?_) (mem_univ (false, false, false, true)))
  exact Set.indicator_nonneg (fun _ _ ↦ (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 b) _

/-- The restricted `dom2Kernel` on `communicatingClass initDom2State` is aperiodic whenever
$\lambda_1, \lambda_2 \in (0, 1)$, $0 < p_1 < 1$, and $0 < p_2 \le 1$. -/
theorem isAperiodic_dom2Kernel_communicatingClass {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1) (hp2_0 : 0 < (p2 : ℝ)) :
    ((dom2Kernel lam1 lam2 p1 p2).subtype
      ((dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass
        initDom2State)).IsAperiodic := by
  have := isIrreducible_dom2Kernel_communicatingClass lam1 lam2 p1 p2
  rw [Kernel.isAperiodic_iff_period_eq_one
    ⟨initDom2State, (Kernel.mem_communicatingClass_iff _ _).mpr (Kernel.Communicates.refl _)⟩]
  rw [Kernel.period_subtype _ (isClosedSet_dom2CommunicatingClass hl1 hl2 hp1_0 hp1_1 hp2_0)]
  exact Kernel.period_eq_one_of_pos_apply (dom2Kernel_initDom2State_self_pos hl1 hl2 hp1_1 hp2_0)

/-- Boundary transience at $p_1 = 1$: when $p_1 = 1$ and $\lambda_2 \in (0, 1)$, `Q₁` always
transmits in `firstTx`, so `Q₂` can never depart (`q2` is non-decreasing along every positive-weight
transition) and `initDom2State` is transient for `dom2Kernel`. -/
theorem isTransient_dom2Kernel_of_p1_eq_one {lam1 lam2 p1 p2 : unitInterval}
    (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1) (hp1 : (p1 : ℝ) = 1) :
    (dom2Kernel lam1 lam2 p1 p2).IsTransient initDom2State := by
  have hbern (r : unitInterval) : 0 < bernoulliWeight (r : ℝ) (decide (0 < (r : ℝ))) := by
    by_cases h : 0 < (r : ℝ)
    · simp [h]
    · simp [le_antisymm (not_lt.mp h) r.2.1]
  let b1 : Bool := decide (0 < (lam1 : ℝ)); let b2 : Bool := decide (0 < (p2 : ℝ))
  have hw : 0 < slotWeight lam1 lam2 p1 p2 (b1, true, true, b2) := by
    rw [slotWeight_def]; simp only [bernoulliWeight_true, hp1]
    exact mul_pos (mul_pos (mul_pos (hbern lam1) hl2.1) one_pos) (hbern p2)
  have hreach_y := dom2Kernel_step_pos (s := initDom2State) hw
  have hy_q2 : 1 ≤ (dom2SlotStep initDom2State (b1, true, true, b2)).q2 := by
    cases b1 <;> cases b2 <;> simp [initDom2State, dom2SlotStep_def]
  have hstep_mono (u v : Dom2State) (huv : 0 < dom2Kernel lam1 lam2 p1 p2 u {v}) : u.q2 ≤ v.q2 := by
    rw [dom2Kernel_apply_singleton, ENNReal.ofReal_pos, dom2Transition_def] at huv
    obtain ⟨a, ha_pos, rfl⟩ := exists_eq_of_innovationTransition_pos huv
      (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
    have ht1 : a.2.2.1 = true := by
      cases h : a.2.2.1 with
      | true => rfl
      | false =>
        rw [slotWeight_def, h, bernoulliWeight_false, hp1, sub_self, mul_zero, zero_mul] at ha_pos
        exact absurd ha_pos (lt_irrefl 0)
    rcases u with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
    dsimp only at ht1; subst ht1; simp only [dom2SlotStep_def]
    cases ph with
    | retransmitReal | retransmitDummy => cases a2 <;> simp
    | firstTx => cases (decide (0 < q2 + if a2 then 1 else 0) && t2) <;> cases a2 <;> simp
  rw [Kernel.isTransient_iff]; intro hrec
  have h0 := dom2Kernel_invariant_of_reaches (P := fun s ↦ 1 ≤ s.q2)
    (fun u v huv hu ↦ hu.trans (hstep_mono u v huv)) (hrec.reaches_of_reaches hreach_y) hy_q2
  exact absurd h0 (by decide)

/-! ### 2. Linear phase-corrected Lyapunov coordinates and drift -/

/-- Linear phase-corrected Lyapunov coordinate for `Q₁` in Dominant System 2. -/
noncomputable def dom2LyapunovW1 (p1 p2 : ℝ) (s : Dom2State) : ℝ :=
  (s.q1 : ℝ) - if s.phase = .retransmitReal then (1 - p1 + p1 * p2) / (1 + p1 * p2) else 0

/-- Linear phase-corrected Lyapunov coordinate for `Q₂` in Dominant System 2. -/
noncomputable def dom2LyapunovW2 (p1 p2 : ℝ) (s : Dom2State) : ℝ :=
  (s.q2 : ℝ) + if s.phase = .firstTx then 0 else p2 * (1 - p1) / (1 + p1 * p2)

private lemma dom2LyapunovW_step_abs_le {p1 p2 : ℝ} (hp1_0 : 0 ≤ p1) (hp1_1 : p1 ≤ 1)
    (hp2_0 : 0 ≤ p2) (hp2_1 : p2 ≤ 1) (s : Dom2State) (a : SlotInnovation) :
    |dom2LyapunovW1 p1 p2 (dom2SlotStep s a) - dom2LyapunovW1 p1 p2 s| ≤ 2 ∧
      |dom2LyapunovW2 p1 p2 (dom2SlotStep s a) - dom2LyapunovW2 p1 p2 s| ≤ 2 := by
  have h1p1p2 : 0 < 1 + p1 * p2 := by positivity
  have hq1_nat : (dom2SlotStep s a).q1 ≤ s.q1 + 1 ∧ s.q1 ≤ (dom2SlotStep s a).q1 + 1 := by
    rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
    dsimp only; rw [dom2SlotStep_def]; dsimp only
    cases ph with
    | retransmitReal | retransmitDummy =>
      cases a1
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · simp only [↓reduceIte]; omega
    | firstTx =>
      cases a1 <;> cases t1 <;> cases (decide (0 < q2 + if a2 then 1 else 0) && t2) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  have hq2_nat : (dom2SlotStep s a).q2 ≤ s.q2 + 1 ∧ s.q2 ≤ (dom2SlotStep s a).q2 + 1 := by
    rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
    dsimp only; rw [dom2SlotStep_def]; dsimp only
    cases ph with
    | retransmitReal | retransmitDummy =>
      cases a2
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · simp only [↓reduceIte]; omega
    | firstTx =>
      by_cases htx : (decide (0 < q2 + if a2 then 1 else 0) && t2) = true
      · rw [htx]
        cases t1 <;> cases a2
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
        · simp only [↓reduceIte]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
        · simp only [↓reduceIte]; omega
      · rw [Bool.eq_false_iff.mpr htx]
        cases t1 <;> cases a2
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
        · simp only [↓reduceIte]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
        · simp only [↓reduceIte]; omega
  have hq1_le1 : ((dom2SlotStep s a).q1 : ℝ) ≤ (s.q1 : ℝ) + 1 := by exact_mod_cast hq1_nat.1
  have hq1_le2 : (s.q1 : ℝ) ≤ ((dom2SlotStep s a).q1 : ℝ) + 1 := by exact_mod_cast hq1_nat.2
  have hq2_le1 : ((dom2SlotStep s a).q2 : ℝ) ≤ (s.q2 : ℝ) + 1 := by exact_mod_cast hq2_nat.1
  have hq2_le2 : (s.q2 : ℝ) ≤ ((dom2SlotStep s a).q2 : ℝ) + 1 := by exact_mod_cast hq2_nat.2
  have hb1 : 0 ≤ (1 - p1 + p1 * p2) / (1 + p1 * p2) := by positivity
  have hb1' : (1 - p1 + p1 * p2) / (1 + p1 * p2) ≤ 1 := (div_le_one h1p1p2).mpr (by linarith)
  have hb2 : 0 ≤ p2 * (1 - p1) / (1 + p1 * p2) := by positivity
  have hb2' : p2 * (1 - p1) / (1 + p1 * p2) ≤ 1 := (div_le_one h1p1p2).mpr (by nlinarith)
  refine ⟨?_, ?_⟩
  · dsimp only [dom2LyapunovW1]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · dsimp only [dom2LyapunovW2]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma dom2LyapunovW2_drift {lam1 lam2 p1 p2 : ℝ} (hp1_0 : 0 ≤ p1) (hp2_0 : 0 ≤ p2)
    (s : Dom2State) :
    (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom2LyapunovW2 p1 p2 (dom2SlotStep s a) - dom2LyapunovW2 p1 p2 s)) =
      match s.phase with
      | .firstTx =>
        if s.q2 = 0 then
          lam2 - p2 * (1 - p1) / (1 + p1 * p2) + p2 * (1 - p1) * (1 - lam2) / (1 + p1 * p2)
        else
          lam2 - p2 * (1 - p1) / (1 + p1 * p2)
      | .retransmitReal => lam2 - p2 * (1 - p1) / (1 + p1 * p2)
      | .retransmitDummy => lam2 - p2 * (1 - p1) / (1 + p1 * p2) := by
  have hden : 1 + p1 * p2 ≠ 0 := by positivity
  rcases s with ⟨q1, q2, ph⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases ph with
  | retransmitReal =>
    simp only [dom2SlotStep_def, dom2LyapunovW2, slotWeight_def, bernoulliWeight_true,
      bernoulliWeight_false, ↓reduceIte, reduceCtorEq, Nat.cast_add, Nat.cast_one]
    field_simp [hden]; ring
  | retransmitDummy =>
    simp only [dom2SlotStep_def, dom2LyapunovW2, slotWeight_def, bernoulliWeight_true,
      bernoulliWeight_false, ↓reduceIte, reduceCtorEq, Nat.cast_add, Nat.cast_one]
    field_simp [hden]; ring
  | firstTx =>
    rcases q2 with _ | q2
    · simp only [dom2SlotStep_def, dom2LyapunovW2, slotWeight_def, bernoulliWeight_true,
        bernoulliWeight_false, ↓reduceIte, reduceCtorEq, CharP.cast_eq_zero, Nat.cast_one,
        zero_add, lt_self_iff_false, decide_false, Bool.false_and, zero_lt_one, decide_true,
        Bool.true_and, Nat.sub_self, sub_zero]
      split_ifs <;> simp_all <;> field_simp [hden] <;> ring
    · simp only [dom2SlotStep_def, dom2LyapunovW2, slotWeight_def, bernoulliWeight_true,
        bernoulliWeight_false, ↓reduceIte, reduceCtorEq, Nat.succ_ne_zero, Nat.cast_add,
        Nat.cast_one, Nat.add_sub_cancel, show 0 < q2 + 1 by omega, show 0 < q2 + 1 + 1 by omega,
        decide_true, Bool.true_and]
      split_ifs <;> simp_all <;> field_simp [hden] <;> ring

private lemma dom2LyapunovW1_drift {lam1 lam2 p1 p2 : ℝ} (hp1_0 : 0 ≤ p1) (hp2_0 : 0 ≤ p2)
    {s : Dom2State} (hs : Dom2ValidState s) (hq1 : 1 ≤ s.q1) :
    (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom2LyapunovW1 p1 p2 (dom2SlotStep s a) - dom2LyapunovW1 p1 p2 s)) =
      if s.q2 = 0 then
        lam1 - p1 + lam2 * p1 ^ 2 * p2 / (1 + p1 * p2)
      else
        lam1 - p1 / (1 + p1 * p2) := by
  have hden : 1 + p1 * p2 ≠ 0 := by positivity
  rcases s with ⟨q1, q2, ph⟩; dsimp only at hq1
  rcases q1 with _ | m
  · omega
  have hsub1 : m + 1 + 1 - 1 = m + 1 := Nat.add_sub_cancel _ 1
  have hsub2 : m + 1 - 1 = m := Nat.add_sub_cancel _ 1
  have hpos1 : 0 < m + 1 := by omega
  have hpos2 : 0 < m + 1 + 1 := by omega
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases ph with
  | retransmitDummy => dsimp only [Dom2ValidState] at hs; omega
  | retransmitReal =>
    dsimp only [Dom2ValidState] at hs
    have hq2_ne : q2 ≠ 0 := by omega
    simp only [dom2SlotStep_def, dom2LyapunovW1, slotWeight_def, bernoulliWeight_true,
      bernoulliWeight_false, ↓reduceIte, reduceCtorEq, hq2_ne, hsub1, hsub2,
      Nat.cast_add, Nat.cast_one]
    field_simp [hden]; ring
  | firstTx =>
    rcases q2 with _ | q2
    · simp only [dom2SlotStep_def, dom2LyapunovW1, slotWeight_def, bernoulliWeight_true,
        bernoulliWeight_false, ↓reduceIte, reduceCtorEq, CharP.cast_eq_zero, Nat.cast_one,
        Nat.cast_add, zero_add, lt_self_iff_false, decide_false, Bool.false_and, zero_lt_one,
        decide_true, Bool.true_and, hsub1, hsub2, hpos1, hpos2]
      field_simp [hden]; ring
    · simp only [dom2SlotStep_def, dom2LyapunovW1, slotWeight_def, bernoulliWeight_true,
        bernoulliWeight_false, ↓reduceIte, reduceCtorEq, Nat.succ_ne_zero, Nat.cast_add,
        Nat.cast_one, hsub1, hsub2, hpos1, hpos2, show 0 < q2 + 1 by omega,
        show 0 < q2 + 1 + 1 by omega, decide_true, Bool.true_and]
      field_simp [hden]; ring

private lemma dom2LyapunovW1_zero_drift {lam1 lam2 p1 p2 : ℝ} (hp1_0 : 0 ≤ p1) (hp1_1 : p1 ≤ 1)
    (hp2_0 : 0 ≤ p2) (hw_nn : ∀ a, 0 ≤ slotWeight lam1 lam2 p1 p2 a) {s : Dom2State}
    (hs : Dom2ValidState s) (hq1 : s.q1 = 0) :
    (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom2LyapunovW1 p1 p2 (dom2SlotStep s a) - dom2LyapunovW1 p1 p2 s)) ≤ lam1 := by
  have h1p1 : 0 ≤ 1 - p1 := sub_nonneg.mpr hp1_1
  have h1p1p2 : 0 < 1 + p1 * p2 := by positivity
  have hbeta_nn : 0 ≤ (1 - p1 + p1 * p2) / (1 + p1 * p2) := by positivity
  rcases s with ⟨q1, q2, ph⟩; dsimp only at hq1; subst hq1
  have hpt (a : SlotInnovation) :
      dom2LyapunovW1 p1 p2 (dom2SlotStep ⟨0, q2, ph⟩ a) - dom2LyapunovW1 p1 p2 ⟨0, q2, ph⟩ ≤
        if a.1 then (1 : ℝ) else 0 := by
    rcases a with ⟨a1, a2, t1, t2⟩
    cases ph with
    | retransmitReal => dsimp only [Dom2ValidState] at hs; omega
    | retransmitDummy =>
      simp only [dom2LyapunovW1, dom2SlotStep_def, CharP.cast_eq_zero, reduceCtorEq, ↓reduceIte]
      cases a1 <;> cases a2 <;> simp
    | firstTx =>
      simp only [dom2LyapunovW1, dom2SlotStep_def, CharP.cast_eq_zero, reduceCtorEq, ↓reduceIte]
      cases t1 <;> cases t2 <;> cases a1 <;> cases a2 <;>
        rcases q2 with _ | q2 <;> simp <;> linarith
  calc _ ≤ ∑ a : SlotInnovation,
        slotWeight lam1 lam2 p1 p2 a * (if a.1 then (1 : ℝ) else 0) :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hpt a) (hw_nn a)
    _ = lam1 := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, slotWeight_def,
          bernoulliWeight_true, bernoulliWeight_false, ↓reduceIte, Bool.false_eq_true]; ring

private lemma dom2Kernel_subtype_real_singleton {lam1 lam2 p1 p2 : unitInterval}
    (hmeas : MeasurableSet ((dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State))
    (x y : (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State) :
    ((dom2Kernel lam1 lam2 p1 p2).subtype hmeas x).real {y} =
      dom2Transition lam1 lam2 p1 p2 x.1 y.1 := by
  rw [Measure.real_def, Kernel.subtype_apply, Measure.comap_apply Subtype.val
    Subtype.val_injective (fun _ _ ↦ MeasurableSet.of_discrete) _ (measurableSet_singleton y),
    Set.image_singleton, dom2Kernel_apply_singleton, dom2Transition_def,
    ENNReal.toReal_ofReal (innovationTransition_nonneg
      (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 x.1 y.1)]

private lemma dom2Kernel_tsum_subtype {lam1 lam2 p1 p2 : unitInterval}
    {S₀ : Set Dom2State} (hclosed : (dom2Kernel lam1 lam2 p1 p2).IsClosedSet S₀)
    (hmeas : MeasurableSet S₀) (x : S₀) (f : Dom2State → ℝ) :
    (∑' y : S₀, ((dom2Kernel lam1 lam2 p1 p2).subtype hmeas x).real {y} * f y.1) =
      ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * f (dom2SlotStep x.1 a) := by
  have h1 : (∑' u : Dom2State, (dom2Kernel lam1 lam2 p1 p2 x.1).real {u} * f u) =
      ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * f (dom2SlotStep x.1 a) := by
    simp_rw [dom2Kernel_real_singleton, dom2Transition_def]
    exact tsum_innovationTransition_mul dom2SlotStep (slotWeight lam1 lam2 p1 p2) f x.1
  rw [← h1]
  have hts : (∑' y : S₀, ((dom2Kernel lam1 lam2 p1 p2).subtype hmeas x).real {y} * f y.1) =
      ∑' y : S₀, (dom2Kernel lam1 lam2 p1 p2 x.1).real {y.1} * f y.1 :=
    tsum_congr fun y ↦ by
      simp only [Measure.real_def, Kernel.subtype_apply, Measure.comap_apply Subtype.val
        Subtype.val_injective (fun _ _ ↦ MeasurableSet.of_discrete) _ (measurableSet_singleton y),
        Set.image_singleton]
  rw [hts]
  refine tsum_subtype_eq_of_support_subset (f := fun u : Dom2State ↦
    (dom2Kernel lam1 lam2 p1 p2 x.1).real {u} * f u) fun u hu ↦ ?_
  have hu1 : (dom2Kernel lam1 lam2 p1 p2 x.1).real {u} ≠ 0 :=
    left_ne_zero_of_mul (Function.mem_support.mp hu)
  refine Kernel.isClosedSet_iff_forall_reaches_mem.mp hclosed x.1 x.2 u (Kernel.reaches_of_pos ?_)
  rw [dom2Kernel_apply_singleton, ENNReal.ofReal_pos]
  rw [dom2Kernel_real_singleton] at hu1
  exact lt_of_le_of_ne (innovationTransition_nonneg
    (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 x.1 u) (Ne.symm hu1)

private lemma dom2Kernel_summable_of_bound {lam1 lam2 p1 p2 : unitInterval}
    (hmeas : MeasurableSet ((dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State))
    [IsMarkovKernel ((dom2Kernel lam1 lam2 p1 p2).subtype hmeas)]
    (x : (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State)
    {g : Dom2State → ℝ} (hg0 : ∀ u, 0 ≤ g u) {C : ℝ}
    (hC : ∀ a : SlotInnovation, g (dom2SlotStep x.1 a) ≤ C) :
    Summable fun y : (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State ↦
      ((dom2Kernel lam1 lam2 p1 p2).subtype hmeas x).real {y} * g y.1 := by
  let κ₀ := (dom2Kernel lam1 lam2 p1 p2).subtype hmeas
  have hsum_prob : Summable (fun y ↦ (κ₀ x).real {y}) := by
    have h1 : (∑' y, (κ₀ x).real {y}) = 1 := by
      simpa using (integral_countable (μ := κ₀ x) (f := fun _ ↦ (1 : ℝ))
        (integrable_const 1)).symm
    by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at h1; norm_num at h1
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg measureReal_nonneg (hg0 y.1)) (fun y ↦ ?_)
    (hsum_prob.mul_right (max C (0 : ℝ)))
  rcases eq_or_ne ((κ₀ x).real {y}) 0 with hy0 | hyne
  · rw [hy0, zero_mul, zero_mul]
  · have hy_pos : 0 < (κ₀ x).real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hyne)
    rw [dom2Kernel_subtype_real_singleton] at hy_pos
    obtain ⟨a, _, hy_eq⟩ := exists_eq_of_innovationTransition_pos hy_pos
      (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
    rw [← hy_eq]
    exact mul_le_mul_of_nonneg_left (le_trans (hC a) (le_max_left C (0 : ℝ))) measureReal_nonneg

/-! ### 3. Lemma 3.2: Stability and instability of `dom2Kernel` -/

/-- **Lemma 3.2, Sufficiency (Stability / Positive Recurrence)**:
When $\lambda_1, \lambda_2 \in (0, 1)$, $p_1 \in (0, 1)$, $p_2 \in (0, 1]$, and
`dom2StableParams p1 p2 lam1 lam2`, every state in the closed communicating class of
`initDom2State` is positive recurrent for `dom2Kernel`. -/
theorem isPositiveRecurrent_dom2Kernel_of_dom2StableParams {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1) (hp2_0 : 0 < (p2 : ℝ))
    (hstab : dom2StableParams p1 p2 lam1 lam2) (s : Dom2State)
    (hs : s ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State) :
    (dom2Kernel lam1 lam2 p1 p2).IsPositiveRecurrent s := by
  set l1 : ℝ := (lam1 : ℝ); set l2 : ℝ := (lam2 : ℝ)
  set q1 : ℝ := (p1 : ℝ); set q2 : ℝ := (p2 : ℝ)
  have h1p1 : 0 < 1 - q1 := sub_pos.mpr hp1_1
  have h1l2 : 0 < 1 - l2 := sub_pos.mpr hl2.2
  have h1p1p2 : 0 < 1 + q1 * q2 := by positivity
  obtain ⟨hstab2, hstab1⟩ := hstab
  set δ₂ : ℝ := q2 * (1 - q1) / (1 + q1 * q2) - l2
  have hδ₂ : 0 < δ₂ := sub_pos.mpr hstab2
  set δ₁ : ℝ := q1 * (1 - q1 - l2 * q1) / (1 - q1) - l1
  have hδ₁ : 0 < δ₁ := sub_pos.mpr hstab1
  set c₁ : ℝ := q1 ^ 2 / (1 - q1)
  have hc₁ : 0 < c₁ := by positivity
  let L₁ : Dom2State → ℝ := fun u ↦ dom2LyapunovW1 q1 q2 u + c₁ * dom2LyapunovW2 q1 q2 u
  set B₁ : ℝ := 2 + c₁ * 2
  have hB₁ : 0 < B₁ := by positivity
  have hL₁_step (u : Dom2State) (a : SlotInnovation) : |L₁ (dom2SlotStep u a) - L₁ u| ≤ B₁ := by
    obtain ⟨h1, h2⟩ := dom2LyapunovW_step_abs_le hp1_0.le hp1_1.le hp2_0.le p2.2.2 u a
    have heq : L₁ (dom2SlotStep u a) - L₁ u =
        (dom2LyapunovW1 q1 q2 (dom2SlotStep u a) - dom2LyapunovW1 q1 q2 u) +
          c₁ * (dom2LyapunovW2 q1 q2 (dom2SlotStep u a) - dom2LyapunovW2 q1 q2 u) := by
      dsimp only [L₁]; ring
    rw [heq]; have htri := abs_add_le
      (dom2LyapunovW1 q1 q2 (dom2SlotStep u a) - dom2LyapunovW1 q1 q2 u)
      (c₁ * (dom2LyapunovW2 q1 q2 (dom2SlotStep u a) - dom2LyapunovW2 q1 q2 u))
    rw [abs_mul, abs_of_pos hc₁] at htri; dsimp only [B₁]; nlinarith only [htri, h1, h2, hc₁]
  have hW₁_ge (u : Dom2State) : (u.q1 : ℝ) - 1 ≤ dom2LyapunovW1 q1 q2 u := by
    dsimp only [dom2LyapunovW1]; split_ifs
    · have : (1 - q1 + q1 * q2) / (1 + q1 * q2) ≤ 1 := (div_le_one h1p1p2).mpr (by linarith)
      linarith
    · linarith
  have hW₁_nn {u : Dom2State} (hu : Dom2ValidState u) : 0 ≤ dom2LyapunovW1 q1 q2 u := by
    dsimp only [dom2LyapunovW1]; split_ifs with hph
    · rw [Dom2ValidState, hph] at hu
      have hq1_ge : (1 : ℝ) ≤ (u.q1 : ℝ) := by exact_mod_cast hu.1
      have : (1 - q1 + q1 * q2) / (1 + q1 * q2) ≤ 1 := (div_le_one h1p1p2).mpr (by linarith)
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) u.q1]
  have hW₂_ge (u : Dom2State) : (u.q2 : ℝ) ≤ dom2LyapunovW2 q1 q2 u := by
    dsimp only [dom2LyapunovW2]; split_ifs
    · linarith [Nat.cast_nonneg (α := ℝ) u.q2]
    · have : 0 ≤ q2 * (1 - q1) / (1 + q1 * q2) := by positivity
      linarith
  have hW₂_nn (u : Dom2State) : 0 ≤ dom2LyapunovW2 q1 q2 u :=
    (Nat.cast_nonneg (α := ℝ) u.q2).trans (hW₂_ge u)
  have hL₁_nn {u : Dom2State} (hu : Dom2ValidState u) : 0 ≤ L₁ u := by
    dsimp only [L₁]; nlinarith only [hW₁_nn hu, hW₂_nn u, hc₁]
  set M : ℝ := (c₁ * l1 + 1) / δ₂ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (div_nonneg (add_nonneg (mul_nonneg hc₁.le hl1.1.le) zero_le_one) hδ₂.le) zero_lt_one
  have hMδ₂ : c₁ * l1 + 1 ≤ M * δ₂ := by
    have h1 : (c₁ * l1 + 1) / δ₂ ≤ M := by dsimp only [M]; linarith
    have := (div_le_iff₀ hδ₂).mp h1; linarith
  set C₀ : ℝ := B₁ ^ 2 + M * 4 + 2 * δ₁ + 1
  have hC₀ : 0 < C₀ := by positivity
  set δ₀ : ℝ := min δ₁ (min 1 (M * δ₂))
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (lt_min zero_lt_one (by positivity))
  let N : ℕ := Nat.ceil (C₀ / (2 * δ₀)) + 1
  have hN_mul : C₀ ≤ 2 * δ₀ * (N : ℝ) := by
    have h1 : C₀ / (2 * δ₀) ≤ (N : ℝ) := by
      have := Nat.le_ceil (C₀ / (2 * δ₀))
      have hcast : (Nat.ceil (C₀ / (2 * δ₀)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have := (div_le_iff₀ (by positivity : 0 < 2 * δ₀)).mp h1; linarith
  let hclosed := isClosedSet_dom2CommunicatingClass hl1 hl2 hp1_0 hp1_1 hp2_0
  let hmeas := (dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initDom2State
  have := isMarkovKernel_dom2CommunicatingClass hl1 hl2 hp1_0 hp1_1 hp2_0
  let hirr := isIrreducible_dom2Kernel_communicatingClass lam1 lam2 p1 p2
  let S₀ := (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State
  let κ₀ := (dom2Kernel lam1 lam2 p1 p2).subtype hmeas
  let A : Set S₀ := {x : S₀ | x.1.q1 ≤ N ∧ x.1.q2 ≤ N}
  have hA_fin : A.Finite := by
    let φ : S₀ → Fin (N + 1) × Fin (N + 1) × Fin 3 := fun x ↦
      (⟨min x.1.q1 N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
       ⟨min x.1.q2 N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
       match x.1.phase with | .firstTx => 0 | .retransmitReal => 1 | .retransmitDummy => 2)
    refine Set.Finite.of_injOn (s := A) (t := Set.univ) (f := φ) (fun _ _ ↦ Set.mem_univ _)
      (fun x hx y hy hxy ↦ ?_) Set.finite_univ
    have hq1 : x.1.q1 = y.1.q1 := by
      have hx1 : x.1.q1 ≤ N := hx.1; have hy1 : y.1.q1 ≤ N := hy.1
      have h1 := congrArg (fun z ↦ z.1.1) hxy; dsimp only [φ] at h1; omega
    have hq2 : x.1.q2 = y.1.q2 := by
      have hx2 : x.1.q2 ≤ N := hx.2; have hy2 : y.1.q2 ≤ N := hy.2
      have h2 := congrArg (fun z ↦ z.2.1.1) hxy; dsimp only [φ] at h2; omega
    have hph : x.1.phase = y.1.phase := by
      have h3 := congrArg (fun z ↦ z.2.2) hxy; dsimp only [φ] at h3
      cases hxph : x.1.phase <;> cases hyph : y.1.phase <;> simp [hxph, hyph] at h3 ⊢
    exact Subtype.ext (Dom2State.ext hq1 hq2 hph)
  have hA_ne : A.Nonempty := ⟨⟨initDom2State, by simp [S₀]⟩, by simp [A, initDom2State]⟩
  let V : Dom2State → ℝ := fun u ↦ (L₁ u) ^ 2 + M * (dom2LyapunovW2 q1 q2 u) ^ 2
  have hV_nn (u : Dom2State) : 0 ≤ V u := by
    dsimp only [V]; nlinarith only [sq_nonneg (L₁ u), sq_nonneg (dom2LyapunovW2 q1 q2 u), hM]
  have hV_step (u : Dom2State) (a : SlotInnovation) :
      V (dom2SlotStep u a) ≤ 2 * V u + 2 * B₁ ^ 2 + M * 8 := by
    have h1 := hL₁_step u a
    have h2 := (dom2LyapunovW_step_abs_le hp1_0.le hp1_1.le hp2_0.le p2.2.2 u a).2
    have hsq1 : (L₁ (dom2SlotStep u a)) ^ 2 ≤ 2 * (L₁ u) ^ 2 + 2 * B₁ ^ 2 := by
      have hlo := (abs_le.mp h1).1; have hhi := (abs_le.mp h1).2
      have hid : (L₁ (dom2SlotStep u a)) ^ 2 =
          2 * (L₁ (dom2SlotStep u a) - L₁ u) ^ 2 + 2 * (L₁ u) ^ 2 -
            (L₁ (dom2SlotStep u a) - 2 * L₁ u) ^ 2 := by ring
      nlinarith only [hid, hlo, hhi, hB₁, sq_nonneg (L₁ (dom2SlotStep u a) - L₁ u - B₁),
        sq_nonneg (L₁ (dom2SlotStep u a) - L₁ u + B₁),
        sq_nonneg (L₁ (dom2SlotStep u a) - 2 * L₁ u)]
    have hsq2 : (dom2LyapunovW2 q1 q2 (dom2SlotStep u a)) ^ 2 ≤
        2 * (dom2LyapunovW2 q1 q2 u) ^ 2 + 8 := by
      have hlo := (abs_le.mp h2).1; have hhi := (abs_le.mp h2).2
      have hid : (dom2LyapunovW2 q1 q2 (dom2SlotStep u a)) ^ 2 =
          2 * (dom2LyapunovW2 q1 q2 (dom2SlotStep u a) - dom2LyapunovW2 q1 q2 u) ^ 2 +
            2 * (dom2LyapunovW2 q1 q2 u) ^ 2 -
            (dom2LyapunovW2 q1 q2 (dom2SlotStep u a) - 2 * dom2LyapunovW2 q1 q2 u) ^ 2 := by ring
      nlinarith only [hid, hlo, hhi,
        sq_nonneg (dom2LyapunovW2 q1 q2 (dom2SlotStep u a) - dom2LyapunovW2 q1 q2 u - 2),
        sq_nonneg (dom2LyapunovW2 q1 q2 (dom2SlotStep u a) - dom2LyapunovW2 q1 q2 u + 2),
        sq_nonneg (dom2LyapunovW2 q1 q2 (dom2SlotStep u a) - 2 * dom2LyapunovW2 q1 q2 u)]
    dsimp only [V]; nlinarith only [hsq1, hsq2, hM]
  let x₀ : S₀ := ⟨initDom2State, by simp [S₀]⟩
  have hpos_sub : κ₀.IsPositiveRecurrent x₀ := by
    refine Kernel.isPositiveRecurrent_of_foster_real κ₀ A hA_fin hA_ne 1 zero_lt_one
      (fun x ↦ V x.1) (fun x ↦ hV_nn x.1) (fun x hx ↦ ?_)
      (fun a _ ↦ dom2Kernel_summable_of_bound hmeas a hV_nn (hV_step a.1)) x₀
    refine ⟨dom2Kernel_summable_of_bound hmeas x hV_nn (hV_step x.1), ?_⟩
    rw [dom2Kernel_tsum_subtype hclosed hmeas x V]
    have hvalid := (mem_communicatingClass_initDom2State_iff hl1 hl2 hp1_0 hp1_1 hp2_0 x.1).mp x.2
    have hx_not : ¬ (x.1.q1 ≤ N ∧ x.1.q2 ≤ N) := hx
    rcases x with ⟨⟨xq1, xq2, xph⟩, hx2⟩
    dsimp only at hvalid hx_not ⊢
    have hquad_le : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          V (dom2SlotStep ⟨xq1, xq2, xph⟩ a)) - V ⟨xq1, xq2, xph⟩ ≤
        2 * L₁ ⟨xq1, xq2, xph⟩ * (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (L₁ (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - L₁ ⟨xq1, xq2, xph⟩)) + B₁ ^ 2 +
        M * (2 * dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩ *
          (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            (dom2LyapunovW2 q1 q2 (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
              dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩)) + 4) := by
      have hsw : ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * V ⟨xq1, xq2, xph⟩ =
          V ⟨xq1, xq2, xph⟩ := by rw [← sum_mul, sum_slotWeight, one_mul]
      rw [← hsw, ← sum_sub_distrib]
      have hterm (a : SlotInnovation) :
          slotWeight lam1 lam2 p1 p2 a * V (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
            slotWeight lam1 lam2 p1 p2 a * V ⟨xq1, xq2, xph⟩ ≤
          2 * L₁ ⟨xq1, xq2, xph⟩ * (slotWeight lam1 lam2 p1 p2 a *
            (L₁ (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - L₁ ⟨xq1, xq2, xph⟩)) +
            slotWeight lam1 lam2 p1 p2 a * B₁ ^ 2 +
          M * (2 * dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩ *
            (slotWeight lam1 lam2 p1 p2 a *
              (dom2LyapunovW2 q1 q2 (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
                dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩)) +
            slotWeight lam1 lam2 p1 p2 a * 4) := by
        have hw := (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 a
        have hb1 : (L₁ (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - L₁ ⟨xq1, xq2, xph⟩) ^ 2 ≤ B₁ ^ 2 := by
          have h1 := hL₁_step ⟨xq1, xq2, xph⟩ a
          nlinarith only [hB₁, (abs_le.mp h1).1, (abs_le.mp h1).2]
        have hb2 : (dom2LyapunovW2 q1 q2 (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
            dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩) ^ 2 ≤ 4 := by
          have h2 :=
            (dom2LyapunovW_step_abs_le hp1_0.le hp1_1.le hp2_0.le p2.2.2 ⟨xq1, xq2, xph⟩ a).2
          nlinarith only [(abs_le.mp h2).1, (abs_le.mp h2).2]
        have hdiff : V (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - V ⟨xq1, xq2, xph⟩ ≤
            2 * L₁ ⟨xq1, xq2, xph⟩ * (L₁ (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - L₁ ⟨xq1, xq2, xph⟩) +
              B₁ ^ 2 +
            M * (2 * dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩ *
              (dom2LyapunovW2 q1 q2 (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
                dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩) + 4) := by
          have hid : V (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - V ⟨xq1, xq2, xph⟩ =
              2 * L₁ ⟨xq1, xq2, xph⟩ * (L₁ (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - L₁ ⟨xq1, xq2, xph⟩) +
                (L₁ (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - L₁ ⟨xq1, xq2, xph⟩) ^ 2 +
              M * (2 * dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩ *
                (dom2LyapunovW2 q1 q2 (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
                  dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩) +
                (dom2LyapunovW2 q1 q2 (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
                  dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩) ^ 2) := by
            dsimp only [V]; ring
          nlinarith only [hid, hb1, hb2, hM]
        calc slotWeight lam1 lam2 p1 p2 a * V (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
              slotWeight lam1 lam2 p1 p2 a * V ⟨xq1, xq2, xph⟩
            = slotWeight lam1 lam2 p1 p2 a *
                (V (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - V ⟨xq1, xq2, xph⟩) := by ring
          _ ≤ slotWeight lam1 lam2 p1 p2 a * _ := mul_le_mul_of_nonneg_left hdiff hw
          _ = _ := by ring
      calc _ ≤ ∑ a : SlotInnovation, _ := sum_le_sum fun a _ ↦ hterm a
        _ = _ := by
          simp only [sum_add_distrib, ← Finset.mul_sum, ← sum_mul, sum_slotWeight, one_mul]
    set w1 : ℝ := L₁ ⟨xq1, xq2, xph⟩
    set w2 : ℝ := dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩
    set dL1 : ℝ := ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
      (L₁ (dom2SlotStep ⟨xq1, xq2, xph⟩ a) - L₁ ⟨xq1, xq2, xph⟩)
    set dW2 : ℝ := ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
      (dom2LyapunovW2 q1 q2 (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
        dom2LyapunovW2 q1 q2 ⟨xq1, xq2, xph⟩)
    have hdW2_eq : dW2 = if xph = .firstTx ∧ xq2 = 0 then
          l2 - q2 * (1 - q1) / (1 + q1 * q2) + q2 * (1 - q1) * (1 - l2) / (1 + q1 * q2)
        else l2 - q2 * (1 - q1) / (1 + q1 * q2) := by
      have hd := dom2LyapunovW2_drift (lam1 := (lam1 : ℝ)) (lam2 := (lam2 : ℝ))
        hp1_0.le hp2_0.le ⟨xq1, xq2, xph⟩
      change dW2 = _ at hd; rw [hd]
      cases xph <;> by_cases hq2 : xq2 = 0 <;> simp [hq2, l2]
    have hdL1_eq : dL1 = (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (dom2LyapunovW1 q1 q2 (dom2SlotStep ⟨xq1, xq2, xph⟩ a) -
            dom2LyapunovW1 q1 q2 ⟨xq1, xq2, xph⟩)) + c₁ * dW2 := by
      dsimp only [dL1, dW2]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_; dsimp only [L₁]; ring
    by_cases hq1_zero : xq1 = 0
    · have hq2_gt : N < xq2 := by omega
      have hW1_0 := dom2LyapunovW1_zero_drift hp1_0.le hp1_1.le hp2_0.le
        (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 hvalid hq1_zero
      have hq2_ne : xq2 ≠ 0 := by omega
      have hdW2_neg : dW2 = -δ₂ := by
        rw [hdW2_eq]; simp [hq2_ne]; dsimp only [δ₂]; ring
      have hw1_eq : w1 = c₁ * w2 := by
        have hW1_eq : dom2LyapunovW1 q1 q2 ⟨xq1, xq2, xph⟩ = 0 := by
          cases xph <;> simp [dom2LyapunovW1, hq1_zero]
          dsimp only [Dom2ValidState] at hvalid; omega
        dsimp only [w1, w2, L₁]; rw [hW1_eq, zero_add]
      have hdL1_le : dL1 ≤ l1 := by
        rw [hdL1_eq, hdW2_neg]
        have hc1δ : 0 ≤ c₁ * δ₂ := mul_nonneg hc₁.le hδ₂.le
        change _ + c₁ * (-δ₂) ≤ l1
        linarith only [hW1_0, hc1δ]
      have hw2_ge_N : (N : ℝ) ≤ w2 :=
        (by exact_mod_cast hq2_gt.le : (N : ℝ) ≤ (xq2 : ℝ)).trans (hW₂_ge ⟨xq1, xq2, xph⟩)
      have hw2_nn : 0 ≤ w2 := hW₂_nn ⟨xq1, xq2, xph⟩
      have hδ₀_le_1 : δ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hterm1 : 2 * w1 * dL1 ≤ 2 * (c₁ * w2) * l1 := by
        rw [hw1_eq]
        exact mul_le_mul_of_nonneg_left hdL1_le (mul_nonneg zero_le_two (mul_nonneg hc₁.le hw2_nn))
      have hterm2 : M * (2 * w2 * dW2 + 4) ≤ M * (-2 * δ₂ * w2 + 4) := by
        rw [hdW2_neg]; exact le_of_eq (by ring)
      have hcoef : c₁ * l1 - M * δ₂ ≤ -δ₀ := by linarith only [hMδ₂, hδ₀_le_1]
      have hstep : 2 * w2 * (c₁ * l1 - M * δ₂) ≤ 2 * w2 * (-δ₀) :=
        mul_le_mul_of_nonneg_left hcoef (mul_nonneg zero_le_two hw2_nn)
      have hlin_bound :
          2 * (c₁ * w2) * l1 + B₁ ^ 2 + M * (-2 * δ₂ * w2 + 4) + 1 ≤ -2 * δ₀ * w2 + C₀ := by
        have hC_ge : B₁ ^ 2 + M * 4 + 1 ≤ C₀ := by dsimp only [C₀]; linarith only [hδ₁]
        have heq1 : 2 * (c₁ * w2) * l1 + B₁ ^ 2 + M * (-2 * δ₂ * w2 + 4) + 1 =
            2 * w2 * (c₁ * l1 - M * δ₂) + (B₁ ^ 2 + M * 4 + 1) := by ring
        have heq2 : -2 * δ₀ * w2 + C₀ = 2 * w2 * (-δ₀) + C₀ := by ring
        linarith only [hstep, hC_ge, heq1, heq2]
      have hN_bound : -2 * δ₀ * w2 ≤ -2 * δ₀ * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hw2_ge_N (mul_nonneg zero_le_two hδ₀.le)
        linarith only [hmul]
      have hC₀_diff : C₀ - 2 * δ₀ * (N : ℝ) ≤ 0 := by linarith only [hN_mul]
      have h2 : -2 * δ₀ * w2 + C₀ ≤ 0 := by linarith only [hN_bound, hC₀_diff]
      have hquad_le' :
          (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            V (dom2SlotStep ⟨xq1, xq2, xph⟩ a)) - V ⟨xq1, xq2, xph⟩ ≤
            2 * w1 * dL1 + B₁ ^ 2 + M * (2 * w2 * dW2 + 4) := hquad_le
      linarith only [hquad_le', hterm1, hterm2, hlin_bound, h2]
    · have hq1_pos : 1 ≤ xq1 := Nat.pos_of_ne_zero hq1_zero
      have hdL1_le : dL1 ≤ -δ₁ := by
        rw [hdL1_eq, dom2LyapunovW1_drift hp1_0.le hp2_0.le hvalid hq1_pos, hdW2_eq]
        by_cases hq2_zero : xq2 = 0
        · have hph0 : xph = .firstTx := by
            cases xph
            · rfl
            · simp only [Dom2ValidState] at hvalid; omega
            · simp only [Dom2ValidState] at hvalid; omega
          simp only [hq2_zero, ↓reduceIte, hph0, and_self]
          have hident : ((lam1 : ℝ) - (p1 : ℝ) + (lam2 : ℝ) * (p1 : ℝ) ^ 2 * (p2 : ℝ) /
                (1 + (p1 : ℝ) * (p2 : ℝ))) +
              c₁ * (l2 - q2 * (1 - q1) / (1 + q1 * q2) +
                q2 * (1 - q1) * (1 - l2) / (1 + q1 * q2)) = -δ₁ := by
            change (l1 - q1 + l2 * q1 ^ 2 * q2 / (1 + q1 * q2)) + _ = _
            dsimp only [c₁, δ₁]; field_simp [h1p1.ne', h1p1p2.ne']; ring
          rw [hident]
        · simp only [hq2_zero, ↓reduceIte, and_false]
          have hident : ((lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ))) +
              c₁ * (l2 - q2 * (1 - q1) / (1 + q1 * q2)) = -δ₁ := by
            change (l1 - q1 / (1 + q1 * q2)) + _ = _
            dsimp only [c₁, δ₁]; field_simp [h1p1.ne', h1p1p2.ne']; ring
          rw [hident]
      have hw1_nn : 0 ≤ w1 := hL₁_nn hvalid
      by_cases hq2_zero : xq2 = 0
      · have hq1_gt : N < xq1 := by omega
        have hph0 : xph = .firstTx := by
          cases xph
          · rfl
          · simp only [Dom2ValidState] at hvalid; omega
          · simp only [Dom2ValidState] at hvalid; omega
        have hw2_zero : w2 = 0 := by simp [w2, dom2LyapunovW2, hq2_zero, hph0]
        have hw1_ge : (N : ℝ) - 1 ≤ w1 := by
          have h1 : (N : ℝ) ≤ (xq1 : ℝ) := by exact_mod_cast hq1_gt.le
          have h2 := hW₁_ge ⟨xq1, xq2, xph⟩; have h3 := hW₂_nn ⟨xq1, xq2, xph⟩
          dsimp only [w1, L₁]; nlinarith only [h1, h2, h3, hc₁]
        have hδ₀_le : δ₀ ≤ δ₁ := min_le_left _ _
        have ht1 : 2 * w1 * dL1 ≤ -2 * δ₁ * w1 := by nlinarith only [hw1_nn, hdL1_le]
        have ht2 : -2 * δ₁ * w1 ≤ -2 * δ₀ * w1 := by nlinarith only [hw1_nn, hδ₀_le]
        have ht3 : -2 * δ₀ * w1 ≤ -2 * δ₀ * ((N : ℝ) - 1) := by nlinarith only [hδ₀, hw1_ge]
        have hw2_term : M * (2 * w2 * dW2 + 4) = M * 4 := by rw [hw2_zero]; ring
        have hC_ge : 2 * δ₀ + B₁ ^ 2 + M * 4 + 1 ≤ C₀ := by
          dsimp only [C₀]; linarith only [min_le_left δ₁ (min 1 (M * δ₂)),
            min_le_left (1 : ℝ) (M * δ₂), hδ₁]
        linarith only [hquad_le, hw2_term, ht1, ht2, ht3, hN_mul, hC_ge]
      · have hdW2_neg : dW2 = -δ₂ := by
          rw [hdW2_eq]; simp [hq2_zero]; dsimp only [δ₂]; ring
        have hw2_nn : 0 ≤ w2 := hW₂_nn ⟨xq1, xq2, xph⟩
        have ht1 : 2 * w1 * dL1 ≤ -2 * δ₁ * w1 := by nlinarith only [hw1_nn, hdL1_le]
        have ht2 : M * (2 * w2 * dW2 + 4) = -2 * (M * δ₂) * w2 + M * 4 := by rw [hdW2_neg]; ring
        have hδ₀_le1 : δ₀ ≤ δ₁ := min_le_left _ _
        have hδ₀_le2 : δ₀ ≤ M * δ₂ := (min_le_right _ _).trans (min_le_right _ _)
        by_cases hq1_gt : N < xq1
        · have hw1_ge : (N : ℝ) - 1 ≤ w1 := by
            have h1 : (N : ℝ) ≤ (xq1 : ℝ) := by exact_mod_cast hq1_gt.le
            have h2 := hW₁_ge ⟨xq1, xq2, xph⟩; have h3 := hW₂_nn ⟨xq1, xq2, xph⟩
            dsimp only [w1, L₁]; nlinarith only [h1, h2, h3, hc₁]
          have ht1' : -2 * δ₁ * w1 ≤ -2 * δ₀ * ((N : ℝ) - 1) := by
            nlinarith only [hw1_nn, hδ₀_le1, hδ₀, hw1_ge]
          have hprod : 0 ≤ M * δ₂ * w2 := mul_nonneg (mul_nonneg hM.le hδ₂.le) hw2_nn
          have ht2' : -2 * (M * δ₂) * w2 ≤ 0 := by linarith only [hprod]
          have hC_ge : 2 * δ₀ + B₁ ^ 2 + M * 4 + 1 ≤ C₀ := by
            dsimp only [C₀]; linarith only [min_le_left δ₁ (min 1 (M * δ₂)),
              min_le_left (1 : ℝ) (M * δ₂), hδ₁]
          linarith only [hquad_le, ht1, ht2, ht1', ht2', hN_mul, hC_ge]
        · have hq2_gt : N < xq2 := by omega
          have hw2_ge_N : (N : ℝ) ≤ w2 :=
            (by exact_mod_cast hq2_gt.le : (N : ℝ) ≤ (xq2 : ℝ)).trans (hW₂_ge ⟨xq1, xq2, xph⟩)
          have ht1' : -2 * δ₁ * w1 ≤ 0 := by nlinarith only [hδ₁, hw1_nn]
          have ht2' : -2 * (M * δ₂) * w2 ≤ -2 * δ₀ * (N : ℝ) := by
            nlinarith only [hw2_nn, hδ₀_le2, hδ₀, hw2_ge_N]
          have hC_ge : B₁ ^ 2 + M * 4 + 1 ≤ C₀ := by
            dsimp only [C₀]; linarith only [hδ₁]
          linarith only [hquad_le, ht1, ht2, ht1', ht2', hN_mul, hC_ge]
  have hpos_all : ∀ x : S₀, κ₀.IsPositiveRecurrent x := fun x ↦
    ((Kernel.isIrreducible_count_iff_forall_communicates.mp hirr x₀ x).isPositiveRecurrent_iff).mp
      hpos_sub
  have hmean_eq : κ₀.meanReturnTime ⟨s, hs⟩ = (dom2Kernel lam1 lam2 p1 p2).meanReturnTime s := by
    rw [Kernel.meanReturnTime_def, Kernel.meanReturnTime_def]
    have hlint := Kernel.lintegral_hittingAfter_markovChainLaw_subtype
      (dom2Kernel lam1 lam2 p1 p2) hmeas (Measure.dirac (⟨s, hs⟩ : S₀))
      (measurableSet_singleton s) 1
    have hpre : (Subtype.val ⁻¹' ({s} : Set Dom2State) : Set S₀) = {(⟨s, hs⟩ : S₀)} := by
      ext x; simp [Subtype.ext_iff]
    have hmap : Measure.map Subtype.val (Measure.dirac (⟨s, hs⟩ : S₀)) = Measure.dirac s :=
      Measure.map_dirac (⟨s, hs⟩ : S₀)
    rw [hpre, hmap] at hlint
    refine (lintegral_congr fun ω ↦ ?_).trans (hlint.trans (lintegral_congr fun ω ↦ ?_))
    · induction hittingAfter (fun n ω ↦ ω n) {(⟨s, hs⟩ : S₀)} 1 ω using WithTop.recTopCoe <;> rfl
    · induction hittingAfter (fun n ω ↦ ω n) {s} 1 ω using WithTop.recTopCoe <;> rfl
  rw [Kernel.isPositiveRecurrent_iff, ← hmean_eq]
  exact (Kernel.isPositiveRecurrent_iff _ _).mp (hpos_all ⟨s, hs⟩)

/-- **Lemma 3.2, Instability when `Q₂` is overloaded**: if
$\lambda_2 > \frac{p_2 (1 - p_1)}{1 + p_1 p_2}$, every state in `communicatingClass initDom2State`
is transient for `dom2Kernel`. -/
theorem isTransient_dom2Kernel_of_q2_supercritical {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1) (hp2_0 : 0 < (p2 : ℝ))
    (hcrit2 : (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ))
    (s : Dom2State)
    (hs : s ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State) :
    (dom2Kernel lam1 lam2 p1 p2).IsTransient s := by
  set q1 : ℝ := (p1 : ℝ); set q2 : ℝ := (p2 : ℝ); set l2 : ℝ := (lam2 : ℝ)
  have h1p1 : 0 < 1 - q1 := sub_pos.mpr hp1_1
  have h1p1p2 : 0 < 1 + q1 * q2 := by positivity
  set ε : ℝ := l2 - q2 * (1 - q1) / (1 + q1 * q2)
  have hε : 0 < ε := sub_pos.mpr hcrit2
  let hclosed := isClosedSet_dom2CommunicatingClass hl1 hl2 hp1_0 hp1_1 hp2_0
  let hmeas := (dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initDom2State
  have := isMarkovKernel_dom2CommunicatingClass hl1 hl2 hp1_0 hp1_1 hp2_0
  have := isIrreducible_dom2Kernel_communicatingClass lam1 lam2 p1 p2
  let S₀ := (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State
  let κ₀ := (dom2Kernel lam1 lam2 p1 p2).subtype hmeas
  let A : Set S₀ := {x : S₀ | x.1.q2 = 0}
  have hAne : A.Nonempty := ⟨⟨initDom2State, by simp [S₀]⟩, rfl⟩
  let f : S₀ → ℝ := fun x ↦ dom2LyapunovW2 q1 q2 x.1
  have hjump_all (x y : S₀) (hgt : (2 : ℝ) < |f x - f y|) : (κ₀ x).real {y} = 0 := by
    by_contra hne
    have hy_pos : 0 < (κ₀ x).real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    rw [dom2Kernel_subtype_real_singleton] at hy_pos
    obtain ⟨a, _, hy_eq⟩ := exists_eq_of_innovationTransition_pos hy_pos
      (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
    have h2 := (dom2LyapunovW_step_abs_le hp1_0.le hp1_1.le hp2_0.le p2.2.2 x.1 a).2
    rw [abs_sub_comm, hy_eq] at h2; dsimp only [f] at hgt; linarith
  have hk_mem : (⟨0, 1, .firstTx⟩ : Dom2State) ∈ S₀ :=
    (mem_communicatingClass_initDom2State_iff hl1 hl2 hp1_0 hp1_1 hp2_0 _).mpr trivial
  have htrans_sub : κ₀.IsTransient ⟨s, hs⟩ := by
    refine Kernel.isTransient_of_fayolle_lyapunov κ₀ hAne hε (by norm_num : (0 : ℝ) < 2)
      (fun x ↦ by
        dsimp only [f, dom2LyapunovW2]; split_ifs
        · linarith [Nat.cast_nonneg (α := ℝ) x.1.q2]
        · have : 0 ≤ q2 * (1 - q1) / (1 + q1 * q2) := by positivity
          linarith [Nat.cast_nonneg (α := ℝ) x.1.q2, this])
      (fun x hx ↦ ?_) (fun x _ y hgt ↦ hjump_all x y hgt) (k := ⟨⟨0, 1, .firstTx⟩, hk_mem⟩)
      (M := 0) (fun a ha ↦ ?_) (by simp [f, dom2LyapunovW2]) ⟨s, hs⟩
    · have hq2_ne : x.1.q2 ≠ 0 := hx
      rw [dom2Kernel_tsum_subtype hclosed hmeas x
          (fun u ↦ dom2LyapunovW2 q1 q2 u - dom2LyapunovW2 q1 q2 x.1),
        dom2LyapunovW2_drift hp1_0.le hp2_0.le]
      cases x.1.phase <;> simp [hq2_ne, ε, l2]
    · have hvalid := (mem_communicatingClass_initDom2State_iff hl1 hl2 hp1_0 hp1_1 hp2_0 a.1).mp a.2
      have ha0 : a.1.q2 = 0 := ha
      have hph : a.1.phase = .firstTx := by
        cases h : a.1.phase with
        | firstTx => rfl
        | retransmitReal => rw [Dom2ValidState, h] at hvalid; omega
        | retransmitDummy => rw [Dom2ValidState, h] at hvalid; omega
      simp [f, dom2LyapunovW2, ha0, hph]
  exact (Kernel.isTransient_subtype_iff (dom2Kernel lam1 lam2 p1 p2) hmeas ⟨s, hs⟩).mp htrans_sub

/-- **Lemma 3.2, Instability when `Q₁` is overloaded**: if
$\lambda_2 \le \frac{p_2 (1 - p_1)}{1 + p_1 p_2}$ and
$\lambda_1 > \frac{p_1 (1 - p_1 - \lambda_2 p_1)}{1 - p_1}$, every state in
`communicatingClass initDom2State` is transient for `dom2Kernel`. -/
theorem isTransient_dom2Kernel_of_q1_supercritical {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1) (hp2_0 : 0 < (p2 : ℝ))
    (hsub2 : (lam2 : ℝ) ≤ (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)))
    (hcrit1 : (p1 : ℝ) * (1 - (p1 : ℝ) - (lam2 : ℝ) * (p1 : ℝ)) / (1 - (p1 : ℝ)) < (lam1 : ℝ))
    (s : Dom2State)
    (hs : s ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State) :
    (dom2Kernel lam1 lam2 p1 p2).IsTransient s := by
  set l1 : ℝ := (lam1 : ℝ); set l2 : ℝ := (lam2 : ℝ)
  set q1 : ℝ := (p1 : ℝ); set q2 : ℝ := (p2 : ℝ)
  have h1p1 : 0 < 1 - q1 := sub_pos.mpr hp1_1
  have h1p1p2 : 0 < 1 + q1 * q2 := by positivity
  set δ₂ : ℝ := q2 * (1 - q1) / (1 + q1 * q2) - l2
  have hδ₂_nn : 0 ≤ δ₂ := sub_nonneg.mpr hsub2
  set ε₁ : ℝ := l1 - q1 * (1 - q1 - l2 * q1) / (1 - q1)
  have hε₁ : 0 < ε₁ := sub_pos.mpr hcrit1
  set γ_star : ℝ := q1 ^ 2 / (1 - q1)
  have hγ_star : 0 < γ_star := by positivity
  have hε₀_id : l1 - q1 / (1 + q1 * q2) = ε₁ + γ_star * δ₂ := by
    dsimp only [ε₁, γ_star, δ₂]; field_simp [h1p1.ne', h1p1p2.ne']; ring
  set M_avg : ℝ := 4 * γ_star / ε₁ + 1
  have hM_avg : 1 ≤ M_avg := by
    have : 0 ≤ 4 * γ_star / ε₁ := by positivity
    dsimp only [M_avg]; linarith
  have hM_pos : 0 < M_avg := by linarith
  set L_cap : ℝ := 4 + M_avg
  set κ_curv : ℝ := γ_star / (2 * M_avg)
  have hκ_pos : 0 < κ_curv := by positivity
  have hκ_mul_M : 2 * κ_curv * M_avg = γ_star := by
    dsimp only [κ_curv]; field_simp [hM_pos.ne']
  have hκ_quad_le : κ_curv * 4 ≤ ε₁ / 2 := by
    have h1 : 4 * γ_star / ε₁ ≤ M_avg := by dsimp only [M_avg]; linarith
    have h2 : 4 * γ_star ≤ M_avg * ε₁ := (div_le_iff₀ hε₁).mp h1
    have h3 : κ_curv * 4 = 2 * γ_star / M_avg := by
      dsimp only [κ_curv]; field_simp [hM_pos.ne']; ring
    rw [h3, div_le_iff₀ hM_pos]; linarith
  let φ : ℝ → ℝ := fun w ↦
    if w ≤ 4 then γ_star * w
    else if w ≤ L_cap then γ_star * w - κ_curv * (w - 4) ^ 2
    else γ_star * (4 + M_avg / 2)
  let φ' : ℝ → ℝ := fun w ↦
    if w ≤ 4 then γ_star
    else if w ≤ L_cap then γ_star - 2 * κ_curv * (w - 4)
    else 0
  have hφ_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ φ w := by
    dsimp only [φ]; split_ifs with hw4 hwL
    · exact mul_nonneg hγ_star.le hw
    · have h1 : w - 4 ≤ M_avg := by dsimp only [L_cap] at hwL; linarith
      have h2 : (w - 4) ^ 2 ≤ M_avg * (w - 4) := by nlinarith only [hw4, h1]
      have h3 : 2 * M_avg * (γ_star * w - κ_curv * (w - 4) ^ 2) =
          γ_star * (2 * M_avg * w - (w - 4) ^ 2) := by
        dsimp only [κ_curv]; field_simp [hM_pos.ne']
      have h4 : 0 ≤ γ_star * (2 * M_avg * w - (w - 4) ^ 2) := by
        nlinarith only [hγ_star, hM_pos, hw, hw4, h2]
      nlinarith only [hM_pos, h3, h4]
    · positivity
  have hφ_le_top (w : ℝ) : φ w ≤ γ_star * (4 + M_avg / 2) := by
    dsimp only [φ]; split_ifs with hw4 hwL
    · nlinarith only [hγ_star, hM_pos, hw4]
    · have hdiff : γ_star * (4 + M_avg / 2) - (γ_star * w - κ_curv * (w - 4) ^ 2) =
          κ_curv * (L_cap - w) ^ 2 := by
        dsimp only [κ_curv, L_cap]; field_simp [hM_pos.ne']; ring
      have hsq : 0 ≤ κ_curv * (L_cap - w) ^ 2 := mul_nonneg hκ_pos.le (sq_nonneg _)
      linarith only [hdiff, hsq]
    · exact le_rfl
  have hφ'_bounds (w : ℝ) : 0 ≤ φ' w ∧ φ' w ≤ γ_star := by
    dsimp only [φ']; split_ifs with hw4 hwL
    · exact ⟨hγ_star.le, le_rfl⟩
    · have h1 : w - 4 ≤ M_avg := by dsimp only [L_cap] at hwL; linarith
      have h2 : 2 * κ_curv * (w - 4) ≤ 2 * κ_curv * M_avg :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 0 ≤ 2 * κ_curv * (w - 4) := by nlinarith only [hκ_pos, hw4]
      exact ⟨by linarith only [h2, hκ_mul_M], by linarith only [h3]⟩
    · exact ⟨le_rfl, hγ_star.le⟩
  have hφ_quad (w w' : ℝ) : φ' w * (w' - w) - κ_curv * (w' - w) ^ 2 ≤ φ w' - φ w := by
    have htop_eq : γ_star * (4 + M_avg / 2) = γ_star * L_cap - κ_curv * M_avg ^ 2 := by
      dsimp only [κ_curv, L_cap]; field_simp [hM_pos.ne']; ring
    have hL_sub : L_cap - 4 = M_avg := by dsimp only [L_cap]; ring
    dsimp only [φ, φ']
    by_cases hw4 : w ≤ 4
    · by_cases hw'4 : w' ≤ 4
      · simp only [hw4, hw'4, ↓reduceIte]
        have hid : γ_star * w' - γ_star * w - (γ_star * (w' - w) - κ_curv * (w' - w) ^ 2) =
            κ_curv * (w' - w) ^ 2 := by ring
        have hsq : 0 ≤ κ_curv * (w' - w) ^ 2 := mul_nonneg hκ_pos.le (sq_nonneg _)
        linarith only [hid, hsq]
      · by_cases hw'L : w' ≤ L_cap
        · simp only [hw4, hw'4, hw'L, ↓reduceIte]
          have hid : (γ_star * w' - κ_curv * (w' - 4) ^ 2) - γ_star * w -
              (γ_star * (w' - w) - κ_curv * (w' - w) ^ 2) =
              κ_curv * (4 - w) * (2 * w' - w - 4) := by ring
          have h1 : 0 ≤ κ_curv * (4 - w) := mul_nonneg hκ_pos.le (sub_nonneg.mpr hw4)
          have h2 : 0 ≤ 2 * w' - w - 4 := by linarith only [hw4, hw'4]
          have hpos : 0 ≤ κ_curv * (4 - w) * (2 * w' - w - 4) := mul_nonneg h1 h2
          linarith only [hid, hpos]
        · simp only [hw4, hw'4, hw'L, ↓reduceIte, htop_eq]
          have hid : (γ_star * L_cap - κ_curv * M_avg ^ 2) - γ_star * w -
              (γ_star * (w' - w) - κ_curv * (w' - w) ^ 2) =
              κ_curv * ((w' - L_cap) ^ 2 + 2 * (w' - L_cap) * (4 - w) +
                ((L_cap - w) ^ 2 - M_avg ^ 2)) := by
            have h2k : γ_star = 2 * κ_curv * M_avg := hκ_mul_M.symm
            rw [h2k]; ring
          have hLw : M_avg ≤ L_cap - w := by linarith only [hw4, hL_sub]
          have hdiff_sq : 0 ≤ (L_cap - w) ^ 2 - M_avg ^ 2 := by nlinarith only [hLw, hM_pos]
          have hcross : 0 ≤ 2 * (w' - L_cap) * (4 - w) := by nlinarith only [hw4, hw'L]
          have hpos : 0 ≤ κ_curv * ((w' - L_cap) ^ 2 + 2 * (w' - L_cap) * (4 - w) +
              ((L_cap - w) ^ 2 - M_avg ^ 2)) := by
            nlinarith only [hκ_pos, sq_nonneg (w' - L_cap), hcross, hdiff_sq]
          linarith only [hid, hpos]
    · by_cases hwL : w ≤ L_cap
      · by_cases hw'4 : w' ≤ 4
        · simp only [hw4, hwL, hw'4, ↓reduceIte]
          have hid : γ_star * w' - (γ_star * w - κ_curv * (w - 4) ^ 2) -
              ((γ_star - 2 * κ_curv * (w - 4)) * (w' - w) - κ_curv * (w' - w) ^ 2) =
              κ_curv * (w' - 4) ^ 2 := by ring
          have hsq : 0 ≤ κ_curv * (w' - 4) ^ 2 := mul_nonneg hκ_pos.le (sq_nonneg _)
          linarith only [hid, hsq]
        · by_cases hw'L : w' ≤ L_cap
          · simp only [hw4, hwL, hw'4, hw'L, ↓reduceIte]
            have hid : (γ_star * w' - κ_curv * (w' - 4) ^ 2) - (γ_star * w - κ_curv * (w - 4) ^ 2) -
                ((γ_star - 2 * κ_curv * (w - 4)) * (w' - w) - κ_curv * (w' - w) ^ 2) = 0 := by
              ring
            linarith only [hid]
          · simp only [hw4, hwL, hw'4, hw'L, ↓reduceIte, htop_eq]
            have hid : (γ_star * L_cap - κ_curv * M_avg ^ 2) - (γ_star * w - κ_curv * (w - 4) ^ 2) -
                ((γ_star - 2 * κ_curv * (w - 4)) * (w' - w) - κ_curv * (w' - w) ^ 2) =
                κ_curv * (w' - L_cap) ^ 2 := by
              have h2k : γ_star = 2 * κ_curv * M_avg := hκ_mul_M.symm
              have hL4 : L_cap = 4 + M_avg := rfl
              rw [h2k, hL4]; ring
            have hsq : 0 ≤ κ_curv * (w' - L_cap) ^ 2 := mul_nonneg hκ_pos.le (sq_nonneg _)
            linarith only [hid, hsq]
      · by_cases hw'4 : w' ≤ 4
        · simp only [hw4, hwL, hw'4, ↓reduceIte, htop_eq]
          have hid : γ_star * w' - (γ_star * L_cap - κ_curv * M_avg ^ 2) -
              (0 * (w' - w) - κ_curv * (w' - w) ^ 2) =
              κ_curv * ((w' - w) ^ 2 - (L_cap - w') ^ 2 + (w' - 4) ^ 2) := by
            have h2k : γ_star = 2 * κ_curv * M_avg := hκ_mul_M.symm
            have hL4 : L_cap = 4 + M_avg := rfl
            rw [h2k, hL4]; ring
          have hLw : L_cap - w' ≤ w - w' := by linarith only [hwL]
          have hLw0 : 0 ≤ L_cap - w' := by linarith only [hw'4, hL_sub, hM_pos]
          have hdiff_sq : 0 ≤ (w' - w) ^ 2 - (L_cap - w') ^ 2 := by nlinarith only [hLw, hLw0]
          have hpos : 0 ≤ κ_curv * ((w' - w) ^ 2 - (L_cap - w') ^ 2 + (w' - 4) ^ 2) := by
            nlinarith only [hκ_pos, hdiff_sq, sq_nonneg (w' - 4)]
          linarith only [hid, hpos]
        · by_cases hw'L : w' ≤ L_cap
          · simp only [hw4, hwL, hw'4, hw'L, ↓reduceIte, htop_eq]
            have hid : (γ_star * w' - κ_curv * (w' - 4) ^ 2) -
                (γ_star * L_cap - κ_curv * M_avg ^ 2) -
                (0 * (w' - w) - κ_curv * (w' - w) ^ 2) =
                κ_curv * ((w' - w) ^ 2 - (L_cap - w') ^ 2) := by
              have h2k : γ_star = 2 * κ_curv * M_avg := hκ_mul_M.symm
              have hL4 : L_cap = 4 + M_avg := rfl
              rw [h2k, hL4]; ring
            have hLw : L_cap - w' ≤ w - w' := by linarith only [hwL]
            have hLw0 : 0 ≤ L_cap - w' := by linarith only [hw'L]
            have hdiff_sq : 0 ≤ (w' - w) ^ 2 - (L_cap - w') ^ 2 := by nlinarith only [hLw, hLw0]
            have hpos : 0 ≤ κ_curv * ((w' - w) ^ 2 - (L_cap - w') ^ 2) :=
              mul_nonneg hκ_pos.le hdiff_sq
            linarith only [hid, hpos]
          · simp only [hw4, hwL, hw'4, hw'L, ↓reduceIte, htop_eq]
            have hid : (γ_star * L_cap - κ_curv * M_avg ^ 2) -
                (γ_star * L_cap - κ_curv * M_avg ^ 2) -
                (0 * (w' - w) - κ_curv * (w' - w) ^ 2) = κ_curv * (w' - w) ^ 2 := by ring
            have hsq : 0 ≤ κ_curv * (w' - w) ^ 2 := mul_nonneg hκ_pos.le (sq_nonneg _)
            linarith only [hid, hsq]
  have hW1_nonneg {u : Dom2State} (hv : Dom2ValidState u) : 0 ≤ dom2LyapunovW1 q1 q2 u := by
    dsimp only [dom2LyapunovW1]; split_ifs with hph
    · rw [Dom2ValidState, hph] at hv
      have hq1_ge : (1 : ℝ) ≤ (u.q1 : ℝ) := by exact_mod_cast hv.1
      have hbeta : (1 - q1 + q1 * q2) / (1 + q1 * q2) ≤ 1 := (div_le_one h1p1p2).mpr (by linarith)
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) u.q1]
  have hW2_nonneg (u : Dom2State) : 0 ≤ dom2LyapunovW2 q1 q2 u := by
    dsimp only [dom2LyapunovW2]; split_ifs
    · linarith [Nat.cast_nonneg (α := ℝ) u.q2]
    · have : 0 ≤ q2 * (1 - q1) / (1 + q1 * q2) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) u.q2, this]
  let fExt : Dom2State → ℝ := fun u ↦ dom2LyapunovW1 q1 q2 u + φ (dom2LyapunovW2 q1 q2 u)
  let hclosed := isClosedSet_dom2CommunicatingClass hl1 hl2 hp1_0 hp1_1 hp2_0
  let hmeas := (dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initDom2State
  have := isMarkovKernel_dom2CommunicatingClass hl1 hl2 hp1_0 hp1_1 hp2_0
  have := isIrreducible_dom2Kernel_communicatingClass lam1 lam2 p1 p2
  let S₀ := (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State
  let κ₀ := (dom2Kernel lam1 lam2 p1 p2).subtype hmeas
  let f : S₀ → ℝ := fun x ↦ fExt x.1
  have hf_nonneg (x : S₀) : 0 ≤ f x := by
    have hv := (mem_communicatingClass_initDom2State_iff hl1 hl2 hp1_0 hp1_1 hp2_0 x.1).mp x.2
    exact add_nonneg (hW1_nonneg hv) (hφ_nonneg (hW2_nonneg x.1))
  set d_jump : ℝ := 2 + (2 * γ_star + 4 * κ_curv)
  have hd_pos : 0 < d_jump := by positivity
  have hjump_all (x y : S₀) (hgt : d_jump < |f x - f y|) : (κ₀ x).real {y} = 0 := by
    by_contra hne
    have hy_pos : 0 < (κ₀ x).real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    rw [dom2Kernel_subtype_real_singleton] at hy_pos
    obtain ⟨a, _, hy_eq⟩ := exists_eq_of_innovationTransition_pos hy_pos
      (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
    obtain ⟨h1, h2⟩ := dom2LyapunovW_step_abs_le hp1_0.le hp1_1.le hp2_0.le p2.2.2 x.1 a
    rw [abs_sub_comm, hy_eq] at h1 h2
    set w : ℝ := dom2LyapunovW2 q1 q2 x.1
    set w' : ℝ := dom2LyapunovW2 q1 q2 y.1
    have hw_lo : -2 ≤ w' - w := (abs_le.mp (abs_sub_comm w w' ▸ h2)).1
    have hw_hi : w' - w ≤ 2 := (abs_le.mp (abs_sub_comm w w' ▸ h2)).2
    have hw_sq : (w' - w) ^ 2 ≤ 4 := by nlinarith only [hw_lo, hw_hi]
    have hq1 := hφ_quad w w'
    have hq2 := hφ_quad w' w
    have hb1 := hφ'_bounds w
    have hb2 := hφ'_bounds w'
    have hφ_diff : |φ w - φ w'| ≤ 2 * γ_star + 4 * κ_curv := by
      rw [abs_le]; constructor <;> nlinarith only [hq1, hq2, hb1.1, hb1.2, hb2.1, hb2.2,
        hw_lo, hw_hi, hw_sq, hκ_pos]
    have htri : |f x - f y| ≤
        |dom2LyapunovW1 q1 q2 x.1 - dom2LyapunovW1 q1 q2 y.1| + |φ w - φ w'| := by
      have hid : f x - f y =
          (dom2LyapunovW1 q1 q2 x.1 - dom2LyapunovW1 q1 q2 y.1) + (φ w - φ w') := by
        dsimp only [f, fExt, w, w']; ring
      rw [hid]; exact abs_add_le _ _
    dsimp only [d_jump] at hgt; linarith only [hgt, htri, h1, hφ_diff]
  let N_cut : ℕ := 2
  let A : Set S₀ := {x : S₀ | x.1.q1 ≤ N_cut}
  have hAne : A.Nonempty := ⟨⟨initDom2State, by simp [S₀]⟩, by simp [A, initDom2State, N_cut]⟩
  set M_A : ℝ := (N_cut : ℝ) + γ_star * (4 + M_avg / 2)
  let K_target : ℕ := Nat.ceil M_A + 2
  have hk_mem : (⟨K_target, 0, .firstTx⟩ : Dom2State) ∈ S₀ :=
    (mem_communicatingClass_initDom2State_iff hl1 hl2 hp1_0 hp1_1 hp2_0 _).mpr trivial
  have hA_le : ∀ a ∈ A, f a ≤ M_A := fun a ha ↦ by
    have ha_q1 : ((a.1.q1 : ℕ) : ℝ) ≤ (N_cut : ℝ) := Nat.cast_le.mpr ha
    have hW1_le : dom2LyapunovW1 q1 q2 a.1 ≤ ((a.1.q1 : ℕ) : ℝ) := by
      dsimp only [dom2LyapunovW1]; split_ifs
      · have : 0 ≤ (1 - q1 + q1 * q2) / (1 + q1 * q2) := by positivity
        linarith
      · linarith
    have hφ_le := hφ_le_top (dom2LyapunovW2 q1 q2 a.1)
    change dom2LyapunovW1 q1 q2 a.1 + φ (dom2LyapunovW2 q1 q2 a.1) ≤ _
    exact add_le_add (hW1_le.trans ha_q1) hφ_le
  have hk_gt : M_A < f ⟨⟨K_target, 0, .firstTx⟩, hk_mem⟩ := by
    have hceil := Nat.le_ceil M_A
    have hcast : (Nat.ceil M_A : ℝ) + 2 = (K_target : ℝ) := by
      dsimp only [K_target]; push_cast; ring
    have hφ0 : φ 0 = 0 := by simp [φ]
    simp only [f, fExt, dom2LyapunovW1, dom2LyapunovW2, CharP.cast_eq_zero, ↓reduceIte,
      reduceCtorEq, sub_zero, add_zero, hφ0]
    linarith only [hceil, hcast]
  have htrans_sub : κ₀.IsTransient ⟨s, hs⟩ := by
    refine Kernel.isTransient_of_fayolle_lyapunov κ₀ hAne (ε := ε₁ / 2) (d := d_jump)
      (by positivity) hd_pos hf_nonneg (fun x hx ↦ ?_) (fun x _ y hgt ↦ hjump_all x y hgt)
      (k := ⟨⟨K_target, 0, .firstTx⟩, hk_mem⟩) (M := M_A) hA_le hk_gt ⟨s, hs⟩
    have hv := (mem_communicatingClass_initDom2State_iff hl1 hl2 hp1_0 hp1_1 hp2_0 x.1).mp x.2
    have hq1_gt : N_cut < x.1.q1 := Nat.not_le.mp hx
    have hq1_pos : 1 ≤ x.1.q1 := by dsimp only [N_cut] at hq1_gt; omega
    rw [dom2Kernel_tsum_subtype hclosed hmeas x (fun u ↦ fExt u - fExt x.1)]
    have hsplit : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (fExt (dom2SlotStep x.1 a) - fExt x.1)) =
        (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (dom2LyapunovW1 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW1 q1 q2 x.1)) +
        (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (φ (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a)) - φ (dom2LyapunovW2 q1 q2 x.1))) := by
      simp only [← Finset.sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_; dsimp only [fExt]; ring
    rw [hsplit]
    by_cases hq2_lt2 : x.1.q2 < 2
    · have hW2_x_le : dom2LyapunovW2 q1 q2 x.1 ≤ 4 := by
        have hq2_le1 : (x.1.q2 : ℝ) ≤ 1 := by exact_mod_cast (by omega : x.1.q2 ≤ 1)
        dsimp only [dom2LyapunovW2]; split_ifs
        · linarith
        · have : q2 * (1 - q1) / (1 + q1 * q2) ≤ 1 :=
            (div_le_one h1p1p2).mpr (by nlinarith only [hp1_0, hp1_1, hp2_0, p2.2.2])
          linarith
      have hW2_step_le (a : SlotInnovation) : dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) ≤ 4 := by
        have h2 := (dom2LyapunovW_step_abs_le hp1_0.le hp1_1.le hp2_0.le p2.2.2 x.1 a).2
        have hq2_le1 : (x.1.q2 : ℝ) ≤ 1 := by exact_mod_cast (by omega : x.1.q2 ≤ 1)
        have hW2_le2 : dom2LyapunovW2 q1 q2 x.1 ≤ 2 := by
          dsimp only [dom2LyapunovW2]; split_ifs
          · linarith
          · have : q2 * (1 - q1) / (1 + q1 * q2) ≤ 1 :=
              (div_le_one h1p1p2).mpr (by nlinarith only [hp1_0, hp1_1, hp2_0, p2.2.2])
            linarith
        linarith [(abs_le.mp h2).2, hW2_le2]
      have hφ_lin (a : SlotInnovation) :
          φ (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a)) - φ (dom2LyapunovW2 q1 q2 x.1) =
            γ_star * (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW2 q1 q2 x.1) := by
        simp only [φ, hW2_x_le, hW2_step_le a, ↓reduceIte]; ring
      simp_rw [hφ_lin, ← mul_assoc, mul_comm _ γ_star, mul_assoc, ← Finset.mul_sum]
      rw [dom2LyapunovW1_drift hp1_0.le hp2_0.le hv hq1_pos,
        dom2LyapunovW2_drift hp1_0.le hp2_0.le]
      by_cases hq2_0 : x.1.q2 = 0
      · have hph0 : x.1.phase = .firstTx := by
          cases hph : x.1.phase with
          | firstTx => rfl
          | retransmitReal => rw [Dom2ValidState, hph] at hv; omega
          | retransmitDummy => rw [Dom2ValidState, hph] at hv; omega
        simp only [hq2_0, ↓reduceIte, hph0]
        have hid : ((lam1 : ℝ) - (p1 : ℝ) + (lam2 : ℝ) * (p1 : ℝ) ^ 2 * (p2 : ℝ) /
              (1 + (p1 : ℝ) * (p2 : ℝ))) +
            γ_star * ((lam2 : ℝ) - (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) +
              (p2 : ℝ) * (1 - (p1 : ℝ)) * (1 - (lam2 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ))) = ε₁ := by
          have hq1 : (p1 : ℝ) = q1 := rfl
          have hq2 : (p2 : ℝ) = q2 := rfl
          have hl1' : (lam1 : ℝ) = l1 := rfl
          have hl2' : (lam2 : ℝ) = l2 := rfl
          rw [hq1, hq2, hl1', hl2']
          dsimp only [γ_star, ε₁]; field_simp [h1p1.ne', h1p1p2.ne']; ring
        linarith only [hid, hε₁]
      · simp only [hq2_0, ↓reduceIte]
        have hW2_m : (match x.1.phase with
            | .firstTx => (lam2 : ℝ) - q2 * (1 - q1) / (1 + q1 * q2)
            | .retransmitReal | .retransmitDummy =>
                (lam2 : ℝ) - q2 * (1 - q1) / (1 + q1 * q2)) = -δ₂ := by
          cases x.1.phase <;> simp [δ₂, l2]
        rw [hW2_m]
        have hW1_m : (lam1 : ℝ) - q1 / (1 + q1 * q2) = ε₁ + γ_star * δ₂ := hε₀_id
        linarith only [hW1_m, hε₁]
    · have hq2_pos : 1 ≤ x.1.q2 := by omega
      have hq2_ne : x.1.q2 ≠ 0 := by omega
      have hW1_d : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            (dom2LyapunovW1 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW1 q1 q2 x.1)) =
          ε₁ + γ_star * δ₂ := by
        rw [dom2LyapunovW1_drift hp1_0.le hp2_0.le hv hq1_pos]
        simp only [hq2_ne, ↓reduceIte]
        dsimp only [l1, q1, q2] at hε₀_id ⊢; exact hε₀_id
      have hW2_d : (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW2 q1 q2 x.1)) = -δ₂ := by
        rw [dom2LyapunovW2_drift hp1_0.le hp2_0.le]
        cases x.1.phase <;> simp [hq2_ne, δ₂, l2, q1, q2]
      have hpt2 (a : SlotInnovation) :
          slotWeight lam1 lam2 p1 p2 a *
            (φ (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a)) - φ (dom2LyapunovW2 q1 q2 x.1)) ≥
          φ' (dom2LyapunovW2 q1 q2 x.1) * (slotWeight lam1 lam2 p1 p2 a *
            (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW2 q1 q2 x.1)) -
          κ_curv * 4 * slotWeight lam1 lam2 p1 p2 a := by
        have hw := (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 a
        have h2 := (dom2LyapunovW_step_abs_le hp1_0.le hp1_1.le hp2_0.le p2.2.2 x.1 a).2
        have hlo : -2 ≤ dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW2 q1 q2 x.1 :=
          (abs_le.mp h2).1
        have hhi : dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW2 q1 q2 x.1 ≤ 2 :=
          (abs_le.mp h2).2
        have hsq : (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) -
            dom2LyapunovW2 q1 q2 x.1) ^ 2 ≤ 4 := by
          nlinarith only [hlo, hhi]
        have hq := hφ_quad (dom2LyapunovW2 q1 q2 x.1) (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a))
        have hmul := mul_le_mul_of_nonneg_left (by nlinarith only [hq, hsq, hκ_pos] :
          φ' (dom2LyapunovW2 q1 q2 x.1) *
            (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW2 q1 q2 x.1) - κ_curv * 4 ≤
          φ (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a)) - φ (dom2LyapunovW2 q1 q2 x.1)) hw
        linarith [show slotWeight lam1 lam2 p1 p2 a * (φ' (dom2LyapunovW2 q1 q2 x.1) *
            (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW2 q1 q2 x.1) - κ_curv * 4) =
          φ' (dom2LyapunovW2 q1 q2 x.1) * (slotWeight lam1 lam2 p1 p2 a *
            (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a) - dom2LyapunovW2 q1 q2 x.1)) -
          κ_curv * 4 * slotWeight lam1 lam2 p1 p2 a by ring]
      have hsum2 : φ' (dom2LyapunovW2 q1 q2 x.1) * (-δ₂) - κ_curv * 4 ≤
          ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            (φ (dom2LyapunovW2 q1 q2 (dom2SlotStep x.1 a)) - φ (dom2LyapunovW2 q1 q2 x.1)) := by
        refine le_trans ?_ (sum_le_sum fun a _ ↦ hpt2 a)
        rw [sum_sub_distrib, ← Finset.mul_sum, hW2_d, ← Finset.mul_sum, sum_slotWeight, mul_one]
      have hφ'_le : φ' (dom2LyapunovW2 q1 q2 x.1) ≤ γ_star := (hφ'_bounds _).2
      nlinarith only [hW1_d, hsum2, hφ'_le, hδ₂_nn, hκ_quad_le]
  exact (Kernel.isTransient_subtype_iff (dom2Kernel lam1 lam2 p1 p2) hmeas ⟨s, hs⟩).mp htrans_sub

/-- **Combined Lemma 3.2 (Eq. (2), `paper.tex:133-142`)**: For $\lambda_1, \lambda_2 \in (0, 1)$,
$0 < p_1 < 1$, and $0 < p_2 \le 1$, the restricted `dom2Kernel` on
`communicatingClass initDom2State` is irreducible and aperiodic; every state in the communicating
class is positive recurrent whenever `dom2StableParams p1 p2 lam1 lam2` holds, and transient
whenever either arrival rate strictly exceeds its Lemma 3.2 threshold. -/
theorem lemma2_dom2Kernel_stability_and_instability {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1) (hp2_0 : 0 < (p2 : ℝ)) :
    Kernel.IsIrreducible Measure.count ((dom2Kernel lam1 lam2 p1 p2).subtype
      ((dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initDom2State)) ∧
    ((dom2Kernel lam1 lam2 p1 p2).subtype
      ((dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass
        initDom2State)).IsAperiodic ∧
    (dom2StableParams p1 p2 lam1 lam2 →
      ∀ s ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State,
        (dom2Kernel lam1 lam2 p1 p2).IsPositiveRecurrent s) ∧
    (((p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ) ∨
      (p1 : ℝ) * (1 - (p1 : ℝ) - (lam2 : ℝ) * (p1 : ℝ)) / (1 - (p1 : ℝ)) < (lam1 : ℝ)) →
      ∀ s ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State,
        (dom2Kernel lam1 lam2 p1 p2).IsTransient s) := by
  refine ⟨isIrreducible_dom2Kernel_communicatingClass lam1 lam2 p1 p2,
    isAperiodic_dom2Kernel_communicatingClass hl1 hl2 hp1_0 hp1_1 hp2_0,
    fun hstab s hs ↦ isPositiveRecurrent_dom2Kernel_of_dom2StableParams
      hl1 hl2 hp1_0 hp1_1 hp2_0 hstab s hs, fun hunstab s hs ↦ ?_⟩
  have hcomm := (Kernel.mem_communicatingClass_iff _ _).mp hs
  have h0 : initDom2State ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State :=
    (Kernel.mem_communicatingClass_iff _ _).mpr (Kernel.Communicates.refl _)
  refine hcomm.isTransient_iff.mp ?_
  rcases le_or_gt (lam2 : ℝ) ((p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ))) with
    hsub2 | hcrit2
  · rcases hunstab with hlt2 | hcrit1
    · linarith
    · exact isTransient_dom2Kernel_of_q1_supercritical
        hl1 hl2 hp1_0 hp1_1 hp2_0 hsub2 hcrit1 initDom2State h0
  · exact isTransient_dom2Kernel_of_q2_supercritical
      hl1 hl2 hp1_0 hp1_1 hp2_0 hcrit2 initDom2State h0

/-- Unconditional non-degenerate witness at $(\lambda_1, \lambda_2, p_1, p_2) =
(1/8, 1/8, 1/2, 1/2)$ showing joint satisfiability of `dom2StableParams`, irreducibility,
aperiodicity, and ambient positive recurrence including `⟨1, 1, .firstTx⟩`. -/
theorem exists_nontrivial_lemma2_positiveRecurrent :
    ∃ lam1 lam2 p1 p2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      dom2StableParams p1 p2 lam1 lam2 ∧
      Kernel.IsIrreducible Measure.count ((dom2Kernel lam1 lam2 p1 p2).subtype
        ((dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass initDom2State)) ∧
      ((dom2Kernel lam1 lam2 p1 p2).subtype
        ((dom2Kernel lam1 lam2 p1 p2).measurableSet_communicatingClass
          initDom2State)).IsAperiodic ∧
      (∀ s ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State,
        (dom2Kernel lam1 lam2 p1 p2).IsPositiveRecurrent s) ∧
      ∃ s : Dom2State, s ≠ initDom2State ∧
        s ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State ∧
        (dom2Kernel lam1 lam2 p1 p2).IsPositiveRecurrent s := by
  let q : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [q], by norm_num [q]⟩
  have hh : (h : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [h], by norm_num [h]⟩
  have hstab : dom2StableParams h h q q := by
    rw [dom2StableParams_iff]; constructor <;> norm_num [q, h]
  obtain ⟨hirr, haper, hpos, _⟩ := lemma2_dom2Kernel_stability_and_instability hq hq hh.1 hh.2 hh.1
  have h11 : (⟨1, 1, .firstTx⟩ : Dom2State) ∈
      (dom2Kernel q q h h).communicatingClass initDom2State :=
    (mem_communicatingClass_initDom2State_iff hq hq hh.1 hh.2 hh.1 _).mpr trivial
  exact ⟨q, q, h, h, hq, hq, hh, hh, hstab, hirr, haper, hpos hstab,
    ⟨1, 1, .firstTx⟩, by decide, h11, hpos hstab _ h11⟩

/-- Unconditional non-degenerate witnesses for both supercritical branches of Lemma 3.2:
(1) `Q₂` unstable at $(\lambda_1, \lambda_2, p_1, p_2) = (1/8, 3/4, 1/2, 1/2)$, and
(2) `Q₁` unstable (with `Q₂` below threshold) at $(3/4, 1/8, 1/2, 1/2)$. -/
theorem exists_nontrivial_lemma2_transient :
    (∃ lam1 lam2 p1 p2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ) ∧
      ∀ s ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State,
        (dom2Kernel lam1 lam2 p1 p2).IsTransient s) ∧
    (∃ lam1 lam2 p1 p2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam2 : ℝ) < (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) ∧
      (p1 : ℝ) * (1 - (p1 : ℝ) - (lam2 : ℝ) * (p1 : ℝ)) / (1 - (p1 : ℝ)) < (lam1 : ℝ) ∧
      ∀ s ∈ (dom2Kernel lam1 lam2 p1 p2).communicatingClass initDom2State,
        (dom2Kernel lam1 lam2 p1 p2).IsTransient s) := by
  let a : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ha : (a : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [a], by norm_num [a]⟩
  have hb : (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [b], by norm_num [b]⟩
  have hh : (h : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [h], by norm_num [h]⟩
  have hc2 : (h : ℝ) * (1 - (h : ℝ)) / (1 + (h : ℝ) * (h : ℝ)) < (b : ℝ) := by norm_num [b, h]
  have hs2 : (a : ℝ) < (h : ℝ) * (1 - (h : ℝ)) / (1 + (h : ℝ) * (h : ℝ)) := by norm_num [a, h]
  have hc1 : (h : ℝ) * (1 - (h : ℝ) - (a : ℝ) * (h : ℝ)) / (1 - (h : ℝ)) < (b : ℝ) := by
    norm_num [a, b, h]
  exact ⟨⟨a, b, h, h, ha, hb, hh, hh, hc2,
    (lemma2_dom2Kernel_stability_and_instability ha hb hh.1 hh.2 hh.1).2.2.2 (Or.inl hc2)⟩,
    ⟨b, a, h, h, hb, ha, hh, hh, hs2, hc1,
    (lemma2_dom2Kernel_stability_and_instability hb ha hh.1 hh.2 hh.1).2.2.2 (Or.inr hc1)⟩⟩

end Papers.arxiv_1401_1513

