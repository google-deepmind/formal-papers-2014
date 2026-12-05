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
public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import PaperLib.Probability.MarkovChain.StateDependentFoster

/-!
# Sufficiency of the Priority Stability Region (Lemma 3.3, Positive Recurrence)

This module proves the sufficiency direction of Lemma 3.3 (Eqs. (6)–(9), `paper.tex:201-231`) of
Seddik (2014), `arXiv:1401.1513v1`: whenever `0 < p₁, p₂ ≤ 1` and
$(\lambda_1, \lambda_2) \in \mathcal{R}(\mathbf{p})$, every state of the closed communicating
class `origCommunicatingClass` of `initTwoQueueState = (0, 0, firstTx)` is positive recurrent for
the restricted and ambient Markov kernels.

The proof establishes phase-state invariants on `origCommunicatingClass` and applies the
Foster–Lyapunov drift criterion (`ProbabilityTheory.Kernel.isPositiveRecurrent_of_foster_real`) to
quadratic combinations of phase-adjusted linear potentials for Dominant Systems 1 and 2, then
lifts positive recurrence to the ambient kernel `origKernel` via
`ProbabilityTheory.Kernel.isPositiveRecurrent_subtype_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open Finset Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators

/-! ### 1. Communicating-class Foster–Lyapunov bridge and shared drift helpers -/

/-- Closed communicating class of `initTwoQueueState = (0, 0, firstTx)` under `origKernel`. -/
noncomputable abbrev origCommunicatingClass (lam1 lam2 p1 p2 : unitInterval) : Set TwoQueueState :=
  (origKernel lam1 lam2 p1 p2).communicatingClass initTwoQueueState

private def validPhase (s : TwoQueueState) : Prop :=
  s.phase = .retransmit → 1 ≤ s.q1

private lemma validPhase_of_origSlotStep {s : TwoQueueState} (hs : validPhase s)
    (a : SlotInnovation) : validPhase (origSlotStep s a) := by
  rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  intro hret
  cases ph with
  | retransmit => simp [origSlotStep_def] at hret
  | firstTx =>
    simp only [origSlotStep_def] at hret ⊢
    split at hret <;> simp at hret
    rename_i htx1 _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htx1
    exact htx1.1

private lemma validPhase_of_mem_origCommunicatingClass {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} (hs : s ∈ origCommunicatingClass lam1 lam2 p1 p2) :
    validPhase s := by
  have hreach : (origKernel lam1 lam2 p1 p2).Reaches initTwoQueueState s :=
    ((Kernel.communicates_def initTwoQueueState s).mp
      ((Kernel.mem_communicatingClass_iff initTwoQueueState s).mp hs)).1
  obtain ⟨n, hn⟩ := (Kernel.reaches_def initTwoQueueState s).mp hreach
  suffices ∀ m : ℕ, ∀ u t : TwoQueueState, validPhase u →
      0 < ((origKernel lam1 lam2 p1 p2) ^ m) u {t} → validPhase t from
    this n initTwoQueueState s (by simp [validPhase, initTwoQueueState_def]) hn
  intro m; induction m with
  | zero =>
    intro u t hu ht
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton t)] at ht
    by_cases hteq : t = u
    · rwa [hteq]
    · simp [hteq] at ht
  | succ m ih =>
    intro u t hu ht
    have hcomp : ((origKernel lam1 lam2 p1 p2) ^ (m + 1)) u {t} =
        ((origKernel lam1 lam2 p1 p2 ^ m) ∘ₖ origKernel lam1 lam2 p1 p2) u {t} := rfl
    rw [hcomp, Kernel.comp_apply,
      Measure.bind_apply (measurableSet_singleton t)
        (origKernel lam1 lam2 p1 p2 ^ m).aemeasurable,
      lintegral_countable'] at ht
    by_contra hbad
    have hzero : ∀ v : TwoQueueState,
        ((origKernel lam1 lam2 p1 p2 ^ m) v) {t} * (origKernel lam1 lam2 p1 p2) u {v} = 0 := by
      intro v
      by_cases huv : 0 < (origKernel lam1 lam2 p1 p2) u {v}
      · rw [origKernel_apply_singleton, origTransition_def,
          ENNReal.ofReal_pos] at huv
        obtain ⟨a, _, rfl⟩ := exists_eq_of_innovationTransition_pos huv
          (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
        have hv_vp : validPhase (origSlotStep u a) := validPhase_of_origSlotStep hu a
        have hvt0 : ((origKernel lam1 lam2 p1 p2 ^ m) (origSlotStep u a)) {t} = 0 := by
          by_contra hne
          exact hbad (ih (origSlotStep u a) t hv_vp (pos_iff_ne_zero.mpr hne))
        simp [hvt0]
      · simp [nonpos_iff_eq_zero.mp (not_lt.mp huv)]
    simp_rw [hzero] at ht; simp at ht

private lemma summable_and_tsum_kernel_real {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    Summable (fun z : α ↦ (κ x).real {z}) ∧ ∑' z : α, (κ x).real {z} = 1 := by
  have h1 : ∑' z : α, κ x {z} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton (κ x) Set.univ MeasurableSet.univ
  have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  refine ⟨hs, ENNReal.ofReal_eq_one.mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (f := fun z : α ↦ (κ x).real {z})
    (fun _ ↦ ENNReal.toReal_nonneg) hs]
  refine (tsum_congr fun z ↦ ?_).trans h1
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (κ x) {z})]

private theorem isPositiveRecurrent_origCommunicatingClass_of_foster
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (A₀ : Set TwoQueueState) (hA₀ : A₀.Finite) {ε : ℝ} (hε : 0 < ε)
    (V : TwoQueueState → ℝ) (hV0 : ∀ s, 0 ≤ V s)
    (hdrift : ∀ s, validPhase s → s ∉ A₀ →
      ε + ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * (V (origSlotStep s a) - V s) ≤ 0)
    (x : origCommunicatingClass lam1 lam2 p1 p2) :
    @Kernel.IsPositiveRecurrent _ _
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState))
      (isMarkovKernel_origCommunicatingClass hl1 hl2 hp1 hp2) x := by
  have : IsMarkovKernel ((origKernel lam1 lam2 p1 p2).subtype
      ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) :=
    isMarkovKernel_origCommunicatingClass hl1 hl2 hp1 hp2
  have : ((origKernel lam1 lam2 p1 p2).subtype
      ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
        initTwoQueueState)).IsIrreducible Measure.count :=
    isIrreducible_origKernel_communicatingClass _ _ _ _
  have hclosed := isClosedSet_origCommunicatingClass hl1 hl2 hp1 hp2
  let xinit : origCommunicatingClass lam1 lam2 p1 p2 :=
    ⟨initTwoQueueState, (Kernel.mem_communicatingClass_iff _ _).mpr (Kernel.Communicates.refl _)⟩
  let A : Set (origCommunicatingClass lam1 lam2 p1 p2) := {u | u.1 ∈ A₀} ∪ {xinit}
  have hA_fin : A.Finite :=
    (hA₀.preimage Subtype.val_injective.injOn).union (Set.finite_singleton xinit)
  have hs_two (s : TwoQueueState) : Summable fun t : TwoQueueState ↦
      (origKernel lam1 lam2 p1 p2 s).real {t} * V t := by
    refine summable_of_ne_finset_zero (s := Finset.image (origSlotStep s) Finset.univ) fun t ht ↦ ?_
    have h0 : (origKernel lam1 lam2 p1 p2 s).real {t} = 0 := by
      rw [origKernel_real_singleton, origTransition_def, innovationTransition_eq_sum_ite]
      exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun heq ↦
        False.elim (ht (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq⟩))
    rw [h0, zero_mul]
  have hsum_eq (u : origCommunicatingClass lam1 lam2 p1 p2) :
      Summable (fun v : origCommunicatingClass lam1 lam2 p1 p2 ↦
        ((origKernel lam1 lam2 p1 p2).subtype
          ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
            initTwoQueueState) u).real {v} * V v.1) ∧
      ∑' v : origCommunicatingClass lam1 lam2 p1 p2,
        ((origKernel lam1 lam2 p1 p2).subtype
          ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
            initTwoQueueState) u).real {v} * V v.1 =
        ∑' t : TwoQueueState, (origKernel lam1 lam2 p1 p2 u.1).real {t} * V t := by
    have hreal (v : origCommunicatingClass lam1 lam2 p1 p2) :
        ((origKernel lam1 lam2 p1 p2).subtype
          ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
            initTwoQueueState) u).real {v} = (origKernel lam1 lam2 p1 p2 u.1).real {v.1} := by
      rw [Measure.real_def, Measure.real_def, Kernel.subtype_apply_singleton]
    simp_rw [hreal]
    refine ⟨(hs_two u.1).subtype _, tsum_subtype_eq_of_support_subset
      (f := fun t : TwoQueueState ↦ (origKernel lam1 lam2 p1 p2 u.1).real {t} * V t)
      (s := origCommunicatingClass lam1 lam2 p1 p2) fun t ht ↦ by_contra fun hnot ↦ ?_⟩
    have h0 : (origKernel lam1 lam2 p1 p2 u.1).real {t} = 0 := by
      by_contra hne
      have hpos' : 0 < (origKernel lam1 lam2 p1 p2 u.1).real {t} :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      rw [Measure.real_def] at hpos'
      exact hnot (hclosed.mem_of_reaches
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)
        u.2 (Kernel.reaches_of_pos (ENNReal.toReal_pos_iff.mp hpos').1))
    exact ht (by dsimp only; rw [h0, zero_mul])
  refine Kernel.isPositiveRecurrent_of_foster_real
    ((origKernel lam1 lam2 p1 p2).subtype
      ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState))
    A hA_fin ⟨xinit, Or.inr rfl⟩ ε hε (fun u ↦ V u.1) (fun u ↦ hV0 u.1) (fun u hu ↦ ?_)
    (fun a _ ↦ (hsum_eq a).1) x
  obtain ⟨hs_u, htsum_u⟩ := hsum_eq u
  refine ⟨hs_u, ?_⟩
  have hprob_u := summable_and_tsum_kernel_real (origKernel lam1 lam2 p1 p2) u.1
  have hdiff_eq : (∑' t : TwoQueueState, (origKernel lam1 lam2 p1 p2 u.1).real {t} * V t) - V u.1 =
      ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * (V (origSlotStep u.1 a) - V u.1) := by
    have hsub := (hs_two u.1).tsum_sub (hprob_u.1.mul_right (V u.1))
    rw [tsum_mul_right, hprob_u.2, one_mul] at hsub
    rw [← hsub]
    simp_rw [← mul_sub, origKernel_real_singleton, origTransition_def]
    exact tsum_innovationTransition_mul origSlotStep (slotWeight lam1 lam2 p1 p2)
      (fun t ↦ V t - V u.1) u.1
  have hd := hdrift u.1 (validPhase_of_mem_origCommunicatingClass u.2) (fun hm ↦ hu (Or.inl hm))
  linarith [htsum_u, hdiff_eq]

private lemma nat_sub_one_cast_abs_le (q : ℕ) (b : Bool) :
    |(((q + if b then 1 else 0) - 1 : ℕ) : ℝ) - (q : ℝ)| ≤ 1 := by cases q <;> cases b <;> simp

private lemma nat_add_cast_abs_le (q : ℕ) (b : Bool) :
    |(((q + if b then 1 else 0) : ℕ) : ℝ) - (q : ℝ)| ≤ 1 := by cases b <;> simp

private lemma origSlotStep_q1_abs_le (s : TwoQueueState) (a : SlotInnovation) :
    |((origSlotStep s a).q1 : ℝ) - (s.q1 : ℝ)| ≤ 1 := by
  rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  cases ph <;> simp only [origSlotStep_def]
  · split <;> simp only [nat_add_cast_abs_le, nat_sub_one_cast_abs_le]
  · exact nat_sub_one_cast_abs_le q1 a1

private lemma origSlotStep_q2_abs_le (s : TwoQueueState) (a : SlotInnovation) :
    |((origSlotStep s a).q2 : ℝ) - (s.q2 : ℝ)| ≤ 1 := by
  rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  cases ph <;> simp only [origSlotStep_def]
  · split <;> simp only [nat_add_cast_abs_le, nat_sub_one_cast_abs_le]
  · exact nat_add_cast_abs_le q2 a2

private lemma sum_slotWeight_apply (lam1 lam2 p1 p2 : ℝ) (g : SlotInnovation → ℝ) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * g a =
      lam1 * lam2 * p1 * p2 * g (true, true, true, true) +
      lam1 * lam2 * p1 * (1 - p2) * g (true, true, true, false) +
      lam1 * lam2 * (1 - p1) * p2 * g (true, true, false, true) +
      lam1 * lam2 * (1 - p1) * (1 - p2) * g (true, true, false, false) +
      lam1 * (1 - lam2) * p1 * p2 * g (true, false, true, true) +
      lam1 * (1 - lam2) * p1 * (1 - p2) * g (true, false, true, false) +
      lam1 * (1 - lam2) * (1 - p1) * p2 * g (true, false, false, true) +
      lam1 * (1 - lam2) * (1 - p1) * (1 - p2) * g (true, false, false, false) +
      (1 - lam1) * lam2 * p1 * p2 * g (false, true, true, true) +
      (1 - lam1) * lam2 * p1 * (1 - p2) * g (false, true, true, false) +
      (1 - lam1) * lam2 * (1 - p1) * p2 * g (false, true, false, true) +
      (1 - lam1) * lam2 * (1 - p1) * (1 - p2) * g (false, true, false, false) +
      (1 - lam1) * (1 - lam2) * p1 * p2 * g (false, false, true, true) +
      (1 - lam1) * (1 - lam2) * p1 * (1 - p2) * g (false, false, true, false) +
      (1 - lam1) * (1 - lam2) * (1 - p1) * p2 * g (false, false, false, true) +
      (1 - lam1) * (1 - lam2) * (1 - p1) * (1 - p2) * g (false, false, false, false) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, slotWeight_def, bernoulliWeight_true,
    bernoulliWeight_false]; ring

private lemma sum_slotWeight_diff_le_of_jump (lam1 lam2 p1 p2 : unitInterval) {α : Type*}
    (step : α → SlotInnovation → α) (L : α → ℝ) {d : ℝ}
    (hjump : ∀ s a, |L (step s a) - L s| ≤ d) (s : α) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * (L (step s a) - L s) ≤ d := by
  have hw := slotWeight_unitInterval_hyps lam1 lam2 p1 p2
  calc ∑ a, slotWeight lam1 lam2 p1 p2 a * (L (step s a) - L s)
      ≤ ∑ a, slotWeight lam1 lam2 p1 p2 a * d :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (abs_le.mp (hjump s a)).2 (hw.1 a)
    _ = d := by rw [← Finset.sum_mul, hw.2, one_mul]

private lemma sum_slotWeight_sq_sub_le (lam1 lam2 p1 p2 : unitInterval)
    (step : TwoQueueState → SlotInnovation → TwoQueueState) (L : TwoQueueState → ℝ) {d : ℝ}
    (hjump : ∀ s a, |L (step s a) - L s| ≤ d) (s : TwoQueueState) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * (L (step s a) ^ 2 - L s ^ 2) ≤
      2 * L s * (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * (L (step s a) - L s)) +
        d ^ 2 := by
  have hw := slotWeight_unitInterval_hyps lam1 lam2 p1 p2
  calc ∑ a, slotWeight lam1 lam2 p1 p2 a * (L (step s a) ^ 2 - L s ^ 2)
      ≤ ∑ a, slotWeight lam1 lam2 p1 p2 a * (2 * L s * (L (step s a) - L s) + d ^ 2) := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.1 a)
        have hsq : (L (step s a) - L s) ^ 2 ≤ d ^ 2 := by
          refine sq_le_sq.mpr ?_
          rw [abs_of_nonneg ((abs_nonneg _).trans (hjump s a))]
          exact hjump s a
        linarith [show L (step s a) ^ 2 - L s ^ 2 =
          2 * L s * (L (step s a) - L s) + (L (step s a) - L s) ^ 2 by ring]
    _ = ∑ a, (2 * L s * (slotWeight lam1 lam2 p1 p2 a * (L (step s a) - L s)) +
          slotWeight lam1 lam2 p1 p2 a * d ^ 2) :=
        Finset.sum_congr rfl fun a _ ↦ by ring
    _ = 2 * L s * (∑ a, slotWeight lam1 lam2 p1 p2 a * (L (step s a) - L s)) + d ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw.2, one_mul]

private lemma abs_lin3_le {a b c x y z A B C : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |a * x + b * y + c * z| ≤ A + B + C := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  have hB : 0 ≤ B := (abs_nonneg b).trans hb
  have hC : 0 ≤ C := (abs_nonneg c).trans hc
  calc |a * x + b * y + c * z|
      ≤ |a * x| + |b * y| + |c * z| := by
        linarith [abs_add_le (a * x + b * y) (c * z), abs_add_le (a * x) (b * y)]
    _ = |a| * |x| + |b| * |y| + |c| * |z| := by simp only [abs_mul]
    _ ≤ A * 1 + B * 1 + C * 1 :=
        add_le_add (add_le_add (mul_le_mul ha hx (abs_nonneg _) hA)
          (mul_le_mul hb hy (abs_nonneg _) hB)) (mul_le_mul hc hz (abs_nonneg _) hC)
    _ = A + B + C := by ring

/-- `[0, 1]` bounds for the retransmission phase weight in Dominant System 1. -/
lemma dom1_coeff_bounds (p1 p2 : unitInterval) :
    0 ≤ (1 - (p1 : ℝ) * (1 - (p2 : ℝ))) / (1 + (p1 : ℝ) * (p2 : ℝ)) ∧
      (1 - (p1 : ℝ) * (1 - (p2 : ℝ))) / (1 + (p1 : ℝ) * (p2 : ℝ)) ≤ 1 := by
  have hden : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
  exact ⟨div_nonneg (by nlinarith [p1.2.1, p1.2.2, p2.2.1]) hden.le,
    (div_le_one hden).mpr (by nlinarith [p1.2.1, p2.2.1])⟩

/-- `[0, 1]` bounds for the retransmission phase weight in Dominant System 2. -/
lemma dom2_coeff_bounds (p1 p2 : unitInterval) :
    0 ≤ (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) ∧
      (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) ≤ 1 := by
  have hden : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
  exact ⟨div_nonneg (mul_nonneg p2.2.1 (sub_nonneg.mpr p1.2.2)) hden.le,
    (div_le_one hden).mpr (by nlinarith [p1.2.1, p2.2.1, p2.2.2])⟩

/-! ### 2. Sufficiency of Lemma 3.3 (Positive recurrence on `origCommunicatingClass`) -/

/-- Phase-adjusted linear potential `L₁` for Dominant System 1. -/
noncomputable def dom1LyapL1 (p2 : ℝ) (s : TwoQueueState) : ℝ :=
  p2 * (1 + p2) * (s.q1 : ℝ) + (s.q2 : ℝ) -
    p2 ^ 2 * (if s.phase = .retransmit then 1 else 0) + 1

/-- Definitional equation for `dom1LyapL1`. -/
lemma dom1LyapL1_def (p2 : ℝ) (s : TwoQueueState) :
    dom1LyapL1 p2 s = p2 * (1 + p2) * (s.q1 : ℝ) + (s.q2 : ℝ) -
      p2 ^ 2 * (if s.phase = .retransmit then 1 else 0) + 1 := rfl

/-- Phase-adjusted linear potential `L₂` for Dominant System 1. -/
noncomputable def dom1LyapL2 (p1 p2 : ℝ) (s : TwoQueueState) : ℝ :=
  (s.q1 : ℝ) - ((1 - p1 * (1 - p2)) / (1 + p1 * p2)) *
    (if s.phase = .retransmit then 1 else 0) + 1

/-- Definitional equation for `dom1LyapL2`. -/
lemma dom1LyapL2_def (p1 p2 : ℝ) (s : TwoQueueState) :
    dom1LyapL2 p1 p2 s = (s.q1 : ℝ) - ((1 - p1 * (1 - p2)) / (1 + p1 * p2)) *
      (if s.phase = .retransmit then 1 else 0) + 1 := rfl

private lemma dom1LyapL1_nonneg (p2 : unitInterval) (s : TwoQueueState) : 0 ≤ dom1LyapL1 p2 s := by
  dsimp only [dom1LyapL1]
  have h1 : 0 ≤ (p2 : ℝ) * (1 + (p2 : ℝ)) * (s.q1 : ℝ) := by have := p2.2.1; positivity
  have h2 : (p2 : ℝ) ^ 2 * (if s.phase = .retransmit then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> nlinarith [p2.2.1, p2.2.2]
  linarith [show (0 : ℝ) ≤ (s.q2 : ℝ) from Nat.cast_nonneg _]

private lemma dom1LyapL2_nonneg (p1 p2 : unitInterval) (s : TwoQueueState) :
    0 ≤ dom1LyapL2 p1 p2 s := by
  obtain ⟨_, hc1⟩ := dom1_coeff_bounds p1 p2
  dsimp only [dom1LyapL2]; split_ifs <;> linarith [show (0 : ℝ) ≤ (s.q1 : ℝ) from Nat.cast_nonneg _]

/-- One-step variation bound `|L₁(t) - L₁(s)| ≤ 4` under unit queue jumps. -/
lemma dom1LyapL1_diff_le_four (p2 : unitInterval) {s t : TwoQueueState}
    (hq1 : |(t.q1 : ℝ) - (s.q1 : ℝ)| ≤ 1) (hq2 : |(t.q2 : ℝ) - (s.q2 : ℝ)| ≤ 1) :
    |dom1LyapL1 p2 t - dom1LyapL1 p2 s| ≤ 4 := by
  have hrew : dom1LyapL1 p2 t - dom1LyapL1 p2 s =
      ((p2 : ℝ) * (1 + (p2 : ℝ))) * ((t.q1 : ℝ) - (s.q1 : ℝ)) + 1 * ((t.q2 : ℝ) - (s.q2 : ℝ)) +
        (-(p2 : ℝ) ^ 2) * ((if t.phase = .retransmit then 1 else 0) -
          (if s.phase = .retransmit then 1 else 0)) := by dsimp only [dom1LyapL1]; ring
  rw [hrew]
  have ha : |(p2 : ℝ) * (1 + (p2 : ℝ))| ≤ 2 := by
    rw [abs_of_nonneg (by have := p2.2.1; positivity)]; nlinarith [p2.2.1, p2.2.2]
  have hc : |-(p2 : ℝ) ^ 2| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; nlinarith [p2.2.1, p2.2.2]
  have hph : |(if t.phase = .retransmit then (1 : ℝ) else 0) -
      (if s.phase = .retransmit then 1 else 0)| ≤ 1 := by
    cases t.phase <;> cases s.phase <;> norm_num
  exact (abs_lin3_le ha (by norm_num : |(1 : ℝ)| ≤ 1) hc hq1 hq2 hph).trans_eq (by norm_num)

/-- One-step variation bound `|L₂(t) - L₂(s)| ≤ 2` under unit `Q₁` jumps. -/
lemma dom1LyapL2_diff_le_two (p1 p2 : unitInterval) {s t : TwoQueueState}
    (hq1 : |(t.q1 : ℝ) - (s.q1 : ℝ)| ≤ 1) :
    |dom1LyapL2 p1 p2 t - dom1LyapL2 p1 p2 s| ≤ 2 := by
  obtain ⟨hc0, hc1⟩ := dom1_coeff_bounds p1 p2
  set c : ℝ := (1 - (p1 : ℝ) * (1 - (p2 : ℝ))) / (1 + (p1 : ℝ) * (p2 : ℝ))
  have hc : |c| ≤ 1 := by rw [abs_of_nonneg hc0]; exact hc1
  have hrew : dom1LyapL2 p1 p2 t - dom1LyapL2 p1 p2 s =
      1 * ((t.q1 : ℝ) - (s.q1 : ℝ)) + (-c) * ((if t.phase = .retransmit then 1 else 0) -
          (if s.phase = .retransmit then 1 else 0)) + 0 * 0 := by dsimp only [dom1LyapL2, c]; ring
  rw [hrew]
  have hph : |(if t.phase = .retransmit then (1 : ℝ) else 0) -
      (if s.phase = .retransmit then 1 else 0)| ≤ 1 := by
    cases t.phase <;> cases s.phase <;> norm_num
  exact (abs_lin3_le (by norm_num : |(1 : ℝ)| ≤ 1) (by simpa using hc) (by simp : |(0 : ℝ)| ≤ 0)
    hq1 hph (by norm_num)).trans_eq (by norm_num)

/-- Unit jump bound on `q₁` for `dom1SlotStep`. -/
lemma dom1SlotStep_q1_abs_le (s : TwoQueueState) (a : SlotInnovation) :
    |((dom1SlotStep s a).q1 : ℝ) - (s.q1 : ℝ)| ≤ 1 := by
  rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  cases ph <;> simp only [dom1SlotStep_def]
  · split <;> simp only [nat_add_cast_abs_le, nat_sub_one_cast_abs_le]
  · exact nat_sub_one_cast_abs_le q1 a1

/-- Unit jump bound on `q₂` for `dom1SlotStep`. -/
lemma dom1SlotStep_q2_abs_le (s : TwoQueueState) (a : SlotInnovation) :
    |((dom1SlotStep s a).q2 : ℝ) - (s.q2 : ℝ)| ≤ 1 := by
  rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  cases ph <;> simp only [dom1SlotStep_def]
  · split <;> simp only [nat_add_cast_abs_le, nat_sub_one_cast_abs_le]
  · exact nat_add_cast_abs_le q2 a2

private lemma dom1LyapL1_orig_le_dom1 (p2 : unitInterval) (s : TwoQueueState) (a : SlotInnovation) :
    dom1LyapL1 p2 (origSlotStep s a) ≤ dom1LyapL1 p2 (dom1SlotStep s a) := by
  rcases s with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  cases ph with
  | retransmit => simp [origSlotStep_def, dom1SlotStep_def]
  | firstTx =>
    by_cases hq2 : 0 < q2 + if a2 then 1 else 0
    · simp [origSlotStep_def, dom1SlotStep_def, hq2]
    · have hq2' : q2 + (if a2 then 1 else 0) = 0 := by omega
      cases htx1 : decide (0 < q1 + if a1 then 1 else 0) && t1
      · cases t2 <;>
          (simp only [origSlotStep_def, dom1SlotStep_def, hq2', lt_irrefl, decide_false,
            Bool.false_and, htx1]; exact le_rfl)
      · cases t2 with
        | false => simp [origSlotStep_def, dom1SlotStep_def, hq2']
        | true =>
          simp only [origSlotStep_def, dom1SlotStep_def, hq2', lt_irrefl, decide_false,
            Bool.false_and, htx1, dom1LyapL1, ↓reduceIte, reduceCtorEq, Nat.cast_zero, add_zero]
          have hq1_pos : 1 ≤ q1 + if a1 then 1 else 0 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htx1; omega
          rw [Nat.cast_sub hq1_pos, Nat.cast_one]; nlinarith [p2.2.1]

/-- Global lower bound on the expected one-step drift of `dom1LyapL1` under `dom1SlotStep`. -/
lemma dom1LyapL1_dom1_drift_ge {lam1 lam2 p1 p2 : unitInterval} (s : TwoQueueState) :
    (lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) ≤
      ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom1LyapL1 p2 (dom1SlotStep s a) - dom1LyapL1 p2 s) := by
  rw [sum_slotWeight_apply]
  have h1l1 : 0 ≤ 1 - (lam1 : ℝ) := sub_nonneg.mpr lam1.2.2
  have h1l2 : 0 ≤ 1 - (lam2 : ℝ) := sub_nonneg.mpr lam2.2.2
  have h1p1 : 0 ≤ 1 - (p1 : ℝ) := sub_nonneg.mpr p1.2.2
  have h1p2 : 0 ≤ 1 - (p2 : ℝ) := sub_nonneg.mpr p2.2.2
  have hret_nn : 0 ≤ (p2 : ℝ) * (1 + (p2 : ℝ)) * (1 - (lam1 : ℝ)) :=
    mul_nonneg (mul_nonneg p2.2.1 (by linarith [p2.2.1])) h1l1
  have hnn0 : 0 ≤ (p2 : ℝ) * (1 - (lam2 : ℝ)) * (1 - (lam1 : ℝ) * (p1 : ℝ)) :=
    mul_nonneg (mul_nonneg p2.2.1 h1l2)
      (by nlinarith [lam1.2.1, lam1.2.2, p1.2.1, p1.2.2])
  have hnn1 : 0 ≤ (p2 : ℝ) * (1 - (lam2 : ℝ)) * (1 - (p1 : ℝ)) :=
    mul_nonneg (mul_nonneg p2.2.1 h1l2) h1p1
  rcases s with ⟨_ | k, _ | m, ph⟩ <;> cases ph <;>
    simp [dom1SlotStep_def, dom1LyapL1]
  · linarith [show ((lam1 : ℝ) * (lam2 : ℝ) * (p1 : ℝ) * (p2 : ℝ) +
        (lam1 : ℝ) * (p2 : ℝ) - (lam1 : ℝ) * (p1 : ℝ) * (p2 : ℝ) +
        (lam1 : ℝ) * (p2 : ℝ) ^ 2 + (lam2 : ℝ) - (lam2 : ℝ) * (p2 : ℝ)) -
        ((lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ))) =
        (p2 : ℝ) * (1 - (lam2 : ℝ)) * (1 - (lam1 : ℝ) * (p1 : ℝ)) by ring]
  · linarith [show ((lam2 : ℝ) + (p2 : ℝ) ^ 2) -
        ((lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ))) =
        (p2 : ℝ) * (1 + (p2 : ℝ)) * (1 - (lam1 : ℝ)) by ring]
  · linarith
  · linarith [show ((lam2 : ℝ) + (p2 : ℝ) ^ 2) -
        ((lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ))) =
        (p2 : ℝ) * (1 + (p2 : ℝ)) * (1 - (lam1 : ℝ)) by ring]
  · linarith [show ((lam1 : ℝ) * (p2 : ℝ) + (lam1 : ℝ) * (p2 : ℝ) ^ 2 +
        (lam2 : ℝ) + (lam2 : ℝ) * (p1 : ℝ) * (p2 : ℝ) -
        (lam2 : ℝ) * (p2 : ℝ) - (p1 : ℝ) * (p2 : ℝ)) -
        ((lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ))) =
        (p2 : ℝ) * (1 - (lam2 : ℝ)) * (1 - (p1 : ℝ)) by ring]
  · linarith
  · linarith
  · linarith

private lemma dom1LyapL1_dom1_drift_eq {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} (hvp : validPhase s) (hq2 : 1 ≤ s.q2) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom1LyapL1 p2 (dom1SlotStep s a) - dom1LyapL1 p2 s) =
      (lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) := by
  rw [sum_slotWeight_apply]
  rcases s with ⟨q1, _ | m, ph⟩
  · simp at hq2
  · cases ph with
    | retransmit =>
      dsimp only [validPhase] at hvp
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hvp rfl; omega : q1 ≠ 0)
      simp [dom1SlotStep_def, dom1LyapL1]; ring
    | firstTx => rcases q1 with _ | k <;> (simp [dom1SlotStep_def, dom1LyapL1]; ring)

private lemma dom1LyapL1_orig_drift_le {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} (hvp : validPhase s) (hq2 : 1 ≤ s.q2) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom1LyapL1 p2 (origSlotStep s a) - dom1LyapL1 p2 s) ≤
      (lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) := by
  rw [← dom1LyapL1_dom1_drift_eq (lam1 := lam1) (lam2 := lam2) (p1 := p1) hvp hq2]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub_right (dom1LyapL1_orig_le_dom1 p2 s a) _)
    ((slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 a)

/-- Exact expected one-step drift of `dom1LyapL2` under `dom1SlotStep` whenever `1 ≤ s.q1`. -/
lemma dom1LyapL2_drift_of_pos_q1 {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} (hq1 : 1 ≤ s.q1) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom1LyapL2 p1 p2 (dom1SlotStep s a) - dom1LyapL2 p1 p2 s) =
      (lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
  have hden : 1 + (p1 : ℝ) * (p2 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
  have hden' : 1 + (p2 : ℝ) * (p1 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
  rcases s with ⟨_ | k, q2, ph⟩
  · simp at hq1
  · rw [sum_slotWeight_apply]
    cases ph <;>
      (simp [dom1SlotStep_def, dom1LyapL2]; field_simp [hden, hden']; ring)

private lemma dom1LyapL2_orig_drift_of_pos_q1 {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} (hq1 : 1 ≤ s.q1) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom1LyapL2 p1 p2 (origSlotStep s a) - dom1LyapL2 p1 p2 s) ≤
      (lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
  have hden : 1 + (p1 : ℝ) * (p2 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
  have hden' : 1 + (p2 : ℝ) * (p1 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
  have hden_pos : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
  rcases s with ⟨_ | k, q2, ph⟩
  · simp at hq1
  · cases ph with
    | retransmit =>
      suffices ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (dom1LyapL2 p1 p2 (origSlotStep ⟨k + 1, q2, .retransmit⟩ a) -
            dom1LyapL2 p1 p2 ⟨k + 1, q2, .retransmit⟩) =
          (lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) from this.le
      rw [sum_slotWeight_apply]; simp [origSlotStep_def, dom1LyapL2]
      field_simp [hden, hden']; ring
    | firstTx =>
      rcases q2 with _ | m
      · have heq : ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            (dom1LyapL2 p1 p2 (origSlotStep ⟨k + 1, 0, .firstTx⟩ a) -
              dom1LyapL2 p1 p2 ⟨k + 1, 0, .firstTx⟩) =
            (lam1 : ℝ) - (p1 : ℝ) +
              (lam2 : ℝ) * (p1 : ℝ) ^ 2 * (p2 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
          rw [sum_slotWeight_apply]; simp [origSlotStep_def, dom1LyapL2]
          field_simp [hden, hden']; ring
        rw [heq]
        have hdiff : ((lam1 : ℝ) - (p1 : ℝ) +
            (lam2 : ℝ) * (p1 : ℝ) ^ 2 * (p2 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ))) -
            ((lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ))) =
            -((p1 : ℝ) ^ 2 * (p2 : ℝ) * (1 - (lam2 : ℝ))) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
          field_simp [hden, hden']; ring
        have hprod_nn : 0 ≤ (p1 : ℝ) ^ 2 * (p2 : ℝ) * (1 - (lam2 : ℝ)) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) p2.2.1) (sub_nonneg.mpr lam2.2.2)
        linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hprod_nn) hden_pos.le]
      · suffices ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
            (dom1LyapL2 p1 p2 (origSlotStep ⟨k + 1, m + 1, .firstTx⟩ a) -
              dom1LyapL2 p1 p2 ⟨k + 1, m + 1, .firstTx⟩) =
            (lam1 : ℝ) - (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) from this.le
        rw [sum_slotWeight_apply]; simp [origSlotStep_def, dom1LyapL2]
        field_simp [hden, hden']; ring

private lemma finite_twoQueueState_box (N : ℕ) :
    ({s : TwoQueueState | s.q1 ≤ N ∧ s.q2 ≤ N}).Finite := by
  have hsub : {s : TwoQueueState | s.q1 ≤ N ∧ s.q2 ≤ N} ⊆
      (fun p : (Fin (N + 1) × Fin (N + 1)) × Bool ↦
        (⟨p.1.1.1, p.1.2.1, if p.2 then .retransmit else .firstTx⟩ : TwoQueueState)) ''
        Set.univ := by
    rintro ⟨q1, q2, ph⟩ ⟨hq1, hq2⟩
    refine ⟨((⟨q1, Nat.lt_succ_of_le hq1⟩, ⟨q2, Nat.lt_succ_of_le hq2⟩),
      match ph with | .firstTx => false | .retransmit => true), Set.mem_univ _, ?_⟩
    cases ph <;> rfl
  exact (Set.toFinite _).subset hsub

private lemma quad_lyap_drift_combine (lam1 lam2 p1 p2 : unitInterval)
    (L1 L2 : TwoQueueState → ℝ) {M d1 d2 : ℝ} (hM : 0 ≤ M)
    (hj1 : ∀ s a, |L1 (origSlotStep s a) - L1 s| ≤ d1)
    (hj2 : ∀ s a, |L2 (origSlotStep s a) - L2 s| ≤ d2) (s : TwoQueueState) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        ((L1 (origSlotStep s a) ^ 2 + M * L2 (origSlotStep s a) ^ 2) -
          (L1 s ^ 2 + M * L2 s ^ 2)) ≤
      2 * L1 s *
          (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a * (L1 (origSlotStep s a) - L1 s)) +
        d1 ^ 2 + M * (2 * L2 s * (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
          (L2 (origSlotStep s a) - L2 s)) + d2 ^ 2) := by
  have hsp : ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
      ((L1 (origSlotStep s a) ^ 2 + M * L2 (origSlotStep s a) ^ 2) -
        (L1 s ^ 2 + M * L2 s ^ 2)) =
      (∑ a : SlotInnovation,
        slotWeight lam1 lam2 p1 p2 a * (L1 (origSlotStep s a) ^ 2 - L1 s ^ 2)) +
      M * (∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (L2 (origSlotStep s a) ^ 2 - L2 s ^ 2)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsp]
  exact add_le_add (sum_slotWeight_sq_sub_le lam1 lam2 p1 p2 origSlotStep L1 hj1 s)
    (mul_le_mul_of_nonneg_left (sum_slotWeight_sq_sub_le lam1 lam2 p1 p2 origSlotStep L2 hj2 s) hM)

private lemma quad_drift_mono {A B M d1 d2 c1 c2 j1 j2 : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hd1 : d1 ≤ c1) (hd2 : d2 ≤ c2) :
    2 * A * d1 + j1 + M * (2 * B * d2 + j2) ≤ 2 * A * c1 + j1 + M * (2 * B * c2 + j2) := by
  gcongr

/-- **Sufficiency of Lemma 3.3 (Dominant System 1 branch):** when `0 < λ₁, λ₂ < 1`,
`0 < p₁, p₂ ≤ 1`, and `dom1StableParams p1 p2 lam1 lam2`, every state in
`origCommunicatingClass` is positive recurrent for the restricted `origKernel`. -/
theorem isPositiveRecurrent_origCommunicatingClass_of_dom1StableParams
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hdom1 : dom1StableParams p1 p2 lam1 lam2)
    (x : origCommunicatingClass lam1 lam2 p1 p2) :
    @Kernel.IsPositiveRecurrent _ _
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState))
      (isMarkovKernel_origCommunicatingClass hl1 hl2 hp1 hp2) x := by
  set ε1 : ℝ := (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) - (lam2 : ℝ)
  set ε2 : ℝ := (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)) - (lam1 : ℝ)
  have hε1 : 0 < ε1 := sub_pos.mpr hdom1.2
  have hε2 : 0 < ε2 := sub_pos.mpr hdom1.1
  set M : ℝ := max (6 / ε1) (9 / ε2)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((17 + 8 * M) / (2 * ε1))
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((25 + 4 * M) / (2 * M * ε2 - 16))
  let N : ℕ := max N1 N2
  have hj1 : ∀ s a, |dom1LyapL1 p2 (origSlotStep s a) - dom1LyapL1 p2 s| ≤ 4 :=
    fun s a ↦ dom1LyapL1_diff_le_four p2 (origSlotStep_q1_abs_le s a) (origSlotStep_q2_abs_le s a)
  have hj2 : ∀ s a, |dom1LyapL2 p1 p2 (origSlotStep s a) - dom1LyapL2 p1 p2 s| ≤ 2 :=
    fun s a ↦ dom1LyapL2_diff_le_two p1 p2 (origSlotStep_q1_abs_le s a)
  refine isPositiveRecurrent_origCommunicatingClass_of_foster hl1 hl2 hp1 hp2
    _ (finite_twoQueueState_box N) zero_lt_one
    (fun s ↦ dom1LyapL1 p2 s ^ 2 + M * dom1LyapL2 p1 p2 s ^ 2)
    (fun s ↦ add_nonneg (sq_nonneg _) (mul_nonneg hM.le (sq_nonneg _))) (fun s hvp hsA₀ ↦ ?_) x
  have hcomb := quad_lyap_drift_combine lam1 lam2 p1 p2
    (dom1LyapL1 p2) (dom1LyapL2 p1 p2) hM.le hj1 hj2 s
  have hL1_nn := dom1LyapL1_nonneg p2 s
  have hL2_nn := dom1LyapL2_nonneg p1 p2 s
  have hd1_neg (hq2 : 1 ≤ s.q2) : ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
      (dom1LyapL1 p2 (origSlotStep s a) - dom1LyapL1 p2 s) ≤ -ε1 :=
    (dom1LyapL1_orig_drift_le (lam1 := lam1) (lam2 := lam2) (p1 := p1) (p2 := p2) hvp hq2).trans
      (by dsimp only [ε1]; linarith)
  have hM_eps2 : 18 ≤ 2 * M * ε2 := by
    have h1 := (div_le_iff₀ hε2).mp (le_max_right (6 / ε1) (9 / ε2)); linarith [mul_comm M ε2]
  have hmul1 : 17 + 8 * M < 2 * ε1 * (N : ℝ) := by
    have h := (div_lt_iff₀ (show 0 < 2 * ε1 by linarith)).mp
      (hN1.trans_le (Nat.cast_le.mpr (le_max_left N1 N2)))
    linarith [mul_comm (N : ℝ) (2 * ε1)]
  have hmul2 : 25 + 4 * M < (2 * M * ε2 - 16) * (N : ℝ) := by
    have h := (div_lt_iff₀ (show 0 < 2 * M * ε2 - 16 by linarith)).mp
      (hN2.trans_le (Nat.cast_le.mpr (le_max_right N1 N2)))
    linarith [mul_comm (N : ℝ) (2 * M * ε2 - 16)]
  obtain ⟨_, hc1⟩ := dom1_coeff_bounds p1 p2
  rcases eq_or_ne s.q1 0 with hq1_zero | hq1_ne
  · have hq2_gt : N < s.q2 := by by_contra hle; exact hsA₀ ⟨by omega, by omega⟩
    have hph_f : s.phase = .firstTx := by
      cases hph : s.phase with | firstTx => rfl | retransmit => exfalso; have := hvp hph; omega
    have hL1_ge : (N : ℝ) + 1 ≤ dom1LyapL1 p2 s := by
      dsimp only [dom1LyapL1]; rw [hq1_zero, hph_f]
      simp only [Nat.cast_zero, mul_zero, zero_add, reduceCtorEq, ↓reduceIte, sub_zero]
      linarith [show (N : ℝ) ≤ (s.q2 : ℝ) from Nat.cast_le.mpr hq2_gt.le]
    have hL2_eq : dom1LyapL2 p1 p2 s = 1 := by simp [dom1LyapL2, hq1_zero, hph_f]
    have hmon := quad_drift_mono (j1 := 4 ^ 2) (j2 := 2 ^ 2) hL1_nn hL2_nn hM.le
      (hd1_neg (by omega)) (sum_slotWeight_diff_le_of_jump lam1 lam2 p1 p2
        origSlotStep (dom1LyapL2 p1 p2) hj2 s)
    have hstep : 2 * dom1LyapL1 p2 s * (-ε1) + 4 ^ 2 +
        M * (2 * dom1LyapL2 p1 p2 s * 2 + 2 ^ 2) ≤ -1 := by
      rw [hL2_eq]; clear hcomb hd1_neg hmon; nlinarith
    linarith [hcomb.trans (hmon.trans hstep)]
  · have hd2 : ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom1LyapL2 p1 p2 (origSlotStep s a) - dom1LyapL2 p1 p2 s) ≤ -ε2 :=
      (dom1LyapL2_orig_drift_of_pos_q1 (Nat.one_le_iff_ne_zero.mpr hq1_ne)).trans
        (by dsimp only [ε2]; linarith)
    by_cases hq1_big : N < s.q1
    · have hL2_ge : (N : ℝ) + 1 ≤ dom1LyapL2 p1 p2 s := by
        dsimp only [dom1LyapL2]
        have hq1_cast : (N : ℝ) + 1 ≤ (s.q1 : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hq1_big : N + 1 ≤ s.q1)
        split_ifs <;> linarith
      by_cases hq2_zero : s.q2 = 0
      · have hL1_le : dom1LyapL1 p2 s ≤ 2 * dom1LyapL2 p1 p2 s + 1 := by
          dsimp only [dom1LyapL1, dom1LyapL2]; rw [hq2_zero]; simp only [Nat.cast_zero, add_zero]
          have hp2_c : (p2 : ℝ) * (1 + (p2 : ℝ)) ≤ 2 := by nlinarith [p2.2.1, p2.2.2]
          have hq1_nn : (0 : ℝ) ≤ (s.q1 : ℝ) := Nat.cast_nonneg _
          split_ifs <;> nlinarith [p2.2.1]
        have hmon := quad_drift_mono (j1 := 4 ^ 2) (j2 := 2 ^ 2) hL1_nn hL2_nn hM.le
          (sum_slotWeight_diff_le_of_jump lam1 lam2 p1 p2 origSlotStep (dom1LyapL1 p2) hj1 s) hd2
        have hstep : 2 * dom1LyapL1 p2 s * 4 + 4 ^ 2 +
            M * (2 * dom1LyapL2 p1 p2 s * (-ε2) + 2 ^ 2) ≤ -1 := by
          clear hcomb hd1_neg hd2 hmon; nlinarith
        linarith [hcomb.trans (hmon.trans hstep)]
      · have hmon := quad_drift_mono (j1 := 4 ^ 2) (j2 := 2 ^ 2) hL1_nn hL2_nn hM.le
          (hd1_neg (Nat.one_le_iff_ne_zero.mpr hq2_zero)) hd2
        have hstep : 2 * dom1LyapL1 p2 s * (-ε1) + 4 ^ 2 +
            M * (2 * dom1LyapL2 p1 p2 s * (-ε2) + 2 ^ 2) ≤ -1 := by
          clear hcomb hd1_neg hd2 hmon; nlinarith
        linarith [hcomb.trans (hmon.trans hstep)]
    · have hq2_big : N < s.q2 := by by_contra hle; exact hsA₀ ⟨by omega, by omega⟩
      have hL1_ge : (N : ℝ) + 1 ≤ dom1LyapL1 p2 s := by
        dsimp only [dom1LyapL1]
        have h1 : 0 ≤ (p2 : ℝ) * (1 + (p2 : ℝ)) * (s.q1 : ℝ) := by have := p2.2.1; positivity
        have h2 : (p2 : ℝ) ^ 2 ≤ 1 := by nlinarith [p2.2.1, p2.2.2]
        have hq2_cast : (N : ℝ) + 1 ≤ (s.q2 : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hq2_big : N + 1 ≤ s.q2)
        split_ifs <;> linarith
      have hmon := quad_drift_mono (j1 := 4 ^ 2) (j2 := 2 ^ 2) hL1_nn hL2_nn hM.le
        (hd1_neg (by omega)) hd2
      have hstep : 2 * dom1LyapL1 p2 s * (-ε1) + 4 ^ 2 +
          M * (2 * dom1LyapL2 p1 p2 s * (-ε2) + 2 ^ 2) ≤ -1 := by
        clear hcomb hd1_neg hd2 hmon; nlinarith
      linarith [hcomb.trans (hmon.trans hstep)]

/-- Phase-adjusted linear potential `W₁` for Dominant System 2 on `Dom2State`. -/
noncomputable def dom2LyapW1 (p1 : ℝ) (u : Dom2State) : ℝ :=
  (1 - p1) * (u.q1 : ℝ) + p1 ^ 2 * (u.q2 : ℝ) +
    match u.phase with
    | .firstTx => 0 | .retransmitReal => -(1 - p1) ^ 2 | .retransmitDummy => p1 * (1 - p1)

/-- Definitional equation for `dom2LyapW1`. -/
lemma dom2LyapW1_def (p1 : ℝ) (u : Dom2State) :
    dom2LyapW1 p1 u = (1 - p1) * (u.q1 : ℝ) + p1 ^ 2 * (u.q2 : ℝ) +
      match u.phase with
      | .firstTx => 0 | .retransmitReal => -(1 - p1) ^ 2 | .retransmitDummy => p1 * (1 - p1) := rfl

/-- Phase-adjusted linear potential `W₂` for Dominant System 2 on `Dom2State`. -/
noncomputable def dom2LyapW2 (p1 p2 : ℝ) (u : Dom2State) : ℝ :=
  (u.q2 : ℝ) + (p2 * (1 - p1) / (1 + p1 * p2)) *
    match u.phase with | .firstTx => 0 | .retransmitReal => 1 | .retransmitDummy => 1

/-- Definitional equation for `dom2LyapW2`. -/
lemma dom2LyapW2_def (p1 p2 : ℝ) (u : Dom2State) :
    dom2LyapW2 p1 p2 u = (u.q2 : ℝ) + (p2 * (1 - p1) / (1 + p1 * p2)) *
      match u.phase with | .firstTx => 0 | .retransmitReal => 1 | .retransmitDummy => 1 := rfl

private lemma toDom2State_q1 (s : TwoQueueState) : s.toDom2State.q1 = s.q1 := rfl
private lemma toDom2State_q2 (s : TwoQueueState) : s.toDom2State.q2 = s.q2 := rfl
private lemma toDom2State_firstTx (q1 q2 : ℕ) :
    (⟨q1, q2, .firstTx⟩ : TwoQueueState).toDom2State = ⟨q1, q2, .firstTx⟩ := rfl
private lemma toDom2State_retransmit (q1 q2 : ℕ) :
    (⟨q1, q2, .retransmit⟩ : TwoQueueState).toDom2State = ⟨q1, q2, .retransmitReal⟩ := rfl

private lemma dom2LyapW1_add_one_nonneg (p1 : unitInterval) (u : Dom2State) :
    0 ≤ dom2LyapW1 p1 u + 1 := by
  rcases u with ⟨q1, q2, ph⟩
  have h1 : 0 ≤ (1 - (p1 : ℝ)) * (q1 : ℝ) := mul_nonneg (sub_nonneg.mpr p1.2.2) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (p1 : ℝ) ^ 2 * (q2 : ℝ) := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  cases ph <;> dsimp only [dom2LyapW1] <;> nlinarith [p1.2.1, p1.2.2]

private lemma dom2LyapW2_nonneg (p1 p2 : unitInterval) (u : Dom2State) :
    0 ≤ dom2LyapW2 p1 p2 u := by
  obtain ⟨hc0, _⟩ := dom2_coeff_bounds p1 p2
  dsimp only [dom2LyapW2]
  cases u.phase <;> linarith [show (0 : ℝ) ≤ (u.q2 : ℝ) from Nat.cast_nonneg _]

/-- One-step variation bound `|W₁(v) - W₁(u)| ≤ 3` under unit queue jumps. -/
lemma dom2LyapW1_diff_le_three (p1 : unitInterval) {u v : Dom2State}
    (hq1 : |(v.q1 : ℝ) - (u.q1 : ℝ)| ≤ 1) (hq2 : |(v.q2 : ℝ) - (u.q2 : ℝ)| ≤ 1) :
    |dom2LyapW1 p1 v - dom2LyapW1 p1 u| ≤ 3 := by
  let pt : Dom2Phase → ℝ := fun ph ↦ match ph with
    | .firstTx => 0 | .retransmitReal => -(1 - (p1 : ℝ)) ^ 2
    | .retransmitDummy => (p1 : ℝ) * (1 - (p1 : ℝ))
  have hrew : dom2LyapW1 p1 v - dom2LyapW1 p1 u =
      (1 - (p1 : ℝ)) * ((v.q1 : ℝ) - (u.q1 : ℝ)) + (p1 : ℝ) ^ 2 * ((v.q2 : ℝ) - (u.q2 : ℝ)) +
        1 * (pt v.phase - pt u.phase) := by dsimp only [dom2LyapW1, pt]; ring
  rw [hrew]
  have ha : |1 - (p1 : ℝ)| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr p1.2.2)]; linarith [p1.2.1]
  have hb : |(p1 : ℝ) ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [p1.2.1, p1.2.2]
  have hpt : |pt v.phase - pt u.phase| ≤ 1 := by
    cases v.phase <;> cases u.phase <;> dsimp only [pt] <;> rw [abs_le] <;>
      constructor <;> nlinarith [p1.2.1, p1.2.2]
  exact (abs_lin3_le ha hb (by norm_num : |(1 : ℝ)| ≤ 1) hq1 hq2 hpt).trans_eq (by norm_num)

/-- One-step variation bound `|W₂(v) - W₂(u)| ≤ 2` under unit `Q₂` jumps. -/
lemma dom2LyapW2_diff_le_two (p1 p2 : unitInterval) {u v : Dom2State}
    (hq2 : |(v.q2 : ℝ) - (u.q2 : ℝ)| ≤ 1) :
    |dom2LyapW2 p1 p2 v - dom2LyapW2 p1 p2 u| ≤ 2 := by
  obtain ⟨hc0, hc1⟩ := dom2_coeff_bounds p1 p2
  set c : ℝ := (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ))
  let pt : Dom2Phase → ℝ := fun ph ↦ match ph with
    | .firstTx => 0 | .retransmitReal => 1 | .retransmitDummy => 1
  have hc : |c| ≤ 1 := by rw [abs_of_nonneg hc0]; exact hc1
  have hrew : dom2LyapW2 p1 p2 v - dom2LyapW2 p1 p2 u =
      1 * ((v.q2 : ℝ) - (u.q2 : ℝ)) + c * (pt v.phase - pt u.phase) + 0 * 0 := by
    dsimp only [dom2LyapW2, c, pt]; ring
  rw [hrew]
  have hpt : |pt v.phase - pt u.phase| ≤ 1 := by
    cases v.phase <;> cases u.phase <;> dsimp only [pt] <;> norm_num
  exact (abs_lin3_le (by norm_num : |(1 : ℝ)| ≤ 1) hc (by simp : |(0 : ℝ)| ≤ 0)
    hq2 hpt (by norm_num)).trans_eq (by norm_num)

/-- Unit jump bound on `q₁` for `dom2SlotStep`. -/
lemma dom2SlotStep_q1_abs_le (u : Dom2State) (a : SlotInnovation) :
    |((dom2SlotStep u a).q1 : ℝ) - (u.q1 : ℝ)| ≤ 1 := by
  rcases u with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  cases ph <;> simp only [dom2SlotStep_def]
  · split <;> simp only [nat_add_cast_abs_le, nat_sub_one_cast_abs_le]
  · exact nat_sub_one_cast_abs_le q1 a1
  · cases t1 <;> cases a1 <;> simp

/-- Unit jump bound on `q₂` for `dom2SlotStep`. -/
lemma dom2SlotStep_q2_abs_le (u : Dom2State) (a : SlotInnovation) :
    |((dom2SlotStep u a).q2 : ℝ) - (u.q2 : ℝ)| ≤ 1 := by
  rcases u with ⟨q1, q2, ph⟩; rcases a with ⟨a1, a2, t1, t2⟩
  cases ph <;> simp only [dom2SlotStep_def]
  · split <;> simp only [nat_add_cast_abs_le, nat_sub_one_cast_abs_le]
  · exact nat_add_cast_abs_le q2 a2
  · exact nat_add_cast_abs_le q2 a2

/-- Global lower bound on the expected one-step drift of `dom2LyapW1` under `dom2SlotStep`. -/
lemma dom2LyapW1_dom2_drift_ge {lam1 lam2 p1 p2 : unitInterval} (u : Dom2State) :
    (1 - (p1 : ℝ)) * (lam1 : ℝ) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) - (p1 : ℝ) * (1 - (p1 : ℝ)) ≤
      ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom2LyapW1 p1 (dom2SlotStep u a) - dom2LyapW1 p1 u) := by
  rw [sum_slotWeight_apply]
  have h1p1 : 0 ≤ 1 - (p1 : ℝ) := sub_nonneg.mpr p1.2.2
  have h1l1 : 0 ≤ 1 - (lam1 : ℝ) := sub_nonneg.mpr lam1.2.2
  have hnn0 : 0 ≤ (p1 : ℝ) * (1 - (p1 : ℝ)) * (1 - (lam1 : ℝ)) :=
    mul_nonneg (mul_nonneg p1.2.1 h1p1) h1l1
  have hnn1 : 0 ≤ (1 - (p1 : ℝ)) * (1 - (lam1 : ℝ)) := mul_nonneg h1p1 h1l1
  rcases u with ⟨_ | k, _ | m, ph⟩ <;> cases ph <;>
    simp [dom2SlotStep_def, dom2LyapW1]
  · linarith [show ((p1 : ℝ) - (p1 : ℝ) * (lam1 : ℝ) * 2 - (p1 : ℝ) ^ 2 +
        (p1 : ℝ) ^ 2 * (lam1 : ℝ) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) + (lam1 : ℝ)) -
        (-((p1 : ℝ) * (lam1 : ℝ)) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) + (lam1 : ℝ)) =
        (p1 : ℝ) * (1 - (p1 : ℝ)) * (1 - (lam1 : ℝ)) by ring]
  · linarith [show (1 - (p1 : ℝ) + (p1 : ℝ) ^ 2 * (lam2 : ℝ)) -
        (-((p1 : ℝ) * (lam1 : ℝ)) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) + (lam1 : ℝ)) =
        (1 - (p1 : ℝ)) * (1 - (lam1 : ℝ)) by ring]
  · linarith
  · linarith [show ((p1 : ℝ) - (p1 : ℝ) * (lam1 : ℝ) * 2 - (p1 : ℝ) ^ 2 +
        (p1 : ℝ) ^ 2 * (lam1 : ℝ) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) + (lam1 : ℝ)) -
        (-((p1 : ℝ) * (lam1 : ℝ)) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) + (lam1 : ℝ)) =
        (p1 : ℝ) * (1 - (p1 : ℝ)) * (1 - (lam1 : ℝ)) by ring]
  · linarith [show (1 - (p1 : ℝ) + (p1 : ℝ) ^ 2 * (lam2 : ℝ)) -
        (-((p1 : ℝ) * (lam1 : ℝ)) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) + (lam1 : ℝ)) =
        (1 - (p1 : ℝ)) * (1 - (lam1 : ℝ)) by ring]
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

private lemma dom2LyapW1_dom2_drift_eq {lam1 lam2 p1 p2 : unitInterval}
    {u : Dom2State} (hq1 : 1 ≤ u.q1) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom2LyapW1 p1 (dom2SlotStep u a) - dom2LyapW1 p1 u) =
      (1 - (p1 : ℝ)) * (lam1 : ℝ) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) - (p1 : ℝ) * (1 - (p1 : ℝ)) := by
  rw [sum_slotWeight_apply]
  rcases u with ⟨_ | k, q2, ph⟩
  · simp at hq1
  · cases ph <;> rcases q2 with _ | m <;> (simp [dom2SlotStep_def, dom2LyapW1]; ring)

/-- Exact expected one-step drift of `dom2LyapW2` whenever `1 ≤ u.q2`. -/
lemma dom2LyapW2_dom2_drift_eq {lam1 lam2 p1 p2 : unitInterval}
    {u : Dom2State} (hq2 : 1 ≤ u.q2) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom2LyapW2 p1 p2 (dom2SlotStep u a) - dom2LyapW2 p1 p2 u) =
      (lam2 : ℝ) - (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
  have hden : 1 + (p1 : ℝ) * (p2 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
  have hden' : 1 + (p2 : ℝ) * (p1 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
  rw [sum_slotWeight_apply]
  rcases u with ⟨_ | k, _ | m, ph⟩
  · simp at hq2
  · cases ph <;> (simp [dom2SlotStep_def, dom2LyapW2]; field_simp [hden, hden']; ring)
  · simp at hq2
  · cases ph <;> (simp [dom2SlotStep_def, dom2LyapW2]; field_simp [hden, hden']; ring)

private lemma dom2LyapW2_orig_zero_q1_drift_le {lam1 lam2 p1 p2 : unitInterval} (m : ℕ) :
    ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (dom2LyapW2 p1 p2 (origSlotStep ⟨0, m + 1, .firstTx⟩ a).toDom2State -
          dom2LyapW2 p1 p2 (⟨0, m + 1, .firstTx⟩ : TwoQueueState).toDom2State) ≤
      (lam2 : ℝ) - (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
  have hden : 1 + (p1 : ℝ) * (p2 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
  have hden' : 1 + (p2 : ℝ) * (p1 : ℝ) ≠ 0 := by nlinarith [p1.2.1, p2.2.1]
  have hden_pos : 0 < 1 + (p1 : ℝ) * (p2 : ℝ) := by nlinarith [p1.2.1, p2.2.1]
  have heq : ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
      (dom2LyapW2 p1 p2 (origSlotStep ⟨0, m + 1, .firstTx⟩ a).toDom2State -
        dom2LyapW2 p1 p2 (⟨0, m + 1, .firstTx⟩ : TwoQueueState).toDom2State) =
      (lam2 : ℝ) - (p2 : ℝ) +
        (lam1 : ℝ) * (p1 : ℝ) * (p2 : ℝ) * (1 + (p2 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
    have toDom2_q2 (q1 q2 : ℕ) (ph : QueuePhase) :
        ({ q1 := q1, q2 := q2, phase := ph } : TwoQueueState).toDom2State.q2 = q2 := rfl
    have toDom2_ph_f (q1 q2 : ℕ) :
        ({ q1 := q1, q2 := q2, phase := QueuePhase.firstTx } : TwoQueueState).toDom2State.phase =
          .firstTx := rfl
    have toDom2_ph_r (q1 q2 : ℕ) :
        ({ q1 := q1, q2 := q2, phase := QueuePhase.retransmit } : TwoQueueState).toDom2State.phase =
          .retransmitReal := rfl
    rw [sum_slotWeight_apply]
    simp [origSlotStep_def, dom2LyapW2, toDom2_q2, toDom2_ph_f, toDom2_ph_r]
    field_simp [hden, hden']; ring
  rw [heq]
  have hdiff : ((lam2 : ℝ) - (p2 : ℝ) +
      (lam1 : ℝ) * (p1 : ℝ) * (p2 : ℝ) * (1 + (p2 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ))) -
      ((lam2 : ℝ) - (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ))) =
      -((p1 : ℝ) * (p2 : ℝ) * (1 + (p2 : ℝ)) * (1 - (lam1 : ℝ))) /
        (1 + (p1 : ℝ) * (p2 : ℝ)) := by field_simp [hden, hden']; ring
  have hprod_nn : 0 ≤ (p1 : ℝ) * (p2 : ℝ) * (1 + (p2 : ℝ)) * (1 - (lam1 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg p1.2.1 p2.2.1) (by linarith [p2.2.1]))
      (sub_nonneg.mpr lam1.2.2)
  linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hprod_nn) hden_pos.le]

/-- **Sufficiency of Lemma 3.3 (Dominant System 2 branch):** when `0 < λ₁, λ₂ < 1`,
`0 < p₁ < 1`, `0 < p₂ ≤ 1`, and `dom2StableParams p1 p2 lam1 lam2`, every state in
`origCommunicatingClass` is positive recurrent for the restricted `origKernel`. -/
theorem isPositiveRecurrent_origCommunicatingClass_of_dom2StableParams
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp1_lt : (p1 : ℝ) < 1) (hp2 : 0 < (p2 : ℝ))
    (hdom2 : dom2StableParams p1 p2 lam1 lam2)
    (x : origCommunicatingClass lam1 lam2 p1 p2) :
    @Kernel.IsPositiveRecurrent _ _
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState))
      (isMarkovKernel_origCommunicatingClass hl1 hl2 hp1 hp2) x := by
  have hp1_sub : 0 < 1 - (p1 : ℝ) := sub_pos.mpr hp1_lt
  set δ1 : ℝ := (1 - (p1 : ℝ)) * (p1 : ℝ) -
    ((1 - (p1 : ℝ)) * (lam1 : ℝ) + (p1 : ℝ) ^ 2 * (lam2 : ℝ))
  set δ2 : ℝ := (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) - (lam2 : ℝ)
  have hδ1 : 0 < δ1 := by
    have h1 := (lt_div_iff₀ hp1_sub).mp hdom2.2; dsimp only [δ1]; nlinarith
  have hδ2 : 0 < δ2 := sub_pos.mpr hdom2.1
  set M : ℝ := 4 / δ2
  have hM : 0 < M := by positivity
  let W1' : TwoQueueState → ℝ := fun s ↦ dom2LyapW1 p1 s.toDom2State + 1
  let W2' : TwoQueueState → ℝ := fun s ↦ dom2LyapW2 p1 p2 s.toDom2State + 1
  set c_min : ℝ := min (2 * δ1 * (1 - (p1 : ℝ))) 2
  have hc_min : 0 < c_min := lt_min (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((10 + 16 * M) / c_min)
  have hW1_jump : ∀ s a, |W1' (origSlotStep s a) - W1' s| ≤ 3 := fun s a ↦ by
    have hrew : W1' (origSlotStep s a) - W1' s =
        dom2LyapW1 p1 (origSlotStep s a).toDom2State - dom2LyapW1 p1 s.toDom2State := by
      dsimp only [W1']; ring
    rw [hrew]
    exact dom2LyapW1_diff_le_three p1 (origSlotStep_q1_abs_le s a) (origSlotStep_q2_abs_le s a)
  have hW2_jump : ∀ s a, |W2' (origSlotStep s a) - W2' s| ≤ 2 := fun s a ↦ by
    have hrew : W2' (origSlotStep s a) - W2' s =
        dom2LyapW2 p1 p2 (origSlotStep s a).toDom2State - dom2LyapW2 p1 p2 s.toDom2State := by
      dsimp only [W2']; ring
    rw [hrew]; exact dom2LyapW2_diff_le_two p1 p2 (origSlotStep_q2_abs_le s a)
  refine isPositiveRecurrent_origCommunicatingClass_of_foster hl1 hl2 hp1 hp2
    _ (finite_twoQueueState_box N) zero_lt_one (fun s ↦ W1' s ^ 2 + M * W2' s ^ 2)
    (fun s ↦ add_nonneg (sq_nonneg _) (mul_nonneg hM.le (sq_nonneg _))) (fun s hvp hsA₀ ↦ ?_) x
  have hcomb := quad_lyap_drift_combine lam1 lam2 p1 p2 W1' W2' hM.le hW1_jump hW2_jump s
  have hW1_nn : 0 ≤ W1' s := dom2LyapW1_add_one_nonneg p1 s.toDom2State
  have hW2_ge1 : 1 ≤ W2' s := by dsimp only [W2']; linarith [dom2LyapW2_nonneg p1 p2 s.toDom2State]
  have hW2_nn : 0 ≤ W2' s := zero_le_one.trans hW2_ge1
  have hmulN : 10 + 16 * M < c_min * (N : ℝ) := by
    have h := (div_lt_iff₀ hc_min).mp hN; linarith [mul_comm (N : ℝ) c_min]
  have hM_eq : M * (2 * W2' s * (-δ2) + 2 ^ 2) = -8 * W2' s + 4 * M := by
    dsimp only [M]; field_simp [hδ2.ne']; ring
  have hM12 : 0 ≤ 12 * M := by positivity
  obtain ⟨_, hc2_le1⟩ := dom2_coeff_bounds p1 p2
  rcases eq_or_ne s.q1 0 with hq1_zero | hq1_ne
  · have hq2_gt : N < s.q2 := by by_contra hle; exact hsA₀ ⟨by omega, by omega⟩
    have hph_f : s.phase = .firstTx := by
      cases hph : s.phase with | firstTx => rfl | retransmit => exfalso; have := hvp hph; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.q2 ≠ 0)
    have hs_eq : s = ⟨0, m + 1, .firstTx⟩ := by
      rcases s with ⟨q1, q2, ph⟩; dsimp only at hq1_zero hm hph_f; subst hq1_zero hm hph_f; rfl
    have hw2_drift : ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (W2' (origSlotStep s a) - W2' s) ≤ -δ2 := by
      have hrew : (fun a ↦ slotWeight lam1 lam2 p1 p2 a * (W2' (origSlotStep s a) - W2' s)) =
          fun a ↦ slotWeight lam1 lam2 p1 p2 a *
            (dom2LyapW2 p1 p2 (origSlotStep s a).toDom2State - dom2LyapW2 p1 p2 s.toDom2State) := by
        funext a; dsimp only [W2']; ring
      rw [hrew, hs_eq]
      exact (dom2LyapW2_orig_zero_q1_drift_le m).trans (by dsimp only [δ2]; linarith)
    have hW1_le_W2 : W1' s ≤ W2' s := by
      rw [hs_eq]
      dsimp only [W1', W2', dom2LyapW1, dom2LyapW2]
      rw [toDom2State_firstTx]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      have hsq1 : (p1 : ℝ) ^ 2 ≤ 1 := by nlinarith [p1.2.1, p1.2.2]
      have hq2_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hW2_ge_N : (N : ℝ) + 1 ≤ W2' s := by
      rw [hs_eq]
      dsimp only [W2', dom2LyapW2]
      rw [toDom2State_firstTx]
      simp only [mul_zero, add_zero]
      exact_mod_cast Nat.add_le_add_right (show N ≤ m + 1 by omega) 1
    have hc_le2 : c_min ≤ 2 := min_le_right _ _
    have hmon := quad_drift_mono (j1 := 3 ^ 2) (j2 := 2 ^ 2) hW1_nn hW2_nn hM.le
      (sum_slotWeight_diff_le_of_jump lam1 lam2 p1 p2 origSlotStep W1' hW1_jump s) hw2_drift
    have hstep : 2 * W1' s * 3 + 3 ^ 2 + M * (2 * W2' s * (-δ2) + 2 ^ 2) ≤ -1 := by
      clear hcomb hw2_drift hmon; nlinarith
    linarith [hcomb.trans (hmon.trans hstep)]
  · have hq1_pos : 1 ≤ s.q1 := Nat.one_le_iff_ne_zero.mpr hq1_ne
    have hw1_drift : ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (W1' (origSlotStep s a) - W1' s) ≤ -δ1 := by
      have hrew : (fun a ↦ slotWeight lam1 lam2 p1 p2 a * (W1' (origSlotStep s a) - W1' s)) =
          fun a ↦ slotWeight lam1 lam2 p1 p2 a *
            (dom2LyapW1 p1 (dom2SlotStep s.toDom2State a) - dom2LyapW1 p1 s.toDom2State) := by
        funext a; dsimp only [W1']; rw [dom2SlotStep_toDom2State_of_pos hq1_pos a]; ring
      rw [hrew, dom2LyapW1_dom2_drift_eq (u := s.toDom2State) hq1_pos]
      dsimp only [δ1]; linarith
    have hw2_neg (hq2_pos : 1 ≤ s.q2) : ∑ a : SlotInnovation, slotWeight lam1 lam2 p1 p2 a *
        (W2' (origSlotStep s a) - W2' s) ≤ -δ2 := by
      have hrew : (fun a ↦ slotWeight lam1 lam2 p1 p2 a * (W2' (origSlotStep s a) - W2' s)) =
          fun a ↦ slotWeight lam1 lam2 p1 p2 a *
            (dom2LyapW2 p1 p2 (dom2SlotStep s.toDom2State a) - dom2LyapW2 p1 p2 s.toDom2State) := by
        funext a; dsimp only [W2']; rw [dom2SlotStep_toDom2State_of_pos hq1_pos a]; ring
      rw [hrew, dom2LyapW2_dom2_drift_eq (u := s.toDom2State) hq2_pos]
      dsimp only [δ2]; linarith
    by_cases hq1_big : N < s.q1
    · have hW1_ge : (1 - (p1 : ℝ)) * ((N : ℝ) + 1) ≤ W1' s := by
        dsimp only [W1', dom2LyapW1]
        rw [toDom2State_q1, toDom2State_q2]
        have hq2_nn : 0 ≤ (p1 : ℝ) ^ 2 * (s.q2 : ℝ) := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        have hq1_cast : (N : ℝ) + 1 ≤ (s.q1 : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hq1_big : N + 1 ≤ s.q1)
        have h1_le : (1 - (p1 : ℝ)) * ((N : ℝ) + 1) ≤ (1 - (p1 : ℝ)) * (s.q1 : ℝ) :=
          mul_le_mul_of_nonneg_left hq1_cast hp1_sub.le
        rcases s with ⟨q1, q2, ph⟩
        cases ph
        · rw [toDom2State_firstTx]; nlinarith
        · rw [toDom2State_retransmit]; nlinarith
      have hc_le1 : c_min ≤ 2 * δ1 * (1 - (p1 : ℝ)) := min_le_left _ _
      by_cases hq2_zero : s.q2 = 0
      · have hW2_le2 : W2' s ≤ 2 := by
          dsimp only [W2', dom2LyapW2]
          rw [toDom2State_q2, hq2_zero]
          simp only [Nat.cast_zero, zero_add]
          rcases s with ⟨q1, q2, ph⟩
          cases ph
          · rw [toDom2State_firstTx]; linarith
          · rw [toDom2State_retransmit]; linarith
        have hmon := quad_drift_mono (j1 := 3 ^ 2) (j2 := 2 ^ 2) hW1_nn hW2_nn hM.le
          hw1_drift (sum_slotWeight_diff_le_of_jump lam1 lam2 p1 p2 origSlotStep W2' hW2_jump s)
        have hstep : 2 * W1' s * (-δ1) + 3 ^ 2 + M * (2 * W2' s * 2 + 2 ^ 2) ≤ -1 := by
          clear hcomb hw1_drift hmon; nlinarith
        linarith [hcomb.trans (hmon.trans hstep)]
      · have hmon := quad_drift_mono (j1 := 3 ^ 2) (j2 := 2 ^ 2) hW1_nn hW2_nn hM.le
          hw1_drift (hw2_neg (Nat.one_le_iff_ne_zero.mpr hq2_zero))
        have hstep : 2 * W1' s * (-δ1) + 3 ^ 2 + M * (2 * W2' s * (-δ2) + 2 ^ 2) ≤ -1 := by
          clear hcomb hw1_drift hw2_neg hmon; nlinarith
        linarith [hcomb.trans (hmon.trans hstep)]
    · have hq2_big : N < s.q2 := by by_contra hle; exact hsA₀ ⟨by omega, by omega⟩
      have hW2_ge_N : (N : ℝ) + 1 ≤ W2' s := by
        dsimp only [W2', dom2LyapW2]
        rw [toDom2State_q2]
        have hq2_cast : (N : ℝ) ≤ (s.q2 : ℝ) := Nat.cast_le.mpr hq2_big.le
        rcases s with ⟨q1, q2, ph⟩
        cases ph
        · rw [toDom2State_firstTx]; linarith [(dom2_coeff_bounds p1 p2).1]
        · rw [toDom2State_retransmit]; linarith [(dom2_coeff_bounds p1 p2).1]
      have hc_le2 : c_min ≤ 2 := min_le_right _ _
      have hmon := quad_drift_mono (j1 := 3 ^ 2) (j2 := 2 ^ 2) hW1_nn hW2_nn hM.le
        hw1_drift (hw2_neg (by omega))
      have hstep : 2 * W1' s * (-δ1) + 3 ^ 2 + M * (2 * W2' s * (-δ2) + 2 ^ 2) ≤ -1 := by
        clear hcomb hw1_drift hw2_neg hmon; nlinarith
      linarith [hcomb.trans (hmon.trans hstep)]

/-- **Sufficiency of Lemma 3.3 (Unified stability region):** whenever `0 < p₁, p₂ ≤ 1` and
`(λ₁, λ₂) ∈ priorityStabilityRegion p1 p2`, every state in `origCommunicatingClass` is positive
recurrent for the restricted `origKernel`. -/
theorem isPositiveRecurrent_origCommunicatingClass_of_mem_priorityStabilityRegion
    {lam1 lam2 p1 p2 : unitInterval}
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hmem : ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2)
    (x : origCommunicatingClass lam1 lam2 p1 p2) :
    @Kernel.IsPositiveRecurrent _ _
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState))
      (isMarkovKernel_origCommunicatingClass
        (mem_priorityStabilityRegion_iff.mp hmem).1
        (mem_priorityStabilityRegion_iff.mp hmem).2.1 hp1 hp2) x := by
  obtain ⟨hl1, hl2, hreg⟩ := mem_priorityStabilityRegion_iff.mp hmem
  rcases hreg with hdom1 | hdom2
  · exact isPositiveRecurrent_origCommunicatingClass_of_dom1StableParams hl1 hl2 hp1 hp2 hdom1 x
  · have hp1_lt : (p1 : ℝ) < 1 := by
      by_contra hge
      have hp1_eq : (p1 : ℝ) = 1 := le_antisymm p1.2.2 (not_lt.mp hge)
      have hbad := hdom2.1
      rw [hp1_eq] at hbad; simp at hbad; linarith [hl2.1]
    exact isPositiveRecurrent_origCommunicatingClass_of_dom2StableParams
      hl1 hl2 hp1 hp1_lt hp2 hdom2 x

/-- **Sufficiency of Lemma 3.3 (Ambient positive recurrence on `origCommunicatingClass`):**
whenever `λ₁, λ₂ ∈ (0, 1)`, `0 < p₁, p₂ ≤ 1`, and `(λ₁, λ₂) ∈ priorityStabilityRegion p1 p2`,
every state `s ∈ origCommunicatingClass lam1 lam2 p1 p2` is positive recurrent for the ambient
Markov kernel `origKernel`. -/
theorem isPositiveRecurrent_origKernel_of_mem_priorityStabilityRegion
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hmem : ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2) :
    ∀ s ∈ origCommunicatingClass lam1 lam2 p1 p2,
      (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent s := by
  have hclosed := isClosedSet_origCommunicatingClass hl1 hl2 hp1 hp2
  have hmeas := (origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState
  have : IsMarkovKernel ((origKernel lam1 lam2 p1 p2).subtype hmeas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hmeas).mpr hclosed
  intro s hs
  exact (Kernel.isPositiveRecurrent_subtype_iff (origKernel lam1 lam2 p1 p2) hmeas ⟨s, hs⟩).mp
    (isPositiveRecurrent_origCommunicatingClass_of_mem_priorityStabilityRegion
      hp1 hp2 hmem ⟨s, hs⟩)

/-! ### 3. Unconditional non-degenerate witnesses -/

/-- Unconditional non-degenerate witness at interior parameters
`(p₁, p₂, λ₁, λ₂) = (1/2, 1/2, 1/8, 1/8)` in `dom1StableParams` (and hence in
`priorityStabilityRegion`) showing that the restricted communicating class of `origKernel` is
irreducible and aperiodic, and that `origKernel` is ambient positive recurrent at
`initTwoQueueState` and at the non-initial state `⟨1, 1, .firstTx⟩`. -/
theorem exists_nontrivial_origKernel_positiveRecurrent_dom1 :
    ∃ p1 p2 lam1 lam2 : unitInterval,
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      dom1StableParams p1 p2 lam1 lam2 ∧
      ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2 ∧
      Kernel.IsIrreducible Measure.count
        ((origKernel lam1 lam2 p1 p2).subtype
          ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) ∧
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
          initTwoQueueState)).IsAperiodic ∧
      (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent initTwoQueueState ∧
      ∃ s : TwoQueueState, s ≠ initTwoQueueState ∧
        s ∈ origCommunicatingClass lam1 lam2 p1 p2 ∧
        (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent s := by
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let lam1 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let lam2 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p2], by norm_num [p2]⟩
  have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam1], by norm_num [lam1]⟩
  have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
  have hdom1 : dom1StableParams p1 p2 lam1 lam2 := by
    rw [dom1StableParams_iff]; constructor <;> norm_num [p1, p2, lam1, lam2]
  have hmem : ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2 :=
    mem_priorityStabilityRegion_iff.mpr ⟨hl1, hl2, Or.inl hdom1⟩
  have hpos := isPositiveRecurrent_origKernel_of_mem_priorityStabilityRegion
    hl1 hl2 hp1.1 hp2.1 hmem
  have hinit : initTwoQueueState ∈ origCommunicatingClass lam1 lam2 p1 p2 :=
    (Kernel.mem_communicatingClass_iff _ _).mpr (Kernel.Communicates.refl _)
  have hs_mem : (⟨1, 1, .firstTx⟩ : TwoQueueState) ∈ origCommunicatingClass lam1 lam2 p1 p2 := by
    rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
    exact ⟨reaches_diag_origKernel hl1 hl2 hp1.1 hp2.1 1,
      reaches_initTwoQueueState_origKernel hl1 hl2 hp1.1 hp2.1 ⟨1, 1, .firstTx⟩⟩
  exact ⟨p1, p2, lam1, lam2, hp1, hp2, hl1, hl2, hdom1, hmem,
    isIrreducible_origKernel_communicatingClass lam1 lam2 p1 p2,
    isAperiodic_origKernel_communicatingClass hl1 hl2 hp1.1 hp2.1,
    hpos initTwoQueueState hinit,
    ⟨1, 1, .firstTx⟩, by decide, hs_mem, hpos ⟨1, 1, .firstTx⟩ hs_mem⟩

/-- Unconditional non-degenerate witness at interior parameters
`(p₁, p₂, λ₁, λ₂) = (1/2, 1/2, 7/16, 1/16)` in `dom2StableParams \ dom1StableParams` (and hence
in `priorityStabilityRegion`, genuinely exercising the Dominant System 2 sufficiency branch)
showing that `origKernel` is ambient positive recurrent on `origCommunicatingClass`. -/
theorem exists_nontrivial_origKernel_positiveRecurrent_dom2 :
    ∃ p1 p2 lam1 lam2 : unitInterval,
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      dom2StableParams p1 p2 lam1 lam2 ∧
      ¬ dom1StableParams p1 p2 lam1 lam2 ∧
      ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2 ∧
      ∀ s ∈ origCommunicatingClass lam1 lam2 p1 p2,
        (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent s := by
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let lam1 : unitInterval := ⟨7 / 16, by norm_num, by norm_num⟩
  let lam2 : unitInterval := ⟨1 / 16, by norm_num, by norm_num⟩
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p2], by norm_num [p2]⟩
  have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam1], by norm_num [lam1]⟩
  have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
  have hdom2 : dom2StableParams p1 p2 lam1 lam2 := by
    rw [dom2StableParams_iff]; constructor <;> norm_num [p1, p2, lam1, lam2]
  have hnot1 : ¬ dom1StableParams p1 p2 lam1 lam2 := by
    rw [dom1StableParams_iff]; rintro ⟨h1, _⟩; norm_num [p1, p2, lam1] at h1
  have hmem : ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2 :=
    mem_priorityStabilityRegion_iff.mpr ⟨hl1, hl2, Or.inr hdom2⟩
  exact ⟨p1, p2, lam1, lam2, hp1, hp2, hl1, hl2, hdom2, hnot1, hmem,
    isPositiveRecurrent_origKernel_of_mem_priorityStabilityRegion hl1 hl2 hp1.1 hp2.1 hmem⟩

end Papers.arxiv_1401_1513
