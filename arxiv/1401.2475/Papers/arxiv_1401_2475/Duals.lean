/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murat Kirişci, "p_Hahn Sequence Space",
   arXiv:1401.2475, https://arxiv.org/abs/1401.2475. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2475.Defs
public import Papers.arxiv_1401_2475.ClassicalHahnAndHardy
public import Papers.arxiv_1401_2475.MatrixLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# $\alpha$-, $\beta$-, $\gamma$-, and $f$-Duals of $h_p$ and Non-Monotonicity (§3)

Formalization of the remaining Section 3 results of Murat Kirişci, *"$p$-Hahn Sequence Space"*
(`arXiv:1401.2475`), covering:

* **Theorem 3.6 (`\label{thmalpha}`, `main.tex` L360–367)**: Case-2 refutations of
  `[h]^\alpha = d_2` (`alphaDual_pHahnSet_one_ne_d2Set`) and `[h_p]^\alpha = d_1`
  (`alphaDual_pHahnSet_ne_d1Set`), together with the repaired exact characterizations
  `mem_alphaDual_pHahnSet_one_iff` and `mem_alphaDual_pHahnSet_iff`.
* **Theorem 3.7 (`\label{thmbeta}`, `main.tex` L386–407)**: Case-2 refutations of
  `d_3 \subset cs` (`not_d3Set_subset_cs`) and `[h_p]^\beta = d_3` (`betaDual_pHahnSet_ne_d3Set`),
  together with the repaired exact characterizations `mem_betaDual_pHahnSet_iff` and
  `mem_fDual_pHahnSpace_iff`.
* **Corollary 3.9 (`main.tex` L420–425)**: Case-2 refutation of `[h_p]^\beta = [h_p]^f` for
  `1 < p` (`betaDual_pHahnSet_ne_fDual`), along with `[h]^\beta = [h]^f` at `p = 1`
  (`betaDual_pHahnSet_one_eq_fDual`) and `[h_p]^\beta = [h_p]^\gamma` for `1 \le p`
  (`betaDual_pHahnSet_eq_gammaDual`).
* **Corollary 3.11 (`main.tex` L439–441)**: `h_p` is not monotone
  (`not_isMonotoneSeqSpace_pHahnSet`), hence neither solid (`not_isSolidSeqSpace_pHahnSet`) nor
  perfect (`not_isPerfectSeqSpace_pHahnSet`) for all `1 \le p`.
-/

public section

namespace Papers.arxiv_1401_2475

open Filter Set Topology
open scoped ENNReal BigOperators
open SequenceSpace
open PaperLib.SequenceSpace (gammaDual)

/-! ### Private Helpers -/

private lemma abel_sum_mTransform (a x : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), a k * x k =
      (∑ j ∈ Finset.range (N + 1),
        ((((j + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (j + 1), a k) * mTransform x j) +
      (∑ k ∈ Finset.range (N + 1), a k) * x (N + 1) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, mTransform_apply, Nat.cast_one, inv_one, one_mul]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), ih]
    have hsplit : (∑ k ∈ Finset.range (N + 2), a k) =
        (∑ k ∈ Finset.range (N + 1), a k) + a (N + 1) := Finset.sum_range_succ a (N + 1)
    rw [Finset.sum_range_succ _ (N + 1), mTransform_apply]
    have hne : ((N + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hinv : (((N + 1 + 1 : ℕ) : ℂ)⁻¹) * ((N + 1 + 1 : ℕ) : ℂ) = 1 :=
      inv_mul_cancel₀ hne
    calc (∑ j ∈ Finset.range (N + 1),
            ((((j + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (j + 1), a k) * mTransform x j) +
          (∑ k ∈ Finset.range (N + 1), a k) * x (N + 1) + a (N + 1) * x (N + 1)
        = (∑ j ∈ Finset.range (N + 1),
            ((((j + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (j + 1), a k) * mTransform x j) +
          (∑ k ∈ Finset.range (N + 2), a k) * x (N + 1) := by rw [hsplit]; ring
      _ = (∑ j ∈ Finset.range (N + 1),
            ((((j + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (j + 1), a k) * mTransform x j) +
          ((((N + 1 + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 2), a k) *
            (((N + 1 + 1 : ℕ) : ℂ) * (x (N + 1) - x (N + 2))) +
          (∑ k ∈ Finset.range (N + 2), a k) * x (N + 2) := by
          linear_combination
            (∑ k ∈ Finset.range (N + 2), a k) * (x (N + 1) - x (N + 2)) * (-hinv)

private lemma eq_tsum_div_of_memPHahn {p : ℝ} (hp : 1 ≤ p) {x : ℕ → ℂ} (hx : MemPHahn p x)
    (n : ℕ) : x n = ∑' k, mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ) := by
  have hx' := (memPHahn_def _ _).1 hx
  let x' : PHahnSpace p hp := ⟨x, hx'.1, hx'.2⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have heq := congrArg (fun z : PHahnSpace p hp ↦ z n)
    ((PHahnSpace.toLpEquiv p hp).symm_apply_apply x')
  simpa only [PHahnSpace.toLpEquiv_symm_apply, PHahnSpace.toLpEquiv_apply] using heq.symm

private lemma bBasisVec_eq_smul_sum_unitVec {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    bBasisVec p hp k =
      (((k + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ Finset.range (k + 1), PHahnSpace.unitVec p hp j := by
  ext n
  rw [bBasisVec_apply, PHahnSpace.smul_apply, PHahnSpace.finset_sum_apply]
  by_cases hnk : n ≤ k
  · rw [bBasis_apply_of_le hnk, Finset.sum_eq_single n]
    · simp [PHahnSpace.unitVec_apply, unitSeq_self]
    · intro j _ hjn
      simp [PHahnSpace.unitVec_apply, unitSeq_ne hjn.symm]
    · intro hn
      exact (hn (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))).elim
  · have hkn : k < n := Nat.lt_of_not_le hnk
    rw [bBasis_apply_of_gt hkn, Finset.sum_eq_zero, mul_zero]
    intro j hj
    have hnj : n ≠ j := by have := Finset.mem_range.1 hj; omega
    simp [PHahnSpace.unitVec_apply, unitSeq_ne hnj]

private lemma unitVec_succ_eq_sub_bBasisVec {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    PHahnSpace.unitVec p hp (k + 1) =
      ((k + 2 : ℕ) : ℂ) • bBasisVec p hp (k + 1) - ((k + 1 : ℕ) : ℂ) • bBasisVec p hp k := by
  ext n
  rw [PHahnSpace.unitVec_apply, PHahnSpace.sub_apply, PHahnSpace.smul_apply,
    PHahnSpace.smul_apply, bBasisVec_apply, bBasisVec_apply]
  rcases lt_trichotomy n (k + 1) with hlt | rfl | hgt
  · have hnk : n ≤ k := Nat.le_of_lt_succ hlt
    rw [unitSeq_ne hlt.ne, bBasis_apply_of_le hlt.le, bBasis_apply_of_le hnk,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (k + 1))),
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)), sub_self]
  · rw [unitSeq_self, bBasis_apply_of_le le_rfl, bBasis_apply_of_gt (Nat.lt_succ_self k),
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (k + 1))), mul_zero, sub_zero]
  · rw [unitSeq_ne hgt.ne', bBasis_apply_of_gt hgt,
      bBasis_apply_of_gt ((Nat.lt_succ_self k).trans hgt), mul_zero, mul_zero, sub_zero]

private lemma memLpSeq_iff_memℓp {p : ℝ} (hp : 1 < p) (x : ℕ → ℂ) :
    MemLpSeq p x ↔ Memℓp x (ENNReal.ofReal p) := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  rw [memℓp_gen_iff hp_pos, ENNReal.toReal_ofReal (by linarith), memLpSeq_def]

/-! ### Section 1: Theorem 3.6 — $\alpha$-Dual of $h$ and $h_p$ -/

/-- Repaired Theorem 3.6 (`p = 1`): `a ∈ h^α` if and only if
`sup_j (j + 1)⁻¹ ∑_{n=0}^j |a_n| < ∞`. -/
theorem mem_alphaDual_pHahnSet_one_iff (a : ℕ → ℂ) :
    a ∈ alphaDual (pHahnSet 1) ↔
      BddAbove (Set.range fun j : ℕ ↦
        ((j + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (j + 1), ‖a n‖) := by
  let b : ℕ → ℂ := fun n ↦ (‖a n‖ : ℂ)
  have hb_sigma :
      b ∈ sigmaInfty ↔
        BddAbove (Set.range fun j : ℕ ↦
          ((j + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (j + 1), ‖a n‖) := by
    rw [mem_sigmaInfty_iff]
    refine iff_of_eq (congrArg BddAbove (congrArg Set.range (funext fun j ↦ ?_)))
    congr 1
    have hsum : ∑ n ∈ Finset.range (j + 1), b n =
        ((∑ n ∈ Finset.range (j + 1), ‖a n‖ : ℝ) : ℂ) := by
      simp [b, Complex.ofReal_sum]
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  rw [← hb_sigma, ← betaDual_pHahnSet_one_eq_sigmaInfty]
  constructor
  · intro ha
    rw [mem_betaDual_iff]
    intro x hx
    have hl1 : MemL1Seq fun n ↦ b n * x n := by
      rw [memL1Seq_def]
      have hax := (memL1Seq_def _).1 (mem_alphaDual_iff.1 ha x hx)
      refine hax.congr fun n ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact hl1.memCSSeq
  · intro hb
    rw [mem_alphaDual_iff]
    intro x hx
    let y : ℕ → ℂ := fun n ↦ (‖x n‖ : ℂ)
    have hx' : MemPHahn 1 x := (mem_pHahnSet_iff 1 x).1 hx
    have hy_mem : y ∈ pHahnSet 1 := by
      rw [mem_pHahnSet_iff, memPHahn_def]
      refine ⟨?_, ?_⟩
      · rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
        have hx0 := tendsto_zero_iff_norm_tendsto_zero.1
          ((memC0Seq_def _).1 ((memPHahn_def _ _).1 hx').1)
        refine hx0.congr fun n ↦ ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      · rw [memLpSeq_def]
        have hxm : Summable fun n ↦ ‖mTransform x n‖ ^ (1 : ℝ) :=
          (memLpSeq_def _ _).1 ((memPHahn_def _ _).1 hx').2
        refine hxm.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun n ↦ ?_
        simp only [Real.rpow_one, norm_mTransform_apply, forwardDiff_apply]
        have hy_diff : ‖y n - y (n + 1)‖ ≤ ‖x n - x (n + 1)‖ := by
          rw [show y n - y (n + 1) = ((‖x n‖ - ‖x (n + 1)‖ : ℝ) : ℂ) from by simp [y],
            Complex.norm_real, Real.norm_eq_abs]
          exact abs_norm_sub_norm_le (x n) (x (n + 1))
        exact mul_le_mul_of_nonneg_left hy_diff (Nat.cast_nonneg _)
    have hcs : MemCSSeq fun n ↦ b n * y n := mem_betaDual_iff.1 hb y hy_mem
    obtain ⟨s, hs⟩ := (memCSSeq_def _).1 hcs
    have hre : Tendsto (fun N ↦ ∑ n ∈ Finset.range (N + 1), ‖a n * x n‖) atTop (𝓝 s.re) := by
      have h0 := (Complex.continuous_re.tendsto s).comp hs
      refine h0.congr fun N ↦ ?_
      simp only [Function.comp_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show b n * y n = ((‖a n‖ * ‖x n‖ : ℝ) : ℂ) from by simp [b, y],
        Complex.ofReal_re, norm_mul]
    rw [memL1Seq_def]
    refine summable_of_sum_range_le (c := s.re) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hmono : Monotone fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), ‖a k * x k‖ :=
      fun m n hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun _ _ _ ↦ norm_nonneg _
    have hle : ∑ k ∈ Finset.range N, ‖a k * x k‖ ≤ ∑ k ∈ Finset.range (N + 1), ‖a k * x k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun _ _ _ ↦ norm_nonneg _
    exact hle.trans (hmono.ge_of_tendsto hre N)

/-- Case-2 refutation of Theorem 3.6 (`[h]^\alpha = d_2`): `unitSeq 0 ∈ h^\alpha \ d_2`. -/
theorem alphaDual_pHahnSet_one_ne_d2Set : alphaDual (pHahnSet 1) ≠ d2Set := by
  intro heq
  have hunit_alpha : (unitSeq 0 : ℕ → ℂ) ∈ alphaDual (pHahnSet 1) := by
    rw [mem_alphaDual_pHahnSet_one_iff]
    refine ⟨1, Set.forall_mem_range.2 fun j ↦ ?_⟩
    have hsum : ∑ n ∈ Finset.range (j + 1), ‖(unitSeq 0 : ℕ → ℂ) n‖ = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [unitSeq_self]
      · intro n _ hn
        simp [unitSeq_ne hn]
      · intro h0
        exact (h0 (Finset.mem_range.2 (Nat.succ_pos j))).elim
    rw [hsum, mul_one]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)
  rw [heq, mem_d2Set_iff] at hunit_alpha
  obtain ⟨_, hM⟩ := hunit_alpha
  have hharm : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    refine (hM {0}).1.congr fun k ↦ ?_
    simp only [Finset.sum_singleton, unitSeq_self, mul_one, norm_inv, Complex.norm_natCast]
  have hharm0 : Summable fun k : ℕ ↦ (k : ℝ)⁻¹ :=
    (summable_nat_add_iff 1).1 (by simpa only [Nat.cast_add, Nat.cast_one] using hharm)
  exact Real.not_summable_natCast_inv hharm0

/-- Case-2 refutation of Theorem 3.6 (`[h_p]^\alpha = d_1` for `1 < p`):
`a_n = (n + 1)⁻¹ ∈ h_p^\alpha \ d_1`. -/
theorem alphaDual_pHahnSet_ne_d1Set {p : ℝ} (hp : 1 < p) : alphaDual (pHahnSet p) ≠ d1Set p := by
  intro heq
  let a : ℕ → ℂ := fun n ↦ (((n + 1 : ℕ) : ℂ)⁻¹)
  let q := dualConj p
  have hq : 1 < q := one_lt_dualConj hp
  have hpq : p.HolderConjugate q := holderConjugate_dualConj hp
  have ha_alpha : a ∈ alphaDual (pHahnSet p) := by
    rw [mem_alphaDual_iff]
    intro x hx
    have hx_lp : MemLpSeq p x := ((pHahnSet_eq_lp_inter_intBVp hp).subset hx).1
    have ha_sum : Summable fun n : ℕ ↦ ‖a n‖ ^ q := by
      have h1 := (memLpSeq_iff_memℓp hq a).2 (by
        have h := inv_nat_succ_memℓp hp
        simpa only [q] using h)
      exact (memLpSeq_def _ _).1 h1
    rw [memL1Seq_def]
    have hmul := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      ((memLpSeq_def _ _).1 hx_lp) ha_sum).1
    exact hmul.congr fun n ↦ by rw [norm_mul, mul_comm]
  rw [heq, mem_d1Set_iff] at ha_alpha
  obtain ⟨M, hM⟩ := ha_alpha
  have ha_q_sum : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹) ^ q := by
    have h := (memLpSeq_def _ _).1 ((memLpSeq_iff_memℓp hq a).2 (inv_nat_succ_memℓp hp))
    refine h.congr fun k ↦ ?_
    dsimp only [a]
    rw [norm_inv, Complex.norm_natCast]
  let S : ℝ := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)⁻¹) ^ q
  have hS_pos : 0 < S := by
    have h1 : (1 : ℝ) ≤ S := by
      have h0 : (((0 + 1 : ℕ) : ℝ)⁻¹) ^ q = 1 := by norm_num
      rw [← h0]
      exact ha_q_sum.le_tsum 0 fun _ _ ↦ by positivity
    linarith
  have hM_nn : 0 ≤ M := by
    have h0 := (hM {0}).2
    have hnn : 0 ≤ ∑' k : ℕ, ‖∑ n ∈ ({0} : Finset ℕ), (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ q :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    exact hnn.trans h0
  have hbound (N : ℕ) : ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (M / S) ^ (1 / q) := by
    let K := Finset.range N
    have hKM := (hM K).2
    have hsum_eq :
        (∑' k : ℕ, ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ q) =
          (∑ n ∈ K, ((n + 1 : ℕ) : ℝ)⁻¹) ^ q * S := by
      have hterm (k : ℕ) :
          ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ q =
            (∑ n ∈ K, ((n + 1 : ℕ) : ℝ)⁻¹) ^ q * (((k + 1 : ℕ) : ℝ)⁻¹) ^ q := by
        rw [← Finset.mul_sum, norm_mul, norm_inv, Complex.norm_natCast]
        have hre : ‖∑ n ∈ K, a n‖ = ∑ n ∈ K, ((n + 1 : ℕ) : ℝ)⁻¹ := by
          have hs : ∑ n ∈ K, a n = ((∑ n ∈ K, ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
            simp [a, Complex.ofReal_sum]
          rw [hs, Complex.norm_real,
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        rw [hre, mul_comm,
          Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
      simp_rw [hterm]
      exact tsum_mul_left
    rw [hsum_eq] at hKM
    have hdiv : (∑ n ∈ K, ((n + 1 : ℕ) : ℝ)⁻¹) ^ q ≤ M / S :=
      (le_div_iff₀ hS_pos).2 hKM
    calc ∑ n ∈ K, ((n + 1 : ℕ) : ℝ)⁻¹
        = ((∑ n ∈ K, ((n + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
            mul_one_div_cancel (by linarith), Real.rpow_one]
      _ ≤ (M / S) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
            hdiv (by positivity)
  have hharm : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hbound
  have hharm0 : Summable fun n : ℕ ↦ (n : ℝ)⁻¹ :=
    (summable_nat_add_iff 1).1 (by simpa only [Nat.cast_add, Nat.cast_one] using hharm)
  exact Real.not_summable_natCast_inv hharm0

/-- Repaired Theorem 3.6 (`1 < p`): `a ∈ h_p^\alpha` if and only if
`∃ M, ∀ K : Finset ℕ, Summable (fun k ↦ ‖∑ n ∈ K.filter (· ≤ k), (k + 1)⁻¹ a_n‖^q) ∧ ∑' k, ... ≤ M`.
-/
theorem mem_alphaDual_pHahnSet_iff {p : ℝ} (hp : 1 < p) (a : ℕ → ℂ) :
    a ∈ alphaDual (pHahnSet p) ↔
      ∃ M : ℝ, ∀ K : Finset ℕ,
        Summable (fun k : ℕ ↦ ‖∑ n ∈ K.filter (· ≤ k), (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ dualConj p) ∧
        ∑' k : ℕ, ‖∑ n ∈ K.filter (· ≤ k), (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ dualConj p ≤ M := by
  have hp1 : 1 ≤ p := hp.le
  have hq : 1 < dualConj p := one_lt_dualConj hp
  have hpq : p.HolderConjugate (dualConj p) := holderConjugate_dualConj hp
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1
  let D : ℕ → ℕ → ℂ := fun n k ↦ if n ≤ k then (((k + 1 : ℕ) : ℂ)⁻¹) * a n else 0
  have hinv_sum {y : ℕ → ℂ} (hy : MemLpSeq p y) :
      Summable fun k : ℕ ↦ ‖y k‖ * ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have hq_sum : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹) ^ dualConj p := by
      have h1 := (memLpSeq_def _ _).1 ((memLpSeq_iff_memℓp hq _).2 (inv_nat_succ_memℓp hp))
      refine h1.congr fun k ↦ ?_
      rw [norm_inv, Complex.norm_natCast]
    exact (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
      (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity) ((memLpSeq_def _ _).1 hy) hq_sum).1
  have hD_sum {y : ℕ → ℂ} (hy : MemLpSeq p y) (n : ℕ) : Summable fun k ↦ D n k * y k := by
    refine Summable.of_norm ?_
    refine ((hinv_sum hy).mul_left ‖a n‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp only [D]
    split_ifs
    · rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      exact le_of_eq (by ring)
    · rw [zero_mul, norm_zero]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity))
  have hD_row (n : ℕ) : D n ∈ betaDual {y : ℕ → ℂ | MemLpSeq p y} := by
    rw [mem_betaDual_iff]
    intro y hy
    exact ((memL1Seq_def _).2 (hD_sum hy n).norm).memCSSeq
  have hD_eval {y : ℕ → ℂ} (hy : MemLpSeq p y) (n : ℕ) :
      matrixTransform D y n = a n * ∑' j : ℕ, y (n + j) / ((n + j + 1 : ℕ) : ℂ) := by
    have hsum_Dy := hD_sum hy n
    rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hsum_Dy,
      ← hsum_Dy.sum_add_tsum_nat_add n, Finset.sum_eq_zero (fun k hk ↦ ?_), zero_add,
      ← tsum_mul_left]
    · refine tsum_congr fun j ↦ ?_
      dsimp only [D]
      rw [ite_eq_left (Nat.le_add_left n j), add_comm j n]
      ring
    · have hkn : k < n := Finset.mem_range.1 hk
      dsimp only [D]
      rw [ite_eq_right (not_le.2 hkn), zero_mul]
  have hmc :
      a ∈ alphaDual (pHahnSet p) ↔ MemMatrixClass D {y | MemLpSeq p y} {z | MemL1Seq z} := by
    constructor
    · intro ha
      refine memMatrixClass_iff.2 ⟨hD_row, fun y hy ↦ ?_⟩
      let y_lp : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) := ⟨y, (memLpSeq_iff_memℓp hp y).1 hy⟩
      let xVec : PHahnSpace p hp1 := (PHahnSpace.toLpEquiv p hp1).symm y_lp
      have hx_mem : (xVec : ℕ → ℂ) ∈ pHahnSet p := (mem_pHahnSet_iff p _).2 xVec.memPHahn
      have hL1 := mem_alphaDual_iff.1 ha xVec hx_mem
      have hfn : matrixTransform D y = fun n ↦ a n * xVec n := funext fun n ↦ by
        rw [hD_eval hy n]
        congr 1
        exact (PHahnSpace.toLpEquiv_symm_apply p hp1 y_lp n).symm
      rw [Set.mem_ofPred_eq, hfn]
      exact hL1
    · intro hmc
      rw [mem_alphaDual_iff]
      intro x hx
      have hx' : MemPHahn p x := (mem_pHahnSet_iff p x).1 hx
      have hm_lp : MemLpSeq p (mTransform x) := ((memPHahn_def _ _).1 hx').2
      have hL1 := (memMatrixClass_iff.1 hmc).2 (mTransform x) hm_lp
      have hfn : matrixTransform D (mTransform x) = fun n ↦ a n * x n := funext fun n ↦ by
        rw [hD_eval hm_lp n, ← eq_tsum_div_of_memPHahn hp1 hx' n]
      rwa [Set.mem_ofPred_eq, hfn] at hL1
  rw [hmc, memMatrixClass_lp_l1_iff hp D]
  refine exists_congr fun M ↦ forall_congr' fun K ↦ ?_
  have hsum_eq (k : ℕ) :
      ∑ n ∈ K, D n k = ∑ n ∈ K.filter (· ≤ k), (((k + 1 : ℕ) : ℂ)⁻¹) * a n := by
    rw [Finset.sum_filter]
  simp_rw [hsum_eq]

/-! ### Section 2: Theorem 3.7 — $\beta$-Dual and $f$-Dual of $h_p$ ($1 < p$) -/

/-- Case-2 refutation of Theorem 3.7's claimed inclusion `d_3 ⊆ cs`:
the alternating sequence `(-1)^k` lies in `d_3 \ cs` for every `1 < p`. -/
theorem not_d3Set_subset_cs {p : ℝ} (hp : 1 < p) : ¬ (d3Set p ⊆ {x | MemCSSeq x}) := by
  intro hsub
  let a : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k
  have hq : 1 < dualConj p := one_lt_dualConj hp
  have ha_d3 : a ∈ d3Set p := by
    rw [mem_d3Set_iff]
    refine ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
    have hsum_range_le (m : ℕ) : ‖∑ j ∈ Finset.range m, (-1 : ℂ) ^ j‖ ≤ 1 := by
      have hid : ∑ j ∈ Finset.range m, (-1 : ℂ) ^ j = if Even m then 0 else 1 := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          rcases Nat.even_or_odd m with hm | hm
          · simp [hm, hm.neg_one_pow, show ¬ Even (m + 1) by simpa [Nat.even_add_one] using hm]
          · simp [Nat.not_even_iff_odd.mpr hm, hm.neg_one_pow,
              Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hm)]
      rw [hid]
      split_ifs <;> norm_num
    have hIcc_le (k : ℕ) : ‖∑ j ∈ Finset.Icc k n, a j‖ ≤ 1 := by
      by_cases hkn : k ≤ n
      · have hIco : Finset.Icc k n = Finset.Ico k (n + 1) := by ext j; simp
        rw [hIco, Finset.sum_Ico_eq_sum_range]
        have hmul : ∑ i ∈ Finset.range (n + 1 - k), a (k + i) =
            (-1 : ℂ) ^ k * ∑ i ∈ Finset.range (n + 1 - k), (-1 : ℂ) ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [a, pow_add]
        rw [hmul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hsum_range_le (n + 1 - k)
      · have h_empty : Finset.Icc k n = ∅ := Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_le hkn)
        rw [h_empty, Finset.sum_empty, norm_zero]
        exact zero_le_one
    have hterm_le (k : ℕ) : ‖∑ j ∈ Finset.Icc k n, a j‖ ^ dualConj p ≤ 1 := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) (hIcc_le k) (by linarith : 0 ≤ dualConj p)
      simpa only [Real.one_rpow] using h1
    have hsum_le : ∑ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.Icc k n, a j‖ ^ dualConj p ≤
        ((n + 1 : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.Icc k n, a j‖ ^ dualConj p
          ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = ((n + 1 : ℕ) : ℝ) := by simp
    have hinv_le : (((n + 1 : ℕ) : ℝ)⁻¹) ^ dualConj p ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hle1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      calc (((n + 1 : ℕ) : ℝ)⁻¹) ^ dualConj p
          ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hq.le
        _ = ((n + 1 : ℕ) : ℝ)⁻¹ := Real.rpow_one _
    calc (((n + 1 : ℕ) : ℝ)⁻¹) ^ dualConj p *
          ∑ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.Icc k n, a j‖ ^ dualConj p
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul hinv_le hsum_le
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
  have ha_cs : MemCSSeq a := hsub ha_d3
  have ha_c0 := tendsto_zero_iff_norm_tendsto_zero.1 ((memC0Seq_def _).1 ha_cs.memC0Seq)
  have hconst : (fun k : ℕ ↦ ‖a k‖) = fun _ ↦ (1 : ℝ) := funext fun k ↦ by simp [a]
  rw [hconst] at ha_c0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ha_c0)

/-- Characterization of the sequential (`f`-) dual of `PHahnSpace p hp` (`1 < p`):
`a ∈ h_p^f` if and only if `((k + 1)⁻¹ ∑_{j=0}^k a_j) ∈ ℓ_q` (`q = dualConj p`). -/
theorem mem_fDual_pHahnSpace_iff {p : ℝ} (hp : 1 < p) (a : ℕ → ℂ) :
    a ∈ fDual (PHahnSpace p hp.le) (PHahnSpace.unitVec p hp.le) ↔
      MemLpSeq (dualConj p)
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), a j) := by
  let q := dualConj p
  have hq : 1 < q := one_lt_dualConj hp
  have hpq : p.HolderConjugate q := holderConjugate_dualConj hp
  let p' : ℝ≥0∞ := ENNReal.ofReal p
  let q' : ℝ≥0∞ := ENNReal.ofReal q
  have : Fact (1 ≤ p') := fact_one_le_ofReal hp.le
  have : Fact (1 ≤ q') := fact_one_le_ofReal hq.le
  have hp_top : p' ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : p'.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hq_toReal : q'.toReal = q := ENNReal.toReal_ofReal (by linarith)
  have hpq' : p'.toReal.HolderConjugate q'.toReal := by rw [hp_toReal, hq_toReal]; exact hpq
  have : ENNReal.HolderConjugate q' p' := ENNReal.HolderConjugate.of_toReal hpq'.symm
  let c : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), a j
  constructor
  · intro ha
    obtain ⟨f, hf⟩ := (mem_fDual_iff _ a).1 ha
    let g : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) p') :=
      f.comp (PHahnSpace.toLpEquiv p hp.le).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let y : lp (fun _ : ℕ ↦ ℂ) q' := (lp.dualEquiv ℂ ℕ q' p' hp_top).symm g
    have hy_eq (k : ℕ) : y k = c k := by
      rw [lp.dualEquiv_symm_apply hp_top g k]
      change f ((PHahnSpace.toLpEquiv p hp.le).symm (lp.single p' k 1)) = c k
      rw [← toLpEquiv_bBasisVec p hp.le k, (PHahnSpace.toLpEquiv p hp.le).symm_apply_apply,
        bBasisVec_eq_smul_sum_unitVec hp.le k, map_smul, map_sum, smul_eq_mul]
      simp_rw [hf]
      rfl
    have hy_sum : Summable fun k : ℕ ↦ ‖y k‖ ^ q := by
      have h1 := (memℓp_gen_iff (by rw [hq_toReal]; linarith)).1 y.2
      rwa [hq_toReal] at h1
    rw [memLpSeq_def]
    exact hy_sum.congr fun k ↦ by rw [hy_eq k]
  · intro hc
    let y : lp (fun _ : ℕ ↦ ℂ) q' := ⟨c, (memLpSeq_iff_memℓp hq c).1 hc⟩
    let g : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) p') := lp.dualEquiv ℂ ℕ q' p' hp_top y
    let f : StrongDual ℂ (PHahnSpace p hp.le) :=
      g.comp (PHahnSpace.toLpEquiv p hp.le).toContinuousLinearEquiv.toContinuousLinearMap
    have hfb (k : ℕ) : f (bBasisVec p hp.le k) = c k := by
      have harg : (PHahnSpace.toLpEquiv p hp.le).toContinuousLinearEquiv.toContinuousLinearMap
          (bBasisVec p hp.le k) = PHahnSpace.toLpEquiv p hp.le (bBasisVec p hp.le k) := rfl
      rw [ContinuousLinearMap.comp_apply, harg, toLpEquiv_bBasisVec p hp.le k,
        lp.dualEquiv_apply_single hp_top y k 1, mul_one]
    refine (mem_fDual_iff _ a).2 ⟨f, fun k ↦ ?_⟩
    cases k with
    | zero =>
      have h0 : PHahnSpace.unitVec p hp.le 0 = bBasisVec p hp.le 0 := by
        rw [bBasisVec_eq_smul_sum_unitVec hp.le 0]
        simp
      rw [h0, hfb 0]
      simp [c]
    | succ k =>
      rw [unitVec_succ_eq_sub_bBasisVec hp.le k, map_sub, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, hfb (k + 1), hfb k]
      dsimp only [c]
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (k + 1))), one_mul,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)), one_mul,
        Finset.sum_range_succ, add_sub_cancel_left]

/-- Repaired Theorem 3.7 (`1 < p`): `a ∈ h_p^β` if and only if
`((k + 1)⁻¹ ∑_{j=0}^k a_j) ∈ ℓ_q` (`q = dualConj p`) and
`sup_n (n + 1)^(-1/p) |∑_{j=0}^n a_j| < ∞`. -/
theorem mem_betaDual_pHahnSet_iff {p : ℝ} (hp : 1 < p) (a : ℕ → ℂ) :
    a ∈ betaDual (pHahnSet p) ↔
      MemLpSeq (dualConj p)
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), a j) ∧
      BddAbove (Set.range fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ‖∑ j ∈ Finset.range (n + 1), a j‖) := by
  let q := dualConj p
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := one_lt_dualConj hp
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hpq : p.HolderConjugate q := holderConjugate_dualConj hp
  let c : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), a j
  constructor
  · intro ha
    have ha_gamma : a ∈ gammaDual (Set.range fun x : PHahnSpace p hp.le ↦
        fun k ↦ seqCoord ℂ ℕ k x) := by
      have hrg :
          (Set.range fun x : PHahnSpace p hp.le ↦ fun k ↦ seqCoord ℂ ℕ k x) = pHahnSet p := by
        rw [← PHahnSpace.range_toSeqLM p hp.le]
        exact congrArg Set.range
          (funext fun x ↦ funext fun k ↦ by
            rw [PHahnSpace.seqCoord_apply p hp.le, PHahnSpace.toSeqLM_apply])
      rw [hrg]
      exact betaDual_subset_gammaDual' _ ha
    have ha_f : a ∈ fDual (PHahnSpace p hp.le) (PHahnSpace.unitVec p hp.le) :=
      gammaDual_subset_fDual_of_isFrechetSequenceSpace (PHahnSpace.unitVec p hp.le)
        (fun i j ↦ by rw [PHahnSpace.seqCoord_apply p hp.le, PHahnSpace.unitVec_apply]) ha_gamma
    have hc_lp : MemLpSeq q c := (mem_fDual_pHahnSpace_iff hp a).1 ha_f
    refine ⟨hc_lp, ?_⟩
    let p' : ℝ≥0∞ := ENNReal.ofReal p
    let q' : ℝ≥0∞ := ENNReal.ofReal q
    have : Fact (1 ≤ p') := fact_one_le_ofReal hp.le
    have : Fact (1 ≤ q') := fact_one_le_ofReal hq.le
    have hp_toReal : p'.toReal = p := ENNReal.toReal_ofReal (by linarith)
    have hq_toReal : q'.toReal = q := ENNReal.toReal_ofReal (by linarith)
    have hpq' : p'.toReal.HolderConjugate q'.toReal := by rw [hp_toReal, hq_toReal]; exact hpq
    let eSymm := (PHahnSpace.toLpEquiv p hp.le).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have heSymm_apply (z : lp (fun _ : ℕ ↦ ℂ) p') :
        eSymm z = (PHahnSpace.toLpEquiv p hp.le).symm z := rfl
    let T : ℕ → StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) p') := fun N ↦
      (∑ k ∈ Finset.range (N + 1), a k) •
        (((PHahnSpace.isBKSpace p hp.le).coordCLM (N + 1)).comp eSymm)
    have hT_bdd (y : lp (fun _ : ℕ ↦ ℂ) p') : ∃ C : ℝ, ∀ N : ℕ, ‖T N y‖ ≤ C := by
      let x : PHahnSpace p hp.le := (PHahnSpace.toLpEquiv p hp.le).symm y
      have hx_mem : (x : ℕ → ℂ) ∈ pHahnSet p := (mem_pHahnSet_iff p _).2 x.memPHahn
      have hm_eq : mTransform x = y := funext fun j ↦ by
        have he := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) p' ↦ z j)
          ((PHahnSpace.toLpEquiv p hp.le).apply_symm_apply y)
        simpa only [PHahnSpace.toLpEquiv_apply] using he
      have hax_cs : MemCSSeq fun k ↦ a k * x k := mem_betaDual_iff.1 ha x hx_mem
      have hcy_sum : Summable fun j ↦ c j * y j := by
        let c_lp : lp (fun _ : ℕ ↦ ℂ) q' := ⟨c, (memLpSeq_iff_memℓp hq c).1 hc_lp⟩
        have h1 := lp.summable_mul hpq'.symm c_lp y
        exact (h1.congr fun j ↦ (norm_mul (c j) (y j)).symm).of_norm
      have hlim_sub :
          Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N + 1), a k * x k) -
              ∑ j ∈ Finset.range (N + 1), c j * y j) atTop
            (𝓝 (seriesLim (fun k ↦ a k * x k) - ∑' j, c j * y j)) :=
        hax_cs.tendsto_sum_seriesLim.sub
          (hcy_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      have hT_eq (N : ℕ) :
          T N y = (∑ k ∈ Finset.range (N + 1), a k * x k) -
            ∑ j ∈ Finset.range (N + 1), c j * y j := by
        have hval : T N y = (∑ k ∈ Finset.range (N + 1), a k) * x (N + 1) := by
          simp only [T, smul_apply, ContinuousLinearMap.comp_apply,
            heSymm_apply, IsBKSpace.coordCLM_apply, PHahnSpace.toSeqLM_apply, smul_eq_mul, x]
        rw [hval]
        have hab := abel_sum_mTransform a x N
        simp_rw [hm_eq] at hab
        linear_combination -hab
      have hT_tend : Tendsto (fun N ↦ T N y) atTop
          (𝓝 (seriesLim (fun k ↦ a k * x k) - ∑' j, c j * y j)) :=
        hlim_sub.congr fun N ↦ (hT_eq N).symm
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hT_tend)
      exact ⟨C, fun N ↦ hC (T N y) ⟨N, rfl⟩⟩
    obtain ⟨M, hM⟩ := banach_steinhaus hT_bdd
    let M' : ℝ := max M 0
    refine ⟨2 * M', Set.forall_mem_range.2 fun N ↦ ?_⟩
    let yN_seq : ℕ → ℂ := fun m ↦ if N + 1 ≤ m ∧ m < 2 * (N + 1) then 1 else 0
    have hyN_mem : Memℓp yN_seq p' := by
      rw [memℓp_gen_iff (by rw [hp_toReal]; exact hp0), hp_toReal]
      refine summable_of_ne_finset_zero (s := Finset.range (2 * (N + 1))) fun m hm ↦ ?_
      have hge : 2 * (N + 1) ≤ m := by rw [Finset.mem_range, not_lt] at hm; exact hm
      dsimp only [yN_seq]
      rw [ite_eq_right (fun h ↦ by omega), norm_zero, Real.zero_rpow hp0.ne']
    let yN : lp (fun _ : ℕ ↦ ℂ) p' := ⟨yN_seq, hyN_mem⟩
    have hyN_norm : ‖yN‖ = ((N + 1 : ℕ) : ℝ) ^ (1 / p) := by
      have hp_pos' : 0 < p'.toReal := by rw [hp_toReal]; exact hp0
      rw [lp.norm_eq_tsum_rpow hp_pos', hp_toReal]
      have hsum_eq : (∑' m : ℕ, ‖yN m‖ ^ p) = ((N + 1 : ℕ) : ℝ) := by
        have hfin : Summable fun m : ℕ ↦ ‖yN m‖ ^ p := by
          rw [← memLpSeq_def, memLpSeq_iff_memℓp hp]
          exact yN.2
        rw [← hfin.sum_add_tsum_nat_add (2 * (N + 1))]
        have htail : (∑' m : ℕ, ‖yN (m + 2 * (N + 1))‖ ^ p) = 0 := by
          have h0 : (fun m : ℕ ↦ ‖yN (m + 2 * (N + 1))‖ ^ p) = fun _ ↦ 0 := funext fun m ↦ by
            change ‖yN_seq (m + 2 * (N + 1))‖ ^ p = 0
            dsimp only [yN_seq]
            rw [ite_eq_right (fun h ↦ by omega), norm_zero, Real.zero_rpow hp0.ne']
          rw [h0, tsum_zero]
        rw [htail, add_zero]
        have hsplit : Finset.range (2 * (N + 1)) =
            Finset.range (N + 1) ∪ Finset.Ico (N + 1) (2 * (N + 1)) := by
          ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) (2 * (N + 1))) :=
          Finset.disjoint_left.2 fun m hm1 hm2 ↦ by
            rw [Finset.mem_range] at hm1
            rw [Finset.mem_Ico] at hm2
            omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : ∑ m ∈ Finset.range (N + 1), ‖yN m‖ ^ p = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have hlt : m < N + 1 := Finset.mem_range.1 hm
            change ‖yN_seq m‖ ^ p = 0
            dsimp only [yN_seq]
            rw [ite_eq_right (fun h ↦ by omega), norm_zero, Real.zero_rpow hp0.ne']
        rw [hzero, zero_add]
        have hones : ∑ m ∈ Finset.Ico (N + 1) (2 * (N + 1)), ‖yN m‖ ^ p =
            ∑ _m ∈ Finset.Ico (N + 1) (2 * (N + 1)), (1 : ℝ) :=
          Finset.sum_congr rfl fun m hm ↦ by
            obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.1 hm
            change ‖yN_seq m‖ ^ p = 1
            dsimp only [yN_seq]
            rw [ite_eq_left ⟨hm1, hm2⟩, norm_one, Real.one_rpow]
        rw [hones, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        congr 1
        omega
      rw [hsum_eq]
    have hxN_norm : (1 / 2 : ℝ) ≤ ‖((PHahnSpace.toLpEquiv p hp.le).symm yN) (N + 1)‖ := by
      rw [PHahnSpace.toLpEquiv_symm_apply]
      have htsum_eq :
          (∑' k : ℕ, (yN (N + 1 + k) / ((N + 1 + k + 1 : ℕ) : ℂ))) =
            ((∑ k ∈ Finset.range (N + 1), (((N + 1 + k + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) := by
        have hsum_d : Summable fun k : ℕ ↦ yN (N + 1 + k) / ((N + 1 + k + 1 : ℕ) : ℂ) := by
          refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk ↦ ?_
          have hge : N + 1 ≤ k := by rw [Finset.mem_range, not_lt] at hk; exact hk
          change yN_seq (N + 1 + k) / _ = 0
          dsimp only [yN_seq]
          rw [ite_eq_right (fun h ↦ by omega), zero_div]
        rw [← hsum_d.sum_add_tsum_nat_add (N + 1)]
        have htail : (∑' k : ℕ, yN (N + 1 + (k + (N + 1))) /
            ((N + 1 + (k + (N + 1)) + 1 : ℕ) : ℂ)) = 0 := by
          have h0 : (fun k : ℕ ↦ yN (N + 1 + (k + (N + 1))) /
              ((N + 1 + (k + (N + 1)) + 1 : ℕ) : ℂ)) = fun _ ↦ 0 := funext fun k ↦ by
            change yN_seq (N + 1 + (k + (N + 1))) / _ = 0
            dsimp only [yN_seq]
            rw [ite_eq_right (fun h ↦ by omega), zero_div]
          rw [h0, tsum_zero]
        rw [htail, add_zero, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < N + 1 := Finset.mem_range.1 hk
        change yN_seq (N + 1 + k) / ((N + 1 + k + 1 : ℕ) : ℂ) = _
        dsimp only [yN_seq]
        rw [ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, one_div]
        push_cast
        rfl
      rw [htsum_eq, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      have hterm_ge (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
          (((2 * (N + 1) : ℕ) : ℝ)⁻¹) ≤ ((N + 1 + k + 1 : ℕ) : ℝ)⁻¹ := by
        have hlt : k < N + 1 := Finset.mem_range.1 hk
        exact inv_anti₀ (by positivity)
          (by exact_mod_cast (by omega : N + 1 + k + 1 ≤ 2 * (N + 1)))
      calc (1 / 2 : ℝ)
          = ∑ _k ∈ Finset.range (N + 1), (((2 * (N + 1) : ℕ) : ℝ)⁻¹) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
            have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
            field_simp
        _ ≤ ∑ k ∈ Finset.range (N + 1), ((N + 1 + k + 1 : ℕ) : ℝ)⁻¹ :=
            Finset.sum_le_sum hterm_ge
    have hTN_apply :
        ‖T N yN‖ = ‖∑ k ∈ Finset.range (N + 1), a k‖ *
          ‖((PHahnSpace.toLpEquiv p hp.le).symm yN) (N + 1)‖ := by
      have hval : T N yN = (∑ k ∈ Finset.range (N + 1), a k) *
          ((PHahnSpace.toLpEquiv p hp.le).symm yN) (N + 1) := by
        simp only [T, smul_apply, ContinuousLinearMap.comp_apply,
          heSymm_apply, IsBKSpace.coordCLM_apply, PHahnSpace.toSeqLM_apply, smul_eq_mul]
      rw [hval, norm_mul]
    have hlow : (1 / 2 : ℝ) * ‖∑ k ∈ Finset.range (N + 1), a k‖ ≤ ‖T N yN‖ := by
      rw [hTN_apply, mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hxN_norm (norm_nonneg _)
    have hhigh : ‖T N yN‖ ≤ M' * ((N + 1 : ℕ) : ℝ) ^ (1 / p) := by
      calc ‖T N yN‖ ≤ ‖T N‖ * ‖yN‖ := (T N).le_opNorm yN
        _ ≤ M' * ‖yN‖ := mul_le_mul_of_nonneg_right ((hM N).trans (le_max_left M 0)) (norm_nonneg _)
        _ = M' * ((N + 1 : ℕ) : ℝ) ^ (1 / p) := by rw [hyN_norm]
    have hpow_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hcancel : ((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((N + 1 : ℕ) : ℝ) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add hpow_pos, neg_add_cancel, Real.rpow_zero]
    calc ((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ‖∑ j ∈ Finset.range (N + 1), a j‖
        = 2 * (((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) *
            ((1 / 2 : ℝ) * ‖∑ j ∈ Finset.range (N + 1), a j‖)) := by
          ring
      _ ≤ 2 * (((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) * (M' * ((N + 1 : ℕ) : ℝ) ^ (1 / p))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlow.trans hhigh)
            (Real.rpow_nonneg hpow_pos.le _)) zero_le_two
      _ = 2 * M' * (((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((N + 1 : ℕ) : ℝ) ^ (1 / p)) := by ring
      _ = 2 * M' := by rw [hcancel, mul_one]
  · rintro ⟨hc_lp, M, hM⟩
    rw [mem_betaDual_iff]
    intro x hx
    have hx' : MemPHahn p x := (mem_pHahnSet_iff p x).1 hx
    have hm_lp : MemLpSeq p (mTransform x) := ((memPHahn_def _ _).1 hx').2
    have hm_sum : Summable fun j : ℕ ↦ ‖mTransform x j‖ ^ p := (memLpSeq_def _ _).1 hm_lp
    have hc_sum : Summable fun j : ℕ ↦ ‖c j‖ ^ q := (memLpSeq_def _ _).1 hc_lp
    have hcy_sum : Summable fun j : ℕ ↦ c j * mTransform x j := by
      have hmul := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq.symm
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hc_sum hm_sum).1
      exact (hmul.congr fun j ↦ (norm_mul (c j) (mTransform x j)).symm).of_norm
    have hM_nn : 0 ≤ M := by
      have h0 : 0 ≤ ((0 + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ‖∑ j ∈ Finset.range (0 + 1), a j‖ := by
        positivity
      exact h0.trans (hM ⟨0, rfl⟩)
    have hS_bound (N : ℕ) :
        ‖∑ j ∈ Finset.range (N + 1), a j‖ ≤ M * ((N + 1 : ℕ) : ℝ) ^ (1 / p) := by
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h0 := hM ⟨N, rfl⟩
      calc ‖∑ j ∈ Finset.range (N + 1), a j‖
          = ((N + 1 : ℕ) : ℝ) ^ (1 / p) *
              (((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ‖∑ j ∈ Finset.range (N + 1), a j‖) := by
            rw [← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ ((N + 1 : ℕ) : ℝ) ^ (1 / p) * M :=
            mul_le_mul_of_nonneg_left h0 (Real.rpow_nonneg hpos.le _)
        _ = M * ((N + 1 : ℕ) : ℝ) ^ (1 / p) := mul_comm _ _
    have htail_inv_bound (N : ℕ) :
        Summable (fun k : ℕ ↦ (((N + 1 + k + 1 : ℕ) : ℝ)⁻¹) ^ q) ∧
          ∑' k : ℕ, (((N + 1 + k + 1 : ℕ) : ℝ)⁻¹) ^ q ≤
            ((N + 1 : ℕ) : ℝ) ^ (1 - q) / (q - 1) := by
      have hstep (m : ℕ) (hm : 1 ≤ m) :
          (((m + 1 : ℕ) : ℝ)⁻¹) ^ q ≤
            (((m : ℝ) ^ (1 - q) - ((m + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1)) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        have hc : ContinuousOn (fun t : ℝ ↦ t ^ (1 - q)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
          fun t ht ↦ (Real.continuousAt_rpow_const t (1 - q)
            (Or.inl (lt_of_lt_of_le hm_pos ht.1).ne')).continuousWithinAt
        have hd : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ ↦ t ^ (1 - q)) ((1 - q) * t ^ (1 - q - 1)) t :=
          fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm_pos ht.1.le).ne')
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - q))
          (fun t ↦ (1 - q) * t ^ (1 - q - 1)) hlt hc hd
        have hsub1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        rw [hsub1, div_one, show 1 - q - 1 = -q by ring] at hξ_eq
        have hξ_le : ((m + 1 : ℕ) : ℝ) ^ (-q) ≤ ξ ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (lt_trans hm_pos hξ_mem.1) hξ_mem.2.le (by linarith)
        have hinv_eq : (((m + 1 : ℕ) : ℝ)⁻¹) ^ q = ((m + 1 : ℕ) : ℝ) ^ (-q) := by
          rw [Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
        have hdiff_eq : (m : ℝ) ^ (1 - q) - ((m + 1 : ℕ) : ℝ) ^ (1 - q) = (q - 1) * ξ ^ (-q) := by
          linarith
        rw [hinv_eq, hdiff_eq, mul_div_cancel_left₀ _ hq1.ne']
        exact hξ_le
      have hrange (R : ℕ) :
          ∑ k ∈ Finset.range R, (((N + 1 + k + 1 : ℕ) : ℝ)⁻¹) ^ q ≤
            ((N + 1 : ℕ) : ℝ) ^ (1 - q) / (q - 1) := by
        calc ∑ k ∈ Finset.range R, (((N + 1 + k + 1 : ℕ) : ℝ)⁻¹) ^ q
            ≤ ∑ k ∈ Finset.range R,
                ((((N + 1 + k : ℕ) : ℝ) ^ (1 - q) - ((N + 1 + k + 1 : ℕ) : ℝ) ^ (1 - q)) /
                  (q - 1)) :=
              Finset.sum_le_sum fun k _ ↦ hstep (N + 1 + k) (by omega)
          _ = (∑ k ∈ Finset.range R,
                (((N + 1 + k : ℕ) : ℝ) ^ (1 - q) - ((N + 1 + k + 1 : ℕ) : ℝ) ^ (1 - q))) /
                (q - 1) := by rw [Finset.sum_div]
          _ = (((N + 1 : ℕ) : ℝ) ^ (1 - q) - ((N + 1 + R : ℕ) : ℝ) ^ (1 - q)) / (q - 1) := by
              congr 1
              have htele : ∀ R : ℕ, ∑ k ∈ Finset.range R,
                  (((N + 1 + k : ℕ) : ℝ) ^ (1 - q) - ((N + 1 + k + 1 : ℕ) : ℝ) ^ (1 - q)) =
                  ((N + 1 : ℕ) : ℝ) ^ (1 - q) - ((N + 1 + R : ℕ) : ℝ) ^ (1 - q) := by
                intro R'
                induction R' with
                | zero => simp
                | succ R' ih =>
                  rw [Finset.sum_range_succ, ih]
                  have heq1 : N + 1 + (R' + 1) = N + 1 + R' + 1 := by omega
                  rw [heq1]
                  ring
              exact htele R
          _ ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - q) / (q - 1) := by
              refine div_le_div_of_nonneg_right ?_ hq1.le
              linarith [Real.rpow_nonneg (Nat.cast_nonneg (N + 1 + R)) (1 - q)]
      refine ⟨summable_of_sum_range_le (fun _ ↦ by positivity) hrange,
        Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hrange⟩
    have hrem : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range (N + 1), a j) * x (N + 1))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let C : ℝ := M * (q - 1) ^ (-(1 / q))
      have htail_lim :
          Tendsto (fun N : ℕ ↦ C * (∑' k : ℕ, ‖mTransform x (N + 1 + k)‖ ^ p) ^ (1 / p))
            atTop (𝓝 0) := by
        have hsum_tail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖mTransform x (N + 1 + k)‖ ^ p)
            atTop (𝓝 0) := by
          have h0 := (tendsto_sum_nat_add fun k ↦ ‖mTransform x k‖ ^ p).comp
            (tendsto_add_atTop_nat 1)
          exact h0.congr fun N ↦ tsum_congr fun k ↦ by rw [add_comm k (N + 1)]
        have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
          Real.continuousAt_rpow_const 0 (1 / p) (Or.inr (by positivity))
        have hrpow_lim :
            Tendsto (fun N : ℕ ↦ (∑' k : ℕ, ‖mTransform x (N + 1 + k)‖ ^ p) ^ (1 / p))
              atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)] using
            (hcont.tendsto.comp hsum_tail)
        simpa only [mul_zero] using hrpow_lim.const_mul C
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htail_lim
      have htail_m : Summable fun k : ℕ ↦ ‖mTransform x (N + 1 + k)‖ ^ p :=
        ((summable_nat_add_iff (N + 1)).2 hm_sum).congr fun k ↦ by rw [add_comm]
      have hho := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
        (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity) htail_m (htail_inv_bound N).1
      have hdiv_sum :
          Summable fun k : ℕ ↦ ‖mTransform x (N + 1 + k) / ((N + 1 + k + 1 : ℕ) : ℂ)‖ :=
        hho.1.congr fun k ↦ by rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
      have hx_le : ‖x (N + 1)‖ ≤
          (∑' k : ℕ, ‖mTransform x (N + 1 + k)‖ ^ p) ^ (1 / p) *
            (∑' k : ℕ, (((N + 1 + k + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q) := by
        rw [eq_tsum_div_of_memPHahn hp.le hx' (N + 1)]
        calc ‖∑' k : ℕ, mTransform x (N + 1 + k) / ((N + 1 + k + 1 : ℕ) : ℂ)‖
            ≤ ∑' k : ℕ, ‖mTransform x (N + 1 + k) / ((N + 1 + k + 1 : ℕ) : ℂ)‖ :=
              norm_tsum_le_tsum_norm hdiv_sum
          _ = ∑' k : ℕ, ‖mTransform x (N + 1 + k)‖ * ((N + 1 + k + 1 : ℕ) : ℝ)⁻¹ :=
              tsum_congr fun k ↦ by rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          _ ≤ _ := hho.2
      have hq_rpow :
          (∑' k : ℕ, (((N + 1 + k + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q) ≤
            (q - 1) ^ (-(1 / q)) * ((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) := by
        have hposN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        have hexp : (1 - q) * (1 / q) = -(1 / p) := by
          have hinv := hpq.inv_add_inv_eq_one
          have hp_ne : p ≠ 0 := hp0.ne'
          have hq_ne : q ≠ 0 := hq0.ne'
          linarith [show (1 - q) * (1 / q) = q⁻¹ - 1 by field_simp,
            show -(1 / p) = -p⁻¹ by ring]
        calc (∑' k : ℕ, (((N + 1 + k + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q)
            ≤ (((N + 1 : ℕ) : ℝ) ^ (1 - q) / (q - 1)) ^ (1 / q) :=
              Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity)
                (htail_inv_bound N).2 (by positivity)
          _ = (((N + 1 : ℕ) : ℝ) ^ (1 - q)) ^ (1 / q) * ((q - 1)⁻¹) ^ (1 / q) := by
              rw [div_eq_mul_inv]
              exact Real.mul_rpow (Real.rpow_nonneg hposN.le _) (by positivity)
          _ = ((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) * (q - 1) ^ (-(1 / q)) := by
              rw [← Real.rpow_mul hposN.le, hexp, Real.inv_rpow hq1.le, Real.rpow_neg hq1.le]
          _ = (q - 1) ^ (-(1 / q)) * ((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) := mul_comm _ _
      have hposN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hcancel : ((N + 1 : ℕ) : ℝ) ^ (1 / p) * ((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) = 1 := by
        rw [← Real.rpow_add hposN, add_neg_cancel, Real.rpow_zero]
      rw [norm_mul]
      calc ‖∑ j ∈ Finset.range (N + 1), a j‖ * ‖x (N + 1)‖
          ≤ (M * ((N + 1 : ℕ) : ℝ) ^ (1 / p)) *
              ((∑' k : ℕ, ‖mTransform x (N + 1 + k)‖ ^ p) ^ (1 / p) *
                ((q - 1) ^ (-(1 / q)) * ((N + 1 : ℕ) : ℝ) ^ (-(1 / p)))) := by
            refine mul_le_mul (hS_bound N) (hx_le.trans (mul_le_mul_of_nonneg_left hq_rpow
              (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)))
              (norm_nonneg _) (by positivity)
        _ = C * (∑' k : ℕ, ‖mTransform x (N + 1 + k)‖ ^ p) ^ (1 / p) *
              (((N + 1 : ℕ) : ℝ) ^ (1 / p) * ((N + 1 : ℕ) : ℝ) ^ (-(1 / p))) := by
            dsimp only [C]; ring
        _ = C * (∑' k : ℕ, ‖mTransform x (N + 1 + k)‖ ^ p) ^ (1 / p) := by
            rw [hcancel, mul_one]
    have hmain : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), c j * mTransform x j)
        atTop (𝓝 (∑' j, c j * mTransform x j)) :=
      hcy_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [memCSSeq_def]
    refine ⟨∑' j, c j * mTransform x j, ?_⟩
    have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), a k * x k) =
        fun N : ℕ ↦ (∑ j ∈ Finset.range (N + 1), c j * mTransform x j) +
          (∑ k ∈ Finset.range (N + 1), a k) * x (N + 1) :=
      funext fun N ↦ abel_sum_mTransform a x N
    rw [heq]
    simpa only [add_zero] using hmain.add hrem

/-- Case-2 refutation of Theorem 3.7 (`[h_p]^\beta = d_3` for `1 < p`):
`a_j = (j + 1)^(-1/q)` belongs to `d_3 \ h_p^\beta`. -/
theorem betaDual_pHahnSet_ne_d3Set {p : ℝ} (hp : 1 < p) : betaDual (pHahnSet p) ≠ d3Set p := by
  intro heq
  let q := dualConj p
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := one_lt_dualConj hp
  have hq0 : 0 < q := by linarith
  have hpq : p.HolderConjugate q := holderConjugate_dualConj hp
  let a : ℕ → ℂ := fun j ↦ (((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) : ℝ)
  have ha_d3 : a ∈ d3Set p := by
    rw [mem_d3Set_iff]
    refine ⟨p ^ q, Set.forall_mem_range.2 fun n ↦ ?_⟩
    have hstep (j : ℕ) :
        ((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) ≤
          p * (((j + 1 : ℕ) : ℝ) ^ (1 / p) - (j : ℝ) ^ (1 / p)) := by
      have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
      have hc : ContinuousOn (fun t : ℝ ↦ t ^ (1 / p)) (Set.Icc (j : ℝ) ((j + 1 : ℕ) : ℝ)) :=
        fun t _ ↦ (Real.continuousAt_rpow_const t (1 / p)
          (Or.inr (by positivity))).continuousWithinAt
      have hd : ∀ t ∈ Set.Ioo (j : ℝ) ((j + 1 : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ ↦ t ^ (1 / p)) ((1 / p) * t ^ (1 / p - 1)) t :=
        fun t ht ↦ Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg j) ht.1).ne')
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / p))
        (fun t ↦ (1 / p) * t ^ (1 / p - 1)) hlt hc hd
      have hsub1 : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
      have hexp : 1 / p - 1 = -(1 / q) := by
        have hinv := hpq.inv_add_inv_eq_one
        linarith [show 1 / p = p⁻¹ by ring, show 1 / q = q⁻¹ by ring]
      rw [hsub1, div_one, hexp] at hξ_eq
      have hξ_pos : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg j) hξ_mem.1
      have hξ_le : ((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) ≤ ξ ^ (-(1 / q)) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos hξ_mem.2.le
          (by linarith [show (0 : ℝ) < 1 / q by positivity])
      have hp_eq : p * (((j + 1 : ℕ) : ℝ) ^ (1 / p) - (j : ℝ) ^ (1 / p)) = ξ ^ (-(1 / q)) := by
        rw [← hξ_eq, ← mul_assoc, mul_one_div_cancel hp0.ne', one_mul]
      rw [hp_eq]
      exact hξ_le
    have hIcc_le (k : ℕ) : ‖∑ j ∈ Finset.Icc k n, a j‖ ≤ p * ((n + 1 : ℕ) : ℝ) ^ (1 / p) := by
      have hs : ∑ j ∈ Finset.Icc k n, a j =
          ((∑ j ∈ Finset.Icc k n, ((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) : ℝ) : ℂ) := by
        simp [a, Complex.ofReal_sum]
      rw [hs, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      by_cases hkn : k ≤ n
      · calc ∑ j ∈ Finset.Icc k n, ((j + 1 : ℕ) : ℝ) ^ (-(1 / q))
            ≤ ∑ j ∈ Finset.Icc k n,
                (p * (((j + 1 : ℕ) : ℝ) ^ (1 / p) - (j : ℝ) ^ (1 / p))) :=
              Finset.sum_le_sum fun j _ ↦ hstep j
          _ = p * ∑ j ∈ Finset.Icc k n, (((j + 1 : ℕ) : ℝ) ^ (1 / p) - (j : ℝ) ^ (1 / p)) := by
              rw [Finset.mul_sum]
          _ = p * (((n + 1 : ℕ) : ℝ) ^ (1 / p) - (k : ℝ) ^ (1 / p)) := by
              congr 1
              have hIco : Finset.Icc k n = Finset.Ico k (n + 1) := by ext j; simp
              rw [hIco, Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le hkn),
                Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) ^ (1 / p)),
                Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) ^ (1 / p))]
              simp
          _ ≤ p * ((n + 1 : ℕ) : ℝ) ^ (1 / p) := by
              refine mul_le_mul_of_nonneg_left ?_ hp0.le
              linarith [Real.rpow_nonneg (Nat.cast_nonneg k) (1 / p)]
      · have hempty : Finset.Icc k n = ∅ := Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_le hkn)
        rw [hempty, Finset.sum_empty]
        positivity
    have hterm_le (k : ℕ) :
        ‖∑ j ∈ Finset.Icc k n, a j‖ ^ q ≤ p ^ q * ((n + 1 : ℕ) : ℝ) ^ (q / p) := by
      calc ‖∑ j ∈ Finset.Icc k n, a j‖ ^ q
          ≤ (p * ((n + 1 : ℕ) : ℝ) ^ (1 / p)) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) (hIcc_le k) hq0.le
        _ = p ^ q * (((n + 1 : ℕ) : ℝ) ^ (1 / p)) ^ q :=
            Real.mul_rpow hp0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = p ^ q * ((n + 1 : ℕ) : ℝ) ^ (q / p) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]
    have hsum_le :
        ∑ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.Icc k n, a j‖ ^ q ≤
          p ^ q * ((n + 1 : ℕ) : ℝ) ^ q := by
      have hposN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hexp : (1 : ℝ) + q / p = q := by
        have hinv := hpq.inv_add_inv_eq_one
        have hp_ne : p ≠ 0 := hp0.ne'
        have hq_ne : q ≠ 0 := hq0.ne'
        calc (1 : ℝ) + q / p = q * (q⁻¹ + p⁻¹) := by field_simp
          _ = q * 1 := by rw [add_comm, hinv]
          _ = q := mul_one q
      calc ∑ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.Icc k n, a j‖ ^ q
          ≤ ∑ _k ∈ Finset.range (n + 1), (p ^ q * ((n + 1 : ℕ) : ℝ) ^ (q / p)) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = ((n + 1 : ℕ) : ℝ) * (p ^ q * ((n + 1 : ℕ) : ℝ) ^ (q / p)) := by simp
        _ = p ^ q * (((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (q / p)) := by
            rw [Real.rpow_one]; ring
        _ = p ^ q * ((n + 1 : ℕ) : ℝ) ^ q := by
            rw [← Real.rpow_add hposN, hexp]
    have hinv_eq : (((n + 1 : ℕ) : ℝ)⁻¹) ^ q * ((n + 1 : ℕ) : ℝ) ^ q = 1 := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)), Real.one_rpow]
    calc (((n + 1 : ℕ) : ℝ)⁻¹) ^ q * ∑ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.Icc k n, a j‖ ^ q
        ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ q * (p ^ q * ((n + 1 : ℕ) : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = p ^ q * ((((n + 1 : ℕ) : ℝ)⁻¹) ^ q * ((n + 1 : ℕ) : ℝ) ^ q) := by ring
      _ = p ^ q := by rw [hinv_eq, mul_one]
  rw [← heq, mem_betaDual_pHahnSet_iff hp] at ha_d3
  have hc_sum :
      Summable fun k : ℕ ↦ ‖((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), a j‖ ^ q :=
    (memLpSeq_def _ _).1 ha_d3.1
  have hharm : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    refine hc_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hposk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hterm_ge (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        ((k + 1 : ℕ) : ℝ) ^ (-(1 / q)) ≤ ((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) := by
      have hjk : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hjk
        (by linarith [show (0 : ℝ) < 1 / q by positivity])
    have hsum_ge :
        ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / q)) ≤
          ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) := by
      calc ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / q))
          = ∑ _j ∈ Finset.range (k + 1), ((k + 1 : ℕ) : ℝ) ^ (-(1 / q)) := by simp
        _ ≤ ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) :=
            Finset.sum_le_sum hterm_ge
    have hnorm_eq :
        ‖((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), a j‖ =
          ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) := by
      have hs : ∑ j ∈ Finset.range (k + 1), a j =
          ((∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) : ℝ) : ℂ) := by
        simp [a, Complex.ofReal_sum]
      rw [norm_mul, norm_inv, Complex.norm_natCast, hs, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hlow : ((k + 1 : ℕ) : ℝ) ^ (-(1 / q)) ≤
        ‖((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), a j‖ := by
      rw [hnorm_eq]
      calc ((k + 1 : ℕ) : ℝ) ^ (-(1 / q))
          = ((k + 1 : ℕ) : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / q))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hposk.ne', one_mul]
        _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) ^ (-(1 / q)) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    calc ((k + 1 : ℕ) : ℝ)⁻¹
        = ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ = (((k + 1 : ℕ) : ℝ) ^ (-(1 / q))) ^ q := by
          rw [← Real.rpow_mul hposk.le]
          congr 1
          field_simp
      _ ≤ ‖((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), a j‖ ^ q :=
          Real.rpow_le_rpow (Real.rpow_nonneg hposk.le _) hlow hq0.le
  have hharm0 : Summable fun k : ℕ ↦ (k : ℝ)⁻¹ :=
    (summable_nat_add_iff 1).1 (by simpa only [Nat.cast_add, Nat.cast_one] using hharm)
  exact Real.not_summable_natCast_inv hharm0

/-! ### Section 3: Corollary 3.9 — $f$-Dual and $\gamma$-Dual of $h_p$ -/

/-- Case-2 refutation of Corollary 3.9(i) (`[h_p]^\beta = [h_p]^f` for `1 < p`):
`h_p^\beta ≠ h_p^f`. -/
theorem betaDual_pHahnSet_ne_fDual {p : ℝ} (hp : 1 < p) :
    betaDual (pHahnSet p) ≠ fDual (PHahnSpace p hp.le) (PHahnSpace.unitVec p hp.le) := by
  intro heq
  let q := dualConj p
  have hq : 1 < q := one_lt_dualConj hp
  have hpq : p.HolderConjugate q := holderConjugate_dualConj hp
  let c : ℕ → ℂ := fun k ↦
    if k = 2 ^ Nat.log2 k then (((2 : ℝ) ^ (-(Nat.log2 k : ℝ) / (2 * q)) : ℝ) : ℂ) else 0
  let a : ℕ → ℂ := fun
    | 0 => c 0
    | k + 1 => ((k + 2 : ℕ) : ℂ) * c (k + 1) - ((k + 1 : ℕ) : ℂ) * c k
  have hsum_a (k : ℕ) : ∑ j ∈ Finset.range (k + 1), a j = ((k + 1 : ℕ) : ℂ) * c k := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change ((k + 1 : ℕ) : ℂ) * c k +
        (((k + 2 : ℕ) : ℂ) * c (k + 1) - ((k + 1 : ℕ) : ℂ) * c k) = ((k + 2 : ℕ) : ℂ) * c (k + 1)
      ring
  have hc_eq (k : ℕ) : ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), a j = c k := by
    rw [hsum_a k, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)), one_mul]
  have ha_f : a ∈ fDual (PHahnSpace p hp.le) (PHahnSpace.unitVec p hp.le) := by
    rw [mem_fDual_pHahnSpace_iff hp]
    simp_rw [hc_eq]
    rw [memLpSeq_def]
    let r : ℝ := (2 : ℝ) ^ (-(1 / (2 : ℝ)))
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      dsimp only [r]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hgeom : Summable fun m : ℕ ↦ r ^ m := summable_geometric_of_lt_one hr0 hr1
    have hinj : Function.Injective (fun m : ℕ ↦ 2 ^ m) := fun x y hxy ↦ by
      have h := congrArg Nat.log2 hxy
      rwa [Nat.log2_two_pow, Nat.log2_two_pow] at h
    have hsupp : ∀ k, k ∉ Set.range (fun m : ℕ ↦ 2 ^ m) → ‖c k‖ ^ q = 0 := by
      intro k hk
      dsimp only [c]
      rw [ite_eq_right (fun heq2 ↦ hk ⟨Nat.log2 k, heq2.symm⟩), norm_zero,
        Real.zero_rpow (by linarith)]
    refine (hinj.summable_iff hsupp).1 ?_
    refine hgeom.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun m ↦ ?_
    dsimp only [Function.comp_apply, c]
    rw [Nat.log2_two_pow, ite_eq_left rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (by norm_num)]
    have hexp : -(m : ℝ) / (2 * q) * q = -(1 / (2 : ℝ)) * (m : ℝ) := by
      have hq_ne : q ≠ 0 := by linarith
      field_simp
    rw [hexp, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [← heq, mem_betaDual_pHahnSet_iff hp] at ha_f
  obtain ⟨M, hM⟩ := ha_f.2
  let s : ℝ := (2 : ℝ) ^ (1 / (2 * q))
  have hs1 : 1 < s := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt hs1).eventually_gt_atTop M |>.exists
  have hleM : s ^ m ≤ M := by
    have h_at := hM ⟨2 ^ m, rfl⟩
    dsimp only at h_at
    rw [hsum_a (2 ^ m)] at h_at
    have hc2m : c (2 ^ m) = (((2 : ℝ) ^ (-(m : ℝ) / (2 * q)) : ℝ) : ℂ) := by
      dsimp only [c]
      rw [Nat.log2_two_pow, ite_eq_left rfl]
    rw [hc2m, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h_at
    have hpos2 : (0 : ℝ) < ((2 ^ m + 1 : ℕ) : ℝ) := by positivity
    have hpow_ge : (2 : ℝ) ^ ((m : ℝ) / q) ≤ ((2 ^ m + 1 : ℕ) : ℝ) ^ (1 / q) := by
      have h2m_le : (2 : ℝ) ^ (m : ℝ) ≤ ((2 ^ m + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast Nat.le_succ (2 ^ m)
      calc (2 : ℝ) ^ ((m : ℝ) / q)
          = ((2 : ℝ) ^ (m : ℝ)) ^ (1 / q) := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div]
        _ ≤ ((2 ^ m + 1 : ℕ) : ℝ) ^ (1 / q) :=
            Real.rpow_le_rpow (by positivity) h2m_le (by positivity)
    have hexp1 : -(1 / p) + 1 = 1 / q := by
      have hinv := hpq.inv_add_inv_eq_one
      linarith [show 1 / p = p⁻¹ by ring, show 1 / q = q⁻¹ by ring]
    have hmul_eq : ((2 ^ m + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((2 ^ m + 1 : ℕ) : ℝ) =
        ((2 ^ m + 1 : ℕ) : ℝ) ^ (1 / q) := by
      calc ((2 ^ m + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((2 ^ m + 1 : ℕ) : ℝ)
          = ((2 ^ m + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((2 ^ m + 1 : ℕ) : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = ((2 ^ m + 1 : ℕ) : ℝ) ^ (-(1 / p) + 1) := (Real.rpow_add hpos2 _ _).symm
        _ = ((2 ^ m + 1 : ℕ) : ℝ) ^ (1 / q) := by rw [hexp1]
    have hs_eq : s ^ m = (2 : ℝ) ^ ((m : ℝ) / q) * (2 : ℝ) ^ (-(m : ℝ) / (2 * q)) := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    calc s ^ m
        = (2 : ℝ) ^ ((m : ℝ) / q) * (2 : ℝ) ^ (-(m : ℝ) / (2 * q)) := hs_eq
      _ ≤ ((2 ^ m + 1 : ℕ) : ℝ) ^ (1 / q) * (2 : ℝ) ^ (-(m : ℝ) / (2 * q)) :=
          mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      _ = ((2 ^ m + 1 : ℕ) : ℝ) ^ (-(1 / p)) *
            (((2 ^ m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (2 * q))) := by
          rw [← mul_assoc, hmul_eq]
      _ ≤ M := h_at
  linarith

/-- Corollary 3.9(i) at `p = 1`: `[h]^\beta = [h]^f` since `h` has the $AK$-property. -/
theorem betaDual_pHahnSet_one_eq_fDual :
    betaDual (pHahnSet 1) = fDual (PHahnSpace 1 le_rfl) (PHahnSpace.unitVec 1 le_rfl) := by
  have h := betaDual_eq_fDual_of_ak (PHahnSpace.unitVec 1 le_rfl)
    (fun i j ↦ by rw [PHahnSpace.seqCoord_apply 1 le_rfl, PHahnSpace.unitVec_apply])
    (fun x ↦ by
      have ht := isAKSpace_pHahnSpace_one.tendsto_section x (PHahnSpace.unitVec 1 le_rfl)
        (PHahnSpace.toSeqLM_unitVec 1 le_rfl)
      refine ht.congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PHahnSpace.seqCoord_apply 1 le_rfl, PHahnSpace.toSeqLM_apply])
  have hrg :
      (Set.range fun x : PHahnSpace 1 le_rfl ↦ fun k ↦ seqCoord ℂ ℕ k x) = pHahnSet 1 := by
    rw [← PHahnSpace.range_toSeqLM 1 le_rfl]
    exact congrArg Set.range
      (funext fun x ↦ funext fun k ↦ by
        rw [PHahnSpace.seqCoord_apply 1 le_rfl, PHahnSpace.toSeqLM_apply])
  rwa [hrg] at h

/-- Corollary 3.9(ii): `[h_p]^\beta = [h_p]^\gamma` for all `1 \le p`, since `h_p` has the
$AD$-property (`isADSpace_pHahnSpace`). -/
theorem betaDual_pHahnSet_eq_gammaDual (p : ℝ) (hp : 1 ≤ p) :
    betaDual (pHahnSet p) = gammaDual (pHahnSet p) := by
  have had : IsADSpace (fun (x : PHahnSpace p hp) k ↦ seqCoord ℂ ℕ k x) := by
    have hfn : (fun (x : PHahnSpace p hp) k ↦ seqCoord ℂ ℕ k x) = PHahnSpace.toSeqLM p hp :=
      funext fun x ↦ funext fun k ↦ by
        rw [PHahnSpace.seqCoord_apply p hp, PHahnSpace.toSeqLM_apply]
    rw [hfn]
    exact isADSpace_pHahnSpace p hp
  have h := betaDual_eq_gammaDual_of_ad had
  have hrg : (Set.range fun x : PHahnSpace p hp ↦ fun k ↦ seqCoord ℂ ℕ k x) = pHahnSet p := by
    rw [← PHahnSpace.range_toSeqLM p hp]
    exact congrArg Set.range
      (funext fun x ↦ funext fun k ↦ by
        rw [PHahnSpace.seqCoord_apply p hp, PHahnSpace.toSeqLM_apply])
  rwa [hrg] at h

/-! ### Section 4: Corollary 3.11 — $h_p$ is Neither Monotone, Solid, nor Perfect -/

/-- Corollary 3.11(i): `h_p` is not a monotone sequence space for any `1 \le p`. -/
theorem not_isMonotoneSeqSpace_pHahnSet {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsMonotoneSeqSpace (pHahnSet p) := by
  intro hmono
  have hp0 : 0 < p := by linarith
  let α : ℝ := 3 / (2 * p)
  have hα_pos : 0 < α := by positivity
  let x : ℕ → ℂ := fun n ↦ (((n + 1 : ℕ) : ℝ) ^ (-α) : ℝ)
  have hx_mem : x ∈ pHahnSet p := by
    rw [mem_pHahnSet_iff, memPHahn_def]
    refine ⟨?_, ?_⟩
    · rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
      have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have hrpow : Tendsto (fun t : ℝ ↦ t ^ (-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hα_pos
      refine (hrpow.comp hnat).congr fun n ↦ ?_
      simp only [Function.comp_apply, x, Complex.norm_real]
      exact (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)).symm
    · rw [memLpSeq_def]
      have hexp : (1 : ℝ) < 3 / 2 := by norm_num
      have hps : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hexp)
        refine h.congr fun n ↦ ?_
        rw [Real.rpow_neg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
      refine (hps.mul_left (α ^ p)).of_nonneg_of_le
        (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun n ↦ ?_
      let a : ℝ := ((n + 1 : ℕ) : ℝ)
      let b : ℝ := ((n + 2 : ℕ) : ℝ)
      have ha_pos : 0 < a := by positivity
      have hab : a < b := by dsimp [a, b]; exact_mod_cast Nat.lt_succ_self (n + 1)
      have hba1 : b - a = 1 := by dsimp [a, b]; push_cast; ring
      have hc : ContinuousOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc a b) := fun t ht ↦
        (Real.continuousAt_rpow_const t (-α)
          (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt
      have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * t ^ (-α - 1)) t :=
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha_pos ht.1.le).ne')
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α))
        (fun t ↦ -α * t ^ (-α - 1)) hab hc hd
      have hdiff_eq : a ^ (-α) - b ^ (-α) = α * c ^ (-α - 1) := by
        rw [hba1, div_one] at hc_eq
        linarith
      have hc_le : c ^ (-α - 1) ≤ a ^ (-α - 1) :=
        Real.rpow_le_rpow_of_nonpos ha_pos hc_mem.1.le (by linarith)
      have hnorm_m : ‖mTransform x n‖ ≤ α * a ^ (-α) := by
        rw [norm_mTransform_apply, forwardDiff_apply, show x n = ((a ^ (-α) : ℝ) : ℂ) from rfl,
          show x (n + 1) = ((b ^ (-α) : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by
            rw [hdiff_eq]
            exact mul_nonneg hα_pos.le (Real.rpow_nonneg (lt_trans ha_pos hc_mem.1).le _)),
          hdiff_eq]
        calc a * (α * c ^ (-α - 1))
            ≤ a * (α * a ^ (-α - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_le hα_pos.le) ha_pos.le
          _ = α * (a ^ (1 : ℝ) * a ^ (-α - 1)) := by rw [Real.rpow_one]; ring
          _ = α * a ^ (-α) := by
              rw [← Real.rpow_add ha_pos]
              ring_nf
      calc ‖mTransform x n‖ ^ p
          ≤ (α * a ^ (-α)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hnorm_m hp0.le
        _ = α ^ p * (a ^ (-α)) ^ p := Real.mul_rpow hα_pos.le (Real.rpow_nonneg ha_pos.le _)
        _ = α ^ p * a ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_mul ha_pos.le]
            congr 2
            dsimp [α]
            field_simp
  let s : Set ℕ := {n : ℕ | Even n}
  have hy_mem_raw := (isMonotoneSeqSpace_iff (pHahnSet p)).1 hmono x hx_mem s
  let y : ℕ → ℂ := fun k ↦ by classical exact if k ∈ s then x k else 0
  have hy_mem : y ∈ pHahnSet p := by
    convert hy_mem_raw using 1
    ext k
    by_cases hk : k ∈ s <;> simp [y, hk]
  have hy_sum : Summable fun n : ℕ ↦ ‖mTransform y n‖ ^ p :=
    (memLpSeq_def _ _).1 ((memPHahn_def _ _).1 ((mem_pHahnSet_iff p y).1 hy_mem)).2
  have heven_sum : Summable fun m : ℕ ↦ ‖mTransform y (2 * m)‖ ^ p :=
    hy_sum.comp_injective fun m n hmn ↦ by omega
  have hharm : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ := by
    refine (heven_sum.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have heven : 2 * m ∈ s := by simp [s]
    have hodd : 2 * m + 1 ∉ s := by simp [s]
    have hy_val : mTransform y (2 * m) = ((2 * m + 1 : ℕ) : ℂ) * x (2 * m) := by
      classical
      rw [mTransform_apply]
      dsimp only [y]
      rw [ite_eq_left heven, ite_eq_right hodd, sub_zero]
    have hnorm_val : ‖mTransform y (2 * m)‖ ^ p = ((2 * m + 1 : ℕ) : ℝ) ^ (p - 3 / 2) := by
      have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      rw [hy_val, norm_mul, Complex.norm_natCast,
        show ‖x (2 * m)‖ = ((2 * m + 1 : ℕ) : ℝ) ^ (-α) from by
          dsimp only [x]
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)],
        Real.mul_rpow hpos.le (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
      have hexp : (-α) * p = -(3 / 2 : ℝ) := by dsimp [α]; field_simp
      rw [hexp, ← Real.rpow_add hpos, sub_eq_add_neg]
    have hinv_le : ((2 * m + 1 : ℕ) : ℝ)⁻¹ ≤ ((2 * m + 1 : ℕ) : ℝ) ^ (p - 3 / 2) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos (2 * m)) (by linarith)
    have hhalf : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 2 * ((2 * m + 1 : ℕ) : ℝ)⁻¹ := by
      have hpos1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      have hle2 : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * (m + 1))
      calc ((m + 1 : ℕ) : ℝ)⁻¹
          = 2 * (2 * ((m + 1 : ℕ) : ℝ))⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
        _ ≤ 2 * ((2 * m + 1 : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hpos1 hle2) zero_le_two
    rw [hnorm_val]
    exact hhalf.trans (mul_le_mul_of_nonneg_left hinv_le zero_le_two)
  have hharm0 : Summable fun m : ℕ ↦ (m : ℝ)⁻¹ :=
    (summable_nat_add_iff 1).1 (by simpa only [Nat.cast_add, Nat.cast_one] using hharm)
  exact Real.not_summable_natCast_inv hharm0

/-- Corollary 3.11(ii): `h_p` is not a solid (normal) sequence space for any `1 \le p`. -/
theorem not_isSolidSeqSpace_pHahnSet {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsSolidSeqSpace (pHahnSet p) :=
  fun h ↦ not_isMonotoneSeqSpace_pHahnSet hp (isMonotone_of_isSolid h)

/-- Corollary 3.11(iii): `h_p` is not a perfect sequence space for any `1 \le p`. -/
theorem not_isPerfectSeqSpace_pHahnSet {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsPerfectSeqSpace (pHahnSet p) :=
  fun h ↦ not_isSolidSeqSpace_pHahnSet hp (isSolid_of_isPerfect h)

end Papers.arxiv_1401_2475
