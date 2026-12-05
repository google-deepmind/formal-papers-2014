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
public import PaperLib.Analysis.SequenceSpace.DiscreteHardy
public import Mathlib.Analysis.InnerProductSpace.OfNorm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Classical Hahn Space, Discrete Hardy Inequality, Basis, and Inclusion Theorems (§2)

Formalization of Section 2 of Murat Kirişci, *"$p$-Hahn Sequence Space"* (`arXiv:1401.2475`),
including both sound theorems and Case-2 refutations of the three inaccurate assertions in §2.

## Main declarations

* `hahnSpace_completeSpace`, `pHahnSet_one_subset_l1_inter_intC0`,
  `pHahnSet_one_ssubset_l1_inter_intC0`, `betaDual_pHahnSet_one_eq_sigmaInfty`: Lemma 2.1.
* `tsum_tail_div_rpow_le_hardy`: tail discrete Hardy inequality via duality.
* `pHahnSet_eq_lp_inter_intBVp`, `pHahnSet_ne_lp_inter_intBV0p`: Theorem 2.2 and Case-2
  refutation of $h_p = \ell_p \cap \int bv_0^p$.
* `isBKSpace_pHahnSpace`, `isAKSpace_pHahnSpace_one`, `not_isAKSpace_pHahnSpace`: Theorem 2.3
  and Case-2 refutation of the $AK$-property for $1 < p$.
* `bBasisSchauderBasis`, `isMetricBasis_bBasisVec`, `pHahnSpace_hasSum_bBasisVec`,
  `pHahnSpace_expansion_unique`, `isADSpace_pHahnSpace`: Theorem 2.5 and Corollary 2.4.
* `pHahnSpace_two_innerProductSpace`, `pHahnSpace_two_completeSpace`,
  `pHahnSpace_not_parallelogram`, `isEmpty_innerProductSpace_of_ne_two`,
  `not_innerProductSpaceable_of_ne_two`: Theorem 2.6.
* `pHahnSet_ssubset_lInfty`, `not_pHahnSet_incomparable_lInfty`,
  `harmonicPartialSum_not_mem_pHahnSet`: Theorem 2.7 and Case-2 refutation.
* `pHahnSet_subset_of_le`, `pHahnSet_ssubset_of_lt`: Theorem 2.8.
-/

public section

namespace Papers.arxiv_1401_2475

open Filter Set Topology
open scoped ENNReal BigOperators
open SequenceSpace

/-! ### Section 1: Lemma 2.1 — Classical Hahn Space $h$ -/

/-- The classical Hahn space `h = PHahnSpace 1 le_rfl` is a Banach space. -/
theorem hahnSpace_completeSpace : CompleteSpace (PHahnSpace 1 le_rfl) := inferInstance

private lemma summable_norm_forwardDiff_of_memPHahn_one {x : ℕ → ℂ} (hx : MemPHahn 1 x) :
    Summable fun m : ℕ ↦ ‖forwardDiff x m‖ := by
  have hx1 := (memPHahn_def _ _).1 hx
  have hsum : Summable fun m : ℕ ↦ ‖mTransform x m‖ :=
    (memL1Seq_def _).1 ((memLpSeq_one_iff_memL1Seq _).1 hx1.2)
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_mTransform_apply, forwardDiff_apply]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos m)

private lemma eq_tsum_forwardDiff_of_memPHahn_one {x : ℕ → ℂ} (hx : MemPHahn 1 x) (n : ℕ) :
    x n = ∑' k, forwardDiff x (n + k) := by
  have hx1 := (memPHahn_def _ _).1 hx
  have hsum : Summable fun k ↦ forwardDiff x (n + k) :=
    ((summable_nat_add_iff n).2 (summable_norm_forwardDiff_of_memPHahn_one hx).of_norm).congr
      fun k ↦ by rw [add_comm]
  have ht : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, forwardDiff x (n + k)) atTop (𝓝 (x n)) := by
    simp_rw [sum_forwardDiff_add_eq_sub]
    have hx0 : Tendsto (fun N ↦ x (n + N)) atTop (𝓝 0) :=
      ((memC0Seq_def _).1 hx1.1).comp
        (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N hN ↦ le_trans hN (Nat.le_add_left N n)⟩)
    simpa only [sub_zero] using (tendsto_const_nhds (x := x n)).sub hx0
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ht).symm

/-- Lemma 2.1(ii): `h ⊆ ℓ₁ ∩ ∫ c₀`. -/
theorem pHahnSet_one_subset_l1_inter_intC0 :
    pHahnSet 1 ⊆ {x | MemL1Seq x} ∩ intSpace {x | MemC0Seq x} := by
  intro x hx
  have hx' : MemPHahn 1 x := (mem_pHahnSet_iff 1 x).1 hx
  have hsum_m : Summable fun m : ℕ ↦ ‖mTransform x m‖ :=
    (memL1Seq_def _).1 ((memLpSeq_one_iff_memL1Seq _).1 ((memPHahn_def _ _).1 hx').2)
  have hsum_diff : Summable fun m : ℕ ↦ ‖forwardDiff x m‖ :=
    summable_norm_forwardDiff_of_memPHahn_one hx'
  have hsum_diff_shift (n : ℕ) : Summable fun k ↦ ‖forwardDiff x (n + k)‖ :=
    ((summable_nat_add_iff n).2 hsum_diff).congr fun k ↦ by rw [add_comm]
  refine ⟨(memL1Seq_def _).2 ?_, ?_⟩
  · refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := ∑' m, ‖mTransform x m‖)
      fun N ↦ ?_
    let g : ℕ → ℕ → ℝ := fun n m ↦ if n ≤ m then ‖forwardDiff x m‖ else 0
    have hg_sum (n : ℕ) : Summable (g n) :=
      hsum_diff.of_nonneg_of_le (fun m ↦ by dsimp [g]; split_ifs <;> positivity)
        fun m ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; exact norm_nonneg _]
    have hx_le (n : ℕ) : ‖x n‖ ≤ ∑' m, g n m := by
      have h1 : ‖x n‖ ≤ ∑' k, ‖forwardDiff x (n + k)‖ := by
        rw [eq_tsum_forwardDiff_of_memPHahn_one hx' n]
        exact norm_tsum_le_tsum_norm (hsum_diff_shift n)
      refine h1.trans_eq ?_
      rw [← (hg_sum n).sum_add_tsum_nat_add n, Finset.sum_eq_zero, zero_add]
      · refine tsum_congr fun k ↦ ?_
        dsimp [g]
        rw [ite_eq_left (Nat.le_add_left n k), add_comm k n]
      · intro m hm
        have hmn : m < n := Finset.mem_range.1 hm
        dsimp [g]
        exact ite_eq_right (not_le.2 hmn)
    calc ∑ n ∈ Finset.range N, ‖x n‖
        ≤ ∑ n ∈ Finset.range N, ∑' m, g n m := Finset.sum_le_sum fun n _ ↦ hx_le n
      _ = ∑' m, ∑ n ∈ Finset.range N, g n m := (Summable.tsum_finsetSum fun n _ ↦ hg_sum n).symm
      _ ≤ ∑' m, ‖mTransform x m‖ := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_)
            (summable_sum fun n _ ↦ hg_sum n) hsum_m
          have hcard : (∑ n ∈ Finset.range N, if n ≤ m then (1 : ℝ) else 0) ≤
              ((m + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_boole]
            have hsub : ((Finset.range N).filter fun n ↦ n ≤ m) ⊆ Finset.range (m + 1) :=
              fun n hn ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hn).2)
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range (m + 1)).le
          have hmul : (∑ n ∈ Finset.range N, g n m) =
              (∑ n ∈ Finset.range N, if n ≤ m then (1 : ℝ) else 0) * ‖forwardDiff x m‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp [g]
            split_ifs <;> ring
          rw [hmul, norm_mTransform_apply, forwardDiff_apply]
          exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
  · rw [mem_intSpace_iff, Set.mem_ofPred_eq, memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ ↦ ∑' k, ‖mTransform x (n + k)‖) atTop (𝓝 0) :=
      (tendsto_sum_nat_add fun m ↦ ‖mTransform x m‖).congr fun n ↦
        tsum_congr fun k ↦ by rw [add_comm]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    rw [norm_mul, Complex.norm_natCast, eq_tsum_forwardDiff_of_memPHahn_one hx' n]
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsum_diff_shift n))
      (Nat.cast_nonneg _)).trans ?_
    rw [← tsum_mul_left]
    refine (hsum_diff_shift n |>.mul_left _).tsum_le_tsum (fun k ↦ ?_) ?_
    · rw [norm_mTransform_apply, forwardDiff_apply]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.le_add_right n k))
        (norm_nonneg _)
    · exact ((summable_nat_add_iff n).2 hsum_m).congr fun k ↦ by rw [add_comm]

private noncomputable def strictHahnOneWitness (n : ℕ) : ℂ :=
  if n = 2 ^ Nat.log2 n ∧ 2 ≤ n then
    ((((Nat.log2 n + 1 : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (-(Nat.log2 n : ℤ))) : ℝ)
  else 0

private lemma strictHahnOneWitness_pow (m : ℕ) (hm : 1 ≤ m) :
    strictHahnOneWitness (2 ^ m) =
      ((((m + 1 : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (-(m : ℤ))) : ℝ) := by
  have hlog : Nat.log2 (2 ^ m) = m := Nat.log2_two_pow
  have hge : 2 ≤ 2 ^ m :=
    (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) hm)
  rw [strictHahnOneWitness, hlog, ite_eq_left_iff]
  intro hnot
  exact (hnot ⟨rfl, hge⟩).elim

private lemma strictHahnOneWitness_pow_succ (m : ℕ) (hm : 1 ≤ m) :
    strictHahnOneWitness (2 ^ m + 1) = 0 := by
  rw [strictHahnOneWitness, ite_eq_right_iff]
  rintro ⟨heq, _⟩
  have h2m : 2 ≤ 2 ^ m :=
    (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) hm)
  rcases le_or_gt (Nat.log2 (2 ^ m + 1)) m with hle | hgt
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle
    omega
  · have hlt : m + 1 ≤ Nat.log2 (2 ^ m + 1) := hgt
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt
    rw [pow_succ] at this
    omega

/-- Lemma 2.1(ii) strictness: `h ⊂ ℓ₁ ∩ ∫ c₀`. -/
theorem pHahnSet_one_ssubset_l1_inter_intC0 :
    pHahnSet 1 ⊂ {x | MemL1Seq x} ∩ intSpace {x | MemC0Seq x} := by
  refine ssubset_iff_subset_ne.2 ⟨pHahnSet_one_subset_l1_inter_intC0, fun heq ↦ ?_⟩
  have hx_l1 : MemL1Seq strictHahnOneWitness := by
    rw [memL1Seq_def]
    have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hinj : Function.Injective (fun m : ℕ ↦ 2 ^ (m + 1)) := fun a b hab ↦ by
      have ha : Nat.log2 (2 ^ (a + 1)) = Nat.log2 (2 ^ (b + 1)) := congrArg Nat.log2 hab
      rw [Nat.log2_two_pow, Nat.log2_two_pow] at ha
      exact Nat.succ.inj ha
    have hsupp : ∀ n, n ∉ Set.range (fun m : ℕ ↦ 2 ^ (m + 1)) →
        ‖strictHahnOneWitness n‖ = 0 := by
      intro n hn
      rw [norm_eq_zero, strictHahnOneWitness, ite_eq_right_iff]
      rintro ⟨hpow, hn2⟩
      have hlog_pos : 1 ≤ Nat.log2 n := by
        by_contra h0
        have hlt : Nat.log2 n = 0 := by omega
        rw [hlt, pow_zero] at hpow
        omega
      refine (hn ⟨Nat.log2 n - 1, ?_⟩).elim
      change 2 ^ (Nat.log2 n - 1 + 1) = n
      rw [Nat.sub_add_cancel hlog_pos]
      exact hpow.symm
    refine (hinj.summable_iff hsupp).1 ?_
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [strictHahnOneWitness_pow (m + 1) (Nat.succ_pos m), Complex.norm_real, Real.norm_of_nonneg
      (by positivity)]
    have hinv : (((m + 1 + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      exact_mod_cast (by omega : 1 ≤ m + 1 + 1)
    have hpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) ^ m := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
    calc (((m + 1 + 1 : ℕ) : ℝ)⁻¹) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))
        ≤ 1 * (1 / 2 : ℝ) ^ m :=
          mul_le_mul hinv hpow (by positivity) zero_le_one
      _ = (1 / 2 : ℝ) ^ m := one_mul _
  have hx_int : strictHahnOneWitness ∈ intSpace {x | MemC0Seq x} := by
    rw [mem_intSpace_iff, Set.mem_ofPred_eq, memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
    have hlog_tend : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((Nat.log2 n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hnat : Tendsto Nat.log2 atTop atTop :=
        tendsto_atTop_atTop.2 fun k ↦ ⟨2 ^ k, fun n hn ↦ by
          exact_mod_cast (Nat.le_log2 (Nat.lt_of_lt_of_le (by positivity) hn).ne').2 hn⟩
      have hreal : Tendsto (fun n ↦ ((Nat.log2 n + 1 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hnat).atTop_add tendsto_const_nhds |>.congr fun n ↦ by
          push_cast; rfl
      simpa using tendsto_const_nhds.div_atTop hreal
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlog_tend
    rw [norm_mul, Complex.norm_natCast, strictHahnOneWitness]
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hn_eq : ((n + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (Nat.log2 n) := by
        have hle : n + 1 ≤ 2 * 2 ^ Nat.log2 n := by
          have : 1 ≤ 2 ^ Nat.log2 n := Nat.one_le_two_pow
          omega
        exact_mod_cast hle
      have hcancel : (2 : ℝ) ^ (Nat.log2 n) * (2 : ℝ) ^ (-(Nat.log2 n : ℤ)) = 1 := by
        rw [← zpow_natCast (2 : ℝ) (Nat.log2 n), ← zpow_add₀ (by norm_num), add_neg_cancel,
          zpow_zero]
      calc ((n + 1 : ℕ) : ℝ) * ((((Nat.log2 n + 1 : ℕ) : ℝ)⁻¹) *
            (2 : ℝ) ^ (-(Nat.log2 n : ℤ)))
          ≤ (2 * (2 : ℝ) ^ (Nat.log2 n)) * ((((Nat.log2 n + 1 : ℕ) : ℝ)⁻¹) *
            (2 : ℝ) ^ (-(Nat.log2 n : ℤ))) :=
            mul_le_mul_of_nonneg_right hn_eq (by positivity)
        _ = (2 : ℝ) / ((Nat.log2 n + 1 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (Nat.log2 n) * (2 : ℝ) ^ (-(Nat.log2 n : ℤ))) := by ring
        _ = (2 : ℝ) / ((Nat.log2 n + 1 : ℕ) : ℝ) := by rw [hcancel, mul_one]
    · simp only [norm_zero, mul_zero]
      positivity
  have hx_mem : strictHahnOneWitness ∈ pHahnSet 1 := by
    rw [heq]
    exact ⟨hx_l1, hx_int⟩
  have hsum_m : Summable fun m : ℕ ↦ ‖mTransform strictHahnOneWitness m‖ :=
    (memL1Seq_def _).1 ((memLpSeq_one_iff_memL1Seq _).1
      ((memPHahn_def _ _).1 ((mem_pHahnSet_iff 1 _).1 hx_mem)).2)
  have hsum_sub : Summable fun m : ℕ ↦ ‖mTransform strictHahnOneWitness (2 ^ (m + 1))‖ :=
    hsum_m.comp_injective fun a b hab ↦ by
      have ha : Nat.log2 (2 ^ (a + 1)) = Nat.log2 (2 ^ (b + 1)) := congrArg Nat.log2 hab
      rw [Nat.log2_two_pow, Nat.log2_two_pow] at ha
      exact Nat.succ.inj ha
  have hharm : Summable fun m : ℕ ↦ (((m + 2 : ℕ) : ℝ)⁻¹) := by
    refine hsum_sub.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rw [norm_mTransform_apply, forwardDiff_apply,
      strictHahnOneWitness_pow (m + 1) (Nat.succ_pos m),
      strictHahnOneWitness_pow_succ (m + 1) (Nat.succ_pos m), sub_zero,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle1 : (2 : ℝ) ^ (m + 1) ≤ ((2 ^ (m + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    have hcancel : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_natCast (2 : ℝ) (m + 1), ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    calc (((m + 2 : ℕ) : ℝ)⁻¹)
        = (((m + 1 + 1 : ℕ) : ℝ)⁻¹) * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) := by
          rw [hcancel, mul_one]
      _ = (2 : ℝ) ^ (m + 1) * ((((m + 1 + 1 : ℕ) : ℝ)⁻¹) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) := by
          ring
      _ ≤ ((2 ^ (m + 1) + 1 : ℕ) : ℝ) *
          ((((m + 1 + 1 : ℕ) : ℝ)⁻¹) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_right hle1 (by positivity)
  have hharm0 : Summable fun m : ℕ ↦ (m : ℝ)⁻¹ :=
    (summable_nat_add_iff 2).1 (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hharm)
  exact Real.not_summable_natCast_inv hharm0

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

/-- Lemma 2.1(iii): the $\beta$-dual of $h$ equals $\sigma_\infty$. -/
theorem betaDual_pHahnSet_one_eq_sigmaInfty : betaDual (pHahnSet 1) = sigmaInfty := by
  ext a
  constructor
  · intro ha
    rw [← PHahnSpace.range_toSeqLM 1 le_rfl] at ha
    let f : StrongDual ℂ (PHahnSpace 1 le_rfl) :=
      betaDualCLM (PHahnSpace.isBKSpace 1 le_rfl) ha
    rw [mem_sigmaInfty_iff]
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hnorm_b : ‖bBasisVec 1 le_rfl n‖ = 1 := by
      rw [PHahnSpace.norm_def]
      simp only [Real.rpow_one, one_div, inv_one]
      have hcoe : (⇑(bBasisVec 1 le_rfl n) : ℕ → ℂ) = bBasis n :=
        funext fun k ↦ bBasisVec_apply 1 le_rfl n k
      rw [hcoe, mTransform_bBasis, tsum_eq_single n]
      · simp [unitSeq_self]
      · intro k hk
        simp [unitSeq_ne hk]
    have hfb : f (bBasisVec 1 le_rfl n) =
        (((n + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (n + 1), a k := by
      rw [betaDualCLM_apply]
      simp_rw [PHahnSpace.toSeqLM_apply, bBasisVec_apply]
      rw [seriesLim_of_eventually_zero (N := n) (fun k hk ↦ by
        rw [bBasis_apply_of_gt hk, mul_zero])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [bBasis_apply_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), mul_comm]
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), a k‖
        = ‖f (bBasisVec 1 le_rfl n)‖ := by
          rw [hfb, norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ ‖f‖ * ‖bBasisVec 1 le_rfl n‖ := f.le_opNorm _
      _ = ‖f‖ := by rw [hnorm_b, mul_one]
  · rw [betaDual_def]
    intro ha x hx
    rw [mem_sigmaInfty_iff] at ha
    obtain ⟨M, hM⟩ := ha
    have hM_nn : 0 ≤ M := by
      have h0 : (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (0 + 1), a k‖ := by
        positivity
      exact h0.trans (hM ⟨0, rfl⟩)
    have hbound (j : ℕ) : ((j + 1 : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (j + 1), a k‖ ≤ M :=
      hM ⟨j, rfl⟩
    have hx' : MemPHahn 1 x := (mem_pHahnSet_iff 1 x).1 hx
    have hsum_m : Summable fun j : ℕ ↦ ‖mTransform x j‖ :=
      (memL1Seq_def _).1 ((memLpSeq_one_iff_memL1Seq _).1 ((memPHahn_def _ _).1 hx').2)
    have hsum_term : Summable fun j : ℕ ↦
        ((((j + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (j + 1), a k) * mTransform x j := by
      refine Summable.of_norm_bounded (hsum_m.mul_left M) fun j ↦ ?_
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (hbound j) (norm_nonneg _)
    have hx_int : x ∈ intSpace {y | MemC0Seq y} := pHahnSet_one_subset_l1_inter_intC0 hx |>.2
    have hx_c0 : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ) * x j) atTop (𝓝 0) :=
      (memC0Seq_def _).1 ((mem_intSpace_iff _ _).1 hx_int)
    have hrem : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N + 1), a k) * x (N + 1))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_lim : Tendsto (fun N : ℕ ↦ M * ‖((N + 1 + 1 : ℕ) : ℂ) * x (N + 1)‖)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ ‖((N + 1 + 1 : ℕ) : ℂ) * x (N + 1)‖) atTop (𝓝 0) :=
          (tendsto_zero_iff_norm_tendsto_zero.1 hx_c0).comp (tendsto_add_atTop_nat 1)
        simpa only [mul_zero] using h1.const_mul M
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hnorm_lim
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hS : ‖∑ k ∈ Finset.range (N + 1), a k‖ ≤ M * ((N + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [← inv_mul_le_iff₀' hpos]
        exact hbound N
      have hN12 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      calc ‖∑ k ∈ Finset.range (N + 1), a k‖ * ‖x (N + 1)‖
          ≤ (M * ((N + 1 : ℕ) : ℝ)) * ‖x (N + 1)‖ :=
            mul_le_mul_of_nonneg_right hS (norm_nonneg _)
        _ ≤ (M * ((N + 1 + 1 : ℕ) : ℝ)) * ‖x (N + 1)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN12 hM_nn) (norm_nonneg _)
        _ = M * (((N + 1 + 1 : ℕ) : ℝ) * ‖x (N + 1)‖) := by ring
    have hmain : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1),
        ((((j + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (j + 1), a k) * mTransform x j)
        atTop (𝓝 (∑' j, ((((j + 1 : ℕ) : ℂ)⁻¹) *
          ∑ k ∈ Finset.range (j + 1), a k) * mTransform x j)) :=
      hsum_term.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [memCSSeq_def]
    refine ⟨∑' j, ((((j + 1 : ℕ) : ℂ)⁻¹) *
      ∑ k ∈ Finset.range (j + 1), a k) * mTransform x j, ?_⟩
    have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), a k * x k) =
        fun N : ℕ ↦ (∑ j ∈ Finset.range (N + 1),
          ((((j + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (j + 1), a k) * mTransform x j) +
          (∑ k ∈ Finset.range (N + 1), a k) * x (N + 1) :=
      funext fun N ↦ abel_sum_mTransform a x N
    rw [heq]
    simpa only [add_zero] using hmain.add hrem

/-! ### Section 2: Tail Discrete Hardy Inequality via Duality -/

/-- Dual (adjoint) discrete Hardy inequality for tail averages: if `1 < p`, `y ≥ 0`, and
`y ∈ ℓ_p`, then `(∑' j, y (n + j) / (n + j + 1))` belongs to `ℓ_p` with norm bounded by
`p * ‖y‖_{ℓ_p}`. Proved by duality via `SequenceSpace.sum_div_rpow_le_hardy` at the conjugate
exponent `q = dualConj p`. -/
theorem tsum_tail_div_rpow_le_hardy {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ}
    (hy_nonneg : ∀ k, 0 ≤ y k) (hy_sum : Summable fun k ↦ (y k) ^ p) :
    Summable (fun n ↦ (∑' j, y (n + j) / ((n + j + 1 : ℕ) : ℝ)) ^ p) ∧
      ∑' n, (∑' j, y (n + j) / ((n + j + 1 : ℕ) : ℝ)) ^ p ≤ p ^ p * ∑' k, (y k) ^ p := by
  let q := dualConj p
  have hpq : p.HolderConjugate q := holderConjugate_dualConj hp
  have hq : 1 < q := one_lt_dualConj hp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq_div : q / (q - 1) = p := by
    change dualConj p / (dualConj p - 1) = p
    rw [dualConj_def]
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hpm1_mul_q : (p - 1) * q = p := by
    change (p - 1) * dualConj p = p
    rw [dualConj_def]
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp
  have hinv_sum : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹) ^ q := by
    have hps : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-q) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hq)
      refine this.congr fun k ↦ ?_
      rw [Real.rpow_neg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
    refine hps.congr fun k ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.inv_rpow (Nat.cast_nonneg _)]
  have hsum_div : Summable fun k : ℕ ↦ y k / ((k + 1 : ℕ) : ℝ) := by
    have hmul := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hy_nonneg
      (fun _ ↦ by positivity) hy_sum hinv_sum).1
    exact hmul.congr fun k ↦ by rw [div_eq_mul_inv]
  let T : ℕ → ℝ := fun n ↦ ∑' j, y (n + j) / ((n + j + 1 : ℕ) : ℝ)
  have hT_nn (n : ℕ) : 0 ≤ T n :=
    tsum_nonneg fun j ↦ div_nonneg (hy_nonneg _) (Nat.cast_nonneg _)
  have hbound_range (N : ℕ) :
      ∑ n ∈ Finset.range N, (T n) ^ p ≤ p ^ p * ∑' k, (y k) ^ p := by
    rcases (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (hT_nn n) p :
        0 ≤ ∑ n ∈ Finset.range N, (T n) ^ p).eq_or_lt with h0 | hSN_pos
    · rw [← h0]
      exact mul_nonneg (by positivity) (tsum_nonneg fun k ↦ Real.rpow_nonneg (hy_nonneg k) p)
    · let S_N : ℝ := ∑ n ∈ Finset.range N, (T n) ^ p
      let a : ℕ → ℝ := fun n ↦ if n < N then (T n) ^ (p - 1) else 0
      have ha_nn (n : ℕ) : 0 ≤ a n := by
        dsimp [a]
        split_ifs
        · exact Real.rpow_nonneg (hT_nn n) _
        · exact le_rfl
      let g : ℕ → ℕ → ℝ := fun n k ↦ if n ≤ k then a n * (y k / ((k + 1 : ℕ) : ℝ)) else 0
      have hg_sum (n : ℕ) : Summable (g n) :=
        (hsum_div.mul_left (a n)).of_nonneg_of_le
          (fun k ↦ by
            dsimp [g]
            split_ifs
            · exact mul_nonneg (ha_nn n) (div_nonneg (hy_nonneg k) (Nat.cast_nonneg _))
            · exact le_rfl)
          (fun k ↦ by
            dsimp [g]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (ha_nn n) (div_nonneg (hy_nonneg k) (Nat.cast_nonneg _)))
      have hg_tsum (n : ℕ) : ∑' k, g n k = a n * T n := by
        rw [← (hg_sum n).sum_add_tsum_nat_add n, Finset.sum_eq_zero, zero_add, ← tsum_mul_left]
        · refine tsum_congr fun j ↦ ?_
          dsimp [g]
          rw [ite_eq_left (Nat.le_add_left n j), add_comm j n]
        · intro k hk
          have hkn : k < n := Finset.mem_range.1 hk
          dsimp [g]
          exact ite_eq_right (not_le.2 hkn)
      have haT (n : ℕ) (hn : n ∈ Finset.range N) : a n * T n = (T n) ^ p := by
        dsimp [a]
        rw [ite_eq_left (Finset.mem_range.1 hn)]
        rcases (hT_nn n).eq_or_lt with hTn0 | hTn_pos
        · rw [← hTn0, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_mul,
            Real.zero_rpow hp0.ne']
        · calc (T n) ^ (p - 1) * T n
              = (T n) ^ (p - 1) * (T n) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (T n) ^ ((p - 1) + 1) := (Real.rpow_add hTn_pos _ _).symm
            _ = (T n) ^ p := by ring_nf
      let A : ℕ → ℝ := fun k ↦ (∑ n ∈ Finset.range (k + 1), a n) / ((k + 1 : ℕ) : ℝ)
      have hA_nn (k : ℕ) : 0 ≤ A k :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ ha_nn _) (Nat.cast_nonneg _)
      have hrow_eq (k : ℕ) : ∑ n ∈ Finset.range N, g n k = y k * A k := by
        have hsum_ite : (∑ n ∈ Finset.range N, if n ≤ k then a n else 0) =
            ∑ n ∈ Finset.range (k + 1), a n := by
          rcases le_total (k + 1) N with hkN | hNk
          · rw [← Finset.sum_subset (Finset.range_mono hkN) (fun n _ hn ↦
              ite_eq_right (fun hle ↦ hn (Finset.mem_range.2 (Nat.lt_succ_of_le hle))))]
            exact Finset.sum_congr rfl fun n hn ↦
              ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
          · have hsub : Finset.range N ⊆ Finset.range (k + 1) := Finset.range_mono hNk
            have h1 : (∑ n ∈ Finset.range N, if n ≤ k then a n else 0) =
                ∑ n ∈ Finset.range N, a n := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hnk : n ≤ k := by have := Finset.mem_range.1 hn; omega
              exact ite_eq_left hnk
            rw [h1]
            exact Finset.sum_subset hsub fun n _ hn ↦ by
              dsimp [a]
              exact ite_eq_right (fun hlt ↦ hn (Finset.mem_range.2 hlt))
        calc ∑ n ∈ Finset.range N, g n k
            = ∑ n ∈ Finset.range N, (y k / ((k + 1 : ℕ) : ℝ)) * (if n ≤ k then a n else 0) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              dsimp [g]
              split_ifs <;> ring
          _ = (y k / ((k + 1 : ℕ) : ℝ)) * ∑ n ∈ Finset.range N, if n ≤ k then a n else 0 := by
              rw [Finset.mul_sum]
          _ = (y k / ((k + 1 : ℕ) : ℝ)) * ∑ n ∈ Finset.range (k + 1), a n := by rw [hsum_ite]
          _ = y k * A k := by dsimp [A]; ring
      have hsum_yA : Summable fun k ↦ y k * A k := by
        simpa only [← funext hrow_eq] using summable_sum fun n _ ↦ hg_sum n
      have hSN_eq : S_N = ∑' k, y k * A k := by
        calc S_N = ∑ n ∈ Finset.range N, a n * T n :=
              Finset.sum_congr rfl fun n hn ↦ (haT n hn).symm
          _ = ∑ n ∈ Finset.range N, ∑' k, g n k :=
              Finset.sum_congr rfl fun n _ ↦ (hg_tsum n).symm
          _ = ∑' k, ∑ n ∈ Finset.range N, g n k :=
              (Summable.tsum_finsetSum fun n _ ↦ hg_sum n).symm
          _ = ∑' k, y k * A k := tsum_congr hrow_eq
      have hpartial_le (M : ℕ) :
          ∑ k ∈ Finset.range M, y k * A k ≤
            (∑' k, (y k) ^ p) ^ (1 / p) * (p * S_N ^ (1 / q)) := by
        have hho := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range M) hpq
          (fun k _ ↦ hy_nonneg k) (fun k _ ↦ hA_nn k)
        have hY_le : ∑ k ∈ Finset.range M, (y k) ^ p ≤ ∑' k, (y k) ^ p :=
          hy_sum.sum_le_tsum (Finset.range M) fun k _ ↦ Real.rpow_nonneg (hy_nonneg k) p
        have hY_rpow : (∑ k ∈ Finset.range M, (y k) ^ p) ^ (1 / p) ≤
            (∑' k, (y k) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hy_nonneg _) p)
            hY_le (by positivity)
        have hA_sum_eq : (∑ k ∈ Finset.range M, (A k) ^ q) =
            ∑ m ∈ Finset.Icc 1 M, ((∑ n ∈ Finset.range m, a n) / (m : ℝ)) ^ q := by
          refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
            (fun m hm ↦ ?_) (fun k _ ↦ rfl)
          · have := Finset.mem_range.1 hk
            exact Finset.mem_Icc.2 ⟨Nat.succ_pos k, this⟩
          · obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.1 hm
            exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
        have hhardy := SequenceSpace.sum_div_rpow_le_hardy hq ha_nn M
        have hA_le_N : ∑ n ∈ Finset.range M, (a n) ^ q ≤ S_N := by
          have hsub : (∑ n ∈ Finset.range M, (a n) ^ q) ≤ ∑ n ∈ Finset.range N, (a n) ^ q := by
            rcases le_total M N with hMN | hNM
            · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
                fun _ _ _ ↦ Real.rpow_nonneg (ha_nn _) q
            · rw [← Finset.sum_subset (Finset.range_mono hNM) fun n _ hn ↦ ?_]
              dsimp [a]
              rw [ite_eq_right (fun hlt ↦ hn (Finset.mem_range.2 hlt)), Real.zero_rpow hq0.ne']
          refine hsub.trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
          dsimp [a]
          rw [ite_eq_left (Finset.mem_range.1 hn), ← Real.rpow_mul (hT_nn n), hpm1_mul_q]
        have hAq_le : ∑ k ∈ Finset.range M, (A k) ^ q ≤ p ^ q * S_N := by
          rw [hA_sum_eq]
          refine hhardy.trans ?_
          rw [hq_div]
          exact mul_le_mul_of_nonneg_left hA_le_N (by positivity)
        have hAq_rpow : (∑ k ∈ Finset.range M, (A k) ^ q) ^ (1 / q) ≤ p * S_N ^ (1 / q) := by
          calc (∑ k ∈ Finset.range M, (A k) ^ q) ^ (1 / q)
              ≤ (p ^ q * S_N) ^ (1 / q) :=
                Real.rpow_le_rpow
                  (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hA_nn _) q) hAq_le
                  (by positivity)
            _ = (p ^ q) ^ (1 / q) * S_N ^ (1 / q) :=
                Real.mul_rpow (by positivity) hSN_pos.le
            _ = p * S_N ^ (1 / q) := by
                rw [← Real.rpow_mul hp0.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
        calc ∑ k ∈ Finset.range M, y k * A k
            ≤ (∑ k ∈ Finset.range M, (y k) ^ p) ^ (1 / p) *
                (∑ k ∈ Finset.range M, (A k) ^ q) ^ (1 / q) := hho
          _ ≤ (∑' k, (y k) ^ p) ^ (1 / p) * (p * S_N ^ (1 / q)) :=
              mul_le_mul hY_rpow hAq_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
                Real.rpow_nonneg (hA_nn _) q) _)
                (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hy_nonneg _) p) _)
      have hSN_le : S_N ≤ (∑' k, (y k) ^ p) ^ (1 / p) * (p * S_N ^ (1 / q)) := by
        have hle := le_of_tendsto hsum_yA.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial_le)
        rwa [← hSN_eq] at hle
      have hSN_split : S_N = S_N ^ (1 / p) * S_N ^ (1 / q) := by
        rw [← Real.rpow_add hSN_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
      have hSq_pos : 0 < S_N ^ (1 / q) := Real.rpow_pos_of_pos hSN_pos _
      have hSp_le : S_N ^ (1 / p) ≤ p * (∑' k, (y k) ^ p) ^ (1 / p) := by
        refine le_of_mul_le_mul_right ?_ hSq_pos
        calc S_N ^ (1 / p) * S_N ^ (1 / q)
            = S_N := hSN_split.symm
          _ ≤ (∑' k, (y k) ^ p) ^ (1 / p) * (p * S_N ^ (1 / q)) := hSN_le
          _ = (p * (∑' k, (y k) ^ p) ^ (1 / p)) * S_N ^ (1 / q) := by ring
      calc S_N = (S_N ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul hSN_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
        _ ≤ (p * (∑' k, (y k) ^ p) ^ (1 / p)) ^ p :=
            Real.rpow_le_rpow (Real.rpow_nonneg hSN_pos.le _) hSp_le hp0.le
        _ = p ^ p * ((∑' k, (y k) ^ p) ^ (1 / p)) ^ p :=
            Real.mul_rpow hp0.le (Real.rpow_nonneg
              (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hy_nonneg _) p) _)
        _ = p ^ p * ∑' k, (y k) ^ p := by
            rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (hy_nonneg _) p),
              one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hsum_T : Summable fun n ↦ (T n) ^ p :=
    summable_of_sum_range_le (fun n ↦ Real.rpow_nonneg (hT_nn n) p) hbound_range
  refine ⟨hsum_T, ?_⟩
  exact Real.tsum_le_of_sum_range_le (fun n ↦ Real.rpow_nonneg (hT_nn n) p) hbound_range

/-! ### Section 3: Theorem 2.2 — $h_p = \ell_p \cap \int bv^p$ and Counterexample for $bv_0^p$ -/

private lemma eq_tsum_div_of_memPHahn {p : ℝ} (hp : 1 ≤ p) {x : ℕ → ℂ} (hx : MemPHahn p x)
    (n : ℕ) : x n = ∑' k, mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ) := by
  have hx' := (memPHahn_def _ _).1 hx
  let x' : PHahnSpace p hp := ⟨x, hx'.1, hx'.2⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have heq := congrArg (fun z : PHahnSpace p hp ↦ z n)
    ((PHahnSpace.toLpEquiv p hp).symm_apply_apply x')
  simpa only [PHahnSpace.toLpEquiv_symm_apply, PHahnSpace.toLpEquiv_apply] using heq.symm

private lemma summable_norm_div_of_memLpSeq {p : ℝ} (hp : 1 < p) {y : ℕ → ℂ}
    (hy : MemLpSeq p y) : Summable fun k : ℕ ↦ ‖y k‖ / ((k + 1 : ℕ) : ℝ) := by
  let q := dualConj p
  have hpq : p.HolderConjugate q := holderConjugate_dualConj hp
  have hq : 1 < q := one_lt_dualConj hp
  have hinv_sum : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹) ^ q := by
    have hps : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-q) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hq)
      refine this.congr fun k ↦ ?_
      rw [Real.rpow_neg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
    refine hps.congr fun k ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.inv_rpow (Nat.cast_nonneg _)]
  have hmul := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity) ((memLpSeq_def _ _).1 hy) hinv_sum).1
  exact hmul.congr fun k ↦ by rw [div_eq_mul_inv]

private lemma memLpSeq_add_norm_rpow_le {p : ℝ} (hp : 0 ≤ p) {a b : ℕ → ℂ}
    (ha : Summable fun n ↦ ‖a n‖ ^ p) (hb : Summable fun n ↦ ‖b n‖ ^ p)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ ‖a n‖ + ‖b n‖) :
    Summable fun n ↦ ‖c n‖ ^ p := by
  have hsum : Summable fun n ↦ (2 : ℝ) ^ p * (‖a n‖ ^ p + ‖b n‖ ^ p) :=
    (ha.add hb).mul_left ((2 : ℝ) ^ p)
  refine hsum.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun n ↦ ?_
  have hle : ‖c n‖ ≤ 2 * max ‖a n‖ ‖b n‖ := by
    have h1 := hc n
    linarith [le_max_left ‖a n‖ ‖b n‖, le_max_right ‖a n‖ ‖b n‖]
  calc ‖c n‖ ^ p
      ≤ (2 * max ‖a n‖ ‖b n‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hle hp
    _ = (2 : ℝ) ^ p * (max ‖a n‖ ‖b n‖) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
    _ ≤ (2 : ℝ) ^ p * (‖a n‖ ^ p + ‖b n‖ ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖a n‖ ‖b n‖ with hab | hba
        · rw [max_eq_right hab]
          linarith [Real.rpow_nonneg (norm_nonneg (a n)) p]
        · rw [max_eq_left hba]
          linarith [Real.rpow_nonneg (norm_nonneg (b n)) p]

/-- Theorem 2.2 (true identity): `h_p = ℓ_p ∩ ∫ bv^p` for all `1 < p`. -/
theorem pHahnSet_eq_lp_inter_intBVp {p : ℝ} (hp : 1 < p) :
    pHahnSet p = {x | MemLpSeq p x} ∩ intSpace {x | MemBVpSeq p x} := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := hp.le
  ext x
  constructor
  · intro hx
    have hx' : MemPHahn p x := (mem_pHahnSet_iff p x).1 hx
    have hm_lp : MemLpSeq p (mTransform x) := ((memPHahn_def _ _).1 hx').2
    have hsum_m : Summable fun k ↦ ‖mTransform x k‖ ^ p := (memLpSeq_def _ _).1 hm_lp
    have hsum_div : Summable fun k ↦ ‖mTransform x k‖ / ((k + 1 : ℕ) : ℝ) :=
      summable_norm_div_of_memLpSeq hp hm_lp
    have hhardy := (tsum_tail_div_rpow_le_hardy hp (fun _ ↦ norm_nonneg _) hsum_m).1
    have hx_lp : MemLpSeq p x := by
      rw [memLpSeq_def]
      refine hhardy.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun n ↦ ?_
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      rw [eq_tsum_div_of_memPHahn hp1 hx' n]
      have htail : Summable fun j ↦ ‖mTransform x (n + j) / ((n + j + 1 : ℕ) : ℂ)‖ := by
        refine (((summable_nat_add_iff n).2 hsum_div).congr fun j ↦ ?_)
        rw [norm_div, Complex.norm_natCast, add_comm j n]
      refine (norm_tsum_le_tsum_norm htail).trans_eq (tsum_congr fun j ↦ ?_)
      rw [norm_div, Complex.norm_natCast]
    have hx_shift : Summable fun n : ℕ ↦ ‖x (n + 1)‖ ^ p :=
      (summable_nat_add_iff 1).2 ((memLpSeq_def _ _).1 hx_lp)
    refine ⟨hx_lp, ?_⟩
    rw [mem_intSpace_iff, Set.mem_ofPred_eq, memBVpSeq_def]
    refine memLpSeq_add_norm_rpow_le hp0.le hx_shift hsum_m fun n ↦ ?_
    have hid : ((n + 1 + 1 : ℕ) : ℂ) * x (n + 1) - ((n + 1 : ℕ) : ℂ) * x n =
        x (n + 1) - mTransform x n := by
      rw [mTransform_apply]
      push_cast
      ring
    rw [hid]
    exact norm_sub_le _ _
  · rintro ⟨hx_lp, hx_bvp⟩
    have hx_sum : Summable fun n ↦ ‖x n‖ ^ p := (memLpSeq_def _ _).1 hx_lp
    have hx_shift : Summable fun n ↦ ‖x (n + 1)‖ ^ p := (summable_nat_add_iff 1).2 hx_sum
    have hx_c0 : MemC0Seq x := by
      rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
      have hlim_pow : Tendsto (fun n ↦ ‖x n‖ ^ p) atTop (𝓝 0) := hx_sum.tendsto_atTop_zero
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
        Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
      have hlim := (hcont.tendsto.comp hlim_pow).congr fun n ↦ by
        simp only [Function.comp_apply]
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      simpa only [Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)] using hlim
    rw [mem_intSpace_iff, Set.mem_ofPred_eq, memBVpSeq_def] at hx_bvp
    have hm_lp : MemLpSeq p (mTransform x) := by
      rw [memLpSeq_def]
      refine memLpSeq_add_norm_rpow_le hp0.le hx_shift hx_bvp fun n ↦ ?_
      have hid : mTransform x n =
          x (n + 1) - (((n + 1 + 1 : ℕ) : ℂ) * x (n + 1) - ((n + 1 : ℕ) : ℂ) * x n) := by
        rw [mTransform_apply]
        push_cast
        ring
      rw [hid]
      exact norm_sub_le _ _
    exact (mem_pHahnSet_iff p x).2 ((memPHahn_def _ _).2 ⟨hx_c0, hm_lp⟩)

private noncomputable def powerTestSeq (p : ℝ) (n : ℕ) : ℂ :=
  (((n + 1 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p)) : ℝ)

private lemma powerTestSeq_mem_pHahnSet {p : ℝ} (hp : 1 < p) : powerTestSeq p ∈ pHahnSet p := by
  let α : ℝ := (p + 1) / (2 * p)
  have hp0 : 0 < p := by linarith
  have hα_pos : 0 < α := by positivity
  have hneg_eq : -(p + 1) / (2 * p) = -α := by dsimp [α]; ring
  have hc0 : MemC0Seq (powerTestSeq p) := by
    rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ (-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hα_pos
    refine (hrpow.comp hnat).congr fun n ↦ ?_
    simp only [Function.comp_apply, powerTestSeq, Complex.norm_real, hneg_eq]
    exact (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)).symm
  have hlp : MemLpSeq p (mTransform (powerTestSeq p)) := by
    rw [memLpSeq_def]
    have hexp : 1 < (p + 1) / 2 := by linarith
    have hps : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(p + 1) / 2) := by
      have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hexp)
      refine h.congr fun n ↦ ?_
      rw [show -(p + 1) / 2 = -((p + 1) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _),
        Nat.cast_add, Nat.cast_one]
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
    have hnorm_m : ‖mTransform (powerTestSeq p) n‖ ≤ α * a ^ (-α) := by
      rw [norm_mTransform_apply, forwardDiff_apply, powerTestSeq, powerTestSeq, hneg_eq,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by
          rw [show ((n + 1 + 1 : ℕ) : ℝ) = b from rfl,
            show ((n + 1 : ℕ) : ℝ) = a from rfl, hdiff_eq]
          exact mul_nonneg hα_pos.le (Real.rpow_nonneg (lt_trans ha_pos hc_mem.1).le _))]
      rw [show ((n + 1 + 1 : ℕ) : ℝ) = b from rfl, show ((n + 1 : ℕ) : ℝ) = a from rfl, hdiff_eq]
      calc a * (α * c ^ (-α - 1))
          ≤ a * (α * a ^ (-α - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_le hα_pos.le) ha_pos.le
        _ = α * (a ^ (1 : ℝ) * a ^ (-α - 1)) := by rw [Real.rpow_one]; ring
        _ = α * a ^ (-α) := by
            rw [← Real.rpow_add ha_pos]
            ring_nf
    calc ‖mTransform (powerTestSeq p) n‖ ^ p
        ≤ (α * a ^ (-α)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hnorm_m hp0.le
      _ = α ^ p * (a ^ (-α)) ^ p :=
          Real.mul_rpow hα_pos.le (Real.rpow_nonneg ha_pos.le _)
      _ = α ^ p * a ^ (-(p + 1) / 2) := by
          rw [← Real.rpow_mul ha_pos.le]
          congr 2
          dsimp [α]
          field_simp
  exact (mem_pHahnSet_iff p _).2 ((memPHahn_def _ _).2 ⟨hc0, hlp⟩)

/-- Case-2 refutation of Theorem 2.2's claimed second equality `h_p = ℓ_p ∩ ∫ bv_0^p`:
for `1 < p`, `x_n = (n + 1)^{-(p+1)/(2p)}` belongs to `h_p` while `(n + 1) x_n ↛ 0`. -/
theorem pHahnSet_ne_lp_inter_intBV0p {p : ℝ} (hp : 1 < p) :
    pHahnSet p ≠ {x | MemLpSeq p x} ∩ intSpace {x | MemBV0pSeq p x} := by
  intro heq
  have hx_mem : powerTestSeq p ∈ pHahnSet p := powerTestSeq_mem_pHahnSet hp
  rw [heq] at hx_mem
  have hx_int : powerTestSeq p ∈ intSpace {x | MemBV0pSeq p x} := hx_mem.2
  rw [mem_intSpace_iff, Set.mem_ofPred_eq, memBV0pSeq_iff, memC0Seq_def,
    tendsto_zero_iff_norm_tendsto_zero] at hx_int
  have hge (n : ℕ) : 1 ≤ ‖((n + 1 : ℕ) : ℂ) * powerTestSeq p n‖ := by
    rw [norm_mul, Complex.norm_natCast, powerTestSeq, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have ha_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have ha_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc (1 : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) ^ ((p - 1) / (2 * p)) :=
          Real.one_le_rpow ha_ge (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p)) := by
          rw [← Real.rpow_add ha_pos]
          congr 1
          have hp0 : p ≠ 0 := by linarith
          field_simp
          ring
      _ = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p)) := by
          rw [Real.rpow_one]
  have hlim := ge_of_tendsto hx_int.2 (Eventually.of_forall hge)
  linarith

/-! ### Section 4: Theorem 2.3 — $BK$-Property and Failure of $AK$ for $1 < p$ -/

/-- Theorem 2.3 (BK-space part): `PHahnSpace p hp` is a BK-space for all `1 ≤ p`. -/
theorem isBKSpace_pHahnSpace (p : ℝ) (hp : 1 ≤ p) : IsBKSpace (PHahnSpace.toSeqLM p hp) :=
  PHahnSpace.isBKSpace p hp

private lemma mTransform_sub_seqSection_of_lt {p : ℝ} {hp : 1 ≤ p} (x : PHahnSpace p hp)
    {k n : ℕ} (hnk : n < k) : mTransform (⇑(x - x.seqSection k)) n = 0 := by
  rw [mTransform_apply]
  change ((n + 1 : ℕ) : ℂ) *
    ((x n - x.seqSection k n) - (x (n + 1) - x.seqSection k (n + 1))) = 0
  rw [PHahnSpace.seqSection_apply, PHahnSpace.seqSection_apply,
    seqSection_apply_of_le _ hnk.le, seqSection_apply_of_le _ (Nat.succ_le_of_lt hnk)]
  ring

private lemma mTransform_sub_seqSection_self {p : ℝ} {hp : 1 ≤ p} (x : PHahnSpace p hp)
    (k : ℕ) :
    mTransform (⇑(x - x.seqSection k)) k = -((k + 1 : ℕ) : ℂ) * x (k + 1) := by
  rw [mTransform_apply]
  change ((k + 1 : ℕ) : ℂ) *
    ((x k - x.seqSection k k) - (x (k + 1) - x.seqSection k (k + 1))) =
    -((k + 1 : ℕ) : ℂ) * x (k + 1)
  rw [PHahnSpace.seqSection_apply, PHahnSpace.seqSection_apply,
    seqSection_apply_of_le _ le_rfl, seqSection_apply_of_gt _ (Nat.lt_succ_self k)]
  ring

private lemma mTransform_sub_seqSection_of_gt {p : ℝ} {hp : 1 ≤ p} (x : PHahnSpace p hp)
    {k n : ℕ} (hkn : k < n) : mTransform (⇑(x - x.seqSection k)) n = mTransform x n := by
  rw [mTransform_apply, mTransform_apply]
  change ((n + 1 : ℕ) : ℂ) *
    ((x n - x.seqSection k n) - (x (n + 1) - x.seqSection k (n + 1))) =
    ((n + 1 : ℕ) : ℂ) * (x n - x (n + 1))
  rw [PHahnSpace.seqSection_apply, PHahnSpace.seqSection_apply,
    seqSection_apply_of_gt _ hkn, seqSection_apply_of_gt _ (hkn.trans (Nat.lt_succ_self n))]
  ring

private lemma norm_rpow_sub_seqSection {p : ℝ} {hp : 1 ≤ p} (x : PHahnSpace p hp) (k : ℕ) :
    ‖x - x.seqSection k‖ ^ p =
      (((k + 1 : ℕ) : ℝ) * ‖x (k + 1)‖) ^ p + ∑' n, ‖mTransform x (n + (k + 1))‖ ^ p := by
  rw [PHahnSpace.norm_rpow_eq_tsum]
  have hsum : Summable fun n ↦ ‖mTransform (⇑(x - x.seqSection k)) n‖ ^ p :=
    (memLpSeq_def _ _).1 (x - x.seqSection k).memLp
  rw [← hsum.sum_add_tsum_nat_add (k + 1)]
  have hpref : (∑ n ∈ Finset.range (k + 1), ‖mTransform (⇑(x - x.seqSection k)) n‖ ^ p) =
      (((k + 1 : ℕ) : ℝ) * ‖x (k + 1)‖) ^ p := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun n hn ↦ ?_), zero_add]
    · rw [mTransform_sub_seqSection_self, norm_mul, norm_neg, Complex.norm_natCast]
    · rw [mTransform_sub_seqSection_of_lt x (Finset.mem_range.1 hn), norm_zero,
        Real.zero_rpow (by linarith)]
  have htail : (∑' n, ‖mTransform (⇑(x - x.seqSection k)) (n + (k + 1))‖ ^ p) =
      ∑' n, ‖mTransform x (n + (k + 1))‖ ^ p := by
    refine tsum_congr fun n ↦ ?_
    rw [mTransform_sub_seqSection_of_gt x (by omega)]
  rw [hpref, htail]

/-- Theorem 2.3 (AK-space part at `p = 1`): `PHahnSpace 1 le_rfl` is an AK-space. -/
theorem isAKSpace_pHahnSpace_one : IsAKSpace (PHahnSpace.toSeqLM 1 le_rfl) where
  isBKSpace := PHahnSpace.isBKSpace 1 le_rfl
  unitSeq_mem_range k := ⟨PHahnSpace.unitVec 1 le_rfl k, PHahnSpace.toSeqLM_unitVec 1 le_rfl k⟩
  tendsto_section x e he := by
    have he_eq : ∀ k, e k = PHahnSpace.unitVec 1 le_rfl k := fun k ↦
      PHahnSpace.toSeqLM_injective 1 le_rfl
        ((he k).trans (PHahnSpace.toSeqLM_unitVec 1 le_rfl k).symm)
    have hnorm_sec (k : ℕ) :
        ‖x - x.seqSection k‖ =
          ((k + 1 : ℕ) : ℝ) * ‖x (k + 1)‖ + ∑' n, ‖mTransform x (n + (k + 1))‖ := by
      have h := norm_rpow_sub_seqSection x k
      simpa only [Real.rpow_one] using h
    have hx_int : (x : ℕ → ℂ) ∈ intSpace {y | MemC0Seq y} :=
      pHahnSet_one_subset_l1_inter_intC0 ((mem_pHahnSet_iff 1 _).2 x.memPHahn) |>.2
    have hx_c0 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖x (k + 1)‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ‖((k + 1 : ℕ) : ℂ) * x k‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1 ((memC0Seq_def _).1 ((mem_intSpace_iff _ _).1 hx_int))
      have h1 : Tendsto (fun k : ℕ ↦ ‖((k + 1 + 1 : ℕ) : ℂ) * x (k + 1)‖) atTop (𝓝 0) :=
        h0.comp (tendsto_add_atTop_nat 1)
      refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) h1
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (norm_nonneg _)
    have hx_tail : Tendsto (fun k : ℕ ↦ ∑' n, ‖mTransform x (n + (k + 1))‖) atTop (𝓝 0) := by
      have hsum : Summable fun m : ℕ ↦ ‖mTransform x m‖ :=
        (memL1Seq_def _).1 ((memLpSeq_one_iff_memL1Seq _).1 x.memLp)
      have h0 := (tendsto_sum_nat_add fun m ↦ ‖mTransform x m‖).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun k ↦ tsum_congr fun n ↦ by
        simp only [add_comm n (k + 1)]
    have hsec_tend : Tendsto (fun k : ℕ ↦ ‖x - x.seqSection k‖) atTop (𝓝 0) := by
      simpa only [add_zero, funext hnorm_sec] using hx_c0.add hx_tail
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [Metric.tendsto_atTop] at hsec_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsec_tend ε hε
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hsum_eq : (∑ k ∈ Finset.range (N + 1 + m), PHahnSpace.toSeqLM 1 le_rfl x k • e k) =
        x.seqSection (N + m) := by
      rw [PHahnSpace.seqSection_eq_sum_unitVec]
      have heq_range : N + 1 + m = N + m + 1 := by omega
      rw [heq_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PHahnSpace.toSeqLM_apply, he_eq k]
    rw [hsum_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
    have hNm := hN (N + m) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hNm

/-- Case-2 refutation of Theorem 2.3's AK-space claim for `1 < p`:
`PHahnSpace p hp.le` is NOT an AK-space when `1 < p`. -/
theorem not_isAKSpace_pHahnSpace {p : ℝ} (hp : 1 < p) :
    ¬ IsAKSpace (PHahnSpace.toSeqLM p hp.le) := by
  intro hAK
  have hx_mem := (mem_pHahnSet_iff p _).1 (powerTestSeq_mem_pHahnSet hp)
  let x' : PHahnSpace p hp.le :=
    ⟨powerTestSeq p, ((memPHahn_def _ _).1 hx_mem).1, ((memPHahn_def _ _).1 hx_mem).2⟩
  have ht := hAK.tendsto_section x' (PHahnSpace.unitVec p hp.le)
    (PHahnSpace.toSeqLM_unitVec p hp.le)
  have ht_norm : Tendsto (fun m : ℕ ↦ ‖x' - x'.seqSection m‖) atTop (𝓝 0) := by
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 ht).comp (tendsto_add_atTop_nat 1)
    refine h0.congr fun m ↦ ?_
    simp only [Function.comp_apply, PHahnSpace.toSeqLM_apply]
    rw [PHahnSpace.seqSection_eq_sum_unitVec, norm_sub_rev]
  have hge (m : ℕ) : (1 / 2 : ℝ) ≤ ‖x' - x'.seqSection m‖ := by
    have hp0 : 0 < p := by linarith
    have hrpow : (((m + 1 : ℕ) : ℝ) * ‖x' (m + 1)‖) ^ p ≤ ‖x' - x'.seqSection m‖ ^ p := by
      rw [norm_rpow_sub_seqSection]
      have htail_nn : 0 ≤ ∑' n, ‖mTransform x' (n + (m + 1))‖ ^ p :=
        tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      linarith
    have hnorm_le : ((m + 1 : ℕ) : ℝ) * ‖x' (m + 1)‖ ≤ ‖x' - x'.seqSection m‖ := by
      calc ((m + 1 : ℕ) : ℝ) * ‖x' (m + 1)‖
          = ((((m + 1 : ℕ) : ℝ) * ‖x' (m + 1)‖) ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ (‖x' - x'.seqSection m‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) p) hrpow (by positivity)
        _ = ‖x' - x'.seqSection m‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hx_val : ‖x' (m + 1)‖ = ((m + 2 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p)) := by
      change ‖powerTestSeq p (m + 1)‖ = _
      rw [powerTestSeq, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hm12 : (1 / 2 : ℝ) * ((m + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      have : m + 2 ≤ 2 * (m + 1) := by omega
      have hreal : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hpow_ge : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ ((p - 1) / (2 * p)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m + 2)) (by positivity)
    have hprod : ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p)) =
        ((m + 2 : ℕ) : ℝ) ^ ((p - 1) / (2 * p)) := by
      have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      calc ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p))
          = ((m + 2 : ℕ) : ℝ) ^ (1 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p)) := by
            rw [Real.rpow_one]
        _ = ((m + 2 : ℕ) : ℝ) ^ ((1 : ℝ) + -(p + 1) / (2 * p)) :=
            (Real.rpow_add hpos _ _).symm
        _ = ((m + 2 : ℕ) : ℝ) ^ ((p - 1) / (2 * p)) := by
            congr 1
            have hp_ne : p ≠ 0 := by linarith
            field_simp
            ring
    calc (1 / 2 : ℝ)
        ≤ (1 / 2 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ ((p - 1) / (2 * p)) := by linarith
      _ = (1 / 2 : ℝ) * (((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p))) := by
          rw [hprod]
      _ = ((1 / 2 : ℝ) * ((m + 2 : ℕ) : ℝ)) * ((m + 2 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p)) := by
          ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * ‖x' (m + 1)‖ := by
          rw [hx_val]
          exact mul_le_mul_of_nonneg_right hm12 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ‖x' - x'.seqSection m‖ := hnorm_le
  have hlim := ge_of_tendsto ht_norm (Eventually.of_forall hge)
  linarith

/-! ### Section 5: Theorem 2.5 and Corollary 2.4 — Schauder Basis `b^{(k)}` and $AD$-Property -/

private noncomputable def bBasisUncond (p : ℝ) (hp : 1 ≤ p) :
    UnconditionalSchauderBasis ℕ ℂ (PHahnSpace p hp) :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  let bLp := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℂ) (p := ENNReal.ofReal p)
    ENNReal.ofReal_ne_top
  bLp.map (PHahnSpace.toLpEquiv p hp).symm.toContinuousLinearEquiv

/-- Theorem 2.5: the sequences `bBasisVec p hp k` form a Schauder basis for `PHahnSpace p hp`
for every `1 ≤ p`. -/
noncomputable def bBasisSchauderBasis (p : ℝ) (hp : 1 ≤ p) :
    SchauderBasis ℂ (PHahnSpace p hp) :=
  (bBasisUncond p hp).toSchauderBasis

@[simp]
theorem bBasisSchauderBasis_apply (p : ℝ) (hp : 1 ≤ p) (k : ℕ) :
    bBasisSchauderBasis p hp k = bBasisVec p hp k := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  change (bBasisUncond p hp).toSchauderBasis k = bBasisVec p hp k
  rw [UnconditionalSchauderBasis.coe_toSchauderBasis, bBasisUncond,
    GeneralSchauderBasis.map_apply, lp.unconditionalBasis_apply]
  change (PHahnSpace.toLpEquiv p hp).symm (lp.single (ENNReal.ofReal p) k 1) = bBasisVec p hp k
  exact (PHahnSpace.toLpEquiv p hp).symm_apply_eq.2 (toLpEquiv_bBasisVec p hp k).symm

@[simp]
theorem bBasisSchauderBasis_coord_apply (p : ℝ) (hp : 1 ≤ p) (k : ℕ) (x : PHahnSpace p hp) :
    (bBasisSchauderBasis p hp).coord k x = mTransform x k := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  change (bBasisUncond p hp).toSchauderBasis.coord k x = mTransform x k
  rw [UnconditionalSchauderBasis.toSchauderBasis_coord, bBasisUncond,
    GeneralSchauderBasis.map_coord_apply, lp.unconditionalBasis_coord]
  change ((PHahnSpace.toLpEquiv p hp).symm.toContinuousLinearEquiv.symm x) k = mTransform x k
  have hsymm :
      ((PHahnSpace.toLpEquiv p hp).symm.toContinuousLinearEquiv.symm x) =
        PHahnSpace.toLpEquiv p hp x := by
    apply (PHahnSpace.toLpEquiv p hp).symm.injective
    exact ((PHahnSpace.toLpEquiv p hp).symm.toContinuousLinearEquiv.apply_symm_apply x).trans
      ((PHahnSpace.toLpEquiv p hp).symm_apply_apply x).symm
  rw [hsymm, PHahnSpace.toLpEquiv_apply]

/-- Theorem 2.5 (metric/topological basis formulation): `bBasisVec p hp` is a metric Schauder
basis for `PHahnSpace p hp`. -/
theorem isMetricBasis_bBasisVec (p : ℝ) (hp : 1 ≤ p) :
    IsMetricBasis (𝕜 := ℂ) (bBasisVec p hp) := by
  have hmb := (bBasisSchauderBasis p hp).isMetricBasis
  rwa [show (⇑(bBasisSchauderBasis p hp) : ℕ → PHahnSpace p hp) = bBasisVec p hp from
    funext (bBasisSchauderBasis_apply p hp)] at hmb

/-- Theorem 2.5 (unconditional expansion): every `x : PHahnSpace p hp` has the expansion
`x = ∑' k, (mTransform x k) • bBasisVec p hp k`. -/
theorem pHahnSpace_hasSum_bBasisVec {p : ℝ} {hp : 1 ≤ p} (x : PHahnSpace p hp) :
    HasSum (fun k ↦ mTransform x k • bBasisVec p hp k) x := by
  have hexp := (bBasisUncond p hp).expansion x
  refine hexp.congr_fun fun k ↦ ?_
  have hc : (bBasisUncond p hp).coord k x = mTransform x k := by
    rw [← UnconditionalSchauderBasis.toSchauderBasis_coord]
    exact bBasisSchauderBasis_coord_apply p hp k x
  have hb : bBasisUncond p hp k = bBasisVec p hp k := by
    rw [← UnconditionalSchauderBasis.coe_toSchauderBasis]
    exact bBasisSchauderBasis_apply p hp k
  rw [hc, hb]

/-- Theorem 2.5 (uniqueness): the coefficients `μ` in any series expansion
`HasSum (fun k ↦ μ k • bBasisVec p hp k) x` are uniquely equal to `mTransform x`. -/
theorem pHahnSpace_expansion_unique {p : ℝ} {hp : 1 ≤ p} {x : PHahnSpace p hp}
    {μ : ℕ → ℂ} (hμ : HasSum (fun k ↦ μ k • bBasisVec p hp k) x) :
    μ = mTransform x := by
  ext k
  have hμ' : HasSum (fun i ↦ μ i • bBasisSchauderBasis p hp i) x := by
    simpa only [bBasisSchauderBasis_apply] using hμ
  have hc := GeneralSchauderBasis.coord_eq_of_hasSum (b := bBasisSchauderBasis p hp) hμ' k
  rw [bBasisSchauderBasis_coord_apply] at hc
  exact hc.symm

/-- Corollary 2.4: `PHahnSpace p hp` has the $AD$-property for all `1 ≤ p`. -/
theorem isADSpace_pHahnSpace (p : ℝ) (hp : 1 ≤ p) :
    IsADSpace (PHahnSpace.toSeqLM p hp) := by
  rw [isADSpace_iff, Metric.dense_iff]
  intro x r hr
  have ht : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, mTransform x k • bBasisVec p hp k)
      atTop (𝓝 x) :=
    (pHahnSpace_hasSum_bBasisVec x).tendsto_sum_nat
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht r hr
  let y : PHahnSpace p hp := ∑ k ∈ Finset.range N, mTransform x k • bBasisVec p hp k
  refine ⟨y, hN N le_rfl, ?_⟩
  rw [Set.mem_ofPred_eq, memFinSeq_def]
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
  rw [Function.mem_support] at hn
  by_contra hlt
  have hNn : N ≤ n := Nat.le_of_not_lt hlt
  refine hn ?_
  rw [PHahnSpace.toSeqLM_apply]
  change (∑ k ∈ Finset.range N, mTransform x k • bBasisVec p hp k) n = 0
  rw [PHahnSpace.finset_sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k < n := lt_of_lt_of_le (Finset.mem_range.1 hk) hNn
  rw [PHahnSpace.smul_apply, bBasisVec_apply, bBasis_apply_of_gt hkn, mul_zero]

/-! ### Section 6: Theorem 2.6 — Inner Product / Hilbert Structure Exclusively at $p = 2$ -/

private lemma lp_parallelogram_of_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 2)
    (u v : lp (fun _ : ℕ ↦ ℂ) q) :
    ‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖) := by
  subst hq
  exact parallelogram_law_with_norm_mul ℂ u v

/-- Theorem 2.6 (`p = 2`): `PHahnSpace 2 _` admits an inner product inducing its norm. -/
@[instance_reducible]
noncomputable def pHahnSpace_two_innerProductSpace :
    InnerProductSpace ℂ (PHahnSpace 2 (by norm_num)) :=
  InnerProductSpace.ofNorm ℂ fun x y ↦ by
    have : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal (by norm_num)
    let e := PHahnSpace.toLpEquiv 2 (by norm_num)
    rw [← e.norm_map (x + y), ← e.norm_map (x - y), ← e.norm_map x, ← e.norm_map y,
      e.map_add, e.map_sub]
    exact lp_parallelogram_of_eq (by norm_num) (e x) (e y)

/-- Theorem 2.6 (`p = 2`): `PHahnSpace 2 _` is complete (hence a Hilbert space under
`pHahnSpace_two_innerProductSpace`). -/
theorem pHahnSpace_two_completeSpace :
    CompleteSpace (PHahnSpace 2 (by norm_num)) := inferInstance

/-- Theorem 2.6 (`p ≠ 2`): `bBasisVec p hp 0` and `bBasisVec p hp 1` violate the parallelogram
law whenever `p ≠ 2`. -/
theorem pHahnSpace_not_parallelogram {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    ‖bBasisVec p hp 0 + bBasisVec p hp 1‖ ^ 2 + ‖bBasisVec p hp 0 - bBasisVec p hp 1‖ ^ 2 ≠
      2 * (‖bBasisVec p hp 0‖ ^ 2 + ‖bBasisVec p hp 1‖ ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hnorm_b (k : ℕ) : ‖bBasisVec p hp k‖ = 1 := by
    have hrpow : ‖bBasisVec p hp k‖ ^ p = 1 := by
      rw [PHahnSpace.norm_rpow_eq_tsum]
      have hcoe : (⇑(bBasisVec p hp k) : ℕ → ℂ) = bBasis k :=
        funext fun n ↦ bBasisVec_apply p hp k n
      rw [hcoe, mTransform_bBasis, tsum_eq_single k]
      · simp [unitSeq_self, Real.one_rpow]
      · intro n hn
        simp [unitSeq_ne hn, Real.zero_rpow hp0.ne']
    calc ‖bBasisVec p hp k‖
        = (‖bBasisVec p hp k‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = (1 : ℝ) ^ (1 / p) := by rw [hrpow]
      _ = 1 := Real.one_rpow _
  have hnorm_sum : ‖bBasisVec p hp 0 + bBasisVec p hp 1‖ = (2 : ℝ) ^ (1 / p) := by
    have hm (n : ℕ) : mTransform (⇑(bBasisVec p hp 0 + bBasisVec p hp 1)) n =
        unitSeq 0 n + unitSeq 1 n := by
      have hcoe : (⇑(bBasisVec p hp 0 + bBasisVec p hp 1) : ℕ → ℂ) =
          bBasis 0 + bBasis 1 := funext fun m ↦ by
        rw [PHahnSpace.add_apply, Pi.add_apply, bBasisVec_apply, bBasisVec_apply]
      rw [hcoe, mTransform_add, Pi.add_apply, mTransform_bBasis, mTransform_bBasis]
    have hrpow : ‖bBasisVec p hp 0 + bBasisVec p hp 1‖ ^ p = 2 := by
      rw [PHahnSpace.norm_rpow_eq_tsum]
      simp_rw [hm]
      have hsum : Summable fun n : ℕ ↦ ‖(unitSeq 0 n + unitSeq 1 n : ℂ)‖ ^ p := by
        refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦ ?_
        have hn2 : 2 ≤ n := by rw [Finset.mem_range, not_lt] at hn; exact hn
        rw [unitSeq_ne (by omega), unitSeq_ne (by omega), add_zero, norm_zero,
          Real.zero_rpow hp0.ne']
      have htail0 : (∑' n : ℕ, ‖(unitSeq 0 (n + 2) + unitSeq 1 (n + 2) : ℂ)‖ ^ p) = 0 := by
        have hfn : (fun n : ℕ ↦ ‖(unitSeq 0 (n + 2) + unitSeq 1 (n + 2) : ℂ)‖ ^ p) =
            fun _ ↦ 0 := funext fun n ↦ by
          rw [unitSeq_ne (by omega), unitSeq_ne (by omega), add_zero, norm_zero,
            Real.zero_rpow hp0.ne']
        rw [hfn, tsum_zero]
      rw [← hsum.sum_add_tsum_nat_add 2, htail0, add_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [unitSeq_self, unitSeq_ne, Real.one_rpow]
      norm_num
    calc ‖bBasisVec p hp 0 + bBasisVec p hp 1‖
        = (‖bBasisVec p hp 0 + bBasisVec p hp 1‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = (2 : ℝ) ^ (1 / p) := by rw [hrpow]
  have hnorm_sub : ‖bBasisVec p hp 0 - bBasisVec p hp 1‖ = (2 : ℝ) ^ (1 / p) := by
    have hm (n : ℕ) : mTransform (⇑(bBasisVec p hp 0 - bBasisVec p hp 1)) n =
        unitSeq 0 n - unitSeq 1 n := by
      have hcoe : (⇑(bBasisVec p hp 0 - bBasisVec p hp 1) : ℕ → ℂ) =
          bBasis 0 - bBasis 1 := funext fun m ↦ by
        rw [PHahnSpace.sub_apply, Pi.sub_apply, bBasisVec_apply, bBasisVec_apply]
      rw [hcoe, mTransform_sub, Pi.sub_apply, mTransform_bBasis, mTransform_bBasis]
    have hrpow : ‖bBasisVec p hp 0 - bBasisVec p hp 1‖ ^ p = 2 := by
      rw [PHahnSpace.norm_rpow_eq_tsum]
      simp_rw [hm]
      have hsum : Summable fun n : ℕ ↦ ‖(unitSeq 0 n - unitSeq 1 n : ℂ)‖ ^ p := by
        refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦ ?_
        have hn2 : 2 ≤ n := by rw [Finset.mem_range, not_lt] at hn; exact hn
        rw [unitSeq_ne (by omega), unitSeq_ne (by omega), sub_zero, norm_zero,
          Real.zero_rpow hp0.ne']
      have htail0 : (∑' n : ℕ, ‖(unitSeq 0 (n + 2) - unitSeq 1 (n + 2) : ℂ)‖ ^ p) = 0 := by
        have hfn : (fun n : ℕ ↦ ‖(unitSeq 0 (n + 2) - unitSeq 1 (n + 2) : ℂ)‖ ^ p) =
            fun _ ↦ 0 := funext fun n ↦ by
          rw [unitSeq_ne (by omega), unitSeq_ne (by omega), sub_zero, norm_zero,
            Real.zero_rpow hp0.ne']
        rw [hfn, tsum_zero]
      rw [← hsum.sum_add_tsum_nat_add 2, htail0, add_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [unitSeq_self, unitSeq_ne, Real.one_rpow]
      norm_num
    calc ‖bBasisVec p hp 0 - bBasisVec p hp 1‖
        = (‖bBasisVec p hp 0 - bBasisVec p hp 1‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = (2 : ℝ) ^ (1 / p) := by rw [hrpow]
  rw [hnorm_sum, hnorm_sub, hnorm_b 0, hnorm_b 1]
  intro heq
  have h2pow : (2 : ℝ) ^ (2 / p) = (2 : ℝ) ^ (1 : ℝ) := by
    have hsq : ((2 : ℝ) ^ (1 / p)) ^ 2 = (2 : ℝ) ^ (2 / p) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / p)) 2, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hsq] at heq
    rw [Real.rpow_one]
    linarith
  have hexp := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).1
    h2pow
  have hp_eq : p = 2 := by
    field_simp at hexp
    linarith
  exact hp2 hp_eq

/-- Theorem 2.6 (`p ≠ 2`): no `InnerProductSpace ℂ` structure can exist on `PHahnSpace p hp`. -/
theorem isEmpty_innerProductSpace_of_ne_two {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    IsEmpty (InnerProductSpace ℂ (PHahnSpace p hp)) :=
  ⟨fun inst ↦ pHahnSpace_not_parallelogram hp hp2
    (@parallelogram_law_with_norm ℂ (PHahnSpace p hp) _ _ inst
      (bBasisVec p hp 0) (bBasisVec p hp 1))⟩

/-- Theorem 2.6 (`p ≠ 2`): `PHahnSpace p hp` is not `InnerProductSpaceable`. -/
theorem not_innerProductSpaceable_of_ne_two {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    ¬ InnerProductSpaceable (PHahnSpace p hp) := by
  intro h
  have heq := h.parallelogram_identity (bBasisVec p hp 0) (bBasisVec p hp 1)
  simp only [← sq] at heq
  exact pHahnSpace_not_parallelogram hp hp2 heq

/-! ### Section 7: Theorem 2.7 — Strict Inclusion $h_p \subset \ell_\infty$ -/

/-- Theorem 2.7 (true strict inclusion): `pHahnSet p ⊂ ℓ_∞` for every `p : ℝ`. -/
theorem pHahnSet_ssubset_lInfty (p : ℝ) : pHahnSet p ⊂ {x | MemLInftySeq x} := by
  refine ssubset_iff_subset_ne.2 ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · have hc0 : MemC0Seq x := ((memPHahn_def _ _).1 ((mem_pHahnSet_iff p x).1 hx)).1
    exact hc0.memConvergentSeq.memLInftySeq
  · let a : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k
    have ha_inf : a ∈ {x | MemLInftySeq x} := by
      rw [Set.mem_ofPred_eq, memLInftySeq_def]
      refine ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      simp [a]
    rw [← heq] at ha_inf
    have ha_c0 : Tendsto a atTop (𝓝 0) :=
      (memC0Seq_def _).1 ((memPHahn_def _ _).1 ((mem_pHahnSet_iff p a).1 ha_inf)).1
    have hnorm : Tendsto (fun k ↦ ‖a k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 ha_c0
    have hconst : (fun k ↦ ‖a k‖) = fun _ ↦ (1 : ℝ) := funext fun k ↦ by simp [a]
    rw [hconst] at hnorm
    have h10 : (1 : ℝ) = 0 := tendsto_const_nhds_iff.1 hnorm
    norm_num at h10

/-- Case-2 refutation of Theorem 2.7's incomparability claim: `h_p ⊆ ℓ_∞` always holds,
refuting `¬ (h_p ⊆ ℓ_∞) ∧ ¬ (ℓ_∞ ⊆ h_p)`. -/
theorem not_pHahnSet_incomparable_lInfty (p : ℝ) :
    ¬ (¬ (pHahnSet p ⊆ {x | MemLInftySeq x}) ∧ ¬ ({x | MemLInftySeq x} ⊆ pHahnSet p)) :=
  fun h ↦ h.1 (pHahnSet_ssubset_lInfty p).subset

/-- Case-2 refutation of Theorem 2.7's claimed witness: the harmonic partial-sum sequence
`b_k = ∑_{i=0}^k 1 / (i + 1)` does not belong to `h_p`. -/
theorem harmonicPartialSum_not_mem_pHahnSet (p : ℝ) :
    (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), (((i + 1 : ℕ) : ℂ)⁻¹)) ∉ pHahnSet p := by
  intro hb
  have hc0 : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), (((i + 1 : ℕ) : ℂ)⁻¹))
      atTop (𝓝 0) :=
    (memC0Seq_def _).1 ((memPHahn_def _ _).1 ((mem_pHahnSet_iff p _).1 hb)).1
  have hre : Tendsto (fun k : ℕ ↦
      (∑ i ∈ Finset.range (k + 1), (((i + 1 : ℕ) : ℂ)⁻¹)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hc0
  have hge (k : ℕ) : (1 : ℝ) ≤ (∑ i ∈ Finset.range (k + 1), (((i + 1 : ℕ) : ℂ)⁻¹)).re := by
    rw [Complex.re_sum]
    have h0 : (1 : ℝ) = ((((0 + 1 : ℕ) : ℂ)⁻¹)).re := by norm_num
    rw [h0]
    refine Finset.single_le_sum (f := fun i ↦ ((((i + 1 : ℕ) : ℂ)⁻¹)).re)
      (fun i _ ↦ ?_) (Finset.mem_range.2 (Nat.succ_pos k))
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    positivity
  have hlim := ge_of_tendsto hre (Eventually.of_forall hge)
  linarith

/-! ### Section 8: Theorem 2.8 — Monotonicity and Strict Inclusion $h_p \subset h_r$ -/

/-- Theorem 2.8 (inclusion): `h_p ⊆ h_r` whenever `1 ≤ p ≤ r`. -/
theorem pHahnSet_subset_of_le {p r : ℝ} (hp : 1 ≤ p) (hpr : p ≤ r) :
    pHahnSet p ⊆ pHahnSet r := by
  intro x hx
  have hx' := (memPHahn_def _ _).1 ((mem_pHahnSet_iff p x).1 hx)
  have hsum_p : Summable fun n ↦ ‖mTransform x n‖ ^ p := (memLpSeq_def _ _).1 hx'.2
  have hp0 : 0 < p := by linarith
  have ht0 := Metric.tendsto_atTop.1 hsum_p.tendsto_atTop_zero 1 zero_lt_one
  obtain ⟨N, hN⟩ := ht0
  have hle1 (k : ℕ) : ‖mTransform x (k + N)‖ ≤ 1 := by
    have hlt := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] at hlt
    calc ‖mTransform x (k + N)‖
        = (‖mTransform x (k + N)‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (1 : ℝ) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hlt.le (by positivity)
      _ = 1 := Real.one_rpow _
  have hsum_shift : Summable fun k ↦ ‖mTransform x (k + N)‖ ^ r := by
    refine ((summable_nat_add_iff N).2 hsum_p).of_nonneg_of_le
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r) fun k ↦ ?_
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hle1 k) hp0.le hpr
  have hsum_r : Summable fun n ↦ ‖mTransform x n‖ ^ r := (summable_nat_add_iff N).1 hsum_shift
  exact (mem_pHahnSet_iff r x).2 ((memPHahn_def _ _).2 ⟨hx'.1, (memLpSeq_def _ _).2 hsum_r⟩)

/-- Theorem 2.8 (strict inclusion): `h_p ⊂ h_r` whenever `1 ≤ p < r`. -/
theorem pHahnSet_ssubset_of_lt {p r : ℝ} (hp : 1 ≤ p) (hpr : p < r) :
    pHahnSet p ⊂ pHahnSet r := by
  refine ssubset_iff_subset_ne.2 ⟨pHahnSet_subset_of_le hp hpr.le, fun heq ↦ ?_⟩
  let y : ℕ → ℂ := fun n ↦ (((n + 1 : ℕ) : ℝ) ^ (-2 / (p + r)) : ℝ)
  have hpr_pos : 0 < p + r := by linarith
  have hr_pos : 0 < r := by linarith
  have hr_exp : 1 < (2 * r) / (p + r) := by
    rw [one_lt_div hpr_pos]
    linarith
  have hy_sum_r : Summable fun n : ℕ ↦ ‖y n‖ ^ r := by
    have hps := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hr_exp)
    refine hps.congr fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _),
      Nat.cast_add, Nat.cast_one]
    congr 2
    field_simp
  have hr1 : 1 ≤ r := hp.trans hpr.le
  have : Fact (1 ≤ ENNReal.ofReal r) := fact_one_le_ofReal hr1
  have hy_memℓp : Memℓp y (ENNReal.ofReal r) :=
    memℓp_gen (by rwa [ENNReal.toReal_ofReal hr_pos.le])
  let y_lp : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal r) := ⟨y, hy_memℓp⟩
  let x := (PHahnSpace.toLpEquiv r hr1).symm y_lp
  have hx_mem_r : (x : ℕ → ℂ) ∈ pHahnSet r := (mem_pHahnSet_iff r _).2 x.memPHahn
  rw [← heq] at hx_mem_r
  have hm_sum_p : Summable fun n : ℕ ↦ ‖mTransform (x : ℕ → ℂ) n‖ ^ p :=
    (memLpSeq_def _ _).1 ((memPHahn_def _ _).1 ((mem_pHahnSet_iff p _).1 hx_mem_r)).2
  have hm_eq (n : ℕ) : mTransform (x : ℕ → ℂ) n = y n := by
    have he := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal r) ↦ z n)
      ((PHahnSpace.toLpEquiv r hr1).apply_symm_apply y_lp)
    simpa only [PHahnSpace.toLpEquiv_apply] using he
  have hy_sum_p : Summable fun n : ℕ ↦ ‖y n‖ ^ p := by
    simpa only [← hm_eq] using hm_sum_p
  have hp_exp_lt : (2 * p) / (p + r) < 1 := by
    rw [div_lt_one hpr_pos]
    linarith
  have hharm : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹) := by
    refine hy_sum_p.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_neg_one ((n + 1 : ℕ) : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) ?_
    rw [show (-2 / (p + r)) * p = -((2 * p) / (p + r)) by ring]
    linarith
  have hharm0 : Summable fun n : ℕ ↦ (n : ℝ)⁻¹ :=
    (summable_nat_add_iff 1).1 (by simpa only [Nat.cast_add, Nat.cast_one] using hharm)
  exact Real.not_summable_natCast_inv hharm0

end Papers.arxiv_1401_2475
