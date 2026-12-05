module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murat Kirişci, "The sequence space bv and
   some applications", arXiv:1403.1720, https://arxiv.org/abs/1403.1720. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_1720.CesaroBV

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Standing-Hypothesis Non-Vacuity and Literal-Statement Disproofs (`arXiv:1403.1720`)

This module proves, under standard Lean axioms only:

1. Standing-hypothesis non-vacuity for the spaces `bv(C)`, `bv(G)`, and `bv(R)` on genuine
   non-trivial weights and nonzero sequences (`nonvacuity_bvCSeq`, `nonvacuity_bvGSeq`,
   `nonvacuity_bvRSeq`).
2. Counterexamples refuting every literal un-repaired theorem statement in Sections 3.1–3.3 of
   Murat Kirişci's *The Sequence Space `bv` and Some Applications* (`arXiv:1403.1720`), covering
   basis definitions, `α`-, `β`-, and `γ`-dual characterizations, and left/right matrix
   transformations for `bv(C)`, `bv(G)`, and `bv(R)`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_1403_1720

open SequenceSpace

/-! ### Private Analytic and Sequence Helpers -/

section Helpers

private lemma not_summable_of_eventually_ge_pos {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN : ∀ n ≥ N, c ≤ f n) : ¬ Summable f := fun hf ↦ by
  have hle : c ≤ 0 := ge_of_tendsto hf.tendsto_atTop_zero (eventually_atTop.2 ⟨N, hN⟩)
  linarith

private lemma not_summable_inv_nat_add_one : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := fun h ↦
  Real.not_summable_natCast_inv <| (summable_nat_add_iff 1).1 <| by
    simpa [Nat.cast_add, Nat.cast_one] using h

private lemma norm_nat_add_one (n : ℕ) : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
  rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
  push_cast; rfl

private lemma not_memL1Seq_inv_nat_add_one : ¬ MemL1Seq (fun n : ℕ ↦ ((n + 1 : ℂ))⁻¹) := fun h ↦
  not_summable_inv_nat_add_one <| ((memL1Seq_def _).1 h).congr fun n ↦ by
    rw [norm_inv, norm_nat_add_one]

private lemma not_memBSSeq_inv_nat_add_one : ¬ MemBSSeq (fun n : ℕ ↦ ((n + 1 : ℂ))⁻¹) := by
  intro h
  obtain ⟨M, hM⟩ := (memBSSeq_def _).1 h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
  refine not_summable_inv_nat_add_one
    (summable_of_sum_range_le (c := M) (fun _ ↦ by positivity) fun N ↦ ?_)
  cases N with
  | zero => simpa using hM0
  | succ m =>
    have hle : ‖∑ k ∈ Finset.range (m + 1), ((k + 1 : ℂ))⁻¹‖ ≤ M := hM ⟨m, rfl⟩
    have hcast : ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℂ))⁻¹ =
        (((∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1)⁻¹) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hle
    exact hle

private lemma not_memL1Seq_constOne : ¬ MemL1Seq (constOneSeq : ℕ → ℂ) :=
  fun h ↦ not_summable_of_eventually_ge_pos zero_lt_one (N := 0) (fun _ _ ↦ by simp)
    ((memL1Seq_def _).1 h)

private lemma not_memC0Seq_constOne : ¬ MemC0Seq (constOneSeq : ℕ → ℂ) := fun h ↦ by
  have h0 := (memC0Seq_def _).1 h
  rw [constOneSeq_def] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

private lemma not_memConvergentSeq_altOne : ¬ MemConvergentSeq (fun n : ℕ ↦ (-1 : ℂ) ^ n) := by
  intro h
  obtain ⟨L, hL⟩ := (memConvergentSeq_def _).1 h
  have hdiff : Tendsto (fun n ↦ (-1 : ℂ) ^ (n + 1) - (-1 : ℂ) ^ n) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.1 hdiff
  have h2 (n : ℕ) : ‖(-1 : ℂ) ^ (n + 1) - (-1 : ℂ) ^ n‖ = 2 := by
    rw [show (-1 : ℂ) ^ (n + 1) - (-1 : ℂ) ^ n = (-1 : ℂ) ^ n * (-2 : ℂ) by rw [pow_succ]; ring,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_neg]
    norm_num
  have h02 : (2 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (h2 n).symm) hnorm
  norm_num at h02

private lemma memL1Seq_unitSeq (k : ℕ) : MemL1Seq (unitSeq k : ℕ → ℂ) :=
  (memL1Seq_def _).2 <| summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
    simp [show j ≠ k by simpa using hj]

private lemma memBvCSeq_constOne : memBvCSeq ℂ (constOneSeq : ℕ → ℂ) := by
  have h : (constOneSeq : ℕ → ℂ) = bvCStepSeq ℂ 0 := funext fun n ↦ by cases n <;> simp
  rw [h]; exact memBvCSeq_bvCStepSeq 0

private lemma memBvRSeq_constOne : memBvRSeq ℂ (fun _ ↦ 1) (constOneSeq : ℕ → ℂ) := by
  have h := memBvCSeq_constOne
  rwa [memBvCSeq_def, cesaroMatrix_def, ← memBvRSeq_def] at h

private lemma sum_range_inv_mul_succ {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (m : ℕ) :
    ∑ r ∈ Finset.range m, ((r + 1 : 𝕜) * (r + 2 : 𝕜))⁻¹ = 1 - (m + 1 : 𝕜)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (m : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have h2 : (m : 𝕜) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    push_cast
    rw [show (m : 𝕜) + 1 + 1 = (m : 𝕜) + 2 by ring]
    field_simp [h1, h2]
    ring

private lemma summable_inv_mul_succ : Summable (fun r : ℕ ↦ ((r + 1 : ℝ) * (r + 2 : ℝ))⁻¹) :=
  summable_of_sum_range_le (c := 1) (fun _ ↦ by positivity) fun m ↦ by
    rw [sum_range_inv_mul_succ (𝕜 := ℝ)]
    have : (0 : ℝ) ≤ (m + 1 : ℝ)⁻¹ := by positivity
    linarith

private lemma sum_altHarmonic_even (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k / ((k : ℝ) + 1) =
      ∑ r ∈ Finset.range m, ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 2))⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have hev : (-1 : ℝ) ^ (2 * m) = 1 := (even_two_mul m).neg_one_pow
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, hev, one_mul]
    rw [hev, hodd]
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma summable_altHarmonic_pair :
    Summable (fun r : ℕ ↦ ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 2))⁻¹) :=
  summable_inv_mul_succ.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦
    inv_anti₀ (by positivity) (by nlinarith)

private lemma memCSSeq_altHarmonic :
    MemCSSeq (fun k : ℕ ↦ (-1 : ℂ) ^ k / (k + 1 : ℂ)) := by
  let pair : ℕ → ℝ := fun r ↦ ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 2))⁻¹
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / ((k : ℝ) + 1)
  have hdiv2 : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hlim_base := summable_altHarmonic_pair.hasSum.tendsto_sum_nat.comp hdiv2
  have hrem_le (n : ℕ) :
      |S n - ∑ r ∈ Finset.range (n / 2), pair r| ≤ (((n / 2 : ℕ) : ℝ) + 1)⁻¹ := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv, show m + m = 2 * m by omega]
      have hS : S (2 * m) = (∑ r ∈ Finset.range m, pair r) + 1 / (2 * (m : ℝ) + 1) := by
        dsimp only [S]
        rw [Finset.sum_range_succ, sum_altHarmonic_even m, (even_two_mul m).neg_one_pow]
        push_cast; rfl
      rw [hS, add_sub_cancel_left, abs_of_nonneg (by positivity), one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    · subst hm
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      have hS : S (2 * m + 1) = (∑ r ∈ Finset.range m, pair r) + pair m := by
        dsimp only [S]
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, sum_altHarmonic_even (m + 1),
          Finset.sum_range_succ]
      rw [hS, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by nlinarith)
  have hinv_zero : Tendsto (fun n : ℕ ↦ (((n / 2 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
      hdiv2
  have hrem_zero : Tendsto (fun n ↦ S n - ∑ r ∈ Finset.range (n / 2), pair r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hrem_le n)
      hinv_zero
  have hS_lim : Tendsto S atTop (𝓝 (∑' r, pair r)) := by
    have h := hlim_base.add hrem_zero; rw [add_zero] at h
    exact h.congr fun n ↦ by simp only [Function.comp_apply]; ring
  refine (memCSSeq_def _).2 ⟨((∑' r, pair r : ℝ) : ℂ), ?_⟩
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hS_lim).congr fun n ↦ ?_
  simp only [Function.comp_apply, S]; push_cast; rfl

private lemma norm_partialSum_altHarmonic_ge_half (n : ℕ) :
    (1 / 2 : ℝ) ≤ ‖∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (k + 1 : ℂ)‖ := by
  let pair : ℕ → ℝ := fun r ↦ ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 2))⁻¹
  have hpair_ge (m : ℕ) (hm : 1 ≤ m) : (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.range m, pair r :=
    calc (1 / 2 : ℝ) = pair 0 := by simp [pair]
      _ ≤ ∑ r ∈ Finset.range m, pair r :=
          Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_range.2 hm)
  have hreal : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      rw [show m + m = 2 * m by omega, Finset.sum_range_succ, sum_altHarmonic_even m,
        (even_two_mul m).neg_one_pow]
      cases m with
      | zero => simp; norm_num
      | succ r =>
        have h1 := hpair_ge (r + 1) (by omega)
        have h2 : (0 : ℝ) ≤ 1 / (((2 * (r + 1) : ℕ) : ℝ) + 1) := by positivity
        linarith
    · subst hm
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, sum_altHarmonic_even (m + 1)]
      exact hpair_ge (m + 1) (by omega)
  have hcast : ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (k + 1 : ℂ) =
      (((∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / ((k : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact hreal

private lemma sum_range_two_pow (m : ℕ) : ∑ k ∈ Finset.range m, (2 : ℝ) ^ k = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma rieszWeights_two_pow (n : ℕ) :
    rieszWeights (fun k : ℕ ↦ (2 : ℝ) ^ k) n = 2 ^ (n + 1) - 1 := by
  rw [rieszWeights_def, sum_range_two_pow]

private lemma norm_rieszWeights_two_pow_ratio_le_two (n : ℕ) :
    ‖((rieszWeights (fun k : ℕ ↦ (2 : ℝ) ^ k) n / (2 : ℝ) ^ n : ℝ) : ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, rieszWeights_two_pow]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2 (by rw [pow_succ]; linarith)

private lemma memMatrixClass_unitCol0_bvC :
    MemMatrixClass (fun _ k ↦ if k = 0 then (1 : ℂ) else 0)
      {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | memBvCSeq ℂ x} := by
  let B : ℕ → ℕ → ℂ := fun _ k ↦ if k = 0 then 1 else 0
  rw [memMatrixClass_right_bvC_iff]
  have hΦB (n k : ℕ) : triMatrixMul (cesaroPhiMatrix ℂ) B n k = if n = 0 ∧ k = 0 then 1 else 0 := by
    cases n with
    | zero => rw [triMatrixMul_cesaroPhiMatrix_zero]; simp [B]
    | succ m =>
      rw [triMatrixMul_cesaroPhiMatrix_succ]
      by_cases hk : k = 0
      · subst hk
        simp only [B, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.succ_ne_zero, false_and]
        have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have h2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
        push_cast; field_simp [h1, h2]; ring
      · simp [B, hk]
  rw [memMatrixClass_l1_l1_iff]
  refine ⟨fun k ↦ summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [hΦB]; simp [show n ≠ 0 by simpa using hn],
    1, Set.forall_mem_range.2 fun k ↦ ?_⟩
  rw [tsum_eq_single 0 (fun n hn ↦ by rw [hΦB]; simp [hn]), hΦB]
  by_cases hk : k = 0 <;> simp [hk]

private lemma row_shift_mem_betaDual (X : Set (ℕ → ℂ)) (n : ℕ) :
    (fun k : ℕ ↦ if k = n + 1 then (1 : ℂ) else 0) ∈ betaDual X :=
  mem_betaDual_iff.2 fun x _ ↦ (memCSSeq_def _).2 ⟨x (n + 1),
    tendsto_atTop_of_eventually_const (i₀ := n + 1) fun m hm ↦ by
      rw [Finset.sum_eq_single (n + 1)]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro h; exact (h (Finset.mem_range.2 (by omega))).elim⟩

private lemma memMatrixClass_shift_l1_c0 :
    MemMatrixClass (fun n k : ℕ ↦ if k = n + 1 then (1 : ℂ) else 0)
      {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | MemC0Seq x} := by
  rw [memMatrixClass_l1_c0_iff]
  refine ⟨⟨1, Set.forall_mem_range.2 fun p ↦ by split_ifs <;> simp⟩,
    fun k ↦ (memC0Seq_def _).2 (tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ by
      simp [show k ≠ n + 1 by omega])⟩

private lemma matrixTransform_shift_constOne :
    matrixTransform (fun n k : ℕ ↦ if k = n + 1 then (1 : ℂ) else 0) constOneSeq =
      constOneSeq := by
  ext n
  rw [matrixTransform_apply,
    show (fun k ↦ (if k = n + 1 then (1 : ℂ) else 0) * constOneSeq k) =
      fun k ↦ (constOneSeq : ℕ → ℂ) k * unitSeq (n + 1) k from funext fun k ↦ by
        simp [unitSeq_apply],
    seriesLim_mul_unitSeq]
  simp

end Helpers

/-! ### Section 1: Standing-Hypothesis Non-Vacuity (`bv(C)`, `bv(G)`, `bv(R)`) -/

section NonVacuity

/-- Standing-hypothesis non-vacuity for `bv(C)`: both `BvCSeq ℂ` and `BvCSeq ℝ` are nontrivial
Banach BK-spaces, and the constant-one sequence is a nonzero element of `bv(C)`. -/
theorem nonvacuity_bvCSeq :
    Nontrivial (BvCSeq ℂ) ∧ Nontrivial (BvCSeq ℝ) ∧
      memBvCSeq ℂ (constOneSeq : ℕ → ℂ) ∧ (constOneSeq : ℕ → ℂ) ≠ 0 := by
  have hC : Nontrivial (BvCSeq ℂ) := ⟨⟨bvCSchauderBasis ℂ 0, 0, fun h ↦ by
    have h0 := congr_fun (congr_arg (bvCToSeqLM ℂ) h) 0; simp at h0⟩⟩
  have hR : Nontrivial (BvCSeq ℝ) := ⟨⟨bvCSchauderBasis ℝ 0, 0, fun h ↦ by
    have h0 := congr_fun (congr_arg (bvCToSeqLM ℝ) h) 0; simp at h0⟩⟩
  exact ⟨hC, hR, memBvCSeq_constOne, fun h ↦ by have h0 := congr_fun h 0; simp at h0⟩

/-- Standing-hypothesis non-vacuity for `bv(G)`: the non-constant geometric weight
`u_n = 2⁻ⁿ`, `v_k = 1` satisfies `u, v ∈ U`, yields a nontrivial Banach BK-space `BvGSeq`, and
contains the nonzero basis vector `bvGStepSeq u v 0`. -/
theorem nonvacuity_bvGSeq :
    let u : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
    let v : ℕ → ℂ := fun _ ↦ 1
    ∃ (hu : ∀ k, u k ≠ 0) (hv : ∀ k, v k ≠ 0),
      u 0 ≠ u 1 ∧ Nontrivial (BvGSeq u v hu hv) ∧
        memBvGSeq u v (bvGStepSeq u v 0) ∧ bvGStepSeq u v 0 ≠ 0 := by
  let u : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
  let v : ℕ → ℂ := fun _ ↦ 1
  have hu : ∀ k, u k ≠ 0 := fun k ↦ pow_ne_zero k (inv_ne_zero two_ne_zero)
  have hv : ∀ k, v k ≠ 0 := fun _ ↦ one_ne_zero
  have hnt : Nontrivial (BvGSeq u v hu hv) := ⟨⟨bvGSchauderBasis hu hv 0, 0, fun h ↦ by
    have h0 := congr_fun (congr_arg (bvGToSeqLM hu hv) h) 0; simp [u, v] at h0⟩⟩
  exact ⟨hu, hv, by simp, hnt, memBvGSeq_bvGStepSeq hu hv 0,
    fun h ↦ by have h0 := congr_fun h 0; simp at h0⟩

/-- Standing-hypothesis non-vacuity for `bv(R)`: the non-constant positive weight `q_n = 2ⁿ`
satisfies `∀ k, 0 < q k`, yields a nontrivial Banach BK-space `BvRSeq ℂ`, and contains the nonzero
basis vector `bvRStepSeq ℂ q 0`. -/
theorem nonvacuity_bvRSeq :
    let q : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    ∃ hq : ∀ k, 0 < q k,
      q 0 ≠ q 1 ∧ Nontrivial (BvRSeq ℂ hq) ∧
        memBvRSeq ℂ q (bvRStepSeq ℂ q 0) ∧ bvRStepSeq ℂ q 0 ≠ 0 := by
  let q : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hq : ∀ k, 0 < q k := fun k ↦ by positivity
  have hnt : Nontrivial (BvRSeq ℂ hq) := ⟨⟨bvRSchauderBasis ℂ hq 0, 0, fun h ↦ by
    have h0 := congr_fun (congr_arg (bvRToSeqLM ℂ hq) h) 0; simp [q] at h0⟩⟩
  exact ⟨hq, by simp, hnt, memBvRSeq_bvRStepSeq hq 0,
    fun h ↦ by have h0 := congr_fun h 0; simp at h0⟩

end NonVacuity

/-! ### Section 2: §3.1 `bv(C)` Literal-Statement Disproofs -/

section RefuteBvC

/-- **Disproof of the literal `bv(C)` basis formula**: swapping the `n < k` and `n > k` branches of
`t⁽ᵏ⁾` violates the expansion `x = ∑_k (Φ x)_k t⁽ᵏ⁾` at `x = e⁽⁰⁾ ∈ bv(C)` (whose coordinate `0`
partial sums converge to `0 ≠ 1`), and `Φ t⁽¹⁾ ≠ e⁽¹⁾`. -/
theorem refute_bvC_basis_literal :
    let t_src : ℕ → ℕ → ℂ := fun k n ↦
      if n = k then (k + 1 : ℂ) else if n < k then 1 else 0
    memBvCSeq ℂ (unitSeq 0 : ℕ → ℂ) ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
        matrixTransform (cesaroPhiMatrix ℂ) (unitSeq 0) k * t_src k 0) atTop (𝓝 0) ∧
      ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
        matrixTransform (cesaroPhiMatrix ℂ) (unitSeq 0) k * t_src k 0)
        atTop (𝓝 ((unitSeq 0 : ℕ → ℂ) 0)) ∧
      matrixTransform (cesaroPhiMatrix ℂ) (t_src 1) ≠ unitSeq 1 := by
  let t_src : ℕ → ℕ → ℂ := fun k n ↦
    if n = k then (k + 1 : ℂ) else if n < k then 1 else 0
  have hΦ_lt : IsLowerTriangularMatrix (cesaroPhiMatrix ℂ) :=
    ((isTriangleMatrix_def _).1 (isTriangleMatrix_cesaroPhiMatrix ℂ)).1
  have he0_mem : memBvCSeq ℂ (unitSeq 0 : ℕ → ℂ) := by
    rw [memBvCSeq_def, cesaroMatrix_def, ← memBvRSeq_def, memBvRSeq_def, rieszMatrix_def,
      ← memBvGSeq_def, memBvGSeq_iff_mem_matrixDomain_gamma, ← rieszSigmaMatrix_def,
      ← cesaroPhiMatrix_def, mem_matrixDomain_iff]
    refine ⟨fun n ↦ hΦ_lt.memCSSeq_mul _ n, ?_⟩
    rw [Set.mem_ofPred_eq, matrixTransform_unitSeq, memL1Seq_def, ← summable_nat_add_iff 1]
    refine summable_inv_mul_succ.congr fun m ↦ ?_
    rw [cesaroPhiMatrix_succ_apply, ite_eq_left_iff.mpr (fun h ↦ (h (Nat.succ_pos m)).elim),
      norm_neg, norm_inv, norm_mul, norm_nat_add_one,
      show (m + 2 : ℂ) = (((m + 1 : ℕ) : ℂ) + 1) by push_cast; ring, norm_nat_add_one]
    push_cast; ring
  have hpart (N : ℕ) :
      ∑ k ∈ Finset.range (N + 1),
        matrixTransform (cesaroPhiMatrix ℂ) (unitSeq 0) k * t_src k 0 = ((N + 1 : ℂ))⁻¹ := by
    rw [Finset.sum_range_succ']
    have h0 : matrixTransform (cesaroPhiMatrix ℂ) (unitSeq 0) 0 * t_src 0 0 = 1 := by
      rw [matrixTransform_unitSeq]; dsimp only; rw [cesaroPhiMatrix_zero]; simp [t_src]
    have hrest : ∑ k ∈ Finset.range N,
        matrixTransform (cesaroPhiMatrix ℂ) (unitSeq 0) (k + 1) * t_src (k + 1) 0 =
        -(1 - ((N + 1 : ℂ))⁻¹) := by
      rw [← sum_range_inv_mul_succ (𝕜 := ℂ) N, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [matrixTransform_unitSeq]; dsimp only; rw [cesaroPhiMatrix_succ_apply]
      have hpos : 0 < k + 1 := Nat.succ_pos k
      simp [t_src, hpos]
    rw [h0, hrest]; ring
  have htend0 : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
      matrixTransform (cesaroPhiMatrix ℂ) (unitSeq 0) k * t_src k 0) atTop (𝓝 0) := by
    simp_rw [hpart]
    have hR : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hR).congr fun N ↦ by
        simp only [Function.comp_apply]; push_cast; rfl
  have hnot : ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
      matrixTransform (cesaroPhiMatrix ℂ) (unitSeq 0) k * t_src k 0)
      atTop (𝓝 ((unitSeq 0 : ℕ → ℂ) 0)) := fun h ↦ by
    have h01 := tendsto_nhds_unique htend0 h; simp at h01
  have hne1 : matrixTransform (cesaroPhiMatrix ℂ) (t_src 1) ≠ unitSeq 1 := fun h ↦ by
    have h0 := congr_fun h 0
    rw [hΦ_lt.matrixTransform_apply, Finset.sum_range_one, cesaroPhiMatrix_zero] at h0
    simp [t_src] at h0
  exact ⟨he0_mem, htend0, hnot, hne1⟩

/-- **Disproof of the literal `bv(C)^α` formula**: writing `a_k` instead of `a_n` for `k < n` makes
`e⁽⁰⁾ ∈ bv(C)^α` fail the column-`0` `ℓ₁`-summability condition (`b_{n,0} = 1` for all `n`). -/
theorem refute_bvC_alphaDual_literal :
    let b_src : (ℕ → ℂ) → ℕ → ℕ → ℂ := fun a n k ↦
      if k = n then (n + 1 : ℂ) * a n else if k < n then a k else 0
    (unitSeq 0 : ℕ → ℂ) ∈ alphaDual {x : ℕ → ℂ | memBvCSeq ℂ x} ∧
      ¬ Summable fun n ↦ ‖b_src (unitSeq 0) n 0‖ := by
  let b_src : (ℕ → ℂ) → ℕ → ℕ → ℂ := fun a n k ↦
    if k = n then (n + 1 : ℂ) * a n else if k < n then a k else 0
  have hmem : (unitSeq 0 : ℕ → ℂ) ∈ alphaDual {x : ℕ → ℂ | memBvCSeq ℂ x} := by
    rw [mem_alphaDual_bvC_iff]
    refine ⟨memL1Seq_unitSeq 0, (memLInftySeq_def _).2 ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩⟩
    cases n <;> simp
  have hdiv : ¬ Summable fun n ↦ ‖b_src (unitSeq 0) n 0‖ :=
    not_summable_of_eventually_ge_pos zero_lt_one (N := 0) fun n _ ↦ by cases n <;> simp [b_src]
  exact ⟨hmem, hdiv⟩

/-- **Disproof of the literal `bv(C)^β` and `bv(C)^γ` characterizations**:
1. With the literal `k > n` (`n < k`) branch in `d_{nk}`, the harmonic sequence `a_k = (k + 1)⁻¹`
   satisfies both `d₂` and `d₃` yet lies outside `bv(C)^γ` (hence outside `bv(C)^β`).
2. Even after swapping `k > n` to `k < n` (or using the true `betaCesaroMatrix`), the alternating
   harmonic sequence `a'_k = (-1)^k / (k + 1)` belongs to `bv(C)^β ⊆ bv(C)^γ` yet fails the column
   `ℓ₁`-sum condition `d₃` at `k = 0`. -/
theorem refute_bvC_beta_gamma_dual_literal :
    let d_src : (ℕ → ℂ) → ℕ → ℕ → ℂ := fun a n k ↦
      if k = n then (n + 1 : ℂ) * a n
      else if n < k then ∑ j ∈ Finset.Icc k n, a j else 0
    let d_swap : (ℕ → ℂ) → ℕ → ℕ → ℂ := fun a n k ↦
      if k = n then (n + 1 : ℂ) * a n
      else if k < n then ∑ j ∈ Finset.Icc k n, a j else 0
    let a : ℕ → ℂ := fun k ↦ ((k + 1 : ℂ))⁻¹
    let a' : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k / (k + 1 : ℂ)
    ((∀ k, MemConvergentSeq fun n ↦ d_src a n k) ∧
      (∀ k, Summable fun n ↦ ‖d_src a n k‖) ∧
      BddAbove (Set.range fun k ↦ ∑' n, ‖d_src a n k‖) ∧
      a ∉ gammaDual {x : ℕ → ℂ | memBvCSeq ℂ x} ∧
      a ∉ betaDual {x : ℕ → ℂ | memBvCSeq ℂ x}) ∧
    (a' ∈ betaDual {x : ℕ → ℂ | memBvCSeq ℂ x} ∧
      a' ∈ gammaDual {x : ℕ → ℂ | memBvCSeq ℂ x} ∧
      ¬ Summable (fun n ↦ ‖d_swap a' n 0‖) ∧
      ¬ Summable (fun n ↦ ‖betaCesaroMatrix ℂ a' n 0‖)) := by
  let d_src : (ℕ → ℂ) → ℕ → ℕ → ℂ := fun a n k ↦
    if k = n then (n + 1 : ℂ) * a n else if n < k then ∑ j ∈ Finset.Icc k n, a j else 0
  let d_swap : (ℕ → ℂ) → ℕ → ℕ → ℂ := fun a n k ↦
    if k = n then (n + 1 : ℂ) * a n else if k < n then ∑ j ∈ Finset.Icc k n, a j else 0
  let a : ℕ → ℂ := fun k ↦ ((k + 1 : ℂ))⁻¹
  let a' : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k / (k + 1 : ℂ)
  have hd_src (n k : ℕ) : d_src a n k = if n = k then 1 else 0 := by
    by_cases h : n = k
    · subst h
      have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp [d_src, a, mul_inv_cancel₀ hne]
    · simp only [d_src, ne_comm.1 h, h, ↓reduceIte]
      split_ifs with hlt
      · rw [Finset.Icc_eq_empty (not_le.2 hlt), Finset.sum_empty]
      · rfl
  have hd2 : ∀ k, MemConvergentSeq fun n ↦ d_src a n k := fun k ↦ (memConvergentSeq_def _).2 ⟨0,
    tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ by
      rw [hd_src]; simp [show n ≠ k by omega]⟩
  have hd3_sum : ∀ k, Summable fun n ↦ ‖d_src a n k‖ := fun k ↦
    summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
      rw [hd_src]; simp [show n ≠ k by simpa using hn]
  have hd3_bdd : BddAbove (Set.range fun k ↦ ∑' n, ‖d_src a n k‖) :=
    ⟨1, Set.forall_mem_range.2 fun k ↦ by
      rw [tsum_eq_single k (fun n hn ↦ by rw [hd_src]; simp [hn]), hd_src]; simp⟩
  have ha_ngamma : a ∉ gammaDual {x : ℕ → ℂ | memBvCSeq ℂ x} := fun h ↦
    not_memBSSeq_inv_nat_add_one ((mem_gammaDual_bvC_iff a).1 h).1
  have ha'_beta : a' ∈ betaDual {x : ℕ → ℂ | memBvCSeq ℂ x} := by
    rw [mem_betaDual_bvC_iff]
    refine ⟨memCSSeq_altHarmonic, (memLInftySeq_def _).2 ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩⟩
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp [a', mul_div_cancel₀ _ hne]
  have hd_swap_eq (n : ℕ) : d_swap a' n 0 = ∑ j ∈ Finset.range (n + 1), a' j := by
    cases n with
    | zero => simp [d_swap]
    | succ m =>
      simp only [d_swap, (Nat.succ_pos m).ne, Nat.succ_pos, ↓reduceIte]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega)
        fun _ _ ↦ rfl
  have hbeta_eq (n : ℕ) : betaCesaroMatrix ℂ a' n 0 = ∑ j ∈ Finset.range (n + 1), a' j := by
    rw [betaCesaroMatrix_apply]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.cast_zero, zero_add, one_mul]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hnsum_swap : ¬ Summable fun n ↦ ‖d_swap a' n 0‖ :=
    not_summable_of_eventually_ge_pos (by norm_num : (0 : ℝ) < 1 / 2) (N := 0) fun n _ ↦ by
      rw [hd_swap_eq]; exact norm_partialSum_altHarmonic_ge_half n
  have hnsum_true : ¬ Summable fun n ↦ ‖betaCesaroMatrix ℂ a' n 0‖ :=
    not_summable_of_eventually_ge_pos (by norm_num : (0 : ℝ) < 1 / 2) (N := 0) fun n _ ↦ by
      rw [hbeta_eq]; exact norm_partialSum_altHarmonic_ge_half n
  exact ⟨⟨hd2, hd3_sum, hd3_bdd, ha_ngamma, fun h ↦ ha_ngamma (betaDual_subset_gammaDual _ h)⟩,
    ⟨ha'_beta, betaDual_subset_gammaDual _ ha'_beta, hnsum_swap, hnsum_true⟩⟩

/-- **Disproof of the literal `(bv(C) : Y)` matrix characterization**: defining
`e_{nk} = ∑_{j=0}^{k-1} a_{nj} + (k + 1) a_{nk}` (prefix sum instead of tail sum) allows an
explicit matrix `A` with all rows in `bv(C)^β` and `E ∈ (ℓ₁ : c₀)` while `A e = e ∉ c₀`. -/
theorem refute_bvC_mtrtrf1_literal :
    let A : ℕ → ℕ → ℂ := fun n k ↦
      if n = 0 then (if k = 0 then 1 else 0)
      else if k < n then 0
      else if k = n then ((n + 1 : ℂ))⁻¹
      else (n : ℂ) / ((k : ℂ) * (k + 1 : ℂ))
    let e_src : ℕ → ℕ → ℂ := fun n k ↦
      (∑ j ∈ Finset.range k, A n j) + (k + 1 : ℂ) * A n k
    let Y : Set (ℕ → ℂ) := {x | MemC0Seq x}
    (∀ n, A n ∈ betaDual {x : ℕ → ℂ | memBvCSeq ℂ x}) ∧
      MemMatrixClass e_src {x : ℕ → ℂ | MemL1Seq x} Y ∧
      ¬ MemMatrixClass A {x : ℕ → ℂ | memBvCSeq ℂ x} Y := by
  let A : ℕ → ℕ → ℂ := fun n k ↦
    if n = 0 then (if k = 0 then 1 else 0)
    else if k < n then 0
    else if k = n then ((n + 1 : ℂ))⁻¹
    else (n : ℂ) / ((k : ℂ) * (k + 1 : ℂ))
  let e_src : ℕ → ℕ → ℂ := fun n k ↦
    (∑ j ∈ Finset.range k, A n j) + (k + 1 : ℂ) * A n k
  have hsum_A (m : ℕ) : ∀ r : ℕ,
      ∑ j ∈ Finset.range (m + 1 + r), A (m + 1) j = 1 - (m + 1 : ℂ) / ((m + 1 + r : ℕ) : ℂ) := by
    intro r
    induction r with
    | zero =>
      have h0 : ∑ j ∈ Finset.range (m + 1), A (m + 1) j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [A, Finset.mem_range.1 hj]
      have hne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [add_zero, h0, Nat.cast_add, Nat.cast_one, div_self hne, sub_self]
    | succ r ih =>
      rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by omega, Finset.sum_range_succ, ih]
      set k := m + 1 + r
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hk1' : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hA : A (m + 1) k = (m + 1 : ℂ) / ((k : ℂ) * ((k : ℂ) + 1)) ∨
          (r = 0 ∧ A (m + 1) k = ((m + 1 : ℂ) + 1)⁻¹) := by
        cases r with
        | zero => right; exact ⟨rfl, by simp [A, k]⟩
        | succ s =>
          left
          have hlt : ¬ k < m + 1 := by omega
          have hne : k ≠ m + 1 := by omega
          simp [A, hlt, hne]
      rcases hA with hAk | ⟨rfl, hAk⟩
      · rw [hAk, Nat.cast_succ]; field_simp [hk0, hk1']; ring
      · have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have h2 : (m : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
        rw [hAk]; simp only [k, add_zero, Nat.cast_add, Nat.cast_one]
        field_simp [h1, h2]; ring
  have hA_cs (n : ℕ) : Tendsto (fun m ↦ ∑ k ∈ Finset.range (m + 1), A n k) atTop (𝓝 1) := by
    cases n with
    | zero =>
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ ↦ ?_
      rw [Finset.sum_eq_single 0]
      · simp [A]
      · intro k _ hk0; simp [A, hk0]
      · intro h; exact (h (Finset.mem_range.2 (Nat.succ_pos m))).elim
    | succ m =>
      rw [← tendsto_add_atTop_iff_nat (m + 1)]
      have hEq (r : ℕ) :
          ∑ k ∈ Finset.range (r + (m + 1) + 1), A (m + 1) k =
            1 - (m + 1 : ℂ) / ((m + 1 + (r + 1) : ℕ) : ℂ) := by
        simpa only [show r + (m + 1) + 1 = m + 1 + (r + 1) by omega] using hsum_A m (r + 1)
      simp_rw [hEq]
      have hdiv0 : Tendsto (fun r : ℕ ↦ (m + 1 : ℂ) / ((m + 1 + (r + 1) : ℕ) : ℂ)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun r : ℕ ↦ m + 1 + (r + 1)) atTop atTop :=
          tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun r hr ↦ by omega⟩
        have hR : Tendsto (fun r : ℕ ↦ ((m : ℝ) + 1) * ((m + 1 + (r + 1) : ℕ) : ℝ)⁻¹)
            atTop (𝓝 0) := by
          simpa only [mul_zero, Function.comp_apply] using
            (tendsto_const_nhds (x := (m : ℝ) + 1)).mul
              (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnat))
        simpa [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hR).congr fun r ↦ by
            simp only [Function.comp_apply, div_eq_mul_inv]; push_cast; rfl
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv0
  have hA_beta : ∀ n, A n ∈ betaDual {x : ℕ → ℂ | memBvCSeq ℂ x} := fun n ↦ by
    rw [mem_betaDual_bvC_iff]
    refine ⟨(memCSSeq_def _).2 ⟨1, hA_cs n⟩,
      (memLInftySeq_def _).2 ⟨1, Set.forall_mem_range.2 fun k ↦ ?_⟩⟩
    cases n with
    | zero => cases k <;> simp [A]
    | succ m =>
      by_cases hlt : k < m + 1
      · simp [A, hlt]
      · by_cases heq : k = m + 1
        · subst heq
          have hne : ((m + 1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
          simp only [A, Nat.succ_ne_zero, lt_self_iff_false, ↓reduceIte]
          rw [mul_inv_cancel₀ hne, norm_one]
        · have hgt : m + 1 < k := by omega
          have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          simp only [A, Nat.succ_ne_zero, hlt, heq, ↓reduceIte]
          rw [show (k + 1 : ℂ) * (((m + 1 : ℕ) : ℂ) / ((k : ℂ) * (k + 1 : ℂ))) =
              ((((m + 1 : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; field_simp [hk0, hk1],
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (div_le_one hk_pos).2 (by exact_mod_cast hgt.le)
  have he_val (n k : ℕ) : e_src n k = if k < n then 0 else 1 := by
    cases n with
    | zero =>
      cases k with
      | zero => simp [e_src, A]
      | succ k =>
        simp only [e_src, A, Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0; simp [hj0]
        · intro h; exact (h (Finset.mem_range.2 (Nat.succ_pos k))).elim
    | succ m =>
      by_cases hlt : k < m + 1
      · have hsum0 : ∑ j ∈ Finset.range k, A (m + 1) j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [A, lt_trans (Finset.mem_range.1 hj) hlt]
        simp only [e_src, hlt, ↓reduceIte]
        rw [hsum0]; simp [A, hlt]
      · simp only [e_src, hlt, ↓reduceIte]
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
        rw [hsum_A m r]
        set j := m + 1 + r
        have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        have hj1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        cases r with
        | zero =>
          simp only [A, Nat.succ_ne_zero, lt_self_iff_false, ↓reduceIte, j, add_zero]
          have hne1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          have hne2 : ((m + 1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
          rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl]
          field_simp [hne1, hne2]; ring
        | succ s =>
          have hlt' : ¬ j < m + 1 := by omega
          have hne' : j ≠ m + 1 := by omega
          simp only [A, Nat.succ_ne_zero, hlt', hne', ↓reduceIte]
          field_simp [hj0, hj1]; push_cast; ring
  have he_class : MemMatrixClass e_src {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | MemC0Seq x} := by
    rw [memMatrixClass_l1_c0_iff]
    refine ⟨⟨1, Set.forall_mem_range.2 fun p ↦ by rw [he_val]; split_ifs <;> simp⟩,
      fun k ↦ (memC0Seq_def _).2 (tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ by
        rw [he_val]; simp [show k < n by omega])⟩
  have hA_not : ¬ MemMatrixClass A {x : ℕ → ℂ | memBvCSeq ℂ x} {x : ℕ → ℂ | MemC0Seq x} :=
    fun hA ↦ by
      have hAe : MemC0Seq (matrixTransform A constOneSeq) :=
        (memMatrixClass_iff.1 hA).2 constOneSeq memBvCSeq_constOne
      have hEq : matrixTransform A constOneSeq = constOneSeq := funext fun n ↦ by
        rw [matrixTransform_apply, constOneSeq_apply,
          show (fun k ↦ A n k * (constOneSeq : ℕ → ℂ) k) = A n from funext fun _ ↦ by simp]
        exact tendsto_nhds_unique ((memCSSeq_def _).2 ⟨1, hA_cs n⟩).tendsto_sum_seriesLim (hA_cs n)
      rw [hEq] at hAe
      exact not_memC0Seq_constOne hAe
  exact ⟨hA_beta, he_class, hA_not⟩

/-- **Disproof of the literal `(Y : bv(C))` matrix characterization**:
1. With the literal statement `F = B`, `B_{nk} = δ_{k, 0}` lies in `(ℓ₁ : bv(C))` yet fails
   `B ∈ (ℓ₁ : ℓ₁)`.
2. With the literal formula `F̃_{nk} = a_{nk}/(n+1) - (n(n+1))⁻¹ ∑_{j=0}^n a_{jk}` (summing up to
   `n` instead of `n - 1`), `F̃` disagrees with `Φ * B` already at `(n, k) = (1, 0)`. -/
theorem refute_bvC_mtrtrf2_literal :
    let B : ℕ → ℕ → ℂ := fun _ k ↦ if k = 0 then 1 else 0
    let F_tilde : ℕ → ℕ → ℂ := fun n k ↦
      if n = 0 then B 0 k
      else B n k / (n + 1 : ℂ) -
        ((n : ℂ) * (n + 1 : ℂ))⁻¹ * ∑ j ∈ Finset.range (n + 1), B j k
    let Y : Set (ℕ → ℂ) := {x | MemL1Seq x}
    MemMatrixClass B Y {x : ℕ → ℂ | memBvCSeq ℂ x} ∧
      ¬ MemMatrixClass B Y {x : ℕ → ℂ | MemL1Seq x} ∧
      F_tilde 1 0 ≠ triMatrixMul (cesaroPhiMatrix ℂ) B 1 0 := by
  let B : ℕ → ℕ → ℂ := fun _ k ↦ if k = 0 then 1 else 0
  let F_tilde : ℕ → ℕ → ℂ := fun n k ↦
    if n = 0 then B 0 k
    else B n k / (n + 1 : ℂ) -
      ((n : ℂ) * (n + 1 : ℂ))⁻¹ * ∑ j ∈ Finset.range (n + 1), B j k
  have hnot : ¬ MemMatrixClass B {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | MemL1Seq x} := fun h ↦ by
    have h1 : MemL1Seq (matrixTransform B (unitSeq 0)) :=
      (memMatrixClass_iff.1 h).2 (unitSeq 0) (memL1Seq_unitSeq 0)
    have heq : matrixTransform B (unitSeq 0) = constOneSeq := funext fun n ↦ by
      rw [matrixTransform_unitSeq]; simp [B]
    rw [heq] at h1
    exact not_memL1Seq_constOne h1
  have hne : F_tilde 1 0 ≠ triMatrixMul (cesaroPhiMatrix ℂ) B 1 0 := by
    rw [triMatrixMul_cesaroPhiMatrix_succ]
    simp only [F_tilde, B, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_zero, zero_add]
    norm_num
  exact ⟨memMatrixClass_unitCol0_bvC, hnot, hne⟩

end RefuteBvC

/-! ### Section 3: §3.2 `bv(G)` Literal-Statement Disproofs -/

section RefuteBvG

/-- **Disproof of the literal `bv(G)` basis formula**: using `u_k, u_{k-1}` instead of
`u_n, u_{n-1}` (and `1 < k < n`) makes `Γ s⁽²⁾ ≠ e⁽²⁾` at coordinate `3` and causes the basis
expansion of `bvGStepSeq u v 2 ∈ bv(G)` to converge to `2 ≠ 4` at coordinate `3`. -/
theorem refute_bvG_basis_literal :
    let u : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
    let v : ℕ → ℂ := fun _ ↦ 1
    let s_src : ℕ → ℕ → ℂ := fun k n ↦
      if 1 < k ∧ k < n then (v n)⁻¹ * ((u k)⁻¹ - (u (k - 1))⁻¹)
      else if n = k then (u n * v n)⁻¹ else 0
    (∀ k, u k ≠ 0 ∧ v k ≠ 0) ∧
      matrixTransform (gammaMatrix u v) (s_src 2) ≠ unitSeq 2 ∧
      memBvGSeq u v (bvGStepSeq u v 2) ∧
      ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
        matrixTransform (gammaMatrix u v) (bvGStepSeq u v 2) k * s_src k 3)
        atTop (𝓝 (bvGStepSeq u v 2 3)) := by
  let u : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
  let v : ℕ → ℂ := fun _ ↦ 1
  let s_src : ℕ → ℕ → ℂ := fun k n ↦
    if 1 < k ∧ k < n then (v n)⁻¹ * ((u k)⁻¹ - (u (k - 1))⁻¹)
    else if n = k then (u n * v n)⁻¹ else 0
  have huv : ∀ k, u k ≠ 0 ∧ v k ≠ 0 :=
    fun k ↦ ⟨pow_ne_zero k (inv_ne_zero two_ne_zero), one_ne_zero⟩
  have hne : matrixTransform (gammaMatrix u v) (s_src 2) ≠ unitSeq 2 := fun h ↦ by
    have h3 := congr_fun h 3
    rw [matrixTransform_gammaMatrix_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h3
    simp only [u, v, s_src, unitSeq_apply] at h3; norm_num at h3
  have hmem := memBvGSeq_bvGStepSeq (fun k ↦ (huv k).1) (fun k ↦ (huv k).2) 2
  have hgamma : matrixTransform (gammaMatrix u v) (bvGStepSeq u v 2) = unitSeq 2 := by
    rw [← matrixTransform_gammaInvMatrix_unitSeq u v 2,
      matrixTransform_gammaMatrix_gammaInvMatrix (fun k ↦ (huv k).1) (fun k ↦ (huv k).2)]
  have hlim2 : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
      matrixTransform (gammaMatrix u v) (bvGStepSeq u v 2) k * s_src k 3) atTop (𝓝 2) := by
    rw [hgamma]
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun N hN ↦ ?_
    rw [Finset.sum_eq_single 2]
    · simp only [unitSeq_apply, ↓reduceIte, one_mul, s_src, u, v]; norm_num
    · intro k _ hk2; simp [hk2]
    · intro h; exact (h (Finset.mem_range.2 (by omega))).elim
  have hnot : ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
      matrixTransform (gammaMatrix u v) (bvGStepSeq u v 2) k * s_src k 3)
      atTop (𝓝 (bvGStepSeq u v 2 3)) := fun h ↦ by
    have h24 := tendsto_nhds_unique hlim2 h
    simp only [bvGStepSeq_apply, u, v] at h24; norm_num at h24
  exact ⟨huv, hne, hmem, hnot⟩

/-- **Disproof of the literal `bv(G)^α` formula**: for `u_n = 2⁻ⁿ`, `v_k = 1`, `a_n = 2⁻ⁿ`, the
literal matrix `H` has every row sum and every column sum bounded by `2`, yet `a ∉ bv(G)^α` as
witnessed by `bvGStepSeq u v 0 ∈ bv(G)`. -/
theorem refute_bvG_alphaDual_literal :
    let u : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
    let v : ℕ → ℂ := fun _ ↦ 1
    let a : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
    let h_src : ℕ → ℕ → ℂ := fun n k ↦
      if 1 ≤ k ∧ k < n then (v k)⁻¹ * ((u k)⁻¹ - (u (k - 1))⁻¹) * a n
      else if k = n then a n / (u n * v n) else 0
    (∀ k, u k ≠ 0 ∧ v k ≠ 0) ∧
      (∀ n, ∑ k ∈ Finset.range (n + 1), ‖h_src n k‖ ≤ 2) ∧
      (∀ k, Summable fun n ↦ ‖h_src n k‖) ∧
      (∀ k, ∑' n, ‖h_src n k‖ ≤ 2) ∧
      a ∉ alphaDual {x : ℕ → ℂ | memBvGSeq u v x} := by
  let u : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
  let v : ℕ → ℂ := fun _ ↦ 1
  let a : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
  let h_src : ℕ → ℕ → ℂ := fun n k ↦
    if 1 ≤ k ∧ k < n then (v k)⁻¹ * ((u k)⁻¹ - (u (k - 1))⁻¹) * a n
    else if k = n then a n / (u n * v n) else 0
  have huv : ∀ k, u k ≠ 0 ∧ v k ≠ 0 :=
    fun k ↦ ⟨pow_ne_zero k (inv_ne_zero two_ne_zero), one_ne_zero⟩
  have hdiag (n : ℕ) : ‖h_src n n‖ = 1 := by simp [h_src, u, v, a]
  have hsub (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
      ‖h_src n k‖ = (2 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) ^ n) := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [h_src, Nat.succ_le_succ, Nat.zero_le, hkn, and_self, ↓reduceIte,
        Nat.add_succ_sub_one, add_zero, u, v, a, inv_one, one_mul, inv_pow, inv_inv]
      rw [show (2 : ℂ) ^ (m + 1) - (2 : ℂ) ^ m = (2 : ℂ) ^ m by rw [pow_succ]; ring,
        norm_mul, norm_pow, norm_inv, norm_pow]
      norm_num; rw [one_div, inv_pow]
  have hrow : ∀ n, ∑ k ∈ Finset.range (n + 1), ‖h_src n k‖ ≤ 2 := fun n ↦ by
    cases n with
    | zero => rw [Finset.sum_range_one, hdiag]; norm_num
    | succ m =>
      rw [Finset.sum_range_succ, hdiag, Finset.sum_range_succ']
      have h0 : ‖h_src (m + 1) 0‖ = 0 := by simp [h_src]
      rw [h0, add_zero]
      have hgeom : ∑ k ∈ Finset.range m, ‖h_src (m + 1) (k + 1)‖ =
          ((2 : ℝ) ^ m - 1) * ((1 / 2 : ℝ) ^ (m + 1)) := by
        rw [← sum_range_two_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simpa using hsub (m + 1) (k + 1) (Nat.succ_pos k)
          (Nat.add_lt_add_right (Finset.mem_range.1 hk) 1)
      rw [hgeom]
      have hle : ((2 : ℝ) ^ m - 1) * ((1 / 2 : ℝ) ^ (m + 1)) ≤ 1 :=
        calc ((2 : ℝ) ^ m - 1) * ((1 / 2 : ℝ) ^ (m + 1))
            ≤ (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (m + 1)) := by gcongr; linarith
          _ = 1 / 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
          _ ≤ 1 := by norm_num
      linarith
  have hcol_tail (k m : ℕ) (hk : 1 ≤ k) :
      ‖h_src (m + (k + 1)) k‖ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m) := by
    rw [hsub (m + (k + 1)) k hk (by omega)]
    cases k with
    | zero => omega
    | succ r =>
      simp only [Nat.add_succ_sub_one, add_zero]
      rw [show m + (r + 1 + 1) = (r + 2) + m by omega, pow_add, pow_add, ← mul_assoc]
      congr 1; rw [← mul_assoc, ← mul_pow]; norm_num
  have hcol_sum : ∀ k, Summable fun n ↦ ‖h_src n k‖ := fun k ↦ by
    cases k with
    | zero =>
      exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [h_src, Ne.symm (by simpa using hn)]
    | succ r =>
      rw [← summable_nat_add_iff (r + 2)]
      simp_rw [hcol_tail (r + 1) _ (Nat.succ_pos r)]
      exact summable_geometric_two.mul_left (1 / 4 : ℝ)
  have hcol_le : ∀ k, ∑' n, ‖h_src n k‖ ≤ 2 := fun k ↦ by
    cases k with
    | zero => rw [tsum_eq_single 0 (fun n hn ↦ by simp [h_src, Ne.symm hn]), hdiag]; norm_num
    | succ r =>
      rw [← (hcol_sum (r + 1)).sum_add_tsum_nat_add (r + 2)]
      have hpref : ∑ n ∈ Finset.range (r + 2), ‖h_src n (r + 1)‖ = 1 := by
        rw [Finset.sum_eq_single (r + 1)]
        · exact hdiag (r + 1)
        · intro n hn hne
          have hnot : ¬ (r + 1 < n) := by have := Finset.mem_range.1 hn; omega
          simp [h_src, hnot, Ne.symm hne]
        · intro h; exact (h (Finset.mem_range.2 (Nat.lt_succ_self (r + 1)))).elim
      rw [hpref]; simp_rw [hcol_tail (r + 1) _ (Nat.succ_pos r)]
      rw [tsum_mul_left, tsum_geometric_two]; norm_num
  have hnot_alpha : a ∉ alphaDual {x : ℕ → ℂ | memBvGSeq u v x} := fun ha ↦ by
    have hl1 := mem_alphaDual_iff.1 ha (bvGStepSeq u v 0)
      (memBvGSeq_bvGStepSeq (fun k ↦ (huv k).1) (fun k ↦ (huv k).2) 0)
    refine not_summable_of_eventually_ge_pos (by norm_num : (0 : ℝ) < 1 / 2) (N := 1)
      (fun n hn ↦ ?_) ((memL1Seq_def _).1 hl1)
    cases n with
    | zero => omega
    | succ m =>
      rw [bvGStepSeq_of_gt u v (Nat.succ_pos m)]
      simp only [a, u, v, inv_one, one_mul, Nat.succ_sub_one, Nat.succ_eq_add_one, inv_pow, inv_inv]
      rw [show (2 : ℂ) ^ (m + 1) - (2 : ℂ) ^ m = (2 : ℂ) ^ m by rw [pow_succ]; ring,
        norm_mul, norm_inv, norm_pow, norm_pow]
      norm_num
      rw [pow_succ, mul_inv, mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
      norm_num
  exact ⟨huv, hrow, hcol_sum, hcol_le, hnot_alpha⟩

/-- **Disproof of the literal `bv(G)^β` and `bv(G)^γ` characterizations**:
1. With `u ≡ 1`, `v ≡ 1`, `a_n = (-1)ⁿ` belongs to `bv(G)^β` yet `(a_n / (u_n v_n)) ∉ c`.
2. With `u_n = (n + 1)⁻¹`, `v ≡ 1`, `a_k = (-1)^k / (k + 1)` belongs to `bv(G)^β ⊆ bv(G)^γ` yet
   `(v_k⁻¹ (u_k⁻¹ - u_{k-1}⁻¹) a_k) ∉ ℓ₁`. -/
theorem refute_bvG_beta_gamma_dual_literal :
    let u₁ : ℕ → ℂ := fun _ ↦ 1
    let v₁ : ℕ → ℂ := fun _ ↦ 1
    let a₁ : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n
    let u₂ : ℕ → ℂ := fun n ↦ ((n + 1 : ℝ) : ℂ)⁻¹
    let v₂ : ℕ → ℂ := fun _ ↦ 1
    let a₂ : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k / (k + 1 : ℂ)
    ((∀ k, u₁ k ≠ 0 ∧ v₁ k ≠ 0) ∧
      a₁ ∈ betaDual {x : ℕ → ℂ | memBvGSeq u₁ v₁ x} ∧
      ¬ MemConvergentSeq fun n ↦ a₁ n / (u₁ n * v₁ n)) ∧
    ((∀ k, u₂ k ≠ 0 ∧ v₂ k ≠ 0) ∧
      a₂ ∈ betaDual {x : ℕ → ℂ | memBvGSeq u₂ v₂ x} ∧
      a₂ ∈ gammaDual {x : ℕ → ℂ | memBvGSeq u₂ v₂ x} ∧
      (∀ c₀ : ℂ, ¬ MemL1Seq fun k ↦
        if k = 0 then c₀ else (v₂ k)⁻¹ * ((u₂ k)⁻¹ - (u₂ (k - 1))⁻¹) * a₂ k) ∧
      ¬ MemL1Seq fun k ↦ (v₂ (k + 1))⁻¹ * ((u₂ (k + 1))⁻¹ - (u₂ k)⁻¹) * a₂ (k + 1)) := by
  let u₁ : ℕ → ℂ := fun _ ↦ 1
  let v₁ : ℕ → ℂ := fun _ ↦ 1
  let a₁ : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n
  let u₂ : ℕ → ℂ := fun n ↦ ((n + 1 : ℝ) : ℂ)⁻¹
  let v₂ : ℕ → ℂ := fun _ ↦ 1
  let a₂ : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k / (k + 1 : ℂ)
  have huv₁ : ∀ k, u₁ k ≠ 0 ∧ v₁ k ≠ 0 := fun _ ↦ ⟨one_ne_zero, one_ne_zero⟩
  have ha₁_beta : a₁ ∈ betaDual {x : ℕ → ℂ | memBvGSeq u₁ v₁ x} := by
    rw [mem_betaDual_bvG_iff (fun k ↦ (huv₁ k).1) (fun k ↦ (huv₁ k).2)]
    exact ⟨(memLInftySeq_def _).2 ⟨1, Set.forall_mem_range.2 fun n ↦ by simp [a₁, u₁, v₁]⟩,
      (memCSSeq_def _).2 ⟨0, by simp [u₁, v₁]⟩⟩
  have huv₂ : ∀ k, u₂ k ≠ 0 ∧ v₂ k ≠ 0 := fun k ↦
    ⟨inv_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < k + 1).ne'), one_ne_zero⟩
  have hdiff₂ (k : ℕ) : (u₂ (k + 1))⁻¹ - (u₂ k)⁻¹ = 1 := by
    simp only [u₂, inv_inv]; push_cast; ring
  have ha₂_beta : a₂ ∈ betaDual {x : ℕ → ℂ | memBvGSeq u₂ v₂ x} := by
    rw [mem_betaDual_bvG_iff (fun k ↦ (huv₂ k).1) (fun k ↦ (huv₂ k).2)]
    refine ⟨(memLInftySeq_def _).2 ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩, ?_⟩
    · simp only [a₂, u₂, v₂, mul_one, div_inv_eq_mul]
      have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      push_cast; rw [div_mul_cancel₀ _ hne]; simp
    · rw [show (fun n ↦ a₂ (n + 1) / v₂ (n + 1) * ((u₂ (n + 1))⁻¹ - (u₂ n)⁻¹)) =
        fun n ↦ a₂ (n + 1) from funext fun n ↦ by rw [hdiff₂]; simp [v₂]]
      obtain ⟨L, hL⟩ := (memCSSeq_def _).1 memCSSeq_altHarmonic
      refine (memCSSeq_def _).2 ⟨L - a₂ 0,
        ((hL.comp (tendsto_add_atTop_nat 1)).sub_const (a₂ 0)).congr fun n ↦ ?_⟩
      change (∑ k ∈ Finset.range (n + 2), a₂ k) - a₂ 0 = ∑ k ∈ Finset.range (n + 1), a₂ (k + 1)
      rw [Finset.sum_range_succ' a₂ (n + 1), add_sub_cancel_right]
  have hnot_l1_shift :
      ¬ MemL1Seq fun k ↦ (v₂ (k + 1))⁻¹ * ((u₂ (k + 1))⁻¹ - (u₂ k)⁻¹) * a₂ (k + 1) := fun h ↦ by
    have hnorm : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) + 1 : ℝ)⁻¹) :=
      ((memL1Seq_def _).1 h).congr fun k ↦ by
        rw [hdiff₂]
        simp only [v₂, inv_one, one_mul, a₂, norm_div, norm_pow, norm_neg, norm_one, one_pow,
          one_div, norm_nat_add_one]
    exact not_summable_inv_nat_add_one <|
      (summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) 1).1 <| by
        simpa [Nat.cast_add, Nat.cast_one] using hnorm
  have hnot_l1 (c₀ : ℂ) : ¬ MemL1Seq fun k ↦
      if k = 0 then c₀ else (v₂ k)⁻¹ * ((u₂ k)⁻¹ - (u₂ (k - 1))⁻¹) * a₂ k := fun h ↦
    hnot_l1_shift <| (memL1Seq_def _).2 <| by
      simpa [Nat.succ_ne_zero] using (summable_nat_add_iff 1).2 ((memL1Seq_def _).1 h)
  exact ⟨⟨huv₁, ha₁_beta, by simpa [a₁, u₁, v₁] using not_memConvergentSeq_altOne⟩,
    ⟨huv₂, ha₂_beta, betaDual_subset_gammaDual _ ha₂_beta, hnot_l1, hnot_l1_shift⟩⟩

/-- **Disproof of the literal `(bv(G) : Y)` matrix characterization**: with `u_n = (n + 1)⁻¹`,
`v ≡ 1`, `A_{nk} = δ_{k, n+1}`, and `B_{nk} = v_k⁻¹ (u_k⁻¹ - u_{k-1}⁻¹) A_{nk} = A_{nk}`, every
row of `A` lies in `bv(G)^β` and `B ∈ (ℓ₁ : c₀)`, yet `A e = e ∉ c₀` while `e ∈ bv(G)`. -/
theorem refute_bvG_matrix_from_literal :
    let u : ℕ → ℂ := fun n ↦ ((n + 1 : ℝ) : ℂ)⁻¹
    let v : ℕ → ℂ := fun _ ↦ 1
    let Y : Set (ℕ → ℂ) := {x | MemC0Seq x}
    let A : ℕ → ℕ → ℂ := fun n k ↦ if k = n + 1 then 1 else 0
    let B : ℕ → ℕ → ℂ := fun n k ↦ (v k)⁻¹ * ((u k)⁻¹ - (u (k - 1))⁻¹) * A n k
    (∀ k, u k ≠ 0 ∧ v k ≠ 0) ∧
      (∀ n, A n ∈ betaDual {x : ℕ → ℂ | memBvGSeq u v x}) ∧
      MemMatrixClass B {x : ℕ → ℂ | MemL1Seq x} Y ∧
      ¬ MemMatrixClass A {x : ℕ → ℂ | memBvGSeq u v x} Y := by
  let u : ℕ → ℂ := fun n ↦ ((n + 1 : ℝ) : ℂ)⁻¹
  let v : ℕ → ℂ := fun _ ↦ 1
  let A : ℕ → ℕ → ℂ := fun n k ↦ if k = n + 1 then 1 else 0
  let B : ℕ → ℕ → ℂ := fun n k ↦ (v k)⁻¹ * ((u k)⁻¹ - (u (k - 1))⁻¹) * A n k
  have huv : ∀ k, u k ≠ 0 ∧ v k ≠ 0 := fun k ↦
    ⟨inv_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < k + 1).ne'), one_ne_zero⟩
  have hBA : B = A := by
    ext n k
    by_cases hk : k = n + 1
    · subst hk
      simp only [B, A, v, u, inv_one, one_mul, Nat.add_succ_sub_one, add_zero, inv_inv, ↓reduceIte,
        mul_one]
      push_cast; ring
    · simp [B, A, hk]
  have hB_class : MemMatrixClass B {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | MemC0Seq x} := by
    rw [hBA]; exact memMatrixClass_shift_l1_c0
  have hconst : memBvGSeq u v constOneSeq := by
    have heq : (constOneSeq : ℕ → ℂ) = bvGStepSeq u v 0 := funext fun n ↦ by
      cases n with
      | zero => simp [u, v]
      | succ m =>
        rw [bvGStepSeq_of_gt u v (Nat.succ_pos m)]
        simp only [u, v, inv_one, one_mul, inv_inv, constOneSeq_apply]
        push_cast; ring
    rw [heq]; exact memBvGSeq_bvGStepSeq (fun k ↦ (huv k).1) (fun k ↦ (huv k).2) 0
  have hnot : ¬ MemMatrixClass A {x : ℕ → ℂ | memBvGSeq u v x} {x : ℕ → ℂ | MemC0Seq x} :=
    fun h ↦ by
      have hc0 := (memMatrixClass_iff.1 h).2 constOneSeq hconst
      rw [matrixTransform_shift_constOne] at hc0
      exact not_memC0Seq_constOne hc0
  exact ⟨huv, fun n ↦ row_shift_mem_betaDual _ n, hB_class, hnot⟩

/-- **Disproof of the literal `(Y : bv(G))` matrix characterization**: omitting the diagonal term
`u_n v_n a_{nk}` makes `T = 0` (and even the row-`0`-repaired `T'`) belong to `(ℓ₁ : ℓ₁)` for
`u ≡ 1`, `v ≡ 1`, `A_{nk} = δ_{k, 0}`, while `A e⁽⁰⁾ = e ∉ bv(G) = ℓ₁`. -/
theorem refute_bvG_matrix_to_literal :
    let u : ℕ → ℂ := fun _ ↦ 1
    let v : ℕ → ℂ := fun _ ↦ 1
    let Y : Set (ℕ → ℂ) := {x | MemL1Seq x}
    let A : ℕ → ℕ → ℂ := fun _ k ↦ if k = 0 then 1 else 0
    let T : ℕ → ℕ → ℂ := fun n k ↦
      ∑ j ∈ Finset.range (n + 1), (u n - u (n - 1)) * v j * A j k
    let T' : ℕ → ℕ → ℂ := fun n k ↦
      if n = 0 then u 0 * v 0 * A 0 k
      else ∑ j ∈ Finset.range (n + 1), (u n - u (n - 1)) * v j * A j k
    (∀ k, u k ≠ 0 ∧ v k ≠ 0) ∧
      MemMatrixClass T Y {x : ℕ → ℂ | MemL1Seq x} ∧
      MemMatrixClass T' Y {x : ℕ → ℂ | MemL1Seq x} ∧
      ¬ MemMatrixClass A Y {x : ℕ → ℂ | memBvGSeq u v x} := by
  let u : ℕ → ℂ := fun _ ↦ 1
  let v : ℕ → ℂ := fun _ ↦ 1
  let A : ℕ → ℕ → ℂ := fun _ k ↦ if k = 0 then 1 else 0
  let T : ℕ → ℕ → ℂ := fun n k ↦ ∑ j ∈ Finset.range (n + 1), (u n - u (n - 1)) * v j * A j k
  let T' : ℕ → ℕ → ℂ := fun n k ↦
    if n = 0 then u 0 * v 0 * A 0 k
    else ∑ j ∈ Finset.range (n + 1), (u n - u (n - 1)) * v j * A j k
  have hT0 (n k : ℕ) : T n k = 0 := by simp [T, u]
  have hT_class : MemMatrixClass T {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | MemL1Seq x} :=
    (memMatrixClass_l1_l1_iff _).2
      ⟨fun _ ↦ by simp [hT0], 0, Set.forall_mem_range.2 fun _ ↦ by simp [hT0]⟩
  have hT'_val (n k : ℕ) : T' n k = if n = 0 ∧ k = 0 then 1 else 0 := by
    cases n with
    | zero => simp [T', u, v, A]
    | succ m => simp [T', u]
  have hT'_class : MemMatrixClass T' {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | MemL1Seq x} := by
    rw [memMatrixClass_l1_l1_iff]
    refine ⟨fun k ↦ summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        rw [hT'_val]; simp [show n ≠ 0 by simpa using hn],
      1, Set.forall_mem_range.2 fun k ↦ ?_⟩
    rw [tsum_eq_single 0 (fun n hn ↦ by rw [hT'_val]; simp [hn]), hT'_val]
    by_cases hk : k = 0 <;> simp [hk]
  have hgamma_id : gammaMatrix u v = idMatrix := by
    ext n k
    cases n with
    | zero => simp [u, v, idMatrix_apply, eq_comm]
    | succ m =>
      rw [gammaMatrix_succ_apply, idMatrix_apply]
      by_cases hlt : k < m + 1
      · simp [u, v, hlt, show m + 1 ≠ k by omega]
      · by_cases heq : k = m + 1
        · subst heq; simp [u, v]
        · simp [hlt, heq, ne_comm.1 heq]
  have hA_not : ¬ MemMatrixClass A {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | memBvGSeq u v x} :=
    fun hA ↦ by
      have h1 := (memMatrixClass_iff.1 hA).2 (unitSeq 0) (memL1Seq_unitSeq 0)
      rw [Set.mem_ofPred_eq, memBvGSeq_iff_mem_matrixDomain_gamma, hgamma_id,
        mem_matrixDomain_iff] at h1
      have h2 : MemL1Seq (matrixTransform A (unitSeq 0)) := by
        simpa [matrixTransform_idMatrix] using h1.2
      rw [show matrixTransform A (unitSeq 0) = constOneSeq from funext fun n ↦ by
        rw [matrixTransform_unitSeq]; simp [A]] at h2
      exact not_memL1Seq_constOne h2
  exact ⟨fun _ ↦ ⟨one_ne_zero, one_ne_zero⟩, hT_class, hT'_class, hA_not⟩

end RefuteBvG

/-! ### Section 4: §3.3 `bv(R)` Literal-Statement Disproofs -/

section RefuteBvR

/-- **Disproof of the literal `bv(R)` basis formula**: writing `(Q_k - Q_{k-1}) / q_n` instead of
`1` for `k < n` gives `Σ p⁽¹⁾ ≠ e⁽¹⁾` (at coordinate `2`) for `q_k = 2^k` and breaks the
coordinate-`2` expansion of `bvRStepSeq ℂ q 1 ∈ bv(R)`. -/
theorem refute_bvR_basis_literal :
    let q : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    let p_src : ℕ → ℕ → ℂ := fun k n ↦
      if 1 ≤ k ∧ k < n then (((rieszWeights q k - rieszWeights q (k - 1)) / q n : ℝ) : ℂ)
      else if n = k then ((rieszWeights q n / q n : ℝ) : ℂ) else 0
    (∀ k, 0 < q k) ∧
      matrixTransform (rieszSigmaMatrix ℂ q) (p_src 1) ≠ unitSeq 1 ∧
      memBvRSeq ℂ q (bvRStepSeq ℂ q 1) ∧
      ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
        matrixTransform (rieszSigmaMatrix ℂ q) (bvRStepSeq ℂ q 1) k * p_src k 2)
        atTop (𝓝 (bvRStepSeq ℂ q 1 2)) := by
  let q : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  let p_src : ℕ → ℕ → ℂ := fun k n ↦
    if 1 ≤ k ∧ k < n then (((rieszWeights q k - rieszWeights q (k - 1)) / q n : ℝ) : ℂ)
    else if n = k then ((rieszWeights q n / q n : ℝ) : ℂ) else 0
  have hq : ∀ k, 0 < q k := fun k ↦ by positivity
  have hSig_lt : IsLowerTriangularMatrix (rieszSigmaMatrix ℂ q) :=
    ((isTriangleMatrix_def _).1 (isTriangleMatrix_rieszSigmaMatrix hq)).1
  have hne : matrixTransform (rieszSigmaMatrix ℂ q) (p_src 1) ≠ unitSeq 1 := fun h ↦ by
    have h2 := congr_fun h 2
    rw [hSig_lt.matrixTransform_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h2
    simp only [rieszSigmaMatrix_succ_apply, p_src, rieszWeights_two_pow, q, unitSeq_apply] at h2
    norm_num at h2
  have hsigma : matrixTransform (rieszSigmaMatrix ℂ q) (bvRStepSeq ℂ q 1) = unitSeq 1 := by
    rw [bvRStepSeq_eq_bvGStepSeq hq 1, rieszSigmaMatrix_def,
      ← matrixTransform_gammaInvMatrix_unitSeq (rieszU ℂ q) (rieszV ℂ q) 1,
      matrixTransform_gammaMatrix_gammaInvMatrix (rieszU_ne_zero hq) (rieszV_ne_zero hq)]
  have hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
      matrixTransform (rieszSigmaMatrix ℂ q) (bvRStepSeq ℂ q 1) k * p_src k 2)
      atTop (𝓝 (1 / 2 : ℂ)) := by
    rw [hsigma]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ ?_
    rw [Finset.sum_eq_single 1]
    · simp only [unitSeq_apply, ↓reduceIte, one_mul, p_src, rieszWeights_two_pow, q]; norm_num
    · intro k _ hk1; simp [hk1]
    · intro h; exact (h (Finset.mem_range.2 (by omega))).elim
  have hnot : ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1),
      matrixTransform (rieszSigmaMatrix ℂ q) (bvRStepSeq ℂ q 1) k * p_src k 2)
      atTop (𝓝 (bvRStepSeq ℂ q 1 2)) := fun h ↦ by
    have h12 := tendsto_nhds_unique hlim h; simp only [bvRStepSeq_apply] at h12; norm_num at h12
  exact ⟨hq, hne, memBvRSeq_bvRStepSeq hq 1, hnot⟩

/-- **Disproof of the literal `bv(R)^α` formula**:
1. With `q ≡ 1` and `a_n = (n + 1)⁻¹`, the row sums of `M` are uniformly bounded by `2`, yet
   `a ∉ bv(R)^α`.
2. With `q_k = 2^k` and `a_n = 2⁻ⁿ`, `a ∈ bv(R)^α` yet column `1` of `M` is not summable
   (`‖m_{n,1}‖ = 1/2` for all `n ≥ 2`). -/
theorem refute_bvR_alphaDual_literal :
    let m_src : (ℕ → ℝ) → (ℕ → ℂ) → ℕ → ℕ → ℂ := fun q a n k ↦
      if 1 ≤ k ∧ k < n then (((rieszWeights q n - rieszWeights q (n - 1)) / q k : ℝ) : ℂ) * a n
      else if k = n then ((rieszWeights q n / q n : ℝ) : ℂ) * a n else 0
    let q₁ : ℕ → ℝ := fun _ ↦ 1
    let a₁ : ℕ → ℂ := fun n ↦ ((n + 1 : ℂ))⁻¹
    let q₂ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    let a₂ : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
    ((∀ k, 0 < q₁ k) ∧
      (∀ n, ∑ k ∈ Finset.range (n + 1), ‖m_src q₁ a₁ n k‖ ≤ 2) ∧
      a₁ ∉ alphaDual {x : ℕ → ℂ | memBvRSeq ℂ q₁ x}) ∧
    ((∀ k, 0 < q₂ k) ∧
      a₂ ∈ alphaDual {x : ℕ → ℂ | memBvRSeq ℂ q₂ x} ∧
      ¬ Summable fun n ↦ ‖m_src q₂ a₂ n 1‖) := by
  let m_src : (ℕ → ℝ) → (ℕ → ℂ) → ℕ → ℕ → ℂ := fun q a n k ↦
    if 1 ≤ k ∧ k < n then (((rieszWeights q n - rieszWeights q (n - 1)) / q k : ℝ) : ℂ) * a n
    else if k = n then ((rieszWeights q n / q n : ℝ) : ℂ) * a n else 0
  let q₁ : ℕ → ℝ := fun _ ↦ 1
  let a₁ : ℕ → ℂ := fun n ↦ ((n + 1 : ℂ))⁻¹
  let q₂ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  let a₂ : ℕ → ℂ := fun n ↦ (2 : ℂ)⁻¹ ^ n
  have hq₁ : ∀ k, 0 < q₁ k := fun _ ↦ zero_lt_one
  have hrow₁ : ∀ n, ∑ k ∈ Finset.range (n + 1), ‖m_src q₁ a₁ n k‖ ≤ 2 := fun n ↦ by
    rw [Finset.sum_range_succ]
    have hdiag : ‖m_src q₁ a₁ n n‖ = 1 := by
      have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp only [m_src, q₁, a₁, lt_self_iff_false, and_false, ↓reduceIte, rieszWeights_const_one,
        div_one]
      push_cast; rw [mul_inv_cancel₀ hne, norm_one]
    rw [hdiag]
    have hpref : ∑ k ∈ Finset.range n, ‖m_src q₁ a₁ n k‖ ≤ 1 := by
      cases n with
      | zero => simp
      | succ m =>
        have hterm (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
            ‖m_src q₁ a₁ (m + 1) k‖ ≤ ((m : ℝ) + 2)⁻¹ := by
          by_cases hk1 : 1 ≤ k
          · have hlt : k < m + 1 := Finset.mem_range.1 hk
            simp only [m_src, q₁, a₁, hk1, hlt, and_self, ↓reduceIte, Nat.add_succ_sub_one,
              add_zero, rieszWeights_const_one, div_one]
            rw [show ((m + 1 : ℕ) : ℝ) + 1 - ((m : ℝ) + 1) = 1 by push_cast; ring,
              Complex.ofReal_one, one_mul, norm_inv, norm_nat_add_one]
            push_cast; rw [add_assoc]; norm_num
          · have hk0 : k = 0 := by omega
            subst hk0
            have hz : m_src q₁ a₁ (m + 1) 0 = 0 := by simp [m_src]
            rw [hz, norm_zero]
            positivity
        calc ∑ k ∈ Finset.range (m + 1), ‖m_src q₁ a₁ (m + 1) k‖
            ≤ ∑ _k ∈ Finset.range (m + 1), ((m : ℝ) + 2)⁻¹ := Finset.sum_le_sum hterm
          _ = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by simp [div_eq_mul_inv]
          _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have ha₁_not : a₁ ∉ alphaDual {x : ℕ → ℂ | memBvRSeq ℂ q₁ x} := fun h ↦
    not_memL1Seq_inv_nat_add_one ((mem_alphaDual_bvR_iff hq₁ a₁).1 h).1
  have hq₂ : ∀ k, 0 < q₂ k := fun k ↦ by positivity
  have ha₂_alpha : a₂ ∈ alphaDual {x : ℕ → ℂ | memBvRSeq ℂ q₂ x} := by
    rw [mem_alphaDual_bvR_iff hq₂]
    refine ⟨(memL1Seq_def _).2 (summable_geometric_two.congr fun n ↦ by simp [a₂, one_div]),
      (memLInftySeq_def _).2 ⟨2, Set.forall_mem_range.2 fun n ↦ ?_⟩⟩
    rw [norm_mul]
    have hle1 := norm_rieszWeights_two_pow_ratio_le_two n
    have hle2 : ‖a₂ n‖ ≤ 1 := by
      simp only [a₂, norm_pow, norm_inv]; norm_num
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc ‖((rieszWeights q₂ n / q₂ n : ℝ) : ℂ)‖ * ‖a₂ n‖ ≤ 2 * 1 :=
          mul_le_mul hle1 hle2 (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  have hcol_div : ¬ Summable fun n ↦ ‖m_src q₂ a₂ n 1‖ := by
    refine not_summable_of_eventually_ge_pos (by norm_num : (0 : ℝ) < 1 / 2) (N := 2) fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hlt : 1 < m + 2 := by omega
    simp only [m_src, le_refl, hlt, and_self, ↓reduceIte, Nat.add_succ_sub_one,
      rieszWeights_two_pow, q₂, a₂, pow_one, norm_mul, Complex.norm_real, norm_pow, norm_inv]
    have hsub : (2 : ℝ) ^ (m + 2 + 1) - 1 - ((2 : ℝ) ^ (m + 1 + 1) - 1) = (2 : ℝ) ^ (m + 2) := by
      rw [pow_succ (2 : ℝ) (m + 2)]; ring
    rw [hsub, Real.norm_of_nonneg (by positivity)]
    norm_num
    simp only [div_eq_mul_inv, one_mul]
    rw [mul_right_comm, ← mul_pow]; norm_num
  exact ⟨⟨hq₁, hrow₁, ha₁_not⟩, ⟨hq₂, ha₂_alpha, hcol_div⟩⟩

/-- **Disproof of the literal `bv(R)^β` and `bv(R)^γ` characterizations**:
1. With `q_k = 2^k` and `a_n = (-1)ⁿ / (n + 1)`, `a ∈ bv(R)^β ⊆ bv(R)^γ` yet for every `k`,
   `((Q_n - Q_{n-1}) / q_k) a_n ∉ ℓ₁`.
2. With `q ≡ 1` and `a_n = (-1)ⁿ / (n + 1)`, `a ∈ bv(R)^β` yet `((Q_n / q_n) a_n) = ((-1)ⁿ) ∉ c`.
-/
theorem refute_bvR_beta_gamma_dual_literal :
    let q₁ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    let q₂ : ℕ → ℝ := fun _ ↦ 1
    let a : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n / (n + 1 : ℂ)
    ((∀ k, 0 < q₁ k) ∧
      a ∈ betaDual {x : ℕ → ℂ | memBvRSeq ℂ q₁ x} ∧
      a ∈ gammaDual {x : ℕ → ℂ | memBvRSeq ℂ q₁ x} ∧
      (∀ k (c₀ : ℂ), ¬ MemL1Seq fun n ↦
        if n = 0 then c₀
        else (((rieszWeights q₁ n - rieszWeights q₁ (n - 1)) / q₁ k : ℝ) : ℂ) * a n) ∧
      ∀ k, ¬ MemL1Seq fun n ↦
        (((rieszWeights q₁ (n + 1) - rieszWeights q₁ n) / q₁ k : ℝ) : ℂ) * a (n + 1)) ∧
    ((∀ k, 0 < q₂ k) ∧
      a ∈ betaDual {x : ℕ → ℂ | memBvRSeq ℂ q₂ x} ∧
      ¬ MemConvergentSeq fun n ↦ ((rieszWeights q₂ n / q₂ n : ℝ) : ℂ) * a n) := by
  let q₁ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  let q₂ : ℕ → ℝ := fun _ ↦ 1
  let a : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n / (n + 1 : ℂ)
  have hq₁ : ∀ k, 0 < q₁ k := fun k ↦ by positivity
  have hq₂ : ∀ k, 0 < q₂ k := fun _ ↦ zero_lt_one
  have ha_beta₁ : a ∈ betaDual {x : ℕ → ℂ | memBvRSeq ℂ q₁ x} := by
    rw [mem_betaDual_bvR_iff hq₁]
    refine ⟨memCSSeq_altHarmonic, (memLInftySeq_def _).2 ⟨2, Set.forall_mem_range.2 fun n ↦ ?_⟩⟩
    rw [norm_mul]
    have hle1 := norm_rieszWeights_two_pow_ratio_le_two n
    have hle2 : ‖a n‖ ≤ 1 := by
      simp only [a, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_nat_add_one]
      exact (div_le_one (by positivity)).2 (by linarith)
    calc ‖((rieszWeights q₁ n / q₁ n : ℝ) : ℂ)‖ * ‖a n‖ ≤ 2 * 1 :=
          mul_le_mul hle1 hle2 (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  have h2pow_ge (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnot_l1_shift : ∀ k, ¬ MemL1Seq fun n ↦
      (((rieszWeights q₁ (n + 1) - rieszWeights q₁ n) / q₁ k : ℝ) : ℂ) * a (n + 1) :=
    fun k h ↦ by
      refine not_summable_of_eventually_ge_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ k)
        (N := 0) (fun m _ ↦ ?_) ((memL1Seq_def _).1 h)
      simp only [rieszWeights_two_pow, q₁, a, norm_mul, Complex.norm_real, norm_div, norm_pow,
        norm_neg, norm_one, one_pow, norm_nat_add_one]
      have hsub : (2 : ℝ) ^ (m + 1 + 1) - 1 - ((2 : ℝ) ^ (m + 1) - 1) = (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ (2 : ℝ) (m + 1)]; ring
      rw [hsub, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_mul_div_comm, mul_one]
      have hge := h2pow_ge (m + 1)
      have hk2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
  have hnot_l1 : ∀ k (c₀ : ℂ), ¬ MemL1Seq fun n ↦
      if n = 0 then c₀
      else (((rieszWeights q₁ n - rieszWeights q₁ (n - 1)) / q₁ k : ℝ) : ℂ) * a n :=
    fun k c₀ h ↦ hnot_l1_shift k <| (memL1Seq_def _).2 <| by
      simpa [Nat.succ_ne_zero] using (summable_nat_add_iff 1).2 ((memL1Seq_def _).1 h)
  have ha_beta₂ : a ∈ betaDual {x : ℕ → ℂ | memBvRSeq ℂ q₂ x} := by
    rw [mem_betaDual_bvR_iff hq₂]
    refine ⟨memCSSeq_altHarmonic, (memLInftySeq_def _).2 ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩⟩
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [q₂, a, rieszWeights_const_one, div_one]; push_cast; rw [mul_div_cancel₀ _ hne]; simp
  have ha_nconv₂ : ¬ MemConvergentSeq fun n ↦ ((rieszWeights q₂ n / q₂ n : ℝ) : ℂ) * a n := by
    rw [show (fun n ↦ ((rieszWeights q₂ n / q₂ n : ℝ) : ℂ) * a n) = fun n ↦ (-1 : ℂ) ^ n from
      funext fun n ↦ by
        have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simp only [q₂, a, rieszWeights_const_one, div_one]; push_cast; exact mul_div_cancel₀ _ hne]
    exact not_memConvergentSeq_altOne
  exact ⟨⟨hq₁, ha_beta₁, betaDual_subset_gammaDual _ ha_beta₁, hnot_l1, hnot_l1_shift⟩,
    ⟨hq₂, ha_beta₂, ha_nconv₂⟩⟩

/-- **Disproof of the literal `(bv(R) : Y)` matrix characterization**: with `q ≡ 1` and
`A_{nk} = δ_{k, n+1}`, every row of `A` lies in `bv(R)^β` and both `B_{nk} = ((Q_n - Q_{n-1})/q_k)
A_{nk}` (for any row-`0` factor `c₀`) and `A` belong to `(ℓ₁ : c₀)`, yet `A e = e ∉ c₀` while
`e ∈ bv(R)`. -/
theorem refute_bvR_matrix_from_literal :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Y : Set (ℕ → ℂ) := {x | MemC0Seq x}
    let A : ℕ → ℕ → ℂ := fun n k ↦ if k = n + 1 then 1 else 0
    let B : ℂ → ℕ → ℕ → ℂ := fun c₀ n k ↦
      (if n = 0 then c₀
        else (((rieszWeights q n - rieszWeights q (n - 1)) / q k : ℝ) : ℂ)) * A n k
    (∀ k, 0 < q k) ∧
      (∀ n, A n ∈ betaDual {x : ℕ → ℂ | memBvRSeq ℂ q x}) ∧
      (∀ c₀ : ℂ, MemMatrixClass (B c₀) {x : ℕ → ℂ | MemL1Seq x} Y) ∧
      MemMatrixClass A {x : ℕ → ℂ | MemL1Seq x} Y ∧
      ¬ MemMatrixClass A {x : ℕ → ℂ | memBvRSeq ℂ q x} Y := by
  let q : ℕ → ℝ := fun _ ↦ 1
  let A : ℕ → ℕ → ℂ := fun n k ↦ if k = n + 1 then 1 else 0
  let B : ℂ → ℕ → ℕ → ℂ := fun c₀ n k ↦
    (if n = 0 then c₀
      else (((rieszWeights q n - rieszWeights q (n - 1)) / q k : ℝ) : ℂ)) * A n k
  have hB_class (c₀ : ℂ) :
      MemMatrixClass (B c₀) {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | MemC0Seq x} := by
    rw [memMatrixClass_l1_c0_iff]
    refine ⟨⟨max ‖c₀‖ 1, Set.forall_mem_range.2 fun p ↦ ?_⟩, fun k ↦ (memC0Seq_def _).2
      (tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ by
        simp [B, A, show k ≠ n + 1 by omega])⟩
    cases p.1 with
    | zero =>
      simp only [B, ↓reduceIte, A]
      split_ifs
      · simp
      · simp
    | succ m =>
      simp only [B, Nat.succ_ne_zero, ↓reduceIte, q, A, Nat.add_succ_sub_one, add_zero,
        rieszWeights_const_one, div_one]
      rw [show ((m + 1 : ℕ) : ℝ) + 1 - ((m : ℝ) + 1) = 1 by push_cast; ring,
        Complex.ofReal_one, one_mul]
      split_ifs <;> simp
  have hnot : ¬ MemMatrixClass A {x : ℕ → ℂ | memBvRSeq ℂ q x} {x : ℕ → ℂ | MemC0Seq x} :=
    fun h ↦ by
      have hc0 := (memMatrixClass_iff.1 h).2 constOneSeq memBvRSeq_constOne
      rw [matrixTransform_shift_constOne] at hc0
      exact not_memC0Seq_constOne hc0
  exact ⟨fun _ ↦ zero_lt_one, fun n ↦ row_shift_mem_betaDual _ n, hB_class,
    memMatrixClass_shift_l1_c0, hnot⟩

/-- **Disproof of the literal `(Y : bv(R))` matrix characterization**: summing `(1/Q_n - 1/Q_{n-1})
q_j a_{jk}` up to `j = n` and omitting the diagonal `(q_n / Q_n) a_{nk}` term turns `A_{nk} =
δ_{k, 0} ∈ (ℓ₁ : bv(R))` (for `q ≡ 1`) into `W_{m+1, 0} = -(m + 1)⁻¹`, whose image of `e⁽⁰⁾` fails
to lie in `ℓ₁` (both literally and with row `0` set to `A_{0, k}`). -/
theorem refute_bvR_matrix_to_literal :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Y : Set (ℕ → ℂ) := {x | MemL1Seq x}
    let A : ℕ → ℕ → ℂ := fun _ k ↦ if k = 0 then 1 else 0
    let W_src : ℕ → ℕ → ℂ := fun n k ↦
      ∑ j ∈ Finset.range (n + 1),
        (((1 / rieszWeights q n - 1 / rieszWeights q (n - 1)) * q j : ℝ) : ℂ) * A j k
    let W' : ℕ → ℕ → ℂ := fun n k ↦ if n = 0 then A 0 k else W_src n k
    (∀ k, 0 < q k) ∧
      MemMatrixClass A Y {x : ℕ → ℂ | memBvRSeq ℂ q x} ∧
      ¬ MemMatrixClass W_src Y {x : ℕ → ℂ | MemL1Seq x} ∧
      ¬ MemMatrixClass W' Y {x : ℕ → ℂ | MemL1Seq x} := by
  let q : ℕ → ℝ := fun _ ↦ 1
  let A : ℕ → ℕ → ℂ := fun _ k ↦ if k = 0 then 1 else 0
  let W_src : ℕ → ℕ → ℂ := fun n k ↦
    ∑ j ∈ Finset.range (n + 1),
      (((1 / rieszWeights q n - 1 / rieszWeights q (n - 1)) * q j : ℝ) : ℂ) * A j k
  let W' : ℕ → ℕ → ℂ := fun n k ↦ if n = 0 then A 0 k else W_src n k
  have hA_class : MemMatrixClass A {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | memBvRSeq ℂ q x} := by
    have hset : {x : ℕ → ℂ | memBvRSeq ℂ q x} = {x : ℕ → ℂ | memBvCSeq ℂ x} :=
      Set.ext fun x ↦ by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, memBvCSeq_def, cesaroMatrix_def, ← memBvRSeq_def]
    rw [hset]; exact memMatrixClass_unitCol0_bvC
  have hW_succ (m : ℕ) : W_src (m + 1) 0 = -(((m : ℝ) + 1 : ℝ)⁻¹ : ℂ) := by
    simp only [W_src, q, A, Nat.add_succ_sub_one, add_zero, rieszWeights_const_one, mul_one,
      ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcalc : ((((m : ℝ) + 1 + 1) : ℝ) * (1 / ((m : ℝ) + 1 + 1) - 1 / ((m : ℝ) + 1))) =
        -(((m : ℝ) + 1)⁻¹) := by
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp; ring
    have hcast : (((m + 1 + 1 : ℕ) : ℂ) *
        (((1 / (((m + 1 : ℕ) : ℝ) + 1) - 1 / ((m : ℝ) + 1)) : ℝ) : ℂ)) =
        (((((m : ℝ) + 1 + 1) * (1 / ((m : ℝ) + 1 + 1) - 1 / ((m : ℝ) + 1))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hcalc]; push_cast; rfl
  have hnot_W : ¬ MemMatrixClass W_src {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | MemL1Seq x} :=
    fun h ↦ by
      have hl1 := (memMatrixClass_iff.1 h).2 (unitSeq 0) (memL1Seq_unitSeq 0)
      rw [Set.mem_ofPred_eq, matrixTransform_unitSeq, memL1Seq_def, ← summable_nat_add_iff 1] at hl1
      refine not_summable_inv_nat_add_one (hl1.congr fun m ↦ ?_)
      rw [hW_succ m, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnot_W' : ¬ MemMatrixClass W' {x : ℕ → ℂ | MemL1Seq x} {x : ℕ → ℂ | MemL1Seq x} :=
    fun h ↦ by
      have hl1 := (memMatrixClass_iff.1 h).2 (unitSeq 0) (memL1Seq_unitSeq 0)
      rw [Set.mem_ofPred_eq, matrixTransform_unitSeq, memL1Seq_def, ← summable_nat_add_iff 1] at hl1
      refine not_summable_inv_nat_add_one (hl1.congr fun m ↦ ?_)
      simp only [W', Nat.succ_ne_zero, ↓reduceIte]
      rw [hW_succ m, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact ⟨fun _ ↦ zero_lt_one, hA_class, hnot_W, hnot_W'⟩

end RefuteBvR

end Papers.arxiv_1403_1720
