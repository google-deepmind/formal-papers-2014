module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Fernando C. Carrión L, "A Recursive
   Algorithmic Approach to the Finding of Permutations for the Combination of Any Two Sets",
   arXiv:1401.1450, https://arxiv.org/abs/1401.1450. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_1450.Correctness

import Mathlib.Combinatorics.Colex
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Formalization Notes (`arXiv:1401.1450`)

This module formalizes all concrete examples and numerical tables in `arXiv:1401.1450` (the
Tic-Tac-Toe example, Figures 4–10) and records verified proofs and counterexamples for the two
source discrepancies documented in `Papers/arxiv_1401_1450/README.md` (`## Formalization Notes`):

1. **Line-193 `Algorithm 1` update (`main.tex:193`)**: For `b ≤ 2`, the literal pseudocode matches
   the prose-faithful repair; for `b ≥ 3` (including `fig:isomorphic` at `main.tex:213` and
   Tic-Tac-Toe at `(4, 5)`), literal `v ← (v <<< 1) + 1` in `subtract` produces invalid Hamming
   weights and duplicates.
2. **Section 2.3 storage magnitude (`main.tex:255-256`)**: The exact storage formula `storageBytes`
   yields `739,024` bytes at `(10, 10)` and `14,660,993,127,540,724,272` bytes at `(32, 32)`,
   whereas the prose figures (`> 5` MB and `> 100` EB) omit the `/ 8` byte conversion
   (`storageBits`).
-/

public section

namespace Papers.arxiv_1401_1450

open Finset

/-! ### 1. General valid-code range bounds and Tic-Tac-Toe (`main.tex:73-91`) -/

private theorem card_equivBitIndices' (n : ℕ) :
    (Finset.equivBitIndices n).card = n.bitIndices.length := by
  have hsub : Finset.equivBitIndices n = n.bitIndices.toFinset := by
    apply Finset.equivBitIndices.symm.injective
    rw [Finset.equivBitIndices.symm_apply_apply]
    change n = ∑ i ∈ n.bitIndices.toFinset, 2 ^ i
    exact (Finset.sum_toFinset_bitIndices_two_pow n).symm
  rw [hsub, List.toFinset_card_of_nodup n.bitIndices_nodup]

private theorem equivBitIndices_subset_range' {w n : ℕ} (hn : n < 2 ^ w) :
    Finset.equivBitIndices n ⊆ Finset.range w := by
  intro k hk
  rw [Finset.mem_range]
  by_contra hnk
  have hlt : n < 2 ^ k :=
    hn.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_of_not_lt hnk))
  have hfalse : n.testBit k = false := Nat.testBit_lt_two_pow hlt
  have htrue : n.testBit k = true := by
    rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hk
    exact hk
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

private theorem sum_two_pow_Ico (a m : ℕ) :
    ∑ k ∈ Finset.Ico a (a + m), 2 ^ k = 2 ^ (a + m) - 2 ^ a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIco : Finset.Ico a (a + (m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : a + m ∉ Finset.Ico a (a + m) := by simp
    rw [hIco, Finset.sum_insert hnot, ih]
    have hle : 2 ^ a ≤ 2 ^ (a + m) :=
      Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_add_right a m)
    have hpow : 2 ^ (a + (m + 1)) = 2 * 2 ^ (a + m) := by
      rw [← Nat.add_assoc, Nat.pow_succ']
    omega

private theorem sum_two_pow_ge_of_card {s : Finset ℕ} {b : ℕ} (hs : s.card = b) :
    2 ^ b - 1 ≤ ∑ k ∈ s, 2 ^ k := by
  induction b generalizing s with
  | zero => simp
  | succ b ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    have hm : m ∈ s := Finset.max'_mem s hne
    have hm_ge : b ≤ m := by
      by_contra hlt
      have hsub : s ⊆ Finset.range b := fun k hk =>
        Finset.mem_range.mpr ((Finset.le_max' s k hk).trans_lt (by omega))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range, hs] at hcard
      omega
    have herase : (s.erase m).card = b := by
      rw [Finset.card_erase_of_mem hm, hs]
      omega
    have ih' := ih herase
    have hsplit := Finset.add_sum_erase s (fun k => 2 ^ k) hm
    have hpow_m : 2 ^ b ≤ 2 ^ m := Nat.pow_le_pow_right Nat.one_lt_two.le hm_ge
    have hpow_succ : 2 ^ (b + 1) = 2 * 2 ^ b := Nat.pow_succ'
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega

private theorem sum_two_pow_le_of_subset_range {s : Finset ℕ} {a b : ℕ}
    (hsub : s ⊆ Finset.range (a + b)) (hs : s.card = b) :
    ∑ k ∈ s, 2 ^ k ≤ 2 ^ (a + b) - 2 ^ a := by
  have hcomp_card : (Finset.range (a + b) \ s).card = a := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hs]
    omega
  have hlow := sum_two_pow_ge_of_card hcomp_card
  have hsum_all : ∑ k ∈ Finset.range (a + b), 2 ^ k = 2 ^ (a + b) - 1 := by
    simpa [Nat.Ico_zero_eq_range] using sum_two_pow_Ico 0 (a + b)
  have hsdiff := Finset.sum_sdiff hsub (f := fun k => 2 ^ k)
  rw [hsum_all] at hsdiff
  have hpow : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_add_right a b)
  omega

/-- Every valid `(a, b)`-bitmask lies between `2 ^ b - 1` (all `1`s on the right) and
`2 ^ (a + b) - 2 ^ a` (all `1`s on the left). -/
theorem validCode_range_bounds {a b x : ℕ} (hx : ValidCode a b x) :
    2 ^ b - 1 ≤ x ∧ x ≤ 2 ^ (a + b) - 2 ^ a := by
  have hsum : ∑ k ∈ Finset.equivBitIndices x, 2 ^ k = x :=
    Finset.equivBitIndices.symm_apply_apply x
  have hcard : (Finset.equivBitIndices x).card = b := by
    rw [card_equivBitIndices', hx.2]
  have hsub : Finset.equivBitIndices x ⊆ Finset.range (a + b) :=
    equivBitIndices_subset_range' hx.1
  rw [← hsum]
  exact ⟨sum_two_pow_ge_of_card hcard, sum_two_pow_le_of_subset_range hsub hcard⟩

/-- Tic-Tac-Toe count (`main.tex:89`): `g(4, 5) = 126`, and `shuffleCodes 4 5` produces `126`
distinct codes bounded between `31` and `496`, including both endpoints (`main.tex:91-93`). -/
theorem ticTacToe_summary :
    shuffleCount 4 5 = 126 ∧ (shuffleCodes 4 5).length = 126 ∧
      (∀ x ∈ shuffleCodes 4 5, 31 ≤ x ∧ x ≤ 496) ∧
      31 ∈ shuffleCodes 4 5 ∧ 496 ∈ shuffleCodes 4 5 := by
  have hcnt : shuffleCount 4 5 = 126 := by
    rw [shuffleCount_eq_choose]
    decide
  have hlen : (shuffleCodes 4 5).length = 126 := by
    rw [length_shuffleCodes (by norm_num), hcnt]
  have hbounds : ∀ x ∈ shuffleCodes 4 5, 31 ≤ x ∧ x ≤ 496 := by
    intro x hx
    simpa using validCode_range_bounds (validCode_of_mem_shuffleCodes (by norm_num) hx)
  have h31 : 31 ∈ shuffleCodes 4 5 :=
    (mem_shuffleCodes_iff (by norm_num)).mpr ⟨by norm_num, by decide⟩
  have h496 : 496 ∈ shuffleCodes 4 5 :=
    (mem_shuffleCodes_iff (by norm_num)).mpr ⟨by norm_num, by decide⟩
  exact ⟨hcnt, hlen, hbounds, h31, h496⟩

/-! ### 2. Worked bit-shift, subtraction, and isomorphism figures (`main.tex:104-221`) -/

/-- Worked trace checks for `fig:bit_shifts_one` (`main.tex:104-109`), `fig:subtractions_one`
(`main.tex:113-118`), `fig:subtractions_two` (`main.tex:120-125`), `fig:bit_shifts_two`
(`main.tex:129-134`), and `fig:subtractions_three` (`main.tex:138-143`). -/
theorem worked_ticTacToe_branches :
    ([31, 62, 124, 248, 496].all (fun x => decide (x ∈ shuffleCodes 4 5))) = true ∧
      ([61, 59, 55, 47].all (fun x => decide (x ∈ shuffleCodes 4 5))) = true ∧
      ([121, 115, 103, 79].all (fun x => decide (x ∈ shuffleCodes 4 5))) = true ∧
      ([242, 484].all (fun x => decide (x ∈ shuffleCodes 4 5))) = true ∧
      ([229, 203, 151].all (fun x => decide (x ∈ shuffleCodes 4 5))) = true := by
  have hmem : ∀ x, ValidCode 4 5 x → x ∈ shuffleCodes 4 5 :=
    fun x hx => (mem_shuffleCodes_iff (by norm_num)).mpr hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hmem 31 ⟨by norm_num, by decide⟩, hmem 62 ⟨by norm_num, by decide⟩,
      hmem 124 ⟨by norm_num, by decide⟩, hmem 248 ⟨by norm_num, by decide⟩,
      hmem 496 ⟨by norm_num, by decide⟩⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hmem 61 ⟨by norm_num, by decide⟩, hmem 59 ⟨by norm_num, by decide⟩,
      hmem 55 ⟨by norm_num, by decide⟩, hmem 47 ⟨by norm_num, by decide⟩⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hmem 121 ⟨by norm_num, by decide⟩, hmem 115 ⟨by norm_num, by decide⟩,
      hmem 103 ⟨by norm_num, by decide⟩, hmem 79 ⟨by norm_num, by decide⟩⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hmem 242 ⟨by norm_num, by decide⟩, hmem 484 ⟨by norm_num, by decide⟩⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hmem 229 ⟨by norm_num, by decide⟩, hmem 203 ⟨by norm_num, by decide⟩,
      hmem 151 ⟨by norm_num, by decide⟩⟩

/-- Exact worked example of `fig:isomorphic` (`main.tex:208-221`) for `|A| = 3, |B| = 2` and
swapped `|A| = 2, |B| = 3`. -/
theorem fig_isomorphic_example :
    shuffleCodes 3 2 = [3, 6, 5, 10, 20, 12, 9, 18, 24, 17] ∧
      shuffleCodes 2 3 = [7, 14, 13, 26, 21, 11, 22, 28, 25, 19] ∧
      (shuffleCodes 3 2).map (· ^^^ 31) = [28, 25, 26, 21, 11, 19, 22, 13, 7, 14] ∧
      ((shuffleCodes 3 2).map (· ^^^ 31)).mergeSort (· ≤ ·) =
        [7, 11, 13, 14, 19, 21, 22, 25, 26, 28] ∧
      (shuffleCodes 2 3).mergeSort (· ≤ ·) = [7, 11, 13, 14, 19, 21, 22, 25, 26, 28] := by
  have h1 : shuffleCodes 3 2 = [3, 6, 5, 10, 20, 12, 9, 18, 24, 17] := by
    rw [shuffleCodes_eq_run 3 2]
    decide
  have h2 : shuffleCodes 2 3 = [7, 14, 13, 26, 21, 11, 22, 28, 25, 19] := by
    rw [shuffleCodes_eq_run 2 3]
    decide
  have h3 : (shuffleCodes 3 2).map (· ^^^ 31) = [28, 25, 26, 21, 11, 19, 22, 13, 7, 14] := by
    rw [h1]
    decide
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [h3]
    refine List.Perm.eq_of_pairwise' (r := LE.le) ?_ (by decide)
      ((List.mergeSort_perm _ _).trans (by decide))
    simpa [decide_eq_true_eq] using
      List.pairwise_mergeSort' (r := LE.le) [28, 25, 26, 21, 11, 19, 22, 13, 7, 14]
  · rw [h2]
    refine List.Perm.eq_of_pairwise' (r := LE.le) ?_ (by decide)
      ((List.mergeSort_perm _ _).trans (by decide))
    simpa [decide_eq_true_eq] using
      List.pairwise_mergeSort' (r := LE.le) [7, 14, 13, 26, 21, 11, 22, 28, 25, 19]

/-! ### 3. Result-set growth table (`fig:result_sets`, `main.tex:233-249`) -/

private theorem shuffleCount_of_desc {a b val : ℕ}
    (h : (a + b).descFactorial a = val * a.factorial) : shuffleCount a b = val := by
  rw [shuffleCount_eq_choose]
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (a + b) a
  rw [h, Nat.mul_comm val a.factorial] at hdesc
  exact (Nat.mul_left_cancel (Nat.factorial_pos a) hdesc).symm

/-- Exact verification of all 10 entries in `fig:result_sets` (`main.tex:233-249`). -/
theorem fig_result_sets_table :
    shuffleCount 1 1 = 2 ∧
      shuffleCount 5 5 = 252 ∧
      shuffleCount 10 10 = 184756 ∧
      shuffleCount 20 20 = 137846528820 ∧
      shuffleCount 40 40 = 107507208733336176461620 ∧
      shuffleCount 2 5 = 21 ∧
      shuffleCount 4 10 = 1001 ∧
      shuffleCount 8 20 = 3108105 ∧
      shuffleCount 16 40 = 41648951840265 ∧
      shuffleCount 32 80 = 10484776488844408407191115273 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shuffleCount_eq_choose]; decide
  · rw [shuffleCount_eq_choose]; decide
  · rw [shuffleCount_eq_choose]; decide
  · exact shuffleCount_of_desc (by norm_num [Nat.descFactorial_succ, Nat.factorial_succ])
  · exact shuffleCount_of_desc (by norm_num [Nat.descFactorial_succ, Nat.factorial_succ])
  · rw [shuffleCount_eq_choose]; decide
  · rw [shuffleCount_eq_choose]; decide
  · exact shuffleCount_of_desc (by norm_num [Nat.descFactorial_succ, Nat.factorial_succ])
  · exact shuffleCount_of_desc (by norm_num [Nat.descFactorial_succ, Nat.factorial_succ])
  · exact shuffleCount_of_desc (by norm_num [Nat.descFactorial_succ, Nat.factorial_succ])

/-! ### 4. Formalization-note theorems (`main.tex:193` and `main.tex:255`) -/

private theorem shiftTrace_indep_v_of_ge (a b : ℕ) {j : ℕ} (hj : b - 1 ≤ j) :
    ∀ n p v₁ v₂ i, a - i = n → shiftTrace a b p v₁ i j = shiftTrace a b p v₂ i j := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v₁ v₂ i hlen
    by_cases hi : i < a
    · rw [shiftTrace, shiftTrace]
      simp only [hi, ↓reduceIte]
      have hnot : ¬ j < b - 1 := by omega
      rw [subtractTrace, subtractTrace]
      simp only [hnot, ↓reduceIte, List.nil_append]
      rw [ih (a - (i + 1)) (by omega) (p <<< 1) ((v₁ <<< 1) + 1) ((v₂ <<< 1) + 1) (i + 1) rfl]
    · rw [shiftTrace, shiftTrace]
      simp only [hi, ↓reduceIte]

private theorem literalShiftTrace_eq_shiftTrace_of_ge (a b : ℕ) {j : ℕ} (hj : b - 1 ≤ j) :
    ∀ n p v i, a - i = n → literalShiftTrace a b p v i j = shiftTrace a b p v i j := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v i hlen
    by_cases hi : i < a
    · rw [literalShiftTrace, shiftTrace]
      simp only [hi, ↓reduceIte]
      have hnot : ¬ j < b - 1 := by omega
      rw [literalSubtractTrace, subtractTrace]
      simp only [hnot, ↓reduceIte, List.nil_append]
      rw [ih (a - (i + 1)) (by omega) (p <<< 1) ((v <<< 1) + 1) (i + 1) rfl]
    · rw [literalShiftTrace, shiftTrace]
      simp only [hi, ↓reduceIte]

/-- For `b ≤ 2`, the `main.tex:193` update `v ← (v <<< 1) + 1` in `subtract` is never observed,
so `literalShuffleCodes a b` agrees with `shuffleCodes a b` (explaining why `fig:isomorphic` on
`(3, 2)` did not expose the slip). -/
theorem literalShuffleCodes_eq_of_le_two {a b : ℕ} (hb : b ≤ 2) :
    literalShuffleCodes a b = shuffleCodes a b := by
  refine literalShuffleCodes_eq_shuffleCodes_of_trace ?_
  have haux : ∀ n p v i, a - i = n →
      literalShiftTrace a b p v i 0 = shiftTrace a b p v i 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p v i hlen
      by_cases hi : i < a
      · rw [literalShiftTrace, shiftTrace]
        simp only [hi, ↓reduceIte]
        have hsh := ih (a - (i + 1)) (by omega) (p <<< 1) ((v <<< 1) + 1) (i + 1) rfl
        have hsub : literalSubtractTrace a b (p <<< 1) ((v <<< 1) + 1) (i + 1) 0 =
            subtractTrace a b (p <<< 1) ((v <<< 1) + 1) (i + 1) 0 := by
          by_cases hj : (0 : ℕ) < b - 1
          · have hb2 : b = 2 := by omega
            subst hb2
            rw [literalSubtractTrace, subtractTrace]
            simp only [hj, ↓reduceIte]
            have hnot : ¬ (1 : ℕ) < 2 - 1 := by omega
            rw [literalSubtractTrace, subtractTrace]
            simp only [hnot, ↓reduceIte, List.append_nil]
            rw [literalShiftTrace_eq_shiftTrace_of_ge a 2 (j := 1) (by omega) _ _ _ _ rfl]
            rw [shiftTrace_indep_v_of_ge a 2 (j := 1) (by omega) _ _ _ _ _ rfl]
          · rw [literalSubtractTrace, subtractTrace]
            simp only [hj, ↓reduceIte]
        rw [hsub, hsh]
      · rw [literalShiftTrace, shiftTrace]
        simp only [hi, ↓reduceIte]
  exact haux a (2 ^ b - 1) 0 0 rfl

/-- Counterexample (`main.tex:193`): at `a = 1, b = 3`, literal
`Algorithm 1` outputs `[7, 14, 13, 10]`, emitting invalid weight-2 code `10` and omitting `11`,
whereas `shuffleCodes 1 3 = [7, 14, 13, 11]`. -/
theorem literalShuffleCodes_counterexample_1_3 :
    literalShuffleCodes 1 3 = [7, 14, 13, 10] ∧
      10 ∈ literalShuffleCodes 1 3 ∧ ¬ ValidCode 1 3 10 ∧
      ValidCode 1 3 11 ∧ 11 ∉ literalShuffleCodes 1 3 ∧
      shuffleCodes 1 3 = [7, 14, 13, 11] := by
  rw [literalShuffleCodes_eq_run 1 3, shuffleCodes_eq_run 1 3]
  decide

/-- Counterexample (`main.tex:193` vs. `main.tex:213`, `fig:isomorphic`): at `a = 2, b = 3`,
literal `Algorithm 1` outputs `[7, 14, 13, 26, 19, 10, 20, 28, 25, 18]` rather than the paper's
worked set `D = [7, 14, 13, 26, 21, 11, 22, 28, 25, 19]`. -/
theorem literalShuffleCodes_counterexample_2_3 :
    literalShuffleCodes 2 3 = [7, 14, 13, 26, 19, 10, 20, 28, 25, 18] ∧
      ¬ (literalShuffleCodes 2 3).Perm (shuffleCodes 2 3) ∧
      (∃ x ∈ literalShuffleCodes 2 3, ¬ ValidCode 2 3 x) := by
  rw [literalShuffleCodes_eq_run 2 3, shuffleCodes_eq_run 2 3]
  decide

/-- Counterexample (`main.tex:193`): on Tic-Tac-Toe (`a = 4, b = 5`), literal `Algorithm 1`
produces duplicate outputs and invalid bit-counts. -/
theorem literalShuffleCodes_counterexample_4_5 :
    ¬ (literalShuffleCodes 4 5).Nodup ∧
      (∃ x ∈ literalShuffleCodes 4 5, ¬ ValidCode 4 5 x) := by
  rw [literalShuffleCodes_eq_run 4 5]
  decide

/-- Storage-estimate note (`main.tex:255-256`): at `(10, 10)`, `storageBytes 10 10 = 739024`
bytes (`< 5000000`, disproving `"just over 5 Megabytes"`), whereas `storageBits 10 10 = 5912192`
bits (`> 5000000`). -/
theorem storageBytes_10_10_note :
    storageBytes 10 10 = 739024 ∧ ¬ (5000000 < storageBytes 10 10) ∧
      storageBits 10 10 = 5912192 := by
  have hcnt : shuffleCount 10 10 = 184756 := by
    rw [shuffleCount_eq_choose]
    decide
  have hclog : Nat.clog 2 (10 + 10) = 5 := by decide
  have hsb : storageBytes 10 10 = 739024 := by
    rw [storageBytes_eq_of_count_and_clog hcnt hclog]
    decide
  refine ⟨hsb, ?_, ?_⟩
  · rw [hsb]
    norm_num
  · rw [storageBits_eq_of_count_and_clog hcnt hclog]
    decide

/-- Storage-estimate note (`main.tex:255-256`): at `(32, 32)`,
`storageBytes 32 32 = 14660993127540724272` bytes (`< 100 * 10 ^ 18`, disproving
`"over 100 Exabytes"`), whereas `storageBits 32 32 = 117287945020325794176` bits. -/
theorem storageBytes_32_32_note :
    storageBytes 32 32 = 14660993127540724272 ∧ ¬ (100 * 10 ^ 18 < storageBytes 32 32) ∧
      storageBits 32 32 = 117287945020325794176 := by
  have hcnt : shuffleCount 32 32 = 1832624140942590534 :=
    shuffleCount_of_desc (by norm_num [Nat.descFactorial_succ, Nat.factorial_succ])
  have hclog : Nat.clog 2 (32 + 32) = 6 := by decide
  have hsb : storageBytes 32 32 = 14660993127540724272 := by
    rw [storageBytes_eq_of_count_and_clog hcnt hclog]
    decide
  refine ⟨hsb, ?_, ?_⟩
  · rw [hsb]
    norm_num
  · rw [storageBits_eq_of_count_and_clog hcnt hclog]
    norm_num

end Papers.arxiv_1401_1450
