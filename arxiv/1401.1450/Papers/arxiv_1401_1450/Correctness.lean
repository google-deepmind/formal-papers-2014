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

public import Papers.arxiv_1401_1450.Defs

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-!
# Soundness, Completeness, Complexity, Depth, and Symmetry (`arXiv:1401.1450`)

This module proves the central mathematical conjectures and structural theorems for the
prose-faithful recursive shift-and-subtract shuffle algorithm of `arXiv:1401.1450` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main results

* `Papers.arxiv_1401_1450.validCode_of_mem_shuffleCodes`: every output element is a valid
  `(a, b)`-bitmask (`< 2 ^ (a + b)` with Hamming weight `b`).
* `Papers.arxiv_1401_1450.nodup_shuffleCodes`: the algorithm produces no duplicate permutations.
* `Papers.arxiv_1401_1450.mem_shuffleCodes_iff`: complete characterization — for `0 < a` and
  `0 < b`, `x ∈ shuffleCodes a b ↔ ValidCode a b x`.
* `Papers.arxiv_1401_1450.length_shuffleCodes`: exact output count `(a + b).choose b =
  shuffleCount a b` (`main.tex:38, 251`).
* `Papers.arxiv_1401_1450.mem_shuffleBitStrings_iff`,
  `Papers.arxiv_1401_1450.mem_shuffleMasks`,
  `Papers.arxiv_1401_1450.mem_shuffleInterleavings_iff`: exhaustive, duplicate-free
  enumeration of `Cslib.BitString.weightLayer (a + b) b`, `ShuffleMask b a`, and all
  two-list interleavings `IsInterleaving u v`.
* `Papers.arxiv_1401_1450.depth_le_of_mem_shuffleDepthTrace` and
  `Papers.arxiv_1401_1450.exists_edgeDepth_eq_of_mem_shuffleDepthTrace`: exact recursion-depth
  bound `a + b - 1` (`main.tex:253`).
* `Papers.arxiv_1401_1450.shuffleCodes_xor_perm`: bitwise-complement swap symmetry between
  `shuffleCodes a b` and `shuffleCodes b a` (`fig:isomorphic`, `main.tex:206-221`).
-/

public section

namespace Papers.arxiv_1401_1450

open Finset Cslib Cslib.BitString TauCeti.TypeAHeckeAlgebra

/-! ### 1. Binary word-tree model and arithmetic invariant -/

private def wordCode (b : ℕ) (w : List Bool) : ℕ :=
  2 ^ (b + w.count true) - 1 - binaryValue w

mutual
  private def shiftWords (a b : ℕ) (w : List Bool) (i j : ℕ) : List (List Bool) :=
    if i < a then
      let w' := w ++ [true]
      w' :: (subtractWords a b w' (i + 1) j ++ shiftWords a b w' (i + 1) j)
    else []
  termination_by (a - i) + (b - 1 - j)

  private def subtractWords (a b : ℕ) (w : List Bool) (i j : ℕ) : List (List Bool) :=
    if j < b - 1 then
      let w' := w ++ [false]
      w' :: (shiftWords a b w' i (j + 1) ++ subtractWords a b w' i (j + 1))
    else []
  termination_by (a - i) + (b - 1 - j)
end

private theorem count_true_append (w₁ w₂ : List Bool) :
    (w₁ ++ w₂).count true = w₁.count true + w₂.count true :=
  List.count_append

private theorem count_false_append (w₁ w₂ : List Bool) :
    (w₁ ++ w₂).count false = w₁.count false + w₂.count false :=
  List.count_append

private theorem count_false_add_count_true' (l : List Bool) :
    l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    cases b
    · change l.count false + 1 + (l.count true + 0) = l.length + 1
      omega
    · change l.count false + 0 + (l.count true + 1) = l.length + 1
      omega

private theorem shiftTrace_and_subtractTrace_eq_map (a b : ℕ) (hb : 0 < b) :
    ∀ n p v i j w, (a - i) + (b - 1 - j) = n →
      i ≤ a → j ≤ b - 1 → w.count true = i → w.count false = j →
      v = binaryValue w → p + v = 2 ^ (b + i) - 1 →
      shiftTrace a b p v i j = (shiftWords a b w i j).map (wordCode b) ∧
      subtractTrace a b p v i j = (subtractWords a b w i j).map (wordCode b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v i j w hlen hia hjb hct hcf hv hpv
    constructor
    · by_cases hi : i < a
      · rw [shiftTrace, shiftWords]
        simp only [hi, ↓reduceIte]
        have hlen_w' : (w ++ [true]).count true = i + 1 := by
          rw [count_true_append]
          simp [hct]
        have hcf_w' : (w ++ [true]).count false = j := by
          rw [count_false_append]
          simp [hcf]
        have hv' : (v <<< 1) + 1 = binaryValue (w ++ [true]) := by
          rw [binaryValue_snoc, Nat.shiftLeft_eq, pow_one, hv]
          simp [Bool.toNat_true, Nat.mul_comm]
        have hp'v' : (p <<< 1) + ((v <<< 1) + 1) = 2 ^ (b + (i + 1)) - 1 := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_one]
          have hpow : 2 ^ (b + (i + 1)) = 2 * 2 ^ (b + i) := by
            rw [← Nat.add_assoc, Nat.pow_succ']
          have hpos : 1 ≤ 2 ^ (b + i) := Nat.one_le_two_pow
          omega
        have hp'_eq : p <<< 1 = wordCode b (w ++ [true]) := by
          rw [wordCode, hlen_w', ← hv']
          omega
        have hsub := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
          (p <<< 1) ((v <<< 1) + 1) (i + 1) j (w ++ [true]) rfl (by omega) hjb hlen_w' hcf_w'
          hv' hp'v').2
        have hsh := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
          (p <<< 1) ((v <<< 1) + 1) (i + 1) j (w ++ [true]) rfl (by omega) hjb hlen_w' hcf_w'
          hv' hp'v').1
        rw [hsub, hsh]
        simp only [List.map_cons, List.map_append, hp'_eq]
      · rw [shiftTrace, shiftWords]
        simp only [hi, ↓reduceIte, List.map_nil]
    · by_cases hj : j < b - 1
      · rw [subtractTrace, subtractWords]
        simp only [hj, ↓reduceIte]
        have hwlen : w.length ≤ b + i - 2 := by
          have := count_false_add_count_true' w
          omega
        have hvlt : binaryValue w < 2 ^ (b + i - 2) :=
          (binaryValue_lt_two_pow w).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hwlen)
        have hpow_bi : 2 ^ (b + i) = 4 * 2 ^ (b + i - 2) := by
          have hb2 : 2 ≤ b + i := by omega
          calc
            2 ^ (b + i) = 2 ^ (b + i - 2 + 2) := by congr 1; omega
            _ = 4 * 2 ^ (b + i - 2) := by rw [Nat.pow_add]; ring
        have hvp : v ≤ p := by
          rw [hv]
          omega
        have hlen_w' : (w ++ [false]).count true = i := by
          rw [count_true_append]
          simp [hct]
        have hcf_w' : (w ++ [false]).count false = j + 1 := by
          rw [count_false_append]
          simp [hcf]
        have hv' : v <<< 1 = binaryValue (w ++ [false]) := by
          rw [binaryValue_snoc, Nat.shiftLeft_eq, pow_one, hv]
          simp [Bool.toNat_false, Nat.mul_comm]
        have hp'v' : (p - v) + (v <<< 1) = 2 ^ (b + i) - 1 := by
          rw [Nat.shiftLeft_eq, pow_one]
          omega
        have hp'_eq : p - v = wordCode b (w ++ [false]) := by
          rw [wordCode, hlen_w', ← hv']
          omega
        have hsh := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
          (p - v) (v <<< 1) i (j + 1) (w ++ [false]) rfl hia (by omega) hlen_w' hcf_w'
          hv' hp'v').1
        have hsub := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
          (p - v) (v <<< 1) i (j + 1) (w ++ [false]) rfl hia (by omega) hlen_w' hcf_w'
          hv' hp'v').2
        rw [hsh, hsub]
        simp only [List.map_cons, List.map_append, hp'_eq]
      · rw [subtractTrace, subtractWords]
        simp only [hj, ↓reduceIte, List.map_nil]

private theorem shiftTrace_root_eq_map (a b : ℕ) (hb : 0 < b) :
    shiftTrace a b (2 ^ b - 1) 0 0 0 = (shiftWords a b [] 0 0).map (wordCode b) := by
  exact (shiftTrace_and_subtractTrace_eq_map a b hb _ (2 ^ b - 1) 0 0 0 [] rfl
    (Nat.zero_le a) (Nat.zero_le _) rfl rfl rfl (by simp)).1

private theorem mem_shiftWords_and_subtractWords (a b : ℕ) :
    ∀ n w i j, (a - i) + (b - 1 - j) = n →
      (∀ u, u ∈ shiftWords a b w i j ↔
        ∃ s, u = w ++ s ∧ s ≠ [] ∧ s.head? = some true ∧
          s.count true ≤ a - i ∧ s.count false ≤ b - 1 - j) ∧
      (∀ u, u ∈ subtractWords a b w i j ↔
        ∃ s, u = w ++ s ∧ s ≠ [] ∧ s.head? = some false ∧
          s.count true ≤ a - i ∧ s.count false ≤ b - 1 - j) ∧
      (shiftWords a b w i j).Nodup ∧ (subtractWords a b w i j).Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w i j hlen
    have ih_shift : i < a →
        (∀ u, u ∈ subtractWords a b (w ++ [true]) (i + 1) j ↔
          ∃ s, u = (w ++ [true]) ++ s ∧ s ≠ [] ∧ s.head? = some false ∧
            s.count true ≤ a - (i + 1) ∧ s.count false ≤ b - 1 - j) ∧
        (∀ u, u ∈ shiftWords a b (w ++ [true]) (i + 1) j ↔
          ∃ s, u = (w ++ [true]) ++ s ∧ s ≠ [] ∧ s.head? = some true ∧
            s.count true ≤ a - (i + 1) ∧ s.count false ≤ b - 1 - j) ∧
        (subtractWords a b (w ++ [true]) (i + 1) j).Nodup ∧
        (shiftWords a b (w ++ [true]) (i + 1) j).Nodup := by
      intro hi
      obtain ⟨hsh, hsub, hnd_sh, hnd_sub⟩ :=
        ih ((a - (i + 1)) + (b - 1 - j)) (by omega) (w ++ [true]) (i + 1) j rfl
      exact ⟨hsub, hsh, hnd_sub, hnd_sh⟩
    have ih_sub : j < b - 1 →
        (∀ u, u ∈ shiftWords a b (w ++ [false]) i (j + 1) ↔
          ∃ s, u = (w ++ [false]) ++ s ∧ s ≠ [] ∧ s.head? = some true ∧
            s.count true ≤ a - i ∧ s.count false ≤ b - 1 - (j + 1)) ∧
        (∀ u, u ∈ subtractWords a b (w ++ [false]) i (j + 1) ↔
          ∃ s, u = (w ++ [false]) ++ s ∧ s ≠ [] ∧ s.head? = some false ∧
            s.count true ≤ a - i ∧ s.count false ≤ b - 1 - (j + 1)) ∧
        (shiftWords a b (w ++ [false]) i (j + 1)).Nodup ∧
        (subtractWords a b (w ++ [false]) i (j + 1)).Nodup := by
      intro hj
      obtain ⟨hsh, hsub, hnd_sh, hnd_sub⟩ :=
        ih ((a - i) + (b - 1 - (j + 1))) (by omega) (w ++ [false]) i (j + 1) rfl
      exact ⟨hsh, hsub, hnd_sh, hnd_sub⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      by_cases hi : i < a
      · obtain ⟨hsub, hsh, _, _⟩ := ih_shift hi
        rw [shiftWords]
        simp only [hi, ↓reduceIte, List.mem_cons, List.mem_append, hsub, hsh]
        constructor
        · rintro (rfl | ⟨s, rfl, hne, hhd, hct, hcf⟩ | ⟨s, rfl, hne, hhd, hct, hcf⟩)
          · refine ⟨[true], rfl, by simp, rfl, by simp; omega, by simp⟩
          · refine ⟨true :: s, by simp, by simp, rfl, ?_, ?_⟩
            · rw [List.count_cons]; change s.count true + 1 ≤ a - i; omega
            · rw [List.count_cons]; change s.count false + 0 ≤ b - 1 - j; omega
          · refine ⟨true :: s, by simp, by simp, rfl, ?_, ?_⟩
            · rw [List.count_cons]; change s.count true + 1 ≤ a - i; omega
            · rw [List.count_cons]; change s.count false + 0 ≤ b - 1 - j; omega
        · rintro ⟨s, rfl, hne, hhd, hct, hcf⟩
          rcases s with _ | ⟨c, t⟩
          · exact absurd rfl hne
          · simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            rcases t with _ | ⟨d, t'⟩
            · left; rfl
            · cases d
              · right; left
                refine ⟨false :: t', by simp, by simp, rfl, ?_, ?_⟩
                · rw [List.count_cons] at hct
                  change (false :: t').count true + 1 ≤ a - i at hct
                  omega
                · rw [List.count_cons] at hcf
                  change (false :: t').count false + 0 ≤ b - 1 - j at hcf
                  omega
              · right; right
                refine ⟨true :: t', by simp, by simp, rfl, ?_, ?_⟩
                · rw [List.count_cons] at hct
                  change (true :: t').count true + 1 ≤ a - i at hct
                  omega
                · rw [List.count_cons] at hcf
                  change (true :: t').count false + 0 ≤ b - 1 - j at hcf
                  omega
      · rw [shiftWords]
        simp only [hi, ↓reduceIte, List.not_mem_nil, false_iff, not_exists, not_and]
        intro s _ hne hhd hct _
        rcases s with _ | ⟨c, t⟩
        · exact hne rfl
        · simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          rw [List.count_cons] at hct
          change t.count true + 1 ≤ a - i at hct
          omega
    · intro u
      by_cases hj : j < b - 1
      · obtain ⟨hsh, hsub, _, _⟩ := ih_sub hj
        rw [subtractWords]
        simp only [hj, ↓reduceIte, List.mem_cons, List.mem_append, hsh, hsub]
        constructor
        · rintro (rfl | ⟨s, rfl, hne, hhd, hct, hcf⟩ | ⟨s, rfl, hne, hhd, hct, hcf⟩)
          · refine ⟨[false], rfl, by simp, rfl, by simp, by simp; omega⟩
          · refine ⟨false :: s, by simp, by simp, rfl, ?_, ?_⟩
            · rw [List.count_cons]; change s.count true + 0 ≤ a - i; omega
            · rw [List.count_cons]; change s.count false + 1 ≤ b - 1 - j; omega
          · refine ⟨false :: s, by simp, by simp, rfl, ?_, ?_⟩
            · rw [List.count_cons]; change s.count true + 0 ≤ a - i; omega
            · rw [List.count_cons]; change s.count false + 1 ≤ b - 1 - j; omega
        · rintro ⟨s, rfl, hne, hhd, hct, hcf⟩
          rcases s with _ | ⟨c, t⟩
          · exact absurd rfl hne
          · simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            rcases t with _ | ⟨d, t'⟩
            · left; rfl
            · cases d
              · right; right
                refine ⟨false :: t', by simp, by simp, rfl, ?_, ?_⟩
                · rw [List.count_cons] at hct
                  change (false :: t').count true + 0 ≤ a - i at hct
                  omega
                · rw [List.count_cons] at hcf
                  change (false :: t').count false + 1 ≤ b - 1 - j at hcf
                  omega
              · right; left
                refine ⟨true :: t', by simp, by simp, rfl, ?_, ?_⟩
                · rw [List.count_cons] at hct
                  change (true :: t').count true + 0 ≤ a - i at hct
                  omega
                · rw [List.count_cons] at hcf
                  change (true :: t').count false + 1 ≤ b - 1 - j at hcf
                  omega
      · rw [subtractWords]
        simp only [hj, ↓reduceIte, List.not_mem_nil, false_iff, not_exists, not_and]
        intro s _ hne hhd _ hcf
        rcases s with _ | ⟨c, t⟩
        · exact hne rfl
        · simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          rw [List.count_cons] at hcf
          change t.count false + 1 ≤ b - 1 - j at hcf
          omega
    · by_cases hi : i < a
      · obtain ⟨hsub, hsh, hnd_sub, hnd_sh⟩ := ih_shift hi
        rw [shiftWords]
        simp only [hi, ↓reduceIte, List.nodup_cons, List.mem_append, List.nodup_append]
        refine ⟨?_, hnd_sub, hnd_sh, ?_⟩
        · rintro (h | h)
          · obtain ⟨s, heq, hne, _⟩ := (hsub _).mp h
            have hl := congrArg List.length heq
            simp only [List.length_append] at hl
            rcases s with _ | _
            · exact hne rfl
            · simp at hl
          · obtain ⟨s, heq, hne, _⟩ := (hsh _).mp h
            have hl := congrArg List.length heq
            simp only [List.length_append] at hl
            rcases s with _ | _
            · exact hne rfl
            · simp at hl
        · intro u₁ hu₁ u₂ hu₂ heq
          obtain ⟨s₁, heq₁, hne₁, hhd₁, _⟩ := (hsub u₁).mp hu₁
          obtain ⟨s₂, heq₂, hne₂, hhd₂, _⟩ := (hsh u₂).mp hu₂
          have hs := List.append_cancel_left (heq₁.symm.trans (heq.trans heq₂))
          rcases s₁ with _ | ⟨c₁, _⟩ <;> rcases s₂ with _ | ⟨c₂, _⟩
          · exact hne₁ rfl
          · exact hne₁ rfl
          · exact hne₂ rfl
          · simp only [List.cons.injEq, List.head?_cons, Option.some.injEq] at hs hhd₁ hhd₂
            rw [hhd₁, hhd₂] at hs
            exact Bool.false_ne_true hs.1
      · rw [shiftWords]
        simp [hi]
    · by_cases hj : j < b - 1
      · obtain ⟨hsh, hsub, hnd_sh, hnd_sub⟩ := ih_sub hj
        rw [subtractWords]
        simp only [hj, ↓reduceIte, List.nodup_cons, List.mem_append, List.nodup_append]
        refine ⟨?_, hnd_sh, hnd_sub, ?_⟩
        · rintro (h | h)
          · obtain ⟨s, heq, hne, _⟩ := (hsh _).mp h
            have hl := congrArg List.length heq
            simp only [List.length_append] at hl
            rcases s with _ | _
            · exact hne rfl
            · simp at hl
          · obtain ⟨s, heq, hne, _⟩ := (hsub _).mp h
            have hl := congrArg List.length heq
            simp only [List.length_append] at hl
            rcases s with _ | _
            · exact hne rfl
            · simp at hl
        · intro u₁ hu₁ u₂ hu₂ heq
          obtain ⟨s₁, heq₁, hne₁, hhd₁, _⟩ := (hsh u₁).mp hu₁
          obtain ⟨s₂, heq₂, hne₂, hhd₂, _⟩ := (hsub u₂).mp hu₂
          have hs := List.append_cancel_left (heq₁.symm.trans (heq.trans heq₂))
          rcases s₁ with _ | ⟨c₁, _⟩ <;> rcases s₂ with _ | ⟨c₂, _⟩
          · exact hne₁ rfl
          · exact hne₁ rfl
          · exact hne₂ rfl
          · simp only [List.cons.injEq, List.head?_cons, Option.some.injEq] at hs hhd₁ hhd₂
            rw [hhd₁, hhd₂] at hs
            exact Bool.false_ne_true hs.1.symm
      · rw [subtractWords]
        simp [hj]

private theorem mem_shiftWords_root_iff {a b : ℕ} {w : List Bool} :
    w ∈ shiftWords a b [] 0 0 ↔
      w ≠ [] ∧ w.head? = some true ∧ w.count true ≤ a ∧ w.count false ≤ b - 1 := by
  have h := (mem_shiftWords_and_subtractWords a b _ [] 0 0 rfl).1 w
  simp only [Nat.sub_zero, List.nil_append, exists_eq_left'] at h
  exact h

private theorem nodup_shiftWords_root (a b : ℕ) : (shiftWords a b [] 0 0).Nodup :=
  (mem_shiftWords_and_subtractWords a b _ [] 0 0 rfl).2.2.1

/-! ### 2. Binary properties of `wordCode` and bitstring complements -/

private theorem binaryValue_foldl_eq (l : List Bool) (init : ℕ) :
    l.foldl (fun acc bit => 2 * acc + bit.toNat) init = init * 2 ^ l.length + binaryValue l := by
  induction l generalizing init with
  | nil => simp [binaryValue]
  | cons c l ih =>
    rw [List.foldl_cons, ih]
    conv_rhs =>
      rw [binaryValue, List.foldl_cons, show 2 * 0 + c.toNat = c.toNat from by omega, ih]
    rw [List.length_cons, pow_succ]
    ring

private theorem binaryValue_cons (c : Bool) (l : List Bool) :
    binaryValue (c :: l) = c.toNat * 2 ^ l.length + binaryValue l := by
  rw [binaryValue, List.foldl_cons, show 2 * 0 + c.toNat = c.toNat from by omega,
    binaryValue_foldl_eq]

private theorem two_pow_le_binaryValue_of_head_true {w : List Bool} (hw : w.head? = some true) :
    2 ^ (w.length - 1) ≤ binaryValue w := by
  rcases w with _ | ⟨c, t⟩
  · simp at hw
  · simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    rw [binaryValue_cons, Bool.toNat_true, one_mul, List.length_cons, Nat.add_sub_cancel]
    exact Nat.le_add_right _ _

private theorem head_true_of_two_pow_le_binaryValue {w : List Bool} (hne : w ≠ [])
    (hle : 2 ^ (w.length - 1) ≤ binaryValue w) : w.head? = some true := by
  rcases w with _ | ⟨c, t⟩
  · exact absurd rfl hne
  · cases c
    · exfalso
      rw [binaryValue_cons, Bool.toNat_false, zero_mul, zero_add, List.length_cons,
        Nat.add_sub_cancel] at hle
      exact (Nat.not_lt_of_ge hle) (binaryValue_lt_two_pow t)
    · rfl

private theorem bitIndices_length_binaryValue (w : List Bool) :
    (binaryValue w).bitIndices.length = w.count true := by
  induction w using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton w c ih =>
    rw [binaryValue_snoc, List.count_append]
    cases c
    · simp only [Bool.toNat_false, Nat.add_zero, List.count_cons, List.count_nil]
      rw [Nat.bitIndices_two_mul, List.length_map, ih]
      change w.count true = w.count true + 0
      rfl
    · simp only [Bool.toNat_true, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte]
      rw [Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map, ih]

private theorem sum_two_pow_fin (n : ℕ) : ∑ i : Fin n, 2 ^ (i : ℕ) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.pow_succ']
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private theorem val_equivFin_not_add (n : ℕ) (x : BitString n) :
    (equivFin n (fun i => !x i) : ℕ) + (equivFin n x : ℕ) = 2 ^ n - 1 := by
  rw [val_equivFin_eq_sum, val_equivFin_eq_sum, ← Finset.sum_add_distrib, ← sum_two_pow_fin n]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

private theorem bitIndices_length_complement {n x : ℕ} (hx : x < 2 ^ n) :
    (2 ^ n - 1 - x).bitIndices.length = n - x.bitIndices.length := by
  have hcompl : 2 ^ n - 1 - x < 2 ^ n := by omega
  let bx : BitString n := (equivFin n).symm ⟨x, hx⟩
  have hval_x : (equivFin n bx : ℕ) = x := by simp [bx]
  have hnot := val_equivFin_not_add n bx
  rw [hval_x] at hnot
  have hbx_not : (equivFin n (fun i => !bx i) : ℕ) = 2 ^ n - 1 - x := by omega
  have hsymm : (equivFin n).symm ⟨2 ^ n - 1 - x, hcompl⟩ = fun i => !bx i := by
    apply (equivFin n).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext hbx_not.symm
  rw [← weight_equivFin_symm hcompl, hsymm, weight_not, Fintype.card_fin,
    weight_equivFin_symm hx]

private theorem bitIndices_length_two_pow_sub_one (b : ℕ) :
    (2 ^ b - 1).bitIndices.length = b := by
  have h := bitIndices_length_complement (n := b) (x := 0) (Nat.two_pow_pos b)
  simpa using h

private theorem wordCode_bounds {a b : ℕ} (_hb : 0 < b) {w : List Bool}
    (hct1 : 1 ≤ w.count true) (hct2 : w.count true ≤ a)
    (hcf : w.count false ≤ b - 1) :
    2 ^ (b + w.count true - 1) ≤ wordCode b w ∧ wordCode b w < 2 ^ (b + w.count true) ∧
      wordCode b w < 2 ^ (a + b) := by
  have hwlen : w.length ≤ b + w.count true - 1 := by
    have := count_false_add_count_true' w
    omega
  have hv_lt : binaryValue w < 2 ^ (b + w.count true - 1) :=
    (binaryValue_lt_two_pow w).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hwlen)
  have hpow : 2 ^ (b + w.count true) = 2 * 2 ^ (b + w.count true - 1) := by
    have hbi : 1 ≤ b + w.count true := by omega
    calc
      2 ^ (b + w.count true) = 2 ^ (b + w.count true - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (b + w.count true - 1) := by rw [Nat.pow_succ']
  have hle : 2 ^ (b + w.count true - 1) ≤ wordCode b w := by
    rw [wordCode]
    omega
  have hlt1 : wordCode b w < 2 ^ (b + w.count true) := by
    rw [wordCode]
    have hpos : 1 ≤ 2 ^ (b + w.count true) := Nat.one_le_two_pow
    omega
  have hlt2 : wordCode b w < 2 ^ (a + b) :=
    hlt1.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le (by omega))
  exact ⟨hle, hlt1, hlt2⟩

private theorem wordCode_valid {a b : ℕ} (hb : 0 < b) {w : List Bool}
    (hct1 : 1 ≤ w.count true) (hct2 : w.count true ≤ a)
    (hcf : w.count false ≤ b - 1) :
    ValidCode a b (wordCode b w) := by
  have hbounds := wordCode_bounds hb hct1 hct2 hcf
  have hv_lt : binaryValue w < 2 ^ (b + w.count true) :=
    (binaryValue_lt_two_pow w).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le
      (by have := count_false_add_count_true' w; omega))
  refine ⟨hbounds.2.2, ?_⟩
  rw [wordCode, bitIndices_length_complement hv_lt, bitIndices_length_binaryValue]
  omega

private theorem wordCode_injOn_shiftWords (a b : ℕ) (hb : 0 < b) :
    ∀ w₁ ∈ shiftWords a b [] 0 0, ∀ w₂ ∈ shiftWords a b [] 0 0,
      wordCode b w₁ = wordCode b w₂ → w₁ = w₂ := by
  intro w₁ hw₁ w₂ hw₂ heq
  obtain ⟨hne₁, hhd₁, hct₁, hcf₁⟩ := mem_shiftWords_root_iff.mp hw₁
  obtain ⟨hne₂, hhd₂, hct₂, hcf₂⟩ := mem_shiftWords_root_iff.mp hw₂
  have hc1 : 1 ≤ w₁.count true := by
    rcases w₁ with _ | ⟨c, t⟩
    · exact absurd rfl hne₁
    · simp only [List.head?_cons, Option.some.injEq] at hhd₁
      subst hhd₁
      rw [List.count_cons]
      change t.count true + 1 ≥ 1
      omega
  have hc2 : 1 ≤ w₂.count true := by
    rcases w₂ with _ | ⟨c, t⟩
    · exact absurd rfl hne₂
    · simp only [List.head?_cons, Option.some.injEq] at hhd₂
      subst hhd₂
      rw [List.count_cons]
      change t.count true + 1 ≥ 1
      omega
  have hb₁ := wordCode_bounds hb hc1 hct₁ hcf₁
  have hb₂ := wordCode_bounds hb hc2 hct₂ hcf₂
  have hi_eq : w₁.count true = w₂.count true := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (b + w₁.count true) ≤ 2 ^ (b + w₂.count true - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      omega
    · have hpow : 2 ^ (b + w₂.count true) ≤ 2 ^ (b + w₁.count true - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      omega
  have hv₁_lt : binaryValue w₁ < 2 ^ (b + w₂.count true) := by
    rw [← hi_eq]
    exact (binaryValue_lt_two_pow w₁).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le
      (by have := count_false_add_count_true' w₁; omega))
  have hv₂_lt : binaryValue w₂ < 2 ^ (b + w₂.count true) :=
    (binaryValue_lt_two_pow w₂).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le
      (by have := count_false_add_count_true' w₂; omega))
  have hv_eq : binaryValue w₁ = binaryValue w₂ := by
    rw [wordCode, wordCode, hi_eq] at heq
    have hpos : 1 ≤ 2 ^ (b + w₂.count true) := Nat.one_le_two_pow
    omega
  have hlen_eq : w₁.length = w₂.length := by
    have hl1 := two_pow_le_binaryValue_of_head_true hhd₁
    have hl2 := two_pow_le_binaryValue_of_head_true hhd₂
    have hu1 := binaryValue_lt_two_pow w₁
    have hu2 := binaryValue_lt_two_pow w₂
    by_contra hne_len
    rcases Nat.lt_or_gt_of_ne hne_len with hlt | hgt
    · have hpow : 2 ^ w₁.length ≤ 2 ^ (w₂.length - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      omega
    · have hpow : 2 ^ w₂.length ≤ 2 ^ (w₁.length - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      omega
  exact binaryValue_injective_of_length_eq hlen_eq hv_eq

/-! ### 3. Main soundness, non-duplication, completeness, and cardinality theorems -/

/-- Every integer produced by `shuffleCodes a b` is a valid `(a, b)`-bitmask (`main.tex:98-147`). -/
theorem validCode_of_mem_shuffleCodes {a b x : ℕ} (hb : 0 < b) (hx : x ∈ shuffleCodes a b) :
    ValidCode a b x := by
  rw [mem_shuffleCodes_cons_iff, shiftTrace_root_eq_map a b hb, List.mem_map] at hx
  rcases hx with rfl | ⟨w, hw, rfl⟩
  · refine ⟨?_, bitIndices_length_two_pow_sub_one b⟩
    have hpow : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_add_left b a)
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  · obtain ⟨hne, hhd, hct, hcf⟩ := mem_shiftWords_root_iff.mp hw
    have hc1 : 1 ≤ w.count true := by
      rcases w with _ | ⟨c, t⟩
      · exact absurd rfl hne
      · simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rw [List.count_cons]
        change t.count true + 1 ≥ 1
        omega
    exact wordCode_valid hb hc1 hct hcf

/-- `shuffleCodes a b` contains no duplicate integers (`main.tex:98, 147`). -/
theorem nodup_shuffleCodes (a b : ℕ) (hb : 0 < b) : (shuffleCodes a b).Nodup := by
  rw [nodup_shuffleCodes_cons_iff, shiftTrace_root_eq_map a b hb]
  refine ⟨?_, (nodup_shiftWords_root a b).map_on (wordCode_injOn_shiftWords a b hb)⟩
  rw [List.mem_map]
  rintro ⟨w, hw, heq⟩
  obtain ⟨hne, hhd, hct, hcf⟩ := mem_shiftWords_root_iff.mp hw
  have hc1 : 1 ≤ w.count true := by
    rcases w with _ | ⟨c, t⟩
    · exact absurd rfl hne
    · simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      rw [List.count_cons]
      change t.count true + 1 ≥ 1
      omega
  have hle := (wordCode_bounds hb hc1 hct hcf).1
  have hpow : 2 ^ b ≤ 2 ^ (b + w.count true - 1) :=
    Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  omega

private theorem eq_two_pow_sub_one_of_valid_lt {b x : ℕ} (hxb : x < 2 ^ b)
    (hcnt : x.bitIndices.length = b) : x = 2 ^ b - 1 := by
  let y : BitString b := (equivFin b).symm ⟨x, hxb⟩
  have hwt : weight y = b := by
    simpa [y, hcnt] using weight_equivFin_symm hxb
  have hsub : Finset.univ.filter (fun i : Fin b => y i = true) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact hwt.ge
  have hy_true : y = fun _ => true := by
    ext i
    have hi : i ∈ Finset.univ.filter (fun j : Fin b => y j = true) := by
      rw [hsub]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  have hzero : (equivFin b (fun _ => false) : ℕ) = 0 := val_equivFin_false b
  have hnot := val_equivFin_not_add b (fun _ => false)
  simp only [Bool.not_false, hzero, Nat.add_zero] at hnot
  have hval : (equivFin b y : ℕ) = x := by simp [y]
  rw [← hval, hy_true, hnot]

/-- Completeness of `shuffleCodes a b`: for `0 < b` (and any `a`), every valid `(a, b)`-bitmask
is emitted (`main.tex:25, 98-147, 296, 307`). -/
theorem mem_shuffleCodes_of_validCode {a b x : ℕ} (hb : 0 < b)
    (hx : ValidCode a b x) : x ∈ shuffleCodes a b := by
  rw [mem_shuffleCodes_cons_iff, shiftTrace_root_eq_map a b hb, List.mem_map]
  by_cases hxb : x < 2 ^ b
  · left
    exact eq_two_pow_sub_one_of_valid_lt hxb hx.2
  · right
    have hxpos : 0 < x := by
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    have hlog_lo : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hxpos.ne'
    have hlog_hi : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two x
    set s := Nat.log 2 x + 1
    have hbs : b < s := by
      by_contra hle
      have hpow : 2 ^ s ≤ 2 ^ b := Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_of_not_lt hle)
      omega
    have hsab : s ≤ a + b := by
      by_contra hgt
      have hpow : 2 ^ (a + b) ≤ 2 ^ (s - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      have hlo' : 2 ^ (s - 1) ≤ x := by
        rw [show s - 1 = Nat.log 2 x by omega]
        exact hlog_lo
      have := hx.1
      omega
    set i := s - b
    have hi_pos : 1 ≤ i := by omega
    have hi_le : i ≤ a := by omega
    have hbi : b + i = s := by omega
    set v := 2 ^ (b + i) - 1 - x
    have hv_lt : v < 2 ^ (b + i - 1) := by
      have hpow : 2 ^ (b + i) = 2 * 2 ^ (b + i - 1) := by
        calc
          2 ^ (b + i) = 2 ^ (b + i - 1 + 1) := by congr 1; omega
          _ = 2 * 2 ^ (b + i - 1) := by rw [Nat.pow_succ']
      have hle_x : 2 ^ (b + i - 1) ≤ x := by
        rw [show b + i - 1 = Nat.log 2 x by omega]
        exact hlog_lo
      have hpos_bi : 1 ≤ 2 ^ (b + i - 1) := Nat.one_le_two_pow
      omega
    have hv_bi : v < 2 ^ (b + i) :=
      hv_lt.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le (by omega))
    have hx_bi : x < 2 ^ (b + i) := by simpa [hbi] using hlog_hi
    have hv_cnt : v.bitIndices.length = i := by
      rw [show v = 2 ^ (b + i) - 1 - x from rfl, bitIndices_length_complement hx_bi, hx.2]
      omega
    have hv_pos : 0 < v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      rw [hvz, Nat.bitIndices_zero, List.length_nil] at hv_cnt
      omega
    have hv_lo : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 hv_pos.ne'
    have hv_hi : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two v
    set L := Nat.log 2 v + 1
    have hL_le : L ≤ b + i - 1 := by
      by_contra hgt
      have hpow : 2 ^ (b + i - 1) ≤ 2 ^ (L - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      have hv_lo' : 2 ^ (L - 1) ≤ v := by simpa [L] using hv_lo
      omega
    set w := binaryWord L v
    have hw_len : w.length = L := length_binaryWord hv_hi
    have hw_val : binaryValue w = v := binaryValue_binaryWord L v
    have hw_ne : w ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hw_len
      omega
    have hw_hd : w.head? = some true :=
      head_true_of_two_pow_le_binaryValue hw_ne (by
        rw [hw_val, hw_len]
        simpa [L] using hv_lo)
    have hw_ct : w.count true = i := by
      rw [← bitIndices_length_binaryValue, hw_val, hv_cnt]
    have hw_cf : w.count false ≤ b - 1 := by
      have := count_false_add_count_true' w
      omega
    refine ⟨w, mem_shiftWords_root_iff.mpr ⟨hw_ne, hw_hd, by omega, hw_cf⟩, ?_⟩
    rw [wordCode, hw_ct, hw_val]
    omega

/-- Exact characterization of the output of `shuffleCodes a b` for `0 < b`
(`main.tex:25, 98-147, 296, 307`). -/
theorem mem_shuffleCodes_iff {a b x : ℕ} (hb : 0 < b) :
    x ∈ shuffleCodes a b ↔ ValidCode a b x :=
  ⟨validCode_of_mem_shuffleCodes hb, mem_shuffleCodes_of_validCode hb⟩

/-! ### 4. Cardinality, `BitString` / `ShuffleMask` / interleaving bridges, depth, and symmetry -/

private theorem validCode_toFinset_eq_image (a b : ℕ) (hb : 0 < b) :
    (shuffleCodes a b).toFinset =
      (weightLayer (a + b) b).image (fun x => (equivFin (a + b) x : ℕ)) := by
  ext n
  rw [List.mem_toFinset, mem_shuffleCodes_iff hb, Finset.mem_image]
  constructor
  · intro hn
    refine ⟨(equivFin (a + b)).symm ⟨n, hn.1⟩, ?_, by simp⟩
    rw [mem_weightLayer, weight_equivFin_symm hn.1]
    exact hn.2
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(equivFin (a + b) x).isLt, ?_⟩
    have hwt := weight_equivFin_symm (equivFin (a + b) x).isLt
    simpa [Fin.eta, Equiv.symm_apply_apply, mem_weightLayer.mp hx] using hwt.symm

/-- Exact output length and complexity bound (`main.tex:38, 251`): `shuffleCodes a b` emits
`(a + b).choose b = shuffleCount a b` distinct permutations. -/
theorem length_shuffleCodes {a b : ℕ} (hb : 0 < b) :
    (shuffleCodes a b).length = shuffleCount a b := by
  rw [← List.toFinset_card_of_nodup (nodup_shuffleCodes a b hb),
    validCode_toFinset_eq_image a b hb, Finset.card_image_of_injective]
  · rw [card_weightLayer, shuffleCount_eq_choose_right]
  · intro x y h
    exact (equivFin (a + b)).injective (Fin.ext h)

/-- `BitString (a + b)` list obtained by decoding `shuffleCodes a b` via `Cslib.BitString.equivFin`.
-/
@[expose] def shuffleBitStrings (a b : ℕ) : List (BitString (a + b)) :=
  (shuffleCodes a b).map fun n =>
    (equivFin (a + b)).symm ⟨n % 2 ^ (a + b), Nat.mod_lt n (Nat.two_pow_pos _)⟩

/-- Every bitstring emitted by `shuffleBitStrings a b` lies in `weightLayer (a + b) b`
(`main.tex:98-147`). -/
theorem mem_weightLayer_of_mem_shuffleBitStrings {a b : ℕ} (hb : 0 < b)
    {x : BitString (a + b)} (hx : x ∈ shuffleBitStrings a b) :
    x ∈ weightLayer (a + b) b := by
  rw [shuffleBitStrings, List.mem_map] at hx
  rcases hx with ⟨n, hn, rfl⟩
  have hval := validCode_of_mem_shuffleCodes hb hn
  rw [mem_weightLayer, weight_equivFin_symm]
  simpa [Nat.mod_eq_of_lt hval.1] using hval.2

/-- `shuffleBitStrings a b` has no duplicates (`main.tex:98, 147`). -/
theorem nodup_shuffleBitStrings (a b : ℕ) (hb : 0 < b) : (shuffleBitStrings a b).Nodup := by
  rw [shuffleBitStrings]
  refine (nodup_shuffleCodes a b hb).map_on fun n hn m hm heq => ?_
  have hn_lt := (validCode_of_mem_shuffleCodes hb hn).1
  have hm_lt := (validCode_of_mem_shuffleCodes hb hm).1
  have hfin := congrArg (fun x => (equivFin (a + b) x : ℕ)) heq
  simpa [Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt hm_lt] using hfin

/-- `shuffleBitStrings a b` enumerates `Cslib.BitString.weightLayer (a + b) b` exactly when
`0 < b`. -/
theorem mem_shuffleBitStrings_iff {a b : ℕ} (hb : 0 < b) {x : BitString (a + b)} :
    x ∈ shuffleBitStrings a b ↔ x ∈ weightLayer (a + b) b := by
  constructor
  · exact mem_weightLayer_of_mem_shuffleBitStrings hb
  · intro hx
    rw [shuffleBitStrings, List.mem_map]
    refine ⟨(equivFin (a + b) x : ℕ),
      (mem_shuffleCodes_iff hb).mpr ⟨(equivFin (a + b) x).isLt, ?_⟩, ?_⟩
    · have hwt := weight_equivFin_symm (equivFin (a + b) x).isLt
      simpa [Fin.eta, Equiv.symm_apply_apply, mem_weightLayer.mp hx] using hwt.symm
    · simp [Nat.mod_eq_of_lt (equivFin (a + b) x).isLt]

/-- `shuffleBitStrings a b` has length `shuffleCount a b` (`= (a + b).choose b`). -/
theorem length_shuffleBitStrings {a b : ℕ} (hb : 0 < b) :
    (shuffleBitStrings a b).length = shuffleCount a b := by
  rw [shuffleBitStrings, List.length_map, length_shuffleCodes hb]

/-- List of `TauCeti.TypeAHeckeAlgebra.ShuffleMask b a` produced by `shuffleCodes a b`. -/
@[expose] def shuffleMasks (a b : ℕ) : List (ShuffleMask b a) :=
  (shuffleCodes a b).filterMap fun n =>
    if hn : ValidCode a b n then some (validCodeEquivShuffleMask a b ⟨n, hn⟩) else none

private theorem nodup_filterMap_dite {α β : Type*} (P : α → Prop) [DecidablePred P]
    (f : Subtype P → β) (hf : Function.Injective f) {l : List α} (hl : l.Nodup) :
    (l.filterMap fun x => if hx : P x then some (f ⟨x, hx⟩) else none).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.filterMap_cons]
    split_ifs with hx
    · rw [List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      rw [List.mem_filterMap]
      rintro ⟨y, hy, hfy⟩
      split_ifs at hfy with hyP
      · rw [Option.some.injEq] at hfy
        have hsub : (⟨y, hyP⟩ : Subtype P) = ⟨x, hx⟩ := hf hfy
        have hyx : y = x := congrArg Subtype.val hsub
        subst hyx
        exact hl.1 hy
    · exact ih hl.2

private theorem length_filterMap_dite {α β : Type*} (P : α → Prop) [DecidablePred P]
    (f : Subtype P → β) {l : List α} (hl : ∀ x ∈ l, P x) :
    (l.filterMap fun x => if hx : P x then some (f ⟨x, hx⟩) else none).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : P x := hl x List.mem_cons_self
    have hl' : ∀ y ∈ l, P y := fun y hy => hl y (List.mem_cons_of_mem x hy)
    rw [List.filterMap_cons]
    simp only [hx, ↓reduceDIte, List.length_cons, ih hl']

/-- `shuffleMasks a b` contains no duplicates (`main.tex:98, 147`). -/
theorem nodup_shuffleMasks (a b : ℕ) (hb : 0 < b) : (shuffleMasks a b).Nodup :=
  nodup_filterMap_dite (ValidCode a b) (validCodeEquivShuffleMask a b)
    (validCodeEquivShuffleMask a b).injective (nodup_shuffleCodes a b hb)

/-- Every `TauCeti.TypeAHeckeAlgebra.ShuffleMask b a` appears in `shuffleMasks a b` when
`0 < b`. -/
theorem mem_shuffleMasks {a b : ℕ} (hb : 0 < b) (S : ShuffleMask b a) :
    S ∈ shuffleMasks a b := by
  rw [shuffleMasks, List.mem_filterMap]
  let p := (validCodeEquivShuffleMask a b).symm S
  refine ⟨p.1, (mem_shuffleCodes_iff hb).mpr p.2, ?_⟩
  simp [p, p.2]

/-- `shuffleMasks a b` has length `shuffleCount a b`. -/
theorem length_shuffleMasks {a b : ℕ} (hb : 0 < b) :
    (shuffleMasks a b).length = shuffleCount a b := by
  rw [shuffleMasks, length_filterMap_dite (ValidCode a b) (validCodeEquivShuffleMask a b)
    (fun _ hx => validCode_of_mem_shuffleCodes hb hx), length_shuffleCodes hb]

/-- List of interleavings of `u : List α` and `v : List β` generated via `shuffleBitStrings`. -/
@[expose] def shuffleInterleavings {α β : Type*} (u : List α) (v : List β) :
    List (List (α ⊕ β)) :=
  (shuffleBitStrings u.length v.length).map fun x => interleaveByBits (List.ofFn x) u v

private theorem interleaveByBits_inj_of_weight {α β : Type*} (u : List α) (v : List β)
    {x y : BitString (u.length + v.length)}
    (hx : x ∈ weightLayer (u.length + v.length) v.length)
    (hy : y ∈ weightLayer (u.length + v.length) v.length)
    (heq : interleaveByBits (List.ofFn x) u v = interleaveByBits (List.ofFn y) u v) :
    x = y := by
  have heq' : ((interleavingEquivWeightLayer u v).symm ⟨x, hx⟩).1 =
      ((interleavingEquivWeightLayer u v).symm ⟨y, hy⟩).1 := by
    simpa only [interleavingEquivWeightLayer_symm_apply] using heq
  exact congrArg Subtype.val ((interleavingEquivWeightLayer u v).symm.injective (Subtype.ext heq'))

/-- `shuffleInterleavings u v` contains no duplicate interleavings when `0 < v.length`. -/
theorem nodup_shuffleInterleavings {α β : Type*} (u : List α) (v : List β) (hv : 0 < v.length) :
    (shuffleInterleavings u v).Nodup := by
  rw [shuffleInterleavings]
  refine (nodup_shuffleBitStrings u.length v.length hv).map_on fun x hx y hy heq => ?_
  exact interleaveByBits_inj_of_weight u v
    (mem_weightLayer_of_mem_shuffleBitStrings hv hx)
    (mem_weightLayer_of_mem_shuffleBitStrings hv hy) heq

/-- When `0 < v.length`, `shuffleInterleavings u v` generates every interleaving of `u` and `v`
(`main.tex:36, 73, 98, 225`). -/
theorem mem_shuffleInterleavings_iff {α β : Type*} (u : List α) (v : List β)
    (hv : 0 < v.length) {w : List (α ⊕ β)} :
    w ∈ shuffleInterleavings u v ↔ IsInterleaving u v w := by
  rw [shuffleInterleavings, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem := mem_weightLayer_of_mem_shuffleBitStrings hv hx
    simpa only [interleavingEquivWeightLayer_symm_apply] using
      ((interleavingEquivWeightLayer u v).symm ⟨x, hmem⟩).2
  · intro hw
    let x := interleavingEquivWeightLayer u v ⟨w, hw⟩
    refine ⟨x.1, (mem_shuffleBitStrings_iff hv).mpr x.2, ?_⟩
    have hinv :
        ((interleavingEquivWeightLayer u v).symm (interleavingEquivWeightLayer u v ⟨w, hw⟩)).1 =
          w :=
      congrArg Subtype.val ((interleavingEquivWeightLayer u v).symm_apply_apply ⟨w, hw⟩)
    simpa only [interleavingEquivWeightLayer_symm_apply] using hinv

/-- `shuffleInterleavings u v` has length `shuffleCount u.length v.length`. -/
theorem length_shuffleInterleavings {α β : Type*} (u : List α) (v : List β)
    (hv : 0 < v.length) :
    (shuffleInterleavings u v).length = shuffleCount u.length v.length := by
  rw [shuffleInterleavings, List.length_map, length_shuffleBitStrings hv]

/-! ### 5. Recursion depth bound (`main.tex:253`) and complement swap symmetry (`fig:isomorphic`) -/

private theorem depth_le_of_mem_shift_and_subtractDepthTrace (a b : ℕ) (hb : 0 < b) :
    ∀ n p v i j sd, (a - i) + (b - 1 - j) = n →
      i ≤ a → j ≤ b - 1 → sd ≤ i + j + 1 →
      (∀ e ∈ shiftDepthTrace a b p v i j sd,
        e.edgeDepth ≤ a + b - 1 ∧ e.stackDepth ≤ a + b - 1) ∧
      (∀ e ∈ subtractDepthTrace a b p v i j sd,
        e.edgeDepth ≤ a + b - 1 ∧ e.stackDepth ≤ a + b - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v i j sd hlen hia hjb hsd
    constructor
    · intro e he
      by_cases hi : i < a
      · rw [shiftDepthTrace] at he
        simp only [hi, ↓reduceIte, List.mem_cons, List.mem_append] at he
        have hsub := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
          (p <<< 1) ((v <<< 1) + 1) (i + 1) j (sd + 1) rfl (by omega) hjb (by omega)).2
        have hsh := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
          (p <<< 1) ((v <<< 1) + 1) (i + 1) j sd rfl (by omega) hjb (by omega)).1
        rcases he with rfl | h | h
        · dsimp only
          exact ⟨by omega, by omega⟩
        · exact hsub e h
        · exact hsh e h
      · rw [shiftDepthTrace] at he
        simp only [hi, ↓reduceIte, List.not_mem_nil] at he
    · intro e he
      by_cases hj : j < b - 1
      · rw [subtractDepthTrace] at he
        simp only [hj, ↓reduceIte, List.mem_cons, List.mem_append] at he
        have hsh := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
          (p - v) (v <<< 1) i (j + 1) (sd + 1) rfl hia (by omega) (by omega)).1
        have hsub := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
          (p - v) (v <<< 1) i (j + 1) sd rfl hia (by omega) (by omega)).2
        rcases he with rfl | h | h
        · dsimp only
          exact ⟨by omega, by omega⟩
        · exact hsh e h
        · exact hsub e h
      · rw [subtractDepthTrace] at he
        simp only [hj, ↓reduceIte, List.not_mem_nil] at he

/-- Every node in `shuffleDepthTrace a b` has both tree-edge depth and mutual-recursion stack
nesting depth at most `a + b - 1` when `0 < b` (`main.tex:253`). -/
theorem depth_le_of_mem_shuffleDepthTrace {a b : ℕ} (hb : 0 < b) {e : TraceEntry}
    (he : e ∈ shuffleDepthTrace a b) :
    e.edgeDepth ≤ a + b - 1 ∧ e.stackDepth ≤ a + b - 1 := by
  rw [mem_shuffleDepthTrace_cons_iff] at he
  rcases he with rfl | h
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact (depth_le_of_mem_shift_and_subtractDepthTrace a b hb _ (2 ^ b - 1) 0 0 0 1 rfl
      (Nat.zero_le _) (Nat.zero_le _) (by omega)).1 e h

private theorem exists_edgeDepth_eq_of_shift_and_subtract (a b : ℕ) (hb : 0 < b) :
    ∀ n p v i j sd, (a - i) + (b - 1 - j) = n →
      i ≤ a → j ≤ b - 1 →
      (i < a → ∃ e ∈ shiftDepthTrace a b p v i j sd, e.edgeDepth = a + b - 1) ∧
      (j < b - 1 → ∃ e ∈ subtractDepthTrace a b p v i j sd, e.edgeDepth = a + b - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v i j sd hlen hia hjb
    constructor
    · intro hi
      rw [shiftDepthTrace]
      simp only [hi, ↓reduceIte]
      by_cases hi1 : i + 1 < a
      · obtain ⟨e, he, hed⟩ := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
          (p <<< 1) ((v <<< 1) + 1) (i + 1) j sd rfl (by omega) hjb).1 hi1
        exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), hed⟩
      · by_cases hj : j < b - 1
        · obtain ⟨e, he, hed⟩ := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
            (p <<< 1) ((v <<< 1) + 1) (i + 1) j (sd + 1) rfl (by omega) hjb).2 hj
          exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ he), hed⟩
        · refine ⟨⟨p <<< 1, i + 1 + j, sd⟩, List.mem_cons_self, ?_⟩
          dsimp only
          omega
    · intro hj
      rw [subtractDepthTrace]
      simp only [hj, ↓reduceIte]
      by_cases hj1 : j + 1 < b - 1
      · obtain ⟨e, he, hed⟩ := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
          (p - v) (v <<< 1) i (j + 1) sd rfl hia (by omega)).2 hj1
        exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), hed⟩
      · by_cases hi : i < a
        · obtain ⟨e, he, hed⟩ := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
            (p - v) (v <<< 1) i (j + 1) (sd + 1) rfl hia (by omega)).1 hi
          exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ he), hed⟩
        · refine ⟨⟨p - v, i + (j + 1), sd⟩, List.mem_cons_self, ?_⟩
          dsimp only
          omega

/-- For `0 < a` and `0 < b`, the maximum tree-edge depth `a + b - 1` is attained (`main.tex:253`).
-/
theorem exists_edgeDepth_eq_of_mem_shuffleDepthTrace {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ e ∈ shuffleDepthTrace a b, e.edgeDepth = a + b - 1 := by
  obtain ⟨e, he, hed⟩ := (exists_edgeDepth_eq_of_shift_and_subtract a b hb _
    (2 ^ b - 1) 0 0 0 1 rfl (Nat.zero_le _) (Nat.zero_le _)).1 ha
  exact ⟨e, List.mem_cons_of_mem _ he, hed⟩

private theorem xor_two_pow_sub_one_eq_sub {n x : ℕ} (hx : x < 2 ^ n) :
    x ^^^ (2 ^ n - 1) = 2 ^ n - 1 - x := by
  let bx : BitString n := (equivFin n).symm ⟨x, hx⟩
  let ones : BitString n := fun _ => true
  have hsum : bx + ones = fun i => !bx i := by
    ext i
    rw [Pi.add_apply]
    cases bx i <;> rfl
  have hval_bx : (equivFin n bx : ℕ) = x := by simp [bx]
  have hval_ones : (equivFin n ones : ℕ) = 2 ^ n - 1 := by
    have hnot := val_equivFin_not_add n (fun _ => false)
    have hzero : (equivFin n (fun _ => false) : ℕ) = 0 := val_equivFin_false n
    simpa [ones, hzero] using hnot
  have hadd := val_equivFin_add bx ones
  rw [hval_bx, hval_ones, hsum] at hadd
  have hnot := val_equivFin_not_add n bx
  rw [hval_bx] at hnot
  omega

private theorem validCode_xor_iff {a b x : ℕ} (hx : x < 2 ^ (a + b)) :
    ValidCode b a (x ^^^ (2 ^ (a + b) - 1)) ↔ ValidCode a b x := by
  rw [validCode_iff, validCode_iff, xor_two_pow_sub_one_eq_sub hx,
    bitIndices_length_complement hx]
  constructor
  · rintro ⟨_, hcnt⟩
    refine ⟨hx, ?_⟩
    have hle : x.bitIndices.length ≤ a + b := by
      simpa [weight_equivFin_symm hx] using weight_le_length ((equivFin (a + b)).symm ⟨x, hx⟩)
    omega
  · rintro ⟨_, hcnt⟩
    refine ⟨?_, by omega⟩
    have hpow : 2 ^ (b + a) = 2 ^ (a + b) := by rw [Nat.add_comm]
    omega

/-- Complement swap isomorphism (`fig:isomorphic`, `main.tex:206-221`): XORing every output of
`shuffleCodes a b` with the `(a + b)`-bit mask `2 ^ (a + b) - 1` produces a permutation of
`shuffleCodes b a`. -/
theorem shuffleCodes_xor_perm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((shuffleCodes a b).map (· ^^^ (2 ^ (a + b) - 1))).Perm (shuffleCodes b a) := by
  have hnd1 : ((shuffleCodes a b).map (· ^^^ (2 ^ (a + b) - 1))).Nodup := by
    refine (nodup_shuffleCodes a b hb).map_on fun x _ y _ hxy => ?_
    have hxor := congrArg (· ^^^ (2 ^ (a + b) - 1)) hxy
    simpa [Nat.xor_assoc] using hxor
  have hnd2 : (shuffleCodes b a).Nodup := nodup_shuffleCodes b a ha
  have hmem : ∀ z, z ∈ (shuffleCodes a b).map (· ^^^ (2 ^ (a + b) - 1)) ↔ z ∈ shuffleCodes b a := by
    intro z
    rw [List.mem_map, mem_shuffleCodes_iff ha]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxval := (mem_shuffleCodes_iff hb).mp hx
      exact (validCode_xor_iff hxval.1).mpr hxval
    · intro hz
      have hz_lt : z < 2 ^ (a + b) := by
        simpa [Nat.add_comm] using hz.1
      refine ⟨z ^^^ (2 ^ (a + b) - 1), ?_, by simp [Nat.xor_assoc]⟩
      rw [mem_shuffleCodes_iff hb]
      have hz_ba : ValidCode b a ((z ^^^ (2 ^ (a + b) - 1)) ^^^ (2 ^ (a + b) - 1)) := by
        simpa [Nat.xor_assoc] using hz
      exact (validCode_xor_iff (by
        rw [xor_two_pow_sub_one_eq_sub hz_lt]
        omega)).mp hz_ba
  rw [List.perm_iff_count]
  intro z
  by_cases hz : z ∈ shuffleCodes b a
  · rw [List.count_eq_one_of_mem hnd1 ((hmem z).mpr hz), List.count_eq_one_of_mem hnd2 hz]
  · rw [List.count_eq_zero.mpr (mt (hmem z).mp hz), List.count_eq_zero.mpr hz]

/-- Sorted complement swap identity (`main.tex:206`): sorting `(shuffleCodes a b).map (· ^^^ mask)`
and sorting `shuffleCodes b a` produce the exact same list for all `0 < a` and `0 < b`. -/
theorem shuffleCodes_xor_mergeSort_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((shuffleCodes a b).map (· ^^^ (2 ^ (a + b) - 1))).mergeSort (· ≤ ·) =
      (shuffleCodes b a).mergeSort (· ≤ ·) := by
  have hp1 : List.Pairwise (· ≤ ·)
      (((shuffleCodes a b).map (· ^^^ (2 ^ (a + b) - 1))).mergeSort (· ≤ ·)) := by
    simpa [decide_eq_true_eq] using
      List.pairwise_mergeSort' (r := (· ≤ ·)) ((shuffleCodes a b).map (· ^^^ (2 ^ (a + b) - 1)))
  have hp2 : List.Pairwise (· ≤ ·) ((shuffleCodes b a).mergeSort (· ≤ ·)) := by
    simpa [decide_eq_true_eq] using List.pairwise_mergeSort' (r := (· ≤ ·)) (shuffleCodes b a)
  have hperm : (((shuffleCodes a b).map (· ^^^ (2 ^ (a + b) - 1))).mergeSort (· ≤ ·)).Perm
      ((shuffleCodes b a).mergeSort (· ≤ ·)) :=
    (List.mergeSort_perm _ _).trans
      ((shuffleCodes_xor_perm ha hb).trans (List.mergeSort_perm _ _).symm)
  exact List.Perm.eq_of_pairwise' hp1 hp2 hperm

/-! ### 6. Non-degenerate joint witnesses (`docs/CHECKLIST.md`) -/

/-- Non-vacuity witness on the paper's Tic-Tac-Toe parameters `a = 4`, `b = 5`: `0 < 4`, `0 < 5`,
and `31` is emitted as a valid `(4, 5)`-bitmask. -/
theorem nonvacuity_ticTacToe_parameters :
    0 < 4 ∧ 0 < 5 ∧ ValidCode 4 5 31 ∧ 31 ∈ shuffleCodes 4 5 := by
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by decide⟩, ?_⟩
  exact two_pow_sub_one_mem_shuffleCodes 4 5

/-- Non-vacuity witness for two-list interleaving enumeration on nontrivial lists. -/
theorem nonvacuity_interleaving :
    0 < ([1, 2] : List ℕ).length ∧ 0 < ([true, false, true] : List Bool).length ∧
      ∃ w, w ∈ shuffleInterleavings ([1, 2] : List ℕ) ([true, false, true] : List Bool) ∧
        IsInterleaving ([1, 2] : List ℕ) ([true, false, true] : List Bool) w := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hmem :
      [Sum.inr true, Sum.inr false, Sum.inr true, Sum.inl 1, Sum.inl 2] ∈
        shuffleInterleavings ([1, 2] : List ℕ) ([true, false, true] : List Bool) := by
    rw [mem_shuffleInterleavings_iff ([1, 2] : List ℕ) ([true, false, true] : List Bool)
      (by norm_num)]
    exact ⟨rfl, rfl⟩
  exact ⟨_, hmem, ⟨rfl, rfl⟩⟩

end Papers.arxiv_1401_1450
