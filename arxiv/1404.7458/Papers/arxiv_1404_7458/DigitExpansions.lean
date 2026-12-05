module
/- Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Daniel Krenn, Sara Kropf,
  "Automata in SageMath---Combinatorics meets Theoretical Computer Science", arXiv:1404.7458v4,
  https://arxiv.org/abs/1404.7458v4, DOI: https://doi.org/10.46298/dmtcs.1352. Original paper
  copyright (c) 2016 the authors, licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
  mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
  original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Digit Expansions, Hamming Weight, and the Non-Adjacent Form

This module formalizes the foundational digit-expansion definitions, Prelude examples
(Section 0.1), and classical Non-Adjacent Form (NAF) existence and uniqueness theory
(Section 2, Reitwiesner 1960) of Heuberger, Krenn, and Kropf (`arXiv:1404.7458v4`).

Following the convention of finite-state machines in the paper (Section 2), digit words
are represented least-significant-digit first (`[d₀, d₁, ..., d_{m-1}]` evaluates to
`∑ i, dᵢ · 2ⁱ`).

## Main declarations

* `BitDigit`, `SignedBit`, `ExtendedBit`: concrete finite digit alphabets `{0, 1}`,
  `{-1, 0, 1}`, and `{-2, -1, 0, 1, 2}` used throughout Sections 0–4.
* `evalBase2`, `evalShiftedBase2`, `hammingWeightInt`: LSB-first base-2 integer and
  dyadic-rational evaluations and Hamming weight.
* `prelude_decimal_identity`, `prelude_mul_9999`, `evalBitDigits_binary14`,
  `evalSignedBits_naf14`, `not_exists_signedBits_weight_le_one_eq_fourteen`: Prelude identities,
  Equations (1)–(2), and proof that `14` cannot be represented over `{-1, 0, 1}` with at most
  one nonzero digit.
* `IsNonAdjacentInt`, `IsNAFWord`, `IsCanonicalNAF`: non-adjacent form predicates.
* `intToCanonicalNAF`, `existsUnique_canonicalNAF`: constructive NAF algorithm and
  Reitwiesner's existence and uniqueness theorem for all integers `n : ℤ`.
-/

@[expose] public section

namespace Papers.arxiv_1404_7458

open scoped BigOperators

/-! ### Finite digit alphabets -/

/-- Standard binary digit alphabet `{0, 1}`. -/
inductive BitDigit : Type
  | zero : BitDigit
  | one : BitDigit
  deriving DecidableEq, Repr, Inhabited

instance : Fintype BitDigit where
  elems := {.zero, .one}
  complete x := by
    cases x
    · simp
    · simp

/-- Integer value of a standard binary digit (`0` or `1`). -/
def BitDigit.toInt : BitDigit → ℤ
  | .zero => 0
  | .one => 1

/-- Natural-number weight of a standard binary digit (`0` or `1`). -/
def BitDigit.valNat : BitDigit → ℕ
  | .zero => 0
  | .one => 1

@[simp]
theorem BitDigit.toInt_zero : BitDigit.zero.toInt = 0 := rfl

@[simp]
theorem BitDigit.toInt_one : BitDigit.one.toInt = 1 := rfl

@[simp]
theorem BitDigit.valNat_zero : BitDigit.zero.valNat = 0 := rfl

@[simp]
theorem BitDigit.valNat_one : BitDigit.one.valNat = 1 := rfl

@[simp]
theorem BitDigit.card : Fintype.card BitDigit = 2 := rfl

/-- Signed binary digit alphabet `{-1, 0, 1}` used for the classical non-adjacent form. -/
inductive SignedBit : Type
  | negOne : SignedBit
  | zero : SignedBit
  | posOne : SignedBit
  deriving DecidableEq, Repr, Inhabited

instance : Fintype SignedBit where
  elems := {.negOne, .zero, .posOne}
  complete x := by
    cases x
    · simp
    · simp
    · simp

/-- Integer value of a signed binary digit in `{-1, 0, 1}`. -/
def SignedBit.toInt : SignedBit → ℤ
  | .negOne => -1
  | .zero => 0
  | .posOne => 1

/-- Embeds a standard binary digit `{0, 1}` into `{-1, 0, 1}`. -/
def SignedBit.ofBitDigit : BitDigit → SignedBit
  | .zero => .zero
  | .one => .posOne

/-- Negates a signed binary digit in `{-1, 0, 1}`. -/
def SignedBit.neg : SignedBit → SignedBit
  | .negOne => .posOne
  | .zero => .zero
  | .posOne => .negOne

/-- Absolute value of a signed binary digit as a `BitDigit` (`0` or `1`). -/
def SignedBit.absBit : SignedBit → BitDigit
  | .negOne => .one
  | .zero => .zero
  | .posOne => .one

@[simp]
theorem SignedBit.toInt_negOne : SignedBit.negOne.toInt = -1 := rfl

@[simp]
theorem SignedBit.toInt_zero : SignedBit.zero.toInt = 0 := rfl

@[simp]
theorem SignedBit.toInt_posOne : SignedBit.posOne.toInt = 1 := rfl

@[simp]
theorem SignedBit.toInt_ofBitDigit (b : BitDigit) :
    (SignedBit.ofBitDigit b).toInt = b.toInt := by
  cases b
  · rfl
  · rfl

@[simp]
theorem SignedBit.toInt_neg (d : SignedBit) : d.neg.toInt = -d.toInt := by
  cases d
  · rfl
  · rfl
  · rfl

@[simp]
theorem SignedBit.card : Fintype.card SignedBit = 3 := rfl

theorem SignedBit.toInt_eq_zero_iff (d : SignedBit) : d.toInt = 0 ↔ d = .zero := by
  cases d
  · decide
  · decide
  · decide

theorem SignedBit.abs_toInt_le_one (d : SignedBit) : |d.toInt| ≤ 1 := by
  cases d
  · norm_num
  · norm_num
  · norm_num

/-- Extended signed digit alphabet `{-2, -1, 0, 1, 2}` for the `3/2`–`1/2`-NAF (Section 4). -/
inductive ExtendedBit : Type
  | negTwo : ExtendedBit
  | negOne : ExtendedBit
  | zero : ExtendedBit
  | posOne : ExtendedBit
  | posTwo : ExtendedBit
  deriving DecidableEq, Repr, Inhabited

instance : Fintype ExtendedBit where
  elems := {.negTwo, .negOne, .zero, .posOne, .posTwo}
  complete x := by
    cases x
    · simp
    · simp
    · simp
    · simp
    · simp

/-- Integer value of an extended digit in `{-2, -1, 0, 1, 2}`. -/
def ExtendedBit.toInt : ExtendedBit → ℤ
  | .negTwo => -2
  | .negOne => -1
  | .zero => 0
  | .posOne => 1
  | .posTwo => 2

/-- Indicator of whether an extended digit is nonzero (`0` for `0`, `1` otherwise). -/
def ExtendedBit.weightBit : ExtendedBit → BitDigit
  | .zero => .zero
  | .negTwo => .one
  | .negOne => .one
  | .posOne => .one
  | .posTwo => .one

/-- Componentwise difference `a - b` of two signed digits in `{-1, 0, 1}`, taking values in
`{-2, -1, 0, 1, 2}`. -/
def ExtendedBit.subSigned : SignedBit → SignedBit → ExtendedBit
  | .negOne, .posOne => .negTwo
  | .negOne, .zero => .negOne
  | .zero, .posOne => .negOne
  | .negOne, .negOne => .zero
  | .zero, .zero => .zero
  | .posOne, .posOne => .zero
  | .zero, .negOne => .posOne
  | .posOne, .zero => .posOne
  | .posOne, .negOne => .posTwo

@[simp]
theorem ExtendedBit.toInt_subSigned (a b : SignedBit) :
    (ExtendedBit.subSigned a b).toInt = a.toInt - b.toInt := by
  cases a
  · cases b
    · rfl
    · rfl
    · rfl
  · cases b
    · rfl
    · rfl
    · rfl
  · cases b
    · rfl
    · rfl
    · rfl

@[simp]
theorem ExtendedBit.card : Fintype.card ExtendedBit = 5 := rfl

theorem ExtendedBit.toInt_eq_zero_iff (d : ExtendedBit) : d.toInt = 0 ↔ d = .zero := by
  cases d
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ### Base-2 evaluation and Hamming weight -/

/-- Least-significant-digit-first base-2 integer evaluation of a list of integer digits. -/
def evalBase2 : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 2 * evalBase2 ds

@[simp]
theorem evalBase2_nil : evalBase2 [] = 0 := rfl

@[simp]
theorem evalBase2_cons (d : ℤ) (ds : List ℤ) :
    evalBase2 (d :: ds) = d + 2 * evalBase2 ds := rfl

theorem evalBase2_singleton (d : ℤ) : evalBase2 [d] = d := by
  simp [evalBase2]

theorem evalBase2_append (w₁ w₂ : List ℤ) :
    evalBase2 (w₁ ++ w₂) = evalBase2 w₁ + (2 : ℤ) ^ w₁.length * evalBase2 w₂ := by
  induction w₁ with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, evalBase2_cons, List.length_cons, pow_succ]
    rw [ih]
    ring

@[simp]
theorem evalBase2_replicate_zero (k : ℕ) : evalBase2 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

@[simp]
theorem evalBase2_append_replicate_zero (w : List ℤ) (k : ℕ) :
    evalBase2 (w ++ List.replicate k 0) = evalBase2 w := by
  rw [evalBase2_append, evalBase2_replicate_zero, mul_zero, add_zero]

theorem evalBase2_neg (w : List ℤ) : evalBase2 (w.map Neg.neg) = -evalBase2 w := by
  induction w with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, evalBase2_cons, ih]
    ring

/-- Positional summation formula `∑ i, w[i] * 2^i` for `evalBase2`. -/
theorem evalBase2_eq_sum_pow_two (w : List ℤ) :
    evalBase2 w = ∑ i : Fin w.length, w[i] * (2 : ℤ) ^ (i : ℕ) := by
  induction w with
  | nil => simp
  | cons d ds ih =>
    rw [evalBase2_cons, ih]
    change d + 2 * ∑ i : Fin ds.length, ds[i] * (2 : ℤ) ^ (i : ℕ) =
      ∑ i : Fin (ds.length + 1), (d :: ds)[i] * (2 : ℤ) ^ (i : ℕ)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, List.getElem_cons_zero, mul_one,
      Fin.val_succ, List.getElem_cons_succ, Finset.mul_sum, Fin.getElem_fin]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring

/-- Base-2 integer evaluation on `List BitDigit`. -/
def evalBitDigits (w : List BitDigit) : ℤ :=
  evalBase2 (w.map BitDigit.toInt)

/-- Base-2 integer evaluation on `List SignedBit`. -/
def evalSignedBits (w : List SignedBit) : ℤ :=
  evalBase2 (w.map SignedBit.toInt)

/-- Base-2 integer evaluation on `List ExtendedBit`. -/
def evalExtendedBits (w : List ExtendedBit) : ℤ :=
  evalBase2 (w.map ExtendedBit.toInt)

/-- Dyadic-rational base-2 evaluation starting at weight `2^(-shift)` (used with `shift = 1`
in Section 3.6 and `shift = 2` in Section 4.1–4.2). -/
def evalShiftedBase2 (shift : ℕ) (w : List ℤ) : ℚ :=
  (evalBase2 w : ℚ) / (2 : ℚ) ^ shift

theorem evalSignedBits_def (w : List SignedBit) :
    evalSignedBits w = evalBase2 (w.map SignedBit.toInt) := rfl

theorem evalExtendedBits_def (w : List ExtendedBit) :
    evalExtendedBits w = evalBase2 (w.map ExtendedBit.toInt) := rfl

theorem evalShiftedBase2_def (shift : ℕ) (w : List ℤ) :
    evalShiftedBase2 shift w = (evalBase2 w : ℚ) / (2 : ℚ) ^ shift := rfl

@[simp]
theorem evalBitDigits_nil : evalBitDigits [] = 0 := rfl

@[simp]
theorem evalBitDigits_cons (b : BitDigit) (bs : List BitDigit) :
    evalBitDigits (b :: bs) = b.toInt + 2 * evalBitDigits bs := rfl

theorem evalBitDigits_nonneg (w : List BitDigit) : 0 ≤ evalBitDigits w := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    rw [evalBitDigits_cons]
    have hb : 0 ≤ b.toInt := by
      cases b
      · norm_num
      · norm_num
    linarith

@[simp]
theorem evalSignedBits_nil : evalSignedBits [] = 0 := rfl

@[simp]
theorem evalSignedBits_cons (d : SignedBit) (ds : List SignedBit) :
    evalSignedBits (d :: ds) = d.toInt + 2 * evalSignedBits ds := rfl

@[simp]
theorem evalSignedBits_map_ofBitDigit (w : List BitDigit) :
    evalSignedBits (w.map SignedBit.ofBitDigit) = evalBitDigits w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [ih]

@[simp]
theorem evalExtendedBits_nil : evalExtendedBits [] = 0 := rfl

@[simp]
theorem evalExtendedBits_cons (d : ExtendedBit) (ds : List ExtendedBit) :
    evalExtendedBits (d :: ds) = d.toInt + 2 * evalExtendedBits ds := rfl

/-- Hamming weight (number of nonzero digits) of an integer digit word. -/
def hammingWeightInt (w : List ℤ) : ℕ :=
  w.countP (fun d => decide (d ≠ 0))

/-- Hamming weight of a binary word over `{0, 1}`. -/
def hammingWeightBits (w : List BitDigit) : ℕ :=
  hammingWeightInt (w.map BitDigit.toInt)

/-- Hamming weight of a signed-binary word over `{-1, 0, 1}`. -/
def hammingWeightSigned (w : List SignedBit) : ℕ :=
  hammingWeightInt (w.map SignedBit.toInt)

/-- Hamming weight of an extended signed-binary word over `{-2, -1, 0, 1, 2}`. -/
def hammingWeightExtended (w : List ExtendedBit) : ℕ :=
  hammingWeightInt (w.map ExtendedBit.toInt)

theorem hammingWeightExtended_def (w : List ExtendedBit) :
    hammingWeightExtended w = hammingWeightInt (w.map ExtendedBit.toInt) := rfl

@[simp]
theorem hammingWeightInt_nil : hammingWeightInt [] = 0 := rfl

theorem hammingWeightInt_cons (d : ℤ) (ds : List ℤ) :
    hammingWeightInt (d :: ds) = (if d = 0 then 0 else 1) + hammingWeightInt ds := by
  simp only [hammingWeightInt, List.countP_cons]
  by_cases hd : d = 0
  · subst hd
    simp
  · simp [hd, Nat.add_comm]

@[simp]
theorem hammingWeightInt_append (w₁ w₂ : List ℤ) :
    hammingWeightInt (w₁ ++ w₂) = hammingWeightInt w₁ + hammingWeightInt w₂ := by
  simp [hammingWeightInt, List.countP_append]

@[simp]
theorem hammingWeightInt_replicate_zero (k : ℕ) :
    hammingWeightInt (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, hammingWeightInt_cons, ih]

@[simp]
theorem hammingWeightSigned_nil : hammingWeightSigned [] = 0 := rfl

theorem hammingWeightSigned_cons (d : SignedBit) (ds : List SignedBit) :
    hammingWeightSigned (d :: ds) =
      (if d = .zero then 0 else 1) + hammingWeightSigned ds := by
  unfold hammingWeightSigned
  rw [List.map_cons, hammingWeightInt_cons]
  cases d
  · rfl
  · rfl
  · rfl

@[simp]
theorem hammingWeightSigned_append (w₁ w₂ : List SignedBit) :
    hammingWeightSigned (w₁ ++ w₂) = hammingWeightSigned w₁ + hammingWeightSigned w₂ := by
  simp [hammingWeightSigned]

theorem hammingWeightExtended_eq_sum_weightBit (w : List ExtendedBit) :
    hammingWeightExtended w = (w.map fun d => (ExtendedBit.weightBit d).valNat).sum := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
    unfold hammingWeightExtended at ih ⊢
    rw [List.map_cons, hammingWeightInt_cons, List.map_cons, List.sum_cons, ← ih]
    cases d
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-! ### Section 0.1: Prelude identities, Equations (1)–(2), and Riddle on `14` -/

/-- Opening decimal identity `9000 + 900 + 90 + 9 = 10000 - 1` (Section 0.1). -/
theorem prelude_decimal_identity : (9000 : ℤ) + 900 + 90 + 9 = 10000 - 1 := by
  norm_num

/-- Fast multiplication identity `9999 * n = 10000 * n - n` (Section 0.1). -/
theorem prelude_mul_9999 (n : ℤ) : 9999 * n = 10000 * n - n := by
  ring

/-- Standard binary expansion `[0, 1, 1, 1]` (LSB-first) of `14 = (1110)₂`. -/
def binary14 : List BitDigit :=
  [.zero, .one, .one, .one]

/-- Non-adjacent form `[0, -1, 0, 0, 1]` (LSB-first) of `14 = (1001̄0)₂` (Equations (1)–(2)). -/
def naf14 : List SignedBit :=
  [.zero, .negOne, .zero, .zero, .posOne]

/-- Alternative signed-binary expansion `[0, 1, -1, 0, 1]` of `14 = (101̄10)₂` that violates
non-adjacency (Section 2). -/
def nonNaf14 : List SignedBit :=
  [.zero, .posOne, .negOne, .zero, .posOne]

@[simp]
theorem evalBitDigits_binary14 : evalBitDigits binary14 = 14 := by
  decide

@[simp]
theorem hammingWeightBits_binary14 : hammingWeightBits binary14 = 3 := by
  decide

@[simp]
theorem evalSignedBits_naf14 : evalSignedBits naf14 = 14 := by
  decide

@[simp]
theorem hammingWeightSigned_naf14 : hammingWeightSigned naf14 = 2 := by
  decide

@[simp]
theorem evalSignedBits_nonNaf14 : evalSignedBits nonNaf14 = 14 := by
  decide

/-- Any signed-binary expansion of Hamming weight `0` evaluates to `0`. -/
theorem evalSignedBits_eq_zero_of_weight_eq_zero {w : List SignedBit}
    (hw : hammingWeightSigned w = 0) : evalSignedBits w = 0 := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
    rw [hammingWeightSigned_cons] at hw
    by_cases hd : d = .zero
    · subst hd
      simp only [↓reduceIte, zero_add] at hw
      simp only [evalSignedBits_cons, SignedBit.toInt_zero, zero_add, mul_eq_zero,
        OfNat.ofNat_ne_zero, false_or]
      exact ih hw
    · simp [hd] at hw

/-- Any signed-binary expansion of Hamming weight at most `1` evaluates either to `0` or to
`± 2^k` for some `k : ℕ`. -/
theorem evalSignedBits_of_weight_le_one {w : List SignedBit}
    (hw : hammingWeightSigned w ≤ 1) :
    evalSignedBits w = 0 ∨ ∃ k : ℕ, evalSignedBits w = (2 : ℤ) ^ k ∨
      evalSignedBits w = -((2 : ℤ) ^ k) := by
  induction w with
  | nil => exact Or.inl rfl
  | cons d ds ih =>
    rw [hammingWeightSigned_cons] at hw
    by_cases hd : d = .zero
    · subst hd
      simp only [↓reduceIte, zero_add] at hw
      rcases ih hw with h0 | ⟨k, hk | hk⟩
      · left
        simp [h0]
      · right
        refine ⟨k + 1, Or.inl ?_⟩
        rw [evalSignedBits_cons, SignedBit.toInt_zero, zero_add, hk, pow_succ]
        ring
      · right
        refine ⟨k + 1, Or.inr ?_⟩
        rw [evalSignedBits_cons, SignedBit.toInt_zero, zero_add, hk, pow_succ]
        ring
    · simp only [hd, ↓reduceIte] at hw
      have hds0 : hammingWeightSigned ds = 0 := by omega
      have heval0 : evalSignedBits ds = 0 := evalSignedBits_eq_zero_of_weight_eq_zero hds0
      right
      cases d
      · refine ⟨0, Or.inr ?_⟩
        simp [heval0]
      · contradiction
      · refine ⟨0, Or.inl ?_⟩
        simp [heval0]

/-- Prelude deduction (Section 0.1): `14` cannot be written in base `2` with digits
`{-1, 0, 1}` using at most one nonzero digit, so Hamming weight `2` is strictly optimal. -/
theorem not_exists_signedBits_weight_le_one_eq_fourteen :
    ¬ ∃ w : List SignedBit, hammingWeightSigned w ≤ 1 ∧ evalSignedBits w = 14 := by
  rintro ⟨w, hw, heval⟩
  rcases evalSignedBits_of_weight_le_one hw with h0 | ⟨k, hk | hk⟩
  · omega
  · rw [heval] at hk
    rcases k with _ | _ | _ | _ | k
    · norm_num at hk
    · norm_num at hk
    · norm_num at hk
    · norm_num at hk
    · have hpow : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ (k + 4) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      omega
  · rw [heval] at hk
    have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ k := pow_nonneg (by norm_num) k
    omega

/-! ### Section 2: Non-Adjacent Form and Reitwiesner's Existence and Uniqueness Theorem -/

/-- Non-adjacency condition on integer digit words: no two adjacent entries are both nonzero. -/
inductive IsNonAdjacentInt : List ℤ → Prop
  | nil : IsNonAdjacentInt []
  | singleton (d : ℤ) : IsNonAdjacentInt [d]
  | cons_cons {d₁ d₂ : ℤ} {ds : List ℤ}
      (hadj : d₁ = 0 ∨ d₂ = 0) (htail : IsNonAdjacentInt (d₂ :: ds)) :
      IsNonAdjacentInt (d₁ :: d₂ :: ds)

/-- A signed-binary word over `{-1, 0, 1}` is a Non-Adjacent Form (NAF) if no two adjacent
digits are both nonzero. -/
def IsNAFWord (w : List SignedBit) : Prop :=
  IsNonAdjacentInt (w.map SignedBit.toInt)

/-- Boolean decision procedure for `IsNAFWord`. -/
def isNAFWordBool : List SignedBit → Bool
  | [] => true
  | [_] => true
  | d₁ :: d₂ :: ds => (d₁ == .zero || d₂ == .zero) && isNAFWordBool (d₂ :: ds)

theorem isNAFWord_iff_bool (w : List SignedBit) :
    IsNAFWord w ↔ isNAFWordBool w = true := by
  unfold IsNAFWord
  induction w with
  | nil =>
    simp [isNAFWordBool, IsNonAdjacentInt.nil]
  | cons d₁ tail ih =>
    cases tail with
    | nil =>
      simp [isNAFWordBool, IsNonAdjacentInt.singleton]
    | cons d₂ ds =>
      simp only [List.map_cons, isNAFWordBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · intro h
        cases h with
        | cons_cons hadj htail =>
          refine ⟨?_, ih.mp htail⟩
          rcases hadj with h1 | h2
          · exact Or.inl ((SignedBit.toInt_eq_zero_iff d₁).mp h1)
          · exact Or.inr ((SignedBit.toInt_eq_zero_iff d₂).mp h2)
      · rintro ⟨hadj, htail⟩
        refine IsNonAdjacentInt.cons_cons ?_ (ih.mpr htail)
        rcases hadj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl

instance (w : List SignedBit) : Decidable (IsNAFWord w) :=
  decidable_of_iff (isNAFWordBool w = true) (isNAFWord_iff_bool w).symm

@[simp]
theorem isNAFWord_nil : IsNAFWord [] :=
  IsNonAdjacentInt.nil

@[simp]
theorem isNAFWord_singleton (d : SignedBit) : IsNAFWord [d] :=
  IsNonAdjacentInt.singleton d.toInt

theorem isNAFWord_cons_cons {d₁ d₂ : SignedBit} {ds : List SignedBit} :
    IsNAFWord (d₁ :: d₂ :: ds) ↔ (d₁ = .zero ∨ d₂ = .zero) ∧ IsNAFWord (d₂ :: ds) := by
  rw [isNAFWord_iff_bool, isNAFWord_iff_bool]
  simp [isNAFWordBool, Bool.and_eq_true, Bool.or_eq_true]

theorem isNAFWord_zero_cons {ds : List SignedBit} (h : IsNAFWord ds) :
    IsNAFWord (.zero :: ds) := by
  cases ds with
  | nil => exact isNAFWord_singleton .zero
  | cons d₂ rest => exact isNAFWord_cons_cons.mpr ⟨Or.inl rfl, h⟩

/-- Index-wise characterization of `IsNAFWord`: no two adjacent positions are both nonzero. -/
theorem isNAFWord_iff_forall_adj (w : List SignedBit) :
    IsNAFWord w ↔ ∀ (i : ℕ) (hi : i + 1 < w.length), w[i] = .zero ∨ w[i + 1] = .zero := by
  induction w with
  | nil => simp
  | cons d₁ tail ih =>
    cases tail with
    | nil =>
      simp only [isNAFWord_singleton, List.length_singleton, true_iff]
      intro i hi
      omega
    | cons d₂ ds =>
      rw [isNAFWord_cons_cons, ih]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => exact h0
        | succ j =>
          have hj : j + 1 < (d₂ :: ds).length := by
            simp only [List.length_cons] at hi ⊢
            omega
          exact hrest j hj
      · intro hall
        refine ⟨hall 0 (by simp), fun j hj => ?_⟩
        have hj' : (j + 1) + 1 < (d₁ :: d₂ :: ds).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        exact hall (j + 1) hj'

theorem isNAFWord_naf14 : IsNAFWord naf14 := by
  decide

theorem not_isNAFWord_nonNaf14 : ¬ IsNAFWord nonNaf14 := by
  decide

/-- Canonical NAF (no superfluous trailing zero at the most significant end). -/
def IsCanonicalNAF (w : List SignedBit) : Prop :=
  IsNAFWord w ∧ w.getLast? ≠ some .zero

instance (w : List SignedBit) : Decidable (IsCanonicalNAF w) :=
  instDecidableAnd

@[simp]
theorem isCanonicalNAF_nil : IsCanonicalNAF [] :=
  ⟨isNAFWord_nil, by simp⟩

theorem isCanonicalNAF_naf14 : IsCanonicalNAF naf14 := by
  decide

/-- Constructive Reitwiesner NAF expansion of any integer `n : ℤ`. -/
def intToCanonicalNAF (n : ℤ) : List SignedBit :=
  if hn : n = 0 then
    []
  else if heven : n % 2 = 0 then
    have hlt : (n / 2).natAbs < n.natAbs := by omega
    .zero :: intToCanonicalNAF (n / 2)
  else if hmod1 : n % 4 = 1 then
    have hlt : ((n - 1) / 2).natAbs < n.natAbs := by omega
    .posOne :: intToCanonicalNAF ((n - 1) / 2)
  else
    have hlt : ((n + 1) / 2).natAbs < n.natAbs := by omega
    .negOne :: intToCanonicalNAF ((n + 1) / 2)
termination_by n.natAbs

@[simp]
theorem intToCanonicalNAF_zero : intToCanonicalNAF 0 = [] := by
  rw [intToCanonicalNAF]
  simp

/-- For even `m`, `intToCanonicalNAF m` is either `[]` or begins with `.zero`. -/
theorem intToCanonicalNAF_head_of_even {m : ℤ} (hm : m % 2 = 0) :
    intToCanonicalNAF m = [] ∨ ∃ rest, intToCanonicalNAF m = .zero :: rest := by
  rw [intToCanonicalNAF]
  by_cases h0 : m = 0
  · subst h0
    exact Or.inl (by simp)
  · right
    exact ⟨intToCanonicalNAF (m / 2), by simp [h0, hm]⟩

/-- Evaluation correctness of `intToCanonicalNAF`. -/
theorem evalSignedBits_intToCanonicalNAF (n : ℤ) :
    evalSignedBits (intToCanonicalNAF n) = n := by
  induction n using WellFounded.induction (measure (fun x : ℤ => x.natAbs)).wf with
  | h n ih =>
    rw [intToCanonicalNAF]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp only [hn, ↓reduceDIte]
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceDIte, evalSignedBits_cons, SignedBit.toInt_zero, zero_add]
        have hlt : (n / 2).natAbs < n.natAbs := by omega
        rw [ih (n / 2) hlt]
        omega
      · simp only [heven, ↓reduceDIte]
        by_cases hmod1 : n % 4 = 1
        · simp only [hmod1, ↓reduceDIte, evalSignedBits_cons, SignedBit.toInt_posOne]
          have hlt : ((n - 1) / 2).natAbs < n.natAbs := by omega
          rw [ih ((n - 1) / 2) hlt]
          omega
        · simp only [hmod1, ↓reduceDIte, evalSignedBits_cons, SignedBit.toInt_negOne]
          have hlt : ((n + 1) / 2).natAbs < n.natAbs := by omega
          rw [ih ((n + 1) / 2) hlt]
          omega

/-- `intToCanonicalNAF n` is a canonical NAF for every integer `n`. -/
theorem isCanonicalNAF_intToCanonicalNAF (n : ℤ) :
    IsCanonicalNAF (intToCanonicalNAF n) := by
  induction n using WellFounded.induction (measure (fun x : ℤ => x.natAbs)).wf with
  | h n ih =>
    rw [intToCanonicalNAF]
    by_cases hn : n = 0
    · subst hn
      simp [isCanonicalNAF_nil]
    · simp only [hn, ↓reduceDIte]
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceDIte]
        have hlt : (n / 2).natAbs < n.natAbs := by omega
        have hsub := ih (n / 2) hlt
        refine ⟨isNAFWord_zero_cons hsub.1, ?_⟩
        have hne_nil : intToCanonicalNAF (n / 2) ≠ [] := by
          intro hnil
          have hev := evalSignedBits_intToCanonicalNAF (n / 2)
          rw [hnil, evalSignedBits_nil] at hev
          omega
        rw [List.getLast?_cons_of_ne_nil hne_nil]
        exact hsub.2
      · simp only [heven, ↓reduceDIte]
        by_cases hmod1 : n % 4 = 1
        · simp only [hmod1, ↓reduceDIte]
          have hlt : ((n - 1) / 2).natAbs < n.natAbs := by omega
          have hsub := ih ((n - 1) / 2) hlt
          have hm_even : ((n - 1) / 2) % 2 = 0 := by omega
          refine ⟨?_, ?_⟩
          · rcases intToCanonicalNAF_head_of_even hm_even with hnil | ⟨rest, hcons⟩
            · rw [hnil]
              exact isNAFWord_singleton .posOne
            · rw [hcons] at hsub ⊢
              exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, hsub.1⟩
          · by_cases hnil : intToCanonicalNAF ((n - 1) / 2) = []
            · simp [hnil]
            · rw [List.getLast?_cons_of_ne_nil hnil]
              exact hsub.2
        · simp only [hmod1, ↓reduceDIte]
          have hlt : ((n + 1) / 2).natAbs < n.natAbs := by omega
          have hsub := ih ((n + 1) / 2) hlt
          have hm_even : ((n + 1) / 2) % 2 = 0 := by omega
          refine ⟨?_, ?_⟩
          · rcases intToCanonicalNAF_head_of_even hm_even with hnil | ⟨rest, hcons⟩
            · rw [hnil]
              exact isNAFWord_singleton .negOne
            · rw [hcons] at hsub ⊢
              exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, hsub.1⟩
          · by_cases hnil : intToCanonicalNAF ((n + 1) / 2) = []
            · simp [hnil]
            · rw [List.getLast?_cons_of_ne_nil hnil]
              exact hsub.2

/-- A canonical NAF evaluates to `0` if and only if it is the empty word `[]`. -/
theorem canonicalNAF_eq_nil_of_eval_zero {w : List SignedBit}
    (hcan : IsCanonicalNAF w) (heval : evalSignedBits w = 0) : w = [] := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
    exfalso
    cases d with
    | negOne =>
      simp only [evalSignedBits_cons, SignedBit.toInt_negOne] at heval
      omega
    | posOne =>
      simp only [evalSignedBits_cons, SignedBit.toInt_posOne] at heval
      omega
    | zero =>
      simp only [evalSignedBits_cons, SignedBit.toInt_zero, zero_add] at heval
      have hds0 : evalSignedBits ds = 0 := by omega
      cases ds with
      | nil =>
        exact hcan.2 (by simp)
      | cons d₂ rest =>
        have hcan_ds : IsCanonicalNAF (d₂ :: rest) := by
          refine ⟨(isNAFWord_cons_cons.mp hcan.1).2, ?_⟩
          have hlast := hcan.2
          rwa [List.getLast?_cons_cons] at hlast
        exact List.cons_ne_nil d₂ rest (ih hcan_ds hds0)

/-- In any NAF word whose first digit is nonzero, the tail evaluates to an even integer. -/
theorem evalSignedBits_tail_even_of_isNAFWord {d : SignedBit} {ds : List SignedBit}
    (hnaf : IsNAFWord (d :: ds)) (hd : d ≠ .zero) :
    evalSignedBits ds % 2 = 0 := by
  cases ds with
  | nil => simp
  | cons d₂ rest =>
    have hadj := (isNAFWord_cons_cons.mp hnaf).1
    rcases hadj with rfl | rfl
    · contradiction
    · simp only [evalSignedBits_cons, SignedBit.toInt_zero, zero_add]
      omega

/-- Uniqueness of canonical NAF: two canonical NAFs with the same integer value are equal. -/
theorem canonicalNAF_unique {w₁ w₂ : List SignedBit}
    (h₁ : IsCanonicalNAF w₁) (h₂ : IsCanonicalNAF w₂)
    (heq : evalSignedBits w₁ = evalSignedBits w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    exact (canonicalNAF_eq_nil_of_eval_zero h₂ heq.symm).symm
  | cons d₁ ds₁ ih =>
    cases w₂ with
    | nil =>
      exact canonicalNAF_eq_nil_of_eval_zero h₁ heq
    | cons d₂ ds₂ =>
      have hd_eq : d₁ = d₂ := by
        by_cases hz₁ : d₁ = .zero
        · subst hz₁
          cases d₂ with
          | zero => rfl
          | negOne =>
            simp only [evalSignedBits_cons, SignedBit.toInt_zero,
              SignedBit.toInt_negOne] at heq
            omega
          | posOne =>
            simp only [evalSignedBits_cons, SignedBit.toInt_zero,
              SignedBit.toInt_posOne] at heq
            omega
        · have hev₁ := evalSignedBits_tail_even_of_isNAFWord h₁.1 hz₁
          by_cases hz₂ : d₂ = .zero
          · subst hz₂
            cases d₁ with
            | zero => contradiction
            | negOne =>
              simp only [evalSignedBits_cons, SignedBit.toInt_zero,
                SignedBit.toInt_negOne] at heq
              omega
            | posOne =>
              simp only [evalSignedBits_cons, SignedBit.toInt_zero,
                SignedBit.toInt_posOne] at heq
              omega
          · have hev₂ := evalSignedBits_tail_even_of_isNAFWord h₂.1 hz₂
            cases d₁ with
            | zero => contradiction
            | negOne =>
              cases d₂ with
              | zero => contradiction
              | negOne => rfl
              | posOne =>
                simp only [evalSignedBits_cons, SignedBit.toInt_negOne,
                  SignedBit.toInt_posOne] at heq
                omega
            | posOne =>
              cases d₂ with
              | zero => contradiction
              | posOne => rfl
              | negOne =>
                simp only [evalSignedBits_cons, SignedBit.toInt_negOne,
                  SignedBit.toInt_posOne] at heq
                omega
      subst hd_eq
      simp only [evalSignedBits_cons] at heq
      have htail_eq : evalSignedBits ds₁ = evalSignedBits ds₂ := by omega
      have hcan₁ : IsCanonicalNAF ds₁ := by
        cases ds₁ with
        | nil => exact isCanonicalNAF_nil
        | cons x xs =>
          refine ⟨(isNAFWord_cons_cons.mp h₁.1).2, ?_⟩
          have hlast := h₁.2
          rwa [List.getLast?_cons_cons] at hlast
      have hcan₂ : IsCanonicalNAF ds₂ := by
        cases ds₂ with
        | nil => exact isCanonicalNAF_nil
        | cons x xs =>
          refine ⟨(isNAFWord_cons_cons.mp h₂.1).2, ?_⟩
          have hlast := h₂.2
          rwa [List.getLast?_cons_cons] at hlast
      rw [ih hcan₁ hcan₂ htail_eq]

/-- **Reitwiesner's Existence and Uniqueness Theorem** (Section 2, citing Reitwiesner 1960):
every integer `n : ℤ` admits a unique canonical Non-Adjacent Form representation. -/
theorem existsUnique_canonicalNAF (n : ℤ) :
    ∃! w : List SignedBit, IsCanonicalNAF w ∧ evalSignedBits w = n := by
  refine ⟨intToCanonicalNAF n, ⟨isCanonicalNAF_intToCanonicalNAF n,
    evalSignedBits_intToCanonicalNAF n⟩, ?_⟩
  rintro w ⟨hcan, heval⟩
  exact canonicalNAF_unique hcan (isCanonicalNAF_intToCanonicalNAF n)
    (heval.trans (evalSignedBits_intToCanonicalNAF n).symm)

/-- Explicit evaluation check: `intToCanonicalNAF 14 = [0, -1, 0, 0, 1]`. -/
theorem intToCanonicalNAF_fourteen : intToCanonicalNAF 14 = naf14 :=
  canonicalNAF_unique (isCanonicalNAF_intToCanonicalNAF 14) isCanonicalNAF_naf14
    ((evalSignedBits_intToCanonicalNAF 14).trans evalSignedBits_naf14.symm)

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness: a nontrivial canonical NAF (`naf14`) and a non-NAF (`nonNaf14`)
evaluating to the same integer `14` with strictly smaller Hamming weight (`2 < 3`). -/
theorem witness_naf14_strict_weight_reduction :
    ∃ (wNaf : List SignedBit) (wBin : List BitDigit),
      IsCanonicalNAF wNaf ∧ evalSignedBits wNaf = 14 ∧
      evalBitDigits wBin = 14 ∧ hammingWeightSigned wNaf < hammingWeightBits wBin :=
  ⟨naf14, binary14, isCanonicalNAF_naf14, evalSignedBits_naf14,
    evalBitDigits_binary14, by decide⟩

/-- Two-sided non-vacuity witness for `IsNAFWord` and `IsCanonicalNAF` on nonempty words. -/
theorem nonvacuity_isNAFWord_and_canonical :
    (∃ w : List SignedBit, w ≠ [] ∧ IsCanonicalNAF w) ∧
    (∃ w : List SignedBit, IsNAFWord w ∧ ¬ IsCanonicalNAF w) ∧
    (∃ w : List SignedBit, ¬ IsNAFWord w) := by
  refine ⟨⟨naf14, by decide, isCanonicalNAF_naf14⟩,
    ⟨[.posOne, .zero], by decide, by decide⟩,
    ⟨nonNaf14, not_isNAFWord_nonNaf14⟩⟩

end Papers.arxiv_1404_7458
