module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arul Lawernce Selvakumar, R. S.
   Ratastogi, "Study the function of building blocks in SHA Family", arXiv:1402.1314,
   https://arxiv.org/abs/1402.1314. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_1402_1314.Defs
public import Papers.arxiv_1402_1314.MessageExpansion
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section VI: Table 4 Single-Bit Weights and Table 5 Low-Weight Codeword (`arXiv:1402.1314`)

This module formalizes the quantitative Hamming-weight tables and perturbation-threshold claims of
Section VI of Selvakumar & Ratastogi, *"Study the function of building blocks in SHA Family"*
(`arXiv:1402.1314`, `paper.md:235–289`):

1. **Table 4 (`paper.md:235–247`)**: exact minimum and maximum Hamming weights across all 512
   single-bit inputs (`Fin 16 × Fin 32`) for:
   - original SHA-1 (`[18, 30]` at 40 steps, `[107, 174]` at 80 steps),
   - ADD-modified SHA-1 (`[18, 41]` at 40 steps, `[247, 354]` at 80 steps),
   - XOR-linearised SHA-256 (`[110, 297]` at 40 steps, `[467, 694]` at 64 steps),
   - original SHA-256 (`[137, 307]` at 40 steps, `[507, 709]` at 64 steps).
2. **Table 5 (`paper.md:253, 259, 268, 270, 276–288`)**:
   - verifies that the 40-word vector of Table 5 (read column-major with standard bit reversal) is
     a nonzero codeword of `xorSha256Code 40` of exact Hamming weight `26 < 110` (establishing
     `Set.hammingMinDist (xorSha256Code 40 : Set _) ≤ 26`),
   - extends its first 16 words to a 64-step codeword of exact weight `362 < 467`,
   - computes its nonzero backward word `W_{-1} = 0x33002800`, and
   - proves the perturbation-weight threshold `(2^-39)^4 < 2^-128 < (2^-39)^3`.

All computations are proved inside Lean's kernel via a verified 16-word `Nat` sliding-window
evaluator and SWAR popcount, with zero `native_decide` and only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1402_1314

open Cslib.Crypto.SHA2

/-! ### Verified Fast `Nat` Evaluator and SWAR Popcount -/

/-- A 16-word message block with a single `1` bit in word `w` at bit position `b`. -/
@[expose] def singleBitMsg (w : Fin 16) (b : Fin 32) : Fin 16 → Word32 :=
  fun j ↦ if j = w then 1#32 <<< b.val else 0#32

private def nibbleWeight (n : ℕ) : ℕ :=
  match n % 16 with
  | 0 => 0
  | 1 | 2 | 4 | 8 => 1
  | 3 | 5 | 6 | 9 | 10 | 12 => 2
  | 7 | 11 | 13 | 14 => 3
  | _ => 4

private def fastWordWeight (x : Word32) : ℕ :=
  let n := x.toNat
  nibbleWeight n + nibbleWeight (n / 16) + nibbleWeight (n / 256) + nibbleWeight (n / 4096) +
  nibbleWeight (n / 65536) + nibbleWeight (n / 1048576) +
  nibbleWeight (n / 16777216) + nibbleWeight (n / 268435456)

private theorem nibble_sum_eq (x : Word32) (k : ℕ) (hk : 4 * k + 3 < 32) :
    (x[4 * k]'(by omega)).toNat + (x[4 * k + 1]'(by omega)).toNat +
      (x[4 * k + 2]'(by omega)).toNat + (x[4 * k + 3]'(by omega)).toNat =
      nibbleWeight (x.toNat / 16 ^ k) := by
  have hbit : ∀ j : ℕ, (hj : j < 32) → (x[j]'hj).toNat = (x.toNat / 2 ^ j) % 2 := by
    intro j hj
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit]
    have : (x.toNat >>> j) = x.toNat / 2 ^ j := Nat.shiftRight_eq_div_pow _ _
    rw [this]
    have hmod : x.toNat / 2 ^ j % 2 = 0 ∨ x.toNat / 2 ^ j % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hbit (4 * k) (by omega), hbit (4 * k + 1) (by omega),
    hbit (4 * k + 2) (by omega), hbit (4 * k + 3) (by omega)]
  have hpow : 16 ^ k = 2 ^ (4 * k) := by rw [pow_mul]; rfl
  rw [hpow]
  set q := x.toNat / 2 ^ (4 * k)
  have h1 : x.toNat / 2 ^ (4 * k + 1) = q / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have h2 : x.toNat / 2 ^ (4 * k + 2) = q / 4 := by
    rw [show 2 ^ (4 * k + 2) = 2 ^ (4 * k) * 4 by rw [pow_add]; rfl, ← Nat.div_div_eq_div_mul]
  have h3 : x.toNat / 2 ^ (4 * k + 3) = q / 8 := by
    rw [show 2 ^ (4 * k + 3) = 2 ^ (4 * k) * 8 by rw [pow_add]; rfl, ← Nat.div_div_eq_div_mul]
  rw [h1, h2, h3]
  have hq : q % 2 + q / 2 % 2 + q / 4 % 2 + q / 8 % 2 =
      (q % 16) % 2 + (q % 16) / 2 % 2 + (q % 16) / 4 % 2 + (q % 16) / 8 % 2 := by
    omega
  rw [hq]
  generalize hr : q % 16 = r
  have hrlt : r < 16 := by rw [← hr]; exact Nat.mod_lt _ (by decide)
  have hrmod : r % 16 = r := Nat.mod_eq_of_lt hrlt
  simp only [nibbleWeight, hr]
  interval_cases r <;> decide

private theorem wordWeight_eq_fastWordWeight (x : Word32) :
    wordWeight x = fastWordWeight x := by
  rw [wordWeight_eq_sum]
  let e : Fin 8 × Fin 4 ≃ Fin 32 :=
    { toFun := fun p ↦ ⟨4 * p.1.val + p.2.val, by omega⟩
      invFun := fun i ↦ (⟨i.val / 4, by omega⟩, ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun i ↦ by ext; dsimp; exact Nat.div_add_mod i.val 4 }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ k : Fin 8,
      (∑ j : Fin 4, (x[(e (k, j)).val]).toNat) = nibbleWeight (x.toNat / 16 ^ k.val) := by
    intro k
    rw [Fin.sum_univ_four]
    exact nibble_sum_eq x k.val (by omega)
  simp_rw [hinner]
  rw [Fin.sum_univ_eight]
  simp only [Fin.val_zero, pow_zero, Nat.div_one]
  rfl

private def swarPop (n : ℕ) : ℕ :=
  let a := n - ((n >>> 1) &&& 0x55555555)
  let b := (a &&& 0x33333333) + ((a >>> 2) &&& 0x33333333)
  let c := (b &&& 0x0f0f0f0f) + ((b >>> 4) &&& 0x0f0f0f0f)
  (c &&& 0xff) + ((c >>> 8) &&& 0xff) + ((c >>> 16) &&& 0xff) + (c >>> 24)

private def pack4 (x0 x1 x2 x3 : ℕ) : ℕ :=
  x0 + 256 * (x1 + 256 * (x2 + 256 * x3))

private theorem testBit_add_mul_two_pow {k a b : ℕ} (ha : a < 2 ^ k) (i : ℕ) :
    (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hi
  · have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hdiv : (a + 2 ^ k * b) / 2 ^ i = a / 2 ^ i + 2 * (2 ^ (k - i - 1) * b) := by
      rw [hpow, show 2 ^ i * (2 * 2 ^ (k - i - 1)) * b =
        2 ^ i * (2 * (2 ^ (k - i - 1) * b)) by ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have hmod : (a / 2 ^ i + 2 * (2 ^ (k - i - 1) * b)) % 2 = a / 2 ^ i % 2 := by omega
    rw [hmod]
  · have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem testBit_pack4 {x0 x1 x2 x3 : ℕ}
    (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256) (h3 : x3 < 256) (i : ℕ) :
    (pack4 x0 x1 x2 x3).testBit i =
      if i < 8 then x0.testBit i
      else if i < 16 then x1.testBit (i - 8)
      else if i < 24 then x2.testBit (i - 16)
      else if i < 32 then x3.testBit (i - 24)
      else false := by
  rw [pack4, show (256 : ℕ) = 2 ^ 8 by rfl]
  rw [testBit_add_mul_two_pow h0]
  split_ifs with hi8 hi16 hi24 hi32
  · rfl
  · rw [testBit_add_mul_two_pow h1]
    simp only [show i - 8 < 8 by omega, ↓reduceIte]
  · rw [testBit_add_mul_two_pow h1]
    simp only [show ¬ i - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_mul_two_pow h2]
    simp only [show i - 8 - 8 < 8 by omega, ↓reduceIte]
    congr 1
  · rw [testBit_add_mul_two_pow h1]
    simp only [show ¬ i - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_mul_two_pow h2]
    simp only [show ¬ i - 8 - 8 < 8 by omega, ↓reduceIte]
    congr 1
  · rw [testBit_add_mul_two_pow h1]
    simp only [show ¬ i - 8 < 8 by omega, ↓reduceIte]
    rw [testBit_add_mul_two_pow h2]
    simp only [show ¬ i - 8 - 8 < 8 by omega, ↓reduceIte]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (show x3 < 2 ^ 8 from h3)
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 8 ≤ i - 8 - 8 - 8 by omega)))

private theorem pack4_shr_and {x0 x1 x2 x3 s m : ℕ}
    (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256) (h3 : x3 < 256)
    (hs : s ≤ 8) (hm : m < 2 ^ (8 - s)) :
    ((pack4 x0 x1 x2 x3) >>> s) &&& pack4 m m m m =
      pack4 ((x0 >>> s) &&& m) ((x1 >>> s) &&& m) ((x2 >>> s) &&& m) ((x3 >>> s) &&& m) := by
  have hm256 : m < 256 :=
    lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.zero_lt_two (show 8 - s ≤ 8 by omega))
  have hand_lt : ∀ a, (a >>> s) &&& m < 256 :=
    fun a ↦ lt_of_le_of_lt Nat.and_le_right hm256
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    testBit_pack4 h0 h1 h2 h3 (s + i), testBit_pack4 hm256 hm256 hm256 hm256 i,
    testBit_pack4 (hand_lt x0) (hand_lt x1) (hand_lt x2) (hand_lt x3) i]
  have hm_false : ∀ k : ℕ, 8 - s ≤ k → m.testBit k = false :=
    fun k hk ↦ Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.zero_lt_two hk))
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hsi : s + i < 8
    · simp [hsi]
    · simp [hm_false i (by omega)]
  · by_cases h16 : i < 16
    · simp only [h8, h16, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hsi : s + i < 16
      · have hnot8 : ¬ s + i < 8 := by omega
        simp only [hnot8, hsi, ↓reduceIte]
        congr 2; omega
      · simp [hm_false (i - 8) (by omega)]
    · by_cases h24 : i < 24
      · simp only [h8, h16, h24, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
        by_cases hsi : s + i < 24
        · have hnot8 : ¬ s + i < 8 := by omega
          have hnot16 : ¬ s + i < 16 := by omega
          simp only [hnot8, hnot16, hsi, ↓reduceIte]
          congr 2; omega
        · simp [hm_false (i - 16) (by omega)]
      · by_cases h32 : i < 32
        · simp only [h8, h16, h24, h32, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
          by_cases hsi : s + i < 32
          · have hnot8 : ¬ s + i < 8 := by omega
            have hnot16 : ¬ s + i < 16 := by omega
            have hnot24 : ¬ s + i < 24 := by omega
            simp only [hnot8, hnot16, hnot24, hsi, ↓reduceIte]
            congr 2; omega
          · simp [hm_false (i - 24) (by omega)]
        · simp [h8, h16, h24, h32]

private def byteSwar1 (b : ℕ) : ℕ := b - ((b >>> 1) &&& 0x55)
private def byteSwar2 (b : ℕ) : ℕ := (b &&& 0x33) + ((b >>> 2) &&& 0x33)
private def byteSwar3 (b : ℕ) : ℕ := (b &&& 0x0f) + ((b >>> 4) &&& 0x0f)

private theorem byteSwar_bounds_and_eq (b : ℕ) (hb : b < 256) :
    ((b >>> 1) &&& 0x55) ≤ b ∧
    byteSwar1 b < 256 ∧
    byteSwar2 (byteSwar1 b) < 256 ∧
    byteSwar3 (byteSwar2 (byteSwar1 b)) < 256 ∧
    byteSwar3 (byteSwar2 (byteSwar1 b)) = nibbleWeight b + nibbleWeight (b / 16) := by
  have hdec : ∀ (hi lo : Fin 16),
      let n := lo.val + 16 * hi.val
      ((n >>> 1) &&& 0x55) ≤ n ∧
      byteSwar1 n < 256 ∧
      byteSwar2 (byteSwar1 n) < 256 ∧
      byteSwar3 (byteSwar2 (byteSwar1 n)) < 256 ∧
      byteSwar3 (byteSwar2 (byteSwar1 n)) = nibbleWeight n + nibbleWeight (n / 16) := by
    intro hi lo
    revert lo
    fin_cases hi <;> decide
  have h := hdec ⟨b / 16, by omega⟩ ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have hbeq : b % 16 + 16 * (b / 16) = b := by omega
  simpa only [hbeq] using h

private theorem swarPop_eq_fastWordWeight (x : Word32) :
    swarPop x.toNat = fastWordWeight x := by
  set n := x.toNat
  have hlt : n < 2 ^ 32 := x.isLt
  set b0 := n % 256
  set b1 := (n / 256) % 256
  set b2 := (n / 65536) % 256
  set b3 := n / 16777216
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 256 := by omega
  have hn : n = pack4 b0 b1 b2 b3 := by unfold pack4; omega
  have r0 := byteSwar_bounds_and_eq b0 hb0
  have r1 := byteSwar_bounds_and_eq b1 hb1
  have r2 := byteSwar_bounds_and_eq b2 hb2
  have r3 := byteSwar_bounds_and_eq b3 hb3
  have ha : n - ((n >>> 1) &&& 0x55555555) =
      pack4 (byteSwar1 b0) (byteSwar1 b1) (byteSwar1 b2) (byteSwar1 b3) := by
    rw [hn, show (0x55555555 : ℕ) = pack4 0x55 0x55 0x55 0x55 by rfl,
      pack4_shr_and hb0 hb1 hb2 hb3 (by decide) (by decide)]
    unfold pack4 byteSwar1
    omega
  have hb : (pack4 (byteSwar1 b0) (byteSwar1 b1) (byteSwar1 b2) (byteSwar1 b3) &&& 0x33333333) +
      ((pack4 (byteSwar1 b0) (byteSwar1 b1) (byteSwar1 b2) (byteSwar1 b3) >>> 2) &&& 0x33333333) =
      pack4 (byteSwar2 (byteSwar1 b0)) (byteSwar2 (byteSwar1 b1))
        (byteSwar2 (byteSwar1 b2)) (byteSwar2 (byteSwar1 b3)) := by
    have h0' := pack4_shr_and r0.2.1 r1.2.1 r2.2.1 r3.2.1 (s := 0) (m := 0x33) (by decide)
      (by decide)
    have h2' := pack4_shr_and r0.2.1 r1.2.1 r2.2.1 r3.2.1 (s := 2) (m := 0x33) (by decide)
      (by decide)
    simp only [Nat.shiftRight_zero] at h0'
    rw [show (0x33333333 : ℕ) = pack4 0x33 0x33 0x33 0x33 by rfl, h0', h2']
    unfold pack4 byteSwar2
    ring
  have hc : (pack4 (byteSwar2 (byteSwar1 b0)) (byteSwar2 (byteSwar1 b1))
        (byteSwar2 (byteSwar1 b2)) (byteSwar2 (byteSwar1 b3)) &&& 0x0f0f0f0f) +
      ((pack4 (byteSwar2 (byteSwar1 b0)) (byteSwar2 (byteSwar1 b1))
        (byteSwar2 (byteSwar1 b2)) (byteSwar2 (byteSwar1 b3)) >>> 4) &&& 0x0f0f0f0f) =
      pack4 (byteSwar3 (byteSwar2 (byteSwar1 b0))) (byteSwar3 (byteSwar2 (byteSwar1 b1)))
        (byteSwar3 (byteSwar2 (byteSwar1 b2))) (byteSwar3 (byteSwar2 (byteSwar1 b3))) := by
    have h0' := pack4_shr_and r0.2.2.1 r1.2.2.1 r2.2.2.1 r3.2.2.1 (s := 0) (m := 0x0f) (by decide)
      (by decide)
    have h4' := pack4_shr_and r0.2.2.1 r1.2.2.1 r2.2.2.1 r3.2.2.1 (s := 4) (m := 0x0f) (by decide)
      (by decide)
    simp only [Nat.shiftRight_zero] at h0'
    rw [show (0x0f0f0f0f : ℕ) = pack4 0x0f 0x0f 0x0f 0x0f by rfl, h0', h4']
    unfold pack4 byteSwar3
    ring
  have hswar : swarPop n =
      byteSwar3 (byteSwar2 (byteSwar1 b0)) + byteSwar3 (byteSwar2 (byteSwar1 b1)) +
      byteSwar3 (byteSwar2 (byteSwar1 b2)) + byteSwar3 (byteSwar2 (byteSwar1 b3)) := by
    dsimp only [swarPop]
    rw [ha, hb, hc]
    set c0 := byteSwar3 (byteSwar2 (byteSwar1 b0))
    set c1 := byteSwar3 (byteSwar2 (byteSwar1 b1))
    set c2 := byteSwar3 (byteSwar2 (byteSwar1 b2))
    set c3 := byteSwar3 (byteSwar2 (byteSwar1 b3))
    have hc0 := r0.2.2.2.1; have hc1 := r1.2.2.2.1
    have hc2 := r2.2.2.2.1; have hc3 := r3.2.2.2.1
    simp only [show (0xff : ℕ) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    unfold pack4
    omega
  rw [hswar, r0.2.2.2.2, r1.2.2.2.2, r2.2.2.2.2, r3.2.2.2.2]
  have hnib : ∀ u v : ℕ, u % 16 = v % 16 → nibbleWeight u = nibbleWeight v := by
    intro u v huv; simp only [nibbleWeight, huv]
  have e0 : nibbleWeight b0 = nibbleWeight n := hnib _ _ (by omega)
  have e1 : nibbleWeight (b0 / 16) = nibbleWeight (n / 16) := hnib _ _ (by omega)
  have e2 : nibbleWeight b1 = nibbleWeight (n / 256) := hnib _ _ (by omega)
  have e3 : nibbleWeight (b1 / 16) = nibbleWeight (n / 4096) := hnib _ _ (by omega)
  have e4 : nibbleWeight b2 = nibbleWeight (n / 65536) := hnib _ _ (by omega)
  have e5 : nibbleWeight (b2 / 16) = nibbleWeight (n / 1048576) := hnib _ _ (by omega)
  have e6 : nibbleWeight b3 = nibbleWeight (n / 16777216) := hnib _ _ (by omega)
  have e7 : nibbleWeight (b3 / 16) = nibbleWeight (n / 268435456) := hnib _ _ (by omega)
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  change _ = nibbleWeight n + nibbleWeight (n / 16) + nibbleWeight (n / 256) +
    nibbleWeight (n / 4096) + nibbleWeight (n / 65536) + nibbleWeight (n / 1048576) +
    nibbleWeight (n / 16777216) + nibbleWeight (n / 268435456)
  omega

private theorem wordWeight_eq_swarPop (x : Word32) : wordWeight x = swarPop x.toNat :=
  (wordWeight_eq_fastWordWeight x).trans (swarPop_eq_fastWordWeight x).symm

private def rotr32Nat (x k : ℕ) : ℕ :=
  (x >>> k) ||| ((x <<< (32 - k)) &&& 0xffffffff)

private def rotl1Nat (x : ℕ) : ℕ :=
  ((x <<< 1) &&& 0xffffffff) ||| (x >>> 31)

private def s0Nat (x : ℕ) : ℕ :=
  rotr32Nat x 7 ^^^ rotr32Nat x 18 ^^^ (x >>> 3)

private def s1Nat (x : ℕ) : ℕ :=
  rotr32Nat x 17 ^^^ rotr32Nat x 19 ^^^ (x >>> 10)

private def sha256StepNat (a b c d : ℕ) : ℕ :=
  (s1Nat a + b + s0Nat c + d) &&& 0xffffffff

private def xorSha256StepNat (a b c d : ℕ) : ℕ :=
  s1Nat a ^^^ b ^^^ s0Nat c ^^^ d

private def sha1StepNat (a b c d : ℕ) : ℕ :=
  rotl1Nat (a ^^^ b ^^^ c ^^^ d)

private def addSha1StepNat (a b c d : ℕ) : ℕ :=
  rotl1Nat ((a + b + c + d) &&& 0xffffffff)

private theorem rotr32Nat_eq (x : Word32) (k : ℕ) (hk0 : 0 < k) (hk32 : k < 32) :
    rotr32Nat x.toNat k = (x.rotateRight k).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [rotr32Nat, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft]
  by_cases hi : i < 32
  · have hrhs : (x.rotateRight k).toNat.testBit i = x.toNat.testBit ((i + k) % 32) := by
      rw [← BitVec.getElem_eq_testBit_toNat (x := x.rotateRight k) (i := i) hi,
        getElem_rotateRight_eq_mod x k i hi, BitVec.getElem_eq_testBit_toNat]
    rw [hrhs]
    have hmask : (0xffffffff : ℕ).testBit i = true := by
      have hff : (0xffffffff : ℕ) = 2 ^ 32 - 1 := rfl
      rw [hff, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    rw [hmask, Bool.and_true]
    by_cases hsum : i + k < 32
    · have hnot : ¬ 32 - k ≤ i := by omega
      have hmod : (i + k) % 32 = i + k := Nat.mod_eq_of_lt hsum
      have hcomm : k + i = i + k := by omega
      simp [hnot, hmod, hcomm]
    · have hge : 32 - k ≤ i := by omega
      have hhi : x.toNat.testBit (k + i) = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      have hmod : (i + k) % 32 = i - (32 - k) := by omega
      simp [hge, hhi, hmod]
  · have h1 : x.toNat.testBit (k + i) = false :=
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    have h2 : (0xffffffff : ℕ).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (0xffffffff : ℕ) < 2 ^ 32 by decide)
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    have h3 : (x.rotateRight k).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (x.rotateRight k).isLt
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    rw [h1, h2, h3]
    simp [Bool.and_false]

private theorem rotl1Nat_eq (x : Word32) :
    rotl1Nat x.toNat = (x.rotateLeft 1).toNat := by
  have hlr : x.rotateLeft 1 = x.rotateRight 31 := by
    ext i hi
    rw [getElem_rotateLeft_eq_mod x 1 i hi, getElem_rotateRight_eq_mod x 31 i hi]
  rw [hlr, ← rotr32Nat_eq x 31 (by decide) (by decide), rotl1Nat, rotr32Nat]
  exact Nat.or_comm _ _

private theorem s0Nat_eq (x : Word32) : s0Nat x.toNat = (smallSigma0 x).toNat := by
  simp only [s0Nat, smallSigma0_eq, BitVec.toNat_xor, BitVec.toNat_ushiftRight,
    rotr32Nat_eq x 7 (by decide) (by decide), rotr32Nat_eq x 18 (by decide) (by decide)]

private theorem s1Nat_eq (x : Word32) : s1Nat x.toNat = (smallSigma1 x).toNat := by
  simp only [s1Nat, smallSigma1_eq, BitVec.toNat_xor, BitVec.toNat_ushiftRight,
    rotr32Nat_eq x 17 (by decide) (by decide), rotr32Nat_eq x 19 (by decide) (by decide)]

private theorem sha256StepNat_eq (a b c d : Word32) :
    sha256StepNat a.toNat b.toNat c.toNat d.toNat = (sha256ExpStep a b c d).toNat := by
  simp only [sha256StepNat, sha256ExpStep_eq, s1Nat_eq, s0Nat_eq,
    show (0xffffffff : ℕ) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  omega

private theorem xorSha256StepNat_eq (a b c d : Word32) :
    xorSha256StepNat a.toNat b.toNat c.toNat d.toNat = (xorSha256ExpStep a b c d).toNat := by
  simp only [xorSha256StepNat, xorSha256ExpStep_eq, s1Nat_eq, s0Nat_eq, BitVec.toNat_xor]

private theorem sha1StepNat_eq (a b c d : Word32) :
    sha1StepNat a.toNat b.toNat c.toNat d.toNat = (sha1ExpStep a b c d).toNat := by
  simp only [sha1StepNat, sha1ExpStep_eq, ← rotl1Nat_eq, BitVec.toNat_xor]

private theorem addSha1StepNat_eq (a b c d : Word32) :
    addSha1StepNat a.toNat b.toNat c.toNat d.toNat = (addSha1ExpStep a b c d).toNat := by
  simp only [addSha1StepNat, addSha1ExpStep_eq, ← rotl1Nat_eq,
    show (0xffffffff : ℕ) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  congr 1
  omega

private def packWordsAux (f : ℕ → Word32) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (f 0).toNat + 2 ^ 32 * packWordsAux (fun i ↦ f (i + 1)) n

private def pack16 (M : Fin 16 → Word32) : ℕ :=
  packWordsAux (fun i ↦ if h : i < 16 then M ⟨i, h⟩ else 0#32) 16

private def packAt {N : ℕ} (W : Fin N → Word32) (t : ℕ) : ℕ :=
  packWordsAux (fun i ↦ if h : t + i < N then W ⟨t + i, h⟩ else 0#32) 16

private def initPackWeight (M : Fin 16 → Word32) : ℕ :=
  swarPop (M 0).toNat + swarPop (M 1).toNat + swarPop (M 2).toNat + swarPop (M 3).toNat +
  swarPop (M 4).toNat + swarPop (M 5).toNat + swarPop (M 6).toNat + swarPop (M 7).toNat +
  swarPop (M 8).toNat + swarPop (M 9).toNat + swarPop (M 10).toNat + swarPop (M 11).toNat +
  swarPop (M 12).toNat + swarPop (M 13).toNat + swarPop (M 14).toNat + swarPop (M 15).toNat

private def runPacked256 (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, st, acc =>
    let w0 := st &&& 0xffffffff
    let w1 := (st >>> 32) &&& 0xffffffff
    let w9 := (st >>> 288) &&& 0xffffffff
    let w14 := (st >>> 448) &&& 0xffffffff
    let x := stepNat w14 w9 w1 w0
    runPacked256 stepNat k ((st >>> 32) ||| (x <<< 480)) (acc + swarPop x)

private def runPacked1 (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, st, acc =>
    let w0 := st &&& 0xffffffff
    let w2 := (st >>> 64) &&& 0xffffffff
    let w8 := (st >>> 256) &&& 0xffffffff
    let w13 := (st >>> 416) &&& 0xffffffff
    let x := stepNat w13 w8 w2 w0
    runPacked1 stepNat k ((st >>> 32) ||| (x <<< 480)) (acc + swarPop x)

private def fastExpandWeight256 (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ)
    (M : Fin 16 → Word32) (N : ℕ) : ℕ :=
  runPacked256 stepNat (N - 16) (pack16 M) (initPackWeight M)

private def fastExpandWeight1 (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ)
    (M : Fin 16 → Word32) (N : ℕ) : ℕ :=
  runPacked1 stepNat (N - 16) (pack16 M) (initPackWeight M)

private theorem testBit_packWordsAux (n : ℕ) :
    ∀ (f : ℕ → Word32) (i : ℕ),
      (packWordsAux f n).testBit i =
        if i < 32 * n then (f (i / 32)).toNat.testBit (i % 32) else false := by
  induction n with
  | zero => intro f i; simp [packWordsAux]
  | succ n ih =>
    intro f i
    rw [packWordsAux, testBit_add_mul_two_pow (f 0).isLt]
    by_cases h32 : i < 32
    · have hdiv : i / 32 = 0 := Nat.div_eq_of_lt h32
      have hmod : i % 32 = i := Nat.mod_eq_of_lt h32
      have hlt : i < 32 * (n + 1) := by omega
      simp [h32, hdiv, hmod, hlt]
    · simp only [h32, ↓reduceIte, ih (fun k ↦ f (k + 1)) (i - 32)]
      by_cases hlt : i < 32 * (n + 1)
      · have hlt' : i - 32 < 32 * n := by omega
        have hd : (i - 32) / 32 + 1 = i / 32 := by omega
        have hm : (i - 32) % 32 = i % 32 := by omega
        simp only [hlt, hlt', hd, hm, ↓reduceIte]
      · have hlt' : ¬ i - 32 < 32 * n := by omega
        simp only [hlt, hlt', ↓reduceIte]

private theorem extract_packWordsAux (f : ℕ → Word32) (n j : ℕ) (hj : j < n) :
    ((packWordsAux f n) >>> (32 * j)) &&& 0xffffffff = (f j).toNat := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_packWordsAux]
  by_cases hb : b < 32
  · have hmask : (0xffffffff : ℕ).testBit b = true := by
      rw [show (0xffffffff : ℕ) = 2 ^ 32 - 1 by rfl, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hb
    have hlt : 32 * j + b < 32 * n := by omega
    have hd : (32 * j + b) / 32 = j := by omega
    have hm : (32 * j + b) % 32 = b := by omega
    simp only [hlt, hd, hm, hmask, ↓reduceIte, Bool.and_true]
  · have hmask : (0xffffffff : ℕ).testBit b = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (0xffffffff : ℕ) < 2 ^ 32 by decide)
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    have hrhs : (f j).toNat.testBit b = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (f j).isLt
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    rw [hmask, hrhs, Bool.and_false]

private theorem shift_packWordsAux (f : ℕ → Word32) (x : Word32) :
    ((packWordsAux f 16) >>> 32) ||| (x.toNat <<< 480) =
      packWordsAux (fun i ↦ if i < 15 then f (i + 1) else x) 16 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    testBit_packWordsAux, testBit_packWordsAux]
  by_cases h480 : b < 480
  · have h1 : 32 + b < 32 * 16 := by omega
    have h2 : b < 32 * 16 := by omega
    have h3 : ¬ 480 ≤ b := by omega
    have h4 : b / 32 < 15 := by omega
    have hd : (32 + b) / 32 = b / 32 + 1 := by omega
    have hm : (32 + b) % 32 = b % 32 := by omega
    simp only [h1, h2, h3, h4, hd, hm, ↓reduceIte, decide_false, Bool.false_and, Bool.or_false]
  · by_cases h512 : b < 512
    · have h1 : ¬ 32 + b < 32 * 16 := by omega
      have h2 : b < 32 * 16 := by omega
      have h3 : 480 ≤ b := by omega
      have h4 : ¬ b / 32 < 15 := by omega
      have hm : b - 480 = b % 32 := by omega
      simp only [h1, h2, h3, h4, hm, ↓reduceIte, decide_true, Bool.true_and, Bool.false_or]
    · have h1 : ¬ 32 + b < 32 * 16 := by omega
      have h2 : ¬ b < 32 * 16 := by omega
      have hx : x.toNat.testBit (b - 480) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      simp only [h1, h2, hx, ↓reduceIte, Bool.and_false, Bool.or_self]

private theorem packWordsAux_congr {n : ℕ} {f g : ℕ → Word32} (h : ∀ i < n, f i = g i) :
    packWordsAux f n = packWordsAux g n := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_packWordsAux, testBit_packWordsAux]
  split_ifs with hb
  · rw [h (b / 32) (by omega)]
  · rfl

private theorem pack16_singleBit (w : Fin 16) (b : Fin 32) :
    pack16 (singleBitMsg w b) = (1 <<< b.val) <<< (32 * w.val) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack16, testBit_packWordsAux, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hi : i = 32 * w.val + b.val
  · subst hi
    have hlt : 32 * w.val + b.val < 32 * 16 := by omega
    have hd : (32 * w.val + b.val) / 32 = w.val := by omega
    have hm : (32 * w.val + b.val) % 32 = b.val := by omega
    have hwlt : w.val < 16 := w.is_lt
    simp only [hlt, hd, hm, hwlt, ↓reduceDIte, ↓reduceIte, singleBitMsg, Fin.eta]
    have hge1 : 32 * w.val ≤ 32 * w.val + b.val := by omega
    have hge2 : b.val ≤ 32 * w.val + b.val - 32 * w.val := by omega
    have hsub : 32 * w.val + b.val - 32 * w.val - b.val = 0 := by omega
    simp only [hge1, hge2, hsub, decide_true, Bool.true_and]
    rw [← BitVec.getElem_eq_testBit_toNat (x := 1#32 <<< b.val) (i := b.val) b.is_lt,
      BitVec.getElem_shiftLeft]
    simp only [lt_self_iff_false, decide_false, Bool.not_false, Bool.true_and, Nat.sub_self]
    exact (by decide : (1#32)[0]'(by decide) = Nat.testBit 1 0)
  · have hrhs : (decide (i ≥ 32 * w.val) && (decide (i - 32 * w.val ≥ b.val) &&
        Nat.testBit 1 (i - 32 * w.val - b.val))) = false := by
      by_cases h1 : 32 * w.val ≤ i
      · by_cases h2 : b.val ≤ i - 32 * w.val
        · have hne : i - 32 * w.val - b.val ≠ 0 := by omega
          have htb : Nat.testBit 1 (i - 32 * w.val - b.val) = false :=
            Nat.testBit_lt_two_pow (Nat.one_lt_pow hne (by decide))
          simp [h1, h2, htb]
        · simp [h1, h2]
      · simp [h1]
    rw [hrhs]
    by_cases hlt : i < 32 * 16
    · have hdlt : i / 32 < 16 := by omega
      simp only [hlt, hdlt, ↓reduceIte, ↓reduceDIte, singleBitMsg]
      by_cases hdw : (⟨i / 32, hdlt⟩ : Fin 16) = w
      · simp only [hdw, ↓reduceIte]
        have hdw' : i / 32 = w.val := congr_arg Fin.val hdw
        have hmne : i % 32 ≠ b.val := by omega
        rw [← BitVec.getElem_eq_testBit_toNat (x := 1#32 <<< b.val) (i := i % 32)
          (Nat.mod_lt _ (by decide)), BitVec.getElem_shiftLeft]
        by_cases hltb : i % 32 < b.val
        · simp [hltb]
        · simp only [hltb, decide_false, Bool.not_false, Bool.true_and]
          rw [BitVec.getElem_eq_testBit_toNat]
          change Nat.testBit 1 (i % 32 - b.val) = false
          exact Nat.testBit_lt_two_pow (Nat.one_lt_pow (by omega) (by decide))
      · simp [hdw]
    · simp only [hlt, ↓reduceIte]

private theorem sum_fin_split {N : ℕ} (f : Fin N → ℕ) (hN : 16 ≤ N) :
    (∑ i : Fin N, f i) =
      (∑ j : Fin 16, f ⟨j.val, by omega⟩) +
      (∑ j : Fin (N - 16), f ⟨16 + j.val, by omega⟩) := by
  let e : Fin 16 ⊕ Fin (N - 16) ≃ Fin N :=
    { toFun := fun s ↦ match s with
        | .inl j => ⟨j.val, by omega⟩
        | .inr j => ⟨16 + j.val, by omega⟩
      invFun := fun i ↦ if h : i.val < 16 then .inl ⟨i.val, h⟩
        else .inr ⟨i.val - 16, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl j => simp [j.is_lt]
        | inr j =>
          have hnot : ¬ 16 + j.val < 16 := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun i ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

private theorem sum_fin16_eq_initPackWeight (M : Fin 16 → Word32) :
    (∑ j : Fin 16, wordWeight (M j)) = initPackWeight M := by
  have h16 : ∀ f : Fin 16 → ℕ, ∑ j : Fin 16, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
    intro f
    repeat rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_zero, zero_add]
    rfl
  rw [h16]
  simp only [wordWeight_eq_swarPop, initPackWeight]

private theorem initPackWeight_singleBit (w : Fin 16) (b : Fin 32) :
    initPackWeight (singleBitMsg w b) = 1 := by
  revert b; fin_cases w <;> decide

private theorem runPacked256_eq {N : ℕ}
    (step : Word32 → Word32 → Word32 → Word32 → Word32)
    (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hstep_eq : ∀ a b c d : Word32,
      stepNat a.toNat b.toNat c.toNat d.toNat = (step a b c d).toNat)
    (W : Fin N → Word32) (hW : IsRecurrence step W) :
    ∀ (k t : ℕ) (ht : t + k + 16 ≤ N) (acc : ℕ),
      runPacked256 stepNat k (packAt W t) acc =
        acc + ∑ j : Fin k, wordWeight (W ⟨t + 16 + j.val, by omega⟩) := by
  intro k
  induction k with
  | zero => intro t ht acc; simp [runPacked256]
  | succ k ih =>
    intro t ht acc
    have hex : ∀ (j : ℕ) (hj : j < 16),
        ((packAt W t) >>> (32 * j)) &&& 0xffffffff = (W ⟨t + j, by omega⟩).toNat := by
      intro j hj
      rw [packAt, extract_packWordsAux _ 16 j hj]
      simp only [show t + j < N by omega, ↓reduceDIte]
    have hw0 : packAt W t &&& 0xffffffff = (W ⟨t, by omega⟩).toNat := by
      simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] using hex 0 (by decide)
    have hw1 : (packAt W t >>> 32) &&& 0xffffffff = (W ⟨t + 1, by omega⟩).toNat :=
      hex 1 (by decide)
    have hw9 : (packAt W t >>> 288) &&& 0xffffffff = (W ⟨t + 9, by omega⟩).toNat :=
      hex 9 (by decide)
    have hw14 : (packAt W t >>> 448) &&& 0xffffffff = (W ⟨t + 14, by omega⟩).toNat :=
      hex 14 (by decide)
    have hnext : stepNat (W ⟨t + 14, by omega⟩).toNat (W ⟨t + 9, by omega⟩).toNat
        (W ⟨t + 1, by omega⟩).toNat (W ⟨t, by omega⟩).toNat = (W ⟨t + 16, by omega⟩).toNat := by
      rw [hstep_eq]
      have h := hW ⟨t + 16, by omega⟩ (show 16 ≤ t + 16 by omega)
      have e2 : (⟨t + 16 - 2, by omega⟩ : Fin N) = ⟨t + 14, by omega⟩ := by ext; dsimp; omega
      have e7 : (⟨t + 16 - 7, by omega⟩ : Fin N) = ⟨t + 9, by omega⟩ := by ext; dsimp; omega
      have e15 : (⟨t + 16 - 15, by omega⟩ : Fin N) = ⟨t + 1, by omega⟩ := by ext; dsimp; omega
      have e16 : (⟨t + 16 - 16, by omega⟩ : Fin N) = ⟨t, by omega⟩ := by ext; dsimp; omega
      rw [e2, e7, e15, e16] at h
      exact congr_arg BitVec.toNat h.symm
    have hsh : ((packAt W t) >>> 32) ||| ((W ⟨t + 16, by omega⟩).toNat <<< 480) =
        packAt W (t + 1) := by
      rw [packAt, shift_packWordsAux, packAt]
      refine packWordsAux_congr fun i hi ↦ ?_
      by_cases h15 : i < 15
      · simp only [h15, ↓reduceIte, show t + (i + 1) < N by omega,
          show t + 1 + i < N by omega, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hi15 : i = 15 := by omega
        subst hi15
        simp only [lt_self_iff_false, ↓reduceIte, show t + 1 + 15 < N by omega, ↓reduceDIte]
    dsimp only [runPacked256]
    rw [hw0, hw1, hw9, hw14, hnext, hsh,
      ih (t + 1) (by omega) (acc + swarPop (W ⟨t + 16, by omega⟩).toNat),
      Fin.sum_univ_succ, ← wordWeight_eq_swarPop, Nat.add_assoc]
    exact congrArg (acc + ·) (congrArg (wordWeight (W ⟨t + 16, by omega⟩) + ·)
      (Finset.sum_congr rfl fun j _ ↦ by congr 2; ext; dsimp; omega))

private theorem runPacked1_eq {N : ℕ}
    (step : Word32 → Word32 → Word32 → Word32 → Word32)
    (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hstep_eq : ∀ a b c d : Word32,
      stepNat a.toNat b.toNat c.toNat d.toNat = (step a b c d).toNat)
    (W : Fin N → Word32)
    (hW : ∀ i : Fin N, 16 ≤ i.val →
      W i = step (W ⟨i.val - 3, by omega⟩) (W ⟨i.val - 8, by omega⟩)
        (W ⟨i.val - 14, by omega⟩) (W ⟨i.val - 16, by omega⟩)) :
    ∀ (k t : ℕ) (ht : t + k + 16 ≤ N) (acc : ℕ),
      runPacked1 stepNat k (packAt W t) acc =
        acc + ∑ j : Fin k, wordWeight (W ⟨t + 16 + j.val, by omega⟩) := by
  intro k
  induction k with
  | zero => intro t ht acc; simp [runPacked1]
  | succ k ih =>
    intro t ht acc
    have hex : ∀ (j : ℕ) (hj : j < 16),
        ((packAt W t) >>> (32 * j)) &&& 0xffffffff = (W ⟨t + j, by omega⟩).toNat := by
      intro j hj
      rw [packAt, extract_packWordsAux _ 16 j hj]
      simp only [show t + j < N by omega, ↓reduceDIte]
    have hw0 : packAt W t &&& 0xffffffff = (W ⟨t, by omega⟩).toNat := by
      simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] using hex 0 (by decide)
    have hw2 : (packAt W t >>> 64) &&& 0xffffffff = (W ⟨t + 2, by omega⟩).toNat :=
      hex 2 (by decide)
    have hw8 : (packAt W t >>> 256) &&& 0xffffffff = (W ⟨t + 8, by omega⟩).toNat :=
      hex 8 (by decide)
    have hw13 : (packAt W t >>> 416) &&& 0xffffffff = (W ⟨t + 13, by omega⟩).toNat :=
      hex 13 (by decide)
    have hnext : stepNat (W ⟨t + 13, by omega⟩).toNat (W ⟨t + 8, by omega⟩).toNat
        (W ⟨t + 2, by omega⟩).toNat (W ⟨t, by omega⟩).toNat = (W ⟨t + 16, by omega⟩).toNat := by
      rw [hstep_eq]
      have h := hW ⟨t + 16, by omega⟩ (show 16 ≤ t + 16 by omega)
      have e3 : (⟨t + 16 - 3, by omega⟩ : Fin N) = ⟨t + 13, by omega⟩ := by ext; dsimp; omega
      have e8 : (⟨t + 16 - 8, by omega⟩ : Fin N) = ⟨t + 8, by omega⟩ := by ext; dsimp; omega
      have e14 : (⟨t + 16 - 14, by omega⟩ : Fin N) = ⟨t + 2, by omega⟩ := by ext; dsimp; omega
      have e16 : (⟨t + 16 - 16, by omega⟩ : Fin N) = ⟨t, by omega⟩ := by ext; dsimp; omega
      rw [e3, e8, e14, e16] at h
      exact congr_arg BitVec.toNat h.symm
    have hsh : ((packAt W t) >>> 32) ||| ((W ⟨t + 16, by omega⟩).toNat <<< 480) =
        packAt W (t + 1) := by
      rw [packAt, shift_packWordsAux, packAt]
      refine packWordsAux_congr fun i hi ↦ ?_
      by_cases h15 : i < 15
      · simp only [h15, ↓reduceIte, show t + (i + 1) < N by omega,
          show t + 1 + i < N by omega, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hi15 : i = 15 := by omega
        subst hi15
        simp only [lt_self_iff_false, ↓reduceIte, show t + 1 + 15 < N by omega, ↓reduceDIte]
    dsimp only [runPacked1]
    rw [hw0, hw2, hw8, hw13, hnext, hsh,
      ih (t + 1) (by omega) (acc + swarPop (W ⟨t + 16, by omega⟩).toNat),
      Fin.sum_univ_succ, ← wordWeight_eq_swarPop, Nat.add_assoc]
    exact congrArg (acc + ·) (congrArg (wordWeight (W ⟨t + 16, by omega⟩) + ·)
      (Finset.sum_congr rfl fun j _ ↦ by congr 2; ext; dsimp; omega))

private theorem wordsWeight_expandWords_eq
    (step : Word32 → Word32 → Word32 → Word32 → Word32)
    (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hstep_eq : ∀ a b c d : Word32,
      stepNat a.toNat b.toNat c.toNat d.toNat = (step a b c d).toNat)
    (M : Fin 16 → Word32) (N : ℕ) (hN : 16 ≤ N) :
    wordsWeight (expandWords step M N) = fastExpandWeight256 stepNat M N := by
  have hpack : packAt (expandWords step M N) 0 = pack16 M := by
    rw [packAt, pack16]
    refine packWordsAux_congr fun i hi ↦ ?_
    simp only [Nat.zero_add, show i < N by omega, hi, ↓reduceDIte]
    exact expandWords_lt_sixteen step M N ⟨i, by omega⟩ hi
  rw [fastExpandWeight256, ← hpack,
    runPacked256_eq step stepNat hstep_eq (expandWords step M N)
      (isRecurrence_expandWords step M N) (N - 16) 0 (by omega),
    ← sum_fin16_eq_initPackWeight M, wordsWeight_eq_sum, sum_fin_split _ hN]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [expandWords_lt_sixteen step M N ⟨j.val, by omega⟩ j.is_lt])
    (Finset.sum_congr rfl fun j _ ↦ by congr 2)

private theorem wordsWeight_expandSha1Words_eq
    (step : Word32 → Word32 → Word32 → Word32 → Word32)
    (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hstep_eq : ∀ a b c d : Word32,
      stepNat a.toNat b.toNat c.toNat d.toNat = (step a b c d).toNat)
    (M : Fin 16 → Word32) (N : ℕ) (hN : 16 ≤ N) :
    wordsWeight (expandSha1Words step M N) = fastExpandWeight1 stepNat M N := by
  have hpack : packAt (expandSha1Words step M N) 0 = pack16 M := by
    rw [packAt, pack16]
    refine packWordsAux_congr fun i hi ↦ ?_
    simp only [Nat.zero_add, show i < N by omega, hi, ↓reduceDIte]
    exact expandSha1Words_lt_sixteen step M N ⟨i, by omega⟩ hi
  rw [fastExpandWeight1, ← hpack,
    runPacked1_eq step stepNat hstep_eq (expandSha1Words step M N)
      (fun i hi ↦ expandSha1Words_ge_sixteen step M N i hi) (N - 16) 0 (by omega),
    ← sum_fin16_eq_initPackWeight M, wordsWeight_eq_sum, sum_fin_split _ hN]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [expandSha1Words_lt_sixteen step M N ⟨j.val, by omega⟩ j.is_lt])
    (Finset.sum_congr rfl fun j _ ↦ by congr 2)

private theorem singleBitMsg_rotateRight (w : Fin 16) (b : Fin 32) :
    singleBitMsg w b = fun j ↦ (singleBitMsg w 0 j).rotateRight (32 - b.val) := by
  funext j
  simp only [singleBitMsg]
  split_ifs with h
  · ext i hi
    rw [getElem_rotateRight_eq_mod _ (32 - b.val) i hi]
    simp only [Fin.val_zero, BitVec.shiftLeft_zero]
    rw [BitVec.getElem_shiftLeft]
    by_cases hbi : b.val ≤ i
    · have hmod : (i + (32 - b.val)) % 32 = i - b.val := by omega
      simp only [show ¬ i < b.val by omega, decide_false, Bool.not_false, Bool.true_and, hmod]
    · have hmod : (i + (32 - b.val)) % 32 = i + (32 - b.val) := by omega
      have hne : i + (32 - b.val) ≠ 0 := by omega
      simp only [show i < b.val by omega, decide_true, Bool.not_true, Bool.false_and, hmod]
      symm
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit 1 (i + (32 - b.val)) = false
      exact Nat.testBit_lt_two_pow (Nat.one_lt_pow hne (by decide))
  · exact (zero_rotateRight _).symm

/-! ### Section VI: Table 4 (Single-Bit Differences in Four Message Expansions) -/

/-- **Table 4, column 1 (`orig. SHA-1`, `paper.md:237–241`)**: over all 512 single-bit inputs,
40-step SHA-1 weights range over `[18, 30]` and 80-step SHA-1 weights range over `[107, 174]`. -/
theorem table4_orig_sha1 :
    (∀ w b, 18 ≤ wordsWeight (sha1Expand (singleBitMsg w b) 40) ∧
        wordsWeight (sha1Expand (singleBitMsg w b) 40) ≤ 30) ∧
    (∃ w b, wordsWeight (sha1Expand (singleBitMsg w b) 40) = 18) ∧
    (∃ w b, wordsWeight (sha1Expand (singleBitMsg w b) 40) = 30) ∧
    (∀ w b, 107 ≤ wordsWeight (sha1Expand (singleBitMsg w b) 80) ∧
        wordsWeight (sha1Expand (singleBitMsg w b) 80) ≤ 174) ∧
    (∃ w b, wordsWeight (sha1Expand (singleBitMsg w b) 80) = 107) ∧
    (∃ w b, wordsWeight (sha1Expand (singleBitMsg w b) 80) = 174) := by
  have hrot : ∀ (N : ℕ) (w : Fin 16) (b : Fin 32),
      wordsWeight (sha1Expand (singleBitMsg w b) N) =
        wordsWeight (sha1Expand (singleBitMsg w 0) N) := by
    intro N w b
    rw [singleBitMsg_rotateRight w b, sha1Expand_rotateRight, wordsWeight_eq_sum,
      wordsWeight_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ wordWeight_rotateRight _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w b
    rw [hrot 40 w b, sha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ sha1StepNat_eq _ 40 (by decide)]
    revert w; decide
  · refine ⟨0, 0, ?_⟩
    rw [sha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ sha1StepNat_eq _ 40 (by decide)]
    decide
  · refine ⟨2, 0, ?_⟩
    rw [sha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ sha1StepNat_eq _ 40 (by decide)]
    decide
  · intro w b
    rw [hrot 80 w b, sha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ sha1StepNat_eq _ 80 (by decide)]
    revert w; decide
  · refine ⟨1, 0, ?_⟩
    rw [sha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ sha1StepNat_eq _ 80 (by decide)]
    decide
  · refine ⟨8, 0, ?_⟩
    rw [sha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ sha1StepNat_eq _ 80 (by decide)]
    decide

private def checkRange32Aux (f : ℕ → ℕ) (lo hi : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let wt := f k
    decide (lo ≤ wt ∧ wt ≤ hi) && checkRange32Aux f lo hi k

private theorem checkRange32Aux_eq_true (f : ℕ → ℕ) (lo hi : ℕ) :
    ∀ n, checkRange32Aux f lo hi n = true → ∀ k < n, lo ≤ f k ∧ f k ≤ hi
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [checkRange32Aux, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact checkRange32Aux_eq_true f lo hi n h.2 k (by omega)

private def fastSingleBitWeight256 (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ) (w b N : ℕ) : ℕ :=
  runPacked256 stepNat (N - 16) ((1 <<< b) <<< (32 * w)) 1

private def fastSingleBitWeight1 (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ) (w b N : ℕ) : ℕ :=
  runPacked1 stepNat (N - 16) ((1 <<< b) <<< (32 * w)) 1

private theorem fastExpandWeight256_singleBit (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ)
    (w : Fin 16) (b : Fin 32) (N : ℕ) :
    fastExpandWeight256 stepNat (singleBitMsg w b) N =
      fastSingleBitWeight256 stepNat w.val b.val N := by
  simp only [fastExpandWeight256, fastSingleBitWeight256, pack16_singleBit,
    initPackWeight_singleBit]

private theorem fastExpandWeight1_singleBit (stepNat : ℕ → ℕ → ℕ → ℕ → ℕ)
    (w : Fin 16) (b : Fin 32) (N : ℕ) :
    fastExpandWeight1 stepNat (singleBitMsg w b) N =
      fastSingleBitWeight1 stepNat w.val b.val N := by
  simp only [fastExpandWeight1, fastSingleBitWeight1, pack16_singleBit,
    initPackWeight_singleBit]

private theorem mod_sha1_40_bounds (w : Fin 16) :
    checkRange32Aux (fun b ↦ fastSingleBitWeight1 addSha1StepNat w.val b 40) 18 41 32 = true := by
  fin_cases w <;> decide

private theorem mod_sha1_80_w0 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 0 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w1 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 1 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w2 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 2 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w3 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 3 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w4 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 4 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w5 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 5 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w6 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 6 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w7 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 7 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w8 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 8 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w9 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 9 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w10 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 10 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w11 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 11 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w12 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 12 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w13 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 13 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w14 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 14 b 80) 247 354 32 = true := by decide
private theorem mod_sha1_80_w15 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight1 addSha1StepNat 15 b 80) 247 354 32 = true := by decide

/-- **Table 4, column 2 (`mod. SHA-1`, `paper.md:237–241`)**: over all 512 single-bit inputs,
40-step ADD-modified SHA-1 weights range over `[18, 41]` and 80-step weights range over
`[247, 354]`. -/
theorem table4_mod_sha1 :
    (∀ w b, 18 ≤ wordsWeight (addSha1Expand (singleBitMsg w b) 40) ∧
        wordsWeight (addSha1Expand (singleBitMsg w b) 40) ≤ 41) ∧
    (∃ w b, wordsWeight (addSha1Expand (singleBitMsg w b) 40) = 18) ∧
    (∃ w b, wordsWeight (addSha1Expand (singleBitMsg w b) 40) = 41) ∧
    (∀ w b, 247 ≤ wordsWeight (addSha1Expand (singleBitMsg w b) 80) ∧
        wordsWeight (addSha1Expand (singleBitMsg w b) 80) ≤ 354) ∧
    (∃ w b, wordsWeight (addSha1Expand (singleBitMsg w b) 80) = 247) ∧
    (∃ w b, wordsWeight (addSha1Expand (singleBitMsg w b) 80) = 354) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w b
    rw [addSha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ addSha1StepNat_eq _ 40 (by decide),
      fastExpandWeight1_singleBit]
    exact checkRange32Aux_eq_true _ 18 41 32 (mod_sha1_40_bounds w) b.val b.is_lt
  · refine ⟨12, 29, ?_⟩
    rw [addSha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ addSha1StepNat_eq _ 40 (by decide),
      fastExpandWeight1_singleBit]
    decide
  · refine ⟨2, 25, ?_⟩
    rw [addSha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ addSha1StepNat_eq _ 40 (by decide),
      fastExpandWeight1_singleBit]
    decide
  · intro w b
    rw [addSha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ addSha1StepNat_eq _ 80 (by decide),
      fastExpandWeight1_singleBit]
    refine checkRange32Aux_eq_true
      (fun b ↦ fastSingleBitWeight1 addSha1StepNat w.val b 80) 247 354 32 ?_ b.val b.is_lt
    fin_cases w
    · exact mod_sha1_80_w0
    · exact mod_sha1_80_w1
    · exact mod_sha1_80_w2
    · exact mod_sha1_80_w3
    · exact mod_sha1_80_w4
    · exact mod_sha1_80_w5
    · exact mod_sha1_80_w6
    · exact mod_sha1_80_w7
    · exact mod_sha1_80_w8
    · exact mod_sha1_80_w9
    · exact mod_sha1_80_w10
    · exact mod_sha1_80_w11
    · exact mod_sha1_80_w12
    · exact mod_sha1_80_w13
    · exact mod_sha1_80_w14
    · exact mod_sha1_80_w15
  · refine ⟨12, 29, ?_⟩
    rw [addSha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ addSha1StepNat_eq _ 80 (by decide),
      fastExpandWeight1_singleBit]
    decide
  · refine ⟨2, 30, ?_⟩
    rw [addSha1Expand_eq_expandSha1Words,
      wordsWeight_expandSha1Words_eq _ _ addSha1StepNat_eq _ 80 (by decide),
      fastExpandWeight1_singleBit]
    decide

private theorem mod_sha256_40_bounds (w : Fin 16) :
    checkRange32Aux (fun b ↦ fastSingleBitWeight256 xorSha256StepNat w.val b 40) 110 297 32 =
      true := by
  fin_cases w <;> decide

private theorem mod_sha256_64_w0 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 0 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w1 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 1 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w2 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 2 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w3 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 3 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w4 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 4 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w5 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 5 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w6 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 6 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w7 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 7 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w8 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 8 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w9 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 9 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w10 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 10 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w11 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 11 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w12 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 12 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w13 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 13 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w14 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 14 b 64) 467 694 32 = true := by decide
private theorem mod_sha256_64_w15 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 xorSha256StepNat 15 b 64) 467 694 32 = true := by decide

/-- **Table 4, column 3 (`mod. SHA-256`, XOR-linearised, `paper.md:237–241`)**: over all 512
single-bit inputs, 40-step weights range over `[110, 297]` and 64-step weights range over
`[467, 694]`. -/
theorem table4_mod_sha256 :
    (∀ w b, 110 ≤ wordsWeight (xorSha256Expand (singleBitMsg w b) 40) ∧
        wordsWeight (xorSha256Expand (singleBitMsg w b) 40) ≤ 297) ∧
    (∃ w b, wordsWeight (xorSha256Expand (singleBitMsg w b) 40) = 110) ∧
    (∃ w b, wordsWeight (xorSha256Expand (singleBitMsg w b) 40) = 297) ∧
    (∀ w b, 467 ≤ wordsWeight (xorSha256Expand (singleBitMsg w b) 64) ∧
        wordsWeight (xorSha256Expand (singleBitMsg w b) 64) ≤ 694) ∧
    (∃ w b, wordsWeight (xorSha256Expand (singleBitMsg w b) 64) = 467) ∧
    (∃ w b, wordsWeight (xorSha256Expand (singleBitMsg w b) 64) = 694) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w b
    rw [xorSha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ xorSha256StepNat_eq _ 40 (by decide),
      fastExpandWeight256_singleBit]
    exact checkRange32Aux_eq_true _ 110 297 32 (mod_sha256_40_bounds w) b.val b.is_lt
  · refine ⟨13, 16, ?_⟩
    rw [xorSha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ xorSha256StepNat_eq _ 40 (by decide),
      fastExpandWeight256_singleBit]
    decide
  · refine ⟨1, 6, ?_⟩
    rw [xorSha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ xorSha256StepNat_eq _ 40 (by decide),
      fastExpandWeight256_singleBit]
    decide
  · intro w b
    rw [xorSha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ xorSha256StepNat_eq _ 64 (by decide),
      fastExpandWeight256_singleBit]
    refine checkRange32Aux_eq_true
      (fun b ↦ fastSingleBitWeight256 xorSha256StepNat w.val b 64) 467 694 32 ?_ b.val b.is_lt
    fin_cases w
    · exact mod_sha256_64_w0
    · exact mod_sha256_64_w1
    · exact mod_sha256_64_w2
    · exact mod_sha256_64_w3
    · exact mod_sha256_64_w4
    · exact mod_sha256_64_w5
    · exact mod_sha256_64_w6
    · exact mod_sha256_64_w7
    · exact mod_sha256_64_w8
    · exact mod_sha256_64_w9
    · exact mod_sha256_64_w10
    · exact mod_sha256_64_w11
    · exact mod_sha256_64_w12
    · exact mod_sha256_64_w13
    · exact mod_sha256_64_w14
    · exact mod_sha256_64_w15
  · refine ⟨0, 15, ?_⟩
    rw [xorSha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ xorSha256StepNat_eq _ 64 (by decide),
      fastExpandWeight256_singleBit]
    decide
  · refine ⟨1, 28, ?_⟩
    rw [xorSha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ xorSha256StepNat_eq _ 64 (by decide),
      fastExpandWeight256_singleBit]
    decide

private theorem orig_sha256_40_bounds (w : Fin 16) :
    checkRange32Aux (fun b ↦ fastSingleBitWeight256 sha256StepNat w.val b 40) 137 307 32 =
      true := by
  fin_cases w <;> decide

private theorem orig_sha256_64_w0 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 0 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w1 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 1 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w2 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 2 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w3 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 3 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w4 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 4 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w5 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 5 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w6 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 6 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w7 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 7 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w8 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 8 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w9 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 9 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w10 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 10 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w11 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 11 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w12 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 12 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w13 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 13 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w14 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 14 b 64) 507 709 32 = true := by decide
private theorem orig_sha256_64_w15 : checkRange32Aux
    (fun b ↦ fastSingleBitWeight256 sha256StepNat 15 b 64) 507 709 32 = true := by decide

/-- **Table 4, column 4 (`orig. SHA-256`, `paper.md:237–241`)**: over all 512 single-bit inputs,
40-step weights range over `[137, 307]` and 64-step weights range over `[507, 709]`. -/
theorem table4_orig_sha256 :
    (∀ w b, 137 ≤ wordsWeight (sha256Expand (singleBitMsg w b) 40) ∧
        wordsWeight (sha256Expand (singleBitMsg w b) 40) ≤ 307) ∧
    (∃ w b, wordsWeight (sha256Expand (singleBitMsg w b) 40) = 137) ∧
    (∃ w b, wordsWeight (sha256Expand (singleBitMsg w b) 40) = 307) ∧
    (∀ w b, 507 ≤ wordsWeight (sha256Expand (singleBitMsg w b) 64) ∧
        wordsWeight (sha256Expand (singleBitMsg w b) 64) ≤ 709) ∧
    (∃ w b, wordsWeight (sha256Expand (singleBitMsg w b) 64) = 507) ∧
    (∃ w b, wordsWeight (sha256Expand (singleBitMsg w b) 64) = 709) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w b
    rw [sha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ sha256StepNat_eq _ 40 (by decide),
      fastExpandWeight256_singleBit]
    exact checkRange32Aux_eq_true _ 137 307 32 (orig_sha256_40_bounds w) b.val b.is_lt
  · refine ⟨13, 23, ?_⟩
    rw [sha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ sha256StepNat_eq _ 40 (by decide),
      fastExpandWeight256_singleBit]
    decide
  · refine ⟨1, 30, ?_⟩
    rw [sha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ sha256StepNat_eq _ 40 (by decide),
      fastExpandWeight256_singleBit]
    decide
  · intro w b
    rw [sha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ sha256StepNat_eq _ 64 (by decide),
      fastExpandWeight256_singleBit]
    refine checkRange32Aux_eq_true
      (fun b ↦ fastSingleBitWeight256 sha256StepNat w.val b 64) 507 709 32 ?_ b.val b.is_lt
    fin_cases w
    · exact orig_sha256_64_w0
    · exact orig_sha256_64_w1
    · exact orig_sha256_64_w2
    · exact orig_sha256_64_w3
    · exact orig_sha256_64_w4
    · exact orig_sha256_64_w5
    · exact orig_sha256_64_w6
    · exact orig_sha256_64_w7
    · exact orig_sha256_64_w8
    · exact orig_sha256_64_w9
    · exact orig_sha256_64_w10
    · exact orig_sha256_64_w11
    · exact orig_sha256_64_w12
    · exact orig_sha256_64_w13
    · exact orig_sha256_64_w14
    · exact orig_sha256_64_w15
  · refine ⟨13, 23, ?_⟩
    rw [sha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ sha256StepNat_eq _ 64 (by decide),
      fastExpandWeight256_singleBit]
    decide
  · refine ⟨1, 22, ?_⟩
    rw [sha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ sha256StepNat_eq _ 64 (by decide),
      fastExpandWeight256_singleBit]
    decide

/-! ### Section VI: Table 5 Low-Weight Codeword and Perturbation-Weight Threshold -/

/-- The 40-word expanded message of Table 5 (`paper.md:276–288`), read column-major with each
32-bit word converted from MSB-first (bit-reversed) hex presentation to standard LSB-first
`BitVec 32` orientation. -/
@[expose] def table5Words : Fin 40 → Word32 :=
  fun i ↦ match i.val with
    | 0 | 9 | 11 | 18 | 27 => 0x80000000#32
    | 10 | 17 => 0x11002000#32
    | 12 => 0x14044aa8#32
    | 13 => 0x00205000#32
    | 25 => 0x0a020000#32
    | _ => 0#32

/-- **Table 5 validity (`paper.md:253, 276–288`)**: `table5Words` is a valid 40-step
XOR-linearised SHA-256 expanded message. -/
theorem table5_isXorSha256Expanded : IsXorSha256Expanded table5Words := by
  have h : ∀ i : Fin 40, 16 ≤ i.val →
      table5Words i = xorSha256ExpStep (table5Words ⟨i.val - 2, by omega⟩)
        (table5Words ⟨i.val - 7, by omega⟩) (table5Words ⟨i.val - 15, by omega⟩)
        (table5Words ⟨i.val - 16, by omega⟩) := by
    decide
  exact h

/-- `wordsToBits table5Words` is a nonzero codeword in `xorSha256Code 40`. -/
theorem table5_mem_xorSha256Code :
    wordsToBits table5Words ∈ xorSha256Code 40 ∧ wordsToBits table5Words ≠ 0 := by
  refine ⟨(mem_xorSha256Code_iff (by decide) table5Words).mpr table5_isXorSha256Expanded, ?_⟩
  intro h
  have h0 := congr_fun h ⟨31, by decide⟩
  exact absurd h0 (by decide)

/-- **Table 5 Hamming weight (`paper.md:253`)**: `table5Words` has exact Hamming weight `26`
(strictly below the single-bit minimum `110` from Table 4). -/
theorem table5_hammingNorm :
    hammingNorm (wordsToBits table5Words) = 26 := by
  rw [hammingNorm_wordsToBits, wordsWeight_eq_sum]
  simp_rw [wordWeight_eq_swarPop]
  decide

/-- The minimum Hamming distance of the 40-step XOR-linearised SHA-256 code is at most `26`
(using `TauCeti`'s canonical `Set.hammingMinDist`). -/
theorem xorSha256Code40_hammingMinDist_le :
    Set.hammingMinDist (xorSha256Code 40 : Set (Fin (32 * 40) → ZMod 2)) ≤ 26 := by
  rw [← table5_hammingNorm]
  exact Set.hammingMinDist_le_hammingNorm (xorSha256Code 40).zero_mem
    table5_mem_xorSha256Code.1 table5_mem_xorSha256Code.2

/-- Extending the first 16 words of Table 5 to 64 steps yields a nonzero codeword of
`xorSha256Code 64` of exact Hamming weight `362` (strictly below the single-bit minimum `467`
from Table 4; `paper.md:257–259`). -/
theorem table5_extended64_low_weight :
    let W64 := xorSha256Expand (fun i : Fin 16 ↦ table5Words ⟨i.val, by omega⟩) 64
    wordsToBits W64 ∈ xorSha256Code 64 ∧
      wordsToBits W64 ≠ 0 ∧
      hammingNorm (wordsToBits W64) = 362 ∧
      Set.hammingMinDist (xorSha256Code 64 : Set (Fin (32 * 64) → ZMod 2)) ≤ 362 := by
  intro W64
  have hmem : wordsToBits W64 ∈ xorSha256Code 64 :=
    (mem_xorSha256Code_iff (by decide) W64).mpr (isRecurrence_expandWords xorSha256ExpStep _ 64)
  have hne : wordsToBits W64 ≠ 0 := by
    intro h
    have h0 := congr_fun h ⟨31, by decide⟩
    have hW0 : W64 ⟨0, by decide⟩ = 0x80000000#32 := by
      dsimp only [W64]
      rw [xorSha256Expand_eq_expandWords,
        expandWords_lt_sixteen _ _ 64 ⟨0, by decide⟩ (by decide)]
      rfl
    simp only [wordsToBits_apply, Pi.zero_apply] at h0
    have hidx : (⟨(⟨31, by decide⟩ : Fin (32 * 64)).val / 32, by omega⟩ : Fin 64) =
        ⟨0, by decide⟩ := rfl
    rw [hidx, hW0] at h0
    exact absurd h0 (by decide)
  have hwt : hammingNorm (wordsToBits W64) = 362 := by
    dsimp only [W64]
    rw [hammingNorm_wordsToBits, xorSha256Expand_eq_expandWords,
      wordsWeight_expandWords_eq _ _ xorSha256StepNat_eq _ 64 (by decide)]
    decide
  refine ⟨hmem, hne, hwt, ?_⟩
  rw [← hwt]
  exact Set.hammingMinDist_le_hammingNorm (xorSha256Code 64).zero_mem hmem hne

/-- **Section VI (`paper.md:268`)**: expanding Table 5 one step backward yields the nonzero word
`W_{-1} = W_{15} ⊕ σ₁(W_{13}) ⊕ W_8 ⊕ σ₀(W_0) = 0x33002800 ≠ 0`, confirming the paper's remark
that backward expansion generates nonzero words before step 0. -/
theorem table5_backward_step_nonzero :
    table5Words 15 ^^^ smallSigma1 (table5Words 13) ^^^ table5Words 8 ^^^
      smallSigma0 (table5Words 0) = 0x33002800#32 ∧
    (0x33002800#32 : Word32) ≠ 0#32 := by
  decide

/-- **Section VI (`paper.md:270`)**: perturbation-weight threshold with local-collision probability
`2^-39` vs. birthday bound `2^-128`: `(2^-39)^4 < 2^-128 < (2^-39)^3`. -/
theorem perturbation_weight_threshold :
    ((1 / 2 : ℚ) ^ 39) ^ 4 < (1 / 2 : ℚ) ^ 128 ∧
      (1 / 2 : ℚ) ^ 128 < ((1 / 2 : ℚ) ^ 39) ^ 3 := by
  norm_num

end Papers.arxiv_1402_1314
