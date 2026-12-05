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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_1402_1314.Defs
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Sections V--VI: S-Box Diffusion, Rotational Non-Invariance, and Code (`arXiv:1402.1314`)

This module formalizes Section V and the binary linear-code results of Section VI of Selvakumar &
Ratastogi, *"Study the function of building blocks in SHA Family"* (`arXiv:1402.1314`,
`paper.md:219–256`):

1. **Section V — S-box Hamming weight growth** (`paper.md:226`):
   - `wordWeight (smallSigma0 x) ≤ 3 * wordWeight x` and
     `wordWeight (smallSigma1 x) ≤ 3 * wordWeight x` for all `x : Word32` (and likewise for
     `bigSigma0`, `bigSigma1`).
   - Exact single-bit average weight comparison: `σ₀` has sum `93` (`93/32 < 3`) and `σ₁` has sum
     `86` (`86/32 < 3`), strictly below the three-rotation variants `smallSigma0Rot`,
     `smallSigma1Rot` which both achieve constant weight `3` (sum `96`).
2. **Section V — Rotational invariance vs. non-invariance** (`paper.md:227`):
   - Both SHA-1 (`sha1Expand`) and the three-rotation XOR-linearised SHA-256 variant
     (`xorSha256RotExpand`) are invariant under wordwise right rotation `ROTR^r` for every `r`.
   - Due to the bit-shifts `SHR³` and `SHR¹⁰` in `σ₀` and `σ₁`, neither XOR-linearised SHA-256
     nor original SHA-256 is invariant under ANY nontrivial rotation `0 < r % 32`.
3. **Section VI — Binary linear code over `ZMod 2`** (`paper.md:251–253`):
   - Constructs `xorSha256Code N : TauCeti.LinearCode (ZMod 2) (Fin (32 * N))` and its explicit
     `512 × 32N` generator matrix `xorSha256GeneratorMatrix N`
     (`TauCeti.LinearCode.IsGeneratorMatrix`), proves `Module.finrank (ZMod 2) (xorSha256Code N) =
     512` for all `16 ≤ N`, proves closure under XOR differences, and proves that original SHA-256
     is NOT XOR-linear.

Table 4 single-bit weight bounds and Table 5 low-weight codeword verification live in
`Papers.arxiv_1402_1314.ExpansionWeights`.

## Upstream reuse

- `TauCeti.LinearCode`, `TauCeti.LinearCode.IsGeneratorMatrix`, and `Matrix.generatedBy` from
  `TauCeti.InformationTheory.Coding.*`.
- `Cslib.Crypto.SHA2.Word32` and `Cslib.BitString.weight` via `Defs`.
-/

public section

namespace Papers.arxiv_1402_1314

open Cslib.Crypto.SHA2
open TauCeti
open scoped Matrix

/-! ### Section V: Hamming Weight Bounds for `σ₀`, `σ₁`, `Σ₀`, `Σ₁` -/

/-- Hamming weight is subadditive under bitwise XOR (`paper.md:226`). -/
theorem wordWeight_xor_le (x y : Word32) :
    wordWeight (x ^^^ y) ≤ wordWeight x + wordWeight y := by
  rw [wordWeight_eq_sum, wordWeight_eq_sum, wordWeight_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [BitVec.getElem_xor]
  cases x[i.val] <;> cases y[i.val] <;> decide

/-- Right rotation preserves Hamming weight (`paper.md:226`). -/
theorem wordWeight_rotateRight (x : Word32) (r : ℕ) :
    wordWeight (x.rotateRight r) = wordWeight x := by
  rw [wordWeight_eq_sum, wordWeight_eq_sum]
  let e : Fin 32 ≃ Fin 32 :=
    { toFun := fun i ↦ ⟨(i.val + r) % 32, Nat.mod_lt _ (by decide)⟩
      invFun := fun i ↦ ⟨(i.val + (32 - r % 32)) % 32, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  have hterm : ∀ i : Fin 32, ((x.rotateRight r)[i.val]).toNat = (x[(e i).val]).toNat := by
    intro i
    rw [getElem_rotateRight_eq_mod x r i.val i.is_lt]
    rfl
  simp_rw [hterm]
  exact Equiv.sum_comp e fun i : Fin 32 ↦ (x[i.val]).toNat

/-- Logical right shift never increases Hamming weight (`paper.md:226`). -/
theorem wordWeight_ushiftRight_le (x : Word32) (r : ℕ) :
    wordWeight (x >>> r) ≤ wordWeight x := by
  rw [wordWeight_eq_sum, wordWeight_eq_sum]
  let f : Fin 32 → Fin 32 := fun i ↦ ⟨(i.val + r) % 32, Nat.mod_lt _ (by decide)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval := congr_arg Fin.val hab
    dsimp [f] at hval
    ext
    omega
  have hle : ∀ i : Fin 32, ((x >>> r)[i.val]).toNat ≤ (x[(f i).val]).toNat := by
    intro i
    rw [BitVec.getElem_ushiftRight]
    by_cases h : r + i.val < 32
    · have hmod : (i.val + r) % 32 = r + i.val := by omega
      have hlsb : x.getLsbD (r + i.val) = x[r + i.val]'h := BitVec.getLsbD_eq_getElem h
      simp only [f, hmod, hlsb, le_refl]
    · have hlsb : x.getLsbD (r + i.val) = false :=
        BitVec.getLsbD_of_ge x (r + i.val) (Nat.le_of_not_lt h)
      simp only [hlsb, Bool.toNat_false, Nat.zero_le]
  calc
    ∑ i : Fin 32, ((x >>> r)[i.val]).toNat ≤ ∑ i : Fin 32, (x[(f i).val]).toNat :=
      Finset.sum_le_sum fun i _ ↦ hle i
    _ = ∑ i : Fin 32, (x[i.val]).toNat := by
      let e : Fin 32 ≃ Fin 32 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
      exact Equiv.sum_comp e fun i : Fin 32 ↦ (x[i.val]).toNat

/-- **Section V (`paper.md:226`)**: `σ₀` increases Hamming weight by at most a factor of `3`. -/
theorem wordWeight_smallSigma0_le (x : Word32) :
    wordWeight (smallSigma0 x) ≤ 3 * wordWeight x := by
  have h1 := wordWeight_xor_le (x.rotateRight 7 ^^^ x.rotateRight 18) (x >>> 3)
  have h2 := wordWeight_xor_le (x.rotateRight 7) (x.rotateRight 18)
  have hr7 := wordWeight_rotateRight x 7
  have hr18 := wordWeight_rotateRight x 18
  have hs3 := wordWeight_ushiftRight_le x 3
  change wordWeight ((x.rotateRight 7 ^^^ x.rotateRight 18) ^^^ (x >>> 3)) ≤ 3 * wordWeight x
  omega

/-- **Section V (`paper.md:226`)**: `σ₁` increases Hamming weight by at most a factor of `3`. -/
theorem wordWeight_smallSigma1_le (x : Word32) :
    wordWeight (smallSigma1 x) ≤ 3 * wordWeight x := by
  have h1 := wordWeight_xor_le (x.rotateRight 17 ^^^ x.rotateRight 19) (x >>> 10)
  have h2 := wordWeight_xor_le (x.rotateRight 17) (x.rotateRight 19)
  have hr17 := wordWeight_rotateRight x 17
  have hr19 := wordWeight_rotateRight x 19
  have hs10 := wordWeight_ushiftRight_le x 10
  change wordWeight ((x.rotateRight 17 ^^^ x.rotateRight 19) ^^^ (x >>> 10)) ≤ 3 * wordWeight x
  omega

/-- `Σ₀` increases Hamming weight by at most a factor of `3`. -/
theorem wordWeight_bigSigma0_le (x : Word32) :
    wordWeight (bigSigma0 x) ≤ 3 * wordWeight x := by
  have h1 := wordWeight_xor_le (x.rotateRight 2 ^^^ x.rotateRight 13) (x.rotateRight 22)
  have h2 := wordWeight_xor_le (x.rotateRight 2) (x.rotateRight 13)
  have hr2 := wordWeight_rotateRight x 2
  have hr13 := wordWeight_rotateRight x 13
  have hr22 := wordWeight_rotateRight x 22
  change wordWeight ((x.rotateRight 2 ^^^ x.rotateRight 13) ^^^ x.rotateRight 22) ≤
    3 * wordWeight x
  omega

/-- `Σ₁` increases Hamming weight by at most a factor of `3`. -/
theorem wordWeight_bigSigma1_le (x : Word32) :
    wordWeight (bigSigma1 x) ≤ 3 * wordWeight x := by
  have h1 := wordWeight_xor_le (x.rotateRight 6 ^^^ x.rotateRight 11) (x.rotateRight 25)
  have h2 := wordWeight_xor_le (x.rotateRight 6) (x.rotateRight 11)
  have hr6 := wordWeight_rotateRight x 6
  have hr11 := wordWeight_rotateRight x 11
  have hr25 := wordWeight_rotateRight x 25
  change wordWeight ((x.rotateRight 6 ^^^ x.rotateRight 11) ^^^ x.rotateRight 25) ≤
    3 * wordWeight x
  omega

/-- **Section V (`paper.md:226`)**: on single-bit inputs, replacing the bit-shift in `σ₀` or `σ₁`
with a third rotation strictly increases the average output Hamming weight (`93/32 < 3` for `σ₀`
and `86/32 < 3` for `σ₁`, versus constant `3 = 96/32` for the three-rotation variants). -/
theorem singleBit_sigma_weight_comparison :
    (∑ b : Fin 32, wordWeight (smallSigma0 (1#32 <<< b.val)) = 93) ∧
    (∑ b : Fin 32, wordWeight (smallSigma0Rot (1#32 <<< b.val)) = 96) ∧
    (∑ b : Fin 32, wordWeight (smallSigma1 (1#32 <<< b.val)) = 86) ∧
    (∑ b : Fin 32, wordWeight (smallSigma1Rot (1#32 <<< b.val)) = 96) := by
  simp_rw [wordWeight_eq_wordPopcount]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### Section V: Rotational Invariance (SHA-1 / 3-Rotation) vs. Non-Invariance (SHA-256) -/

/-- Bit indexing formula for left rotation on `BitVec w`. -/
theorem getElem_rotateLeft_eq_mod {w : ℕ} (x : BitVec w) (r i : ℕ) (hi : i < w) :
    (x.rotateLeft r)[i] = x[(i + (w - r % w)) % w]'(Nat.mod_lt _ (by omega)) := by
  rw [BitVec.getElem_rotateLeft]
  have hw : 0 < w := by omega
  have hrm : r % w < w := Nat.mod_lt r hw
  split_ifs with h
  · congr 1
    have h1 : i + (w - r % w) < w := by omega
    rw [Nat.mod_eq_of_lt h1]
    omega
  · congr 1
    have h1 : i + (w - r % w) = w + (i - r % w) := by omega
    have h2 : i - r % w < w := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]

/-- Left and right rotations commute on `BitVec w`. -/
theorem rotateLeft_rotateRight_comm {w : ℕ} (x : BitVec w) (a b : ℕ) :
    (x.rotateRight b).rotateLeft a = (x.rotateLeft a).rotateRight b := by
  ext i hi
  have hw : 0 < w := by omega
  rw [getElem_rotateLeft_eq_mod _ a i hi,
    getElem_rotateRight_eq_mod x b ((i + (w - a % w)) % w) (Nat.mod_lt _ hw),
    getElem_rotateRight_eq_mod _ b i hi,
    getElem_rotateLeft_eq_mod x a ((i + b) % w) (Nat.mod_lt _ hw)]
  congr 1
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.add_assoc,
    Nat.add_comm (w - a % w) b]

/-- **Section V (`paper.md:227`)**: original SHA-1 message expansion is invariant under wordwise
right rotation `ROTR^r` for every `r`. -/
theorem sha1Expand_rotateRight (M : Fin 16 → Word32) (N r : ℕ) :
    sha1Expand (fun j ↦ (M j).rotateRight r) N =
      fun i ↦ (sha1Expand M N i).rotateRight r := by
  funext i
  rcases i with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h16 : n < 16
    · simp only [sha1Expand_eq_expandSha1Words, expandSha1Words_lt_sixteen _ _ N ⟨n, hn⟩ h16]
    · have hge : 16 ≤ n := Nat.le_of_not_lt h16
      simp only [sha1Expand_eq_expandSha1Words] at ih ⊢
      rw [expandSha1Words_ge_sixteen _ _ N ⟨n, hn⟩ hge,
        expandSha1Words_ge_sixteen _ _ N ⟨n, hn⟩ hge]
      simp only [sha1ExpStep_eq]
      rw [ih (n - 3) (by omega) (by omega), ih (n - 8) (by omega) (by omega),
        ih (n - 14) (by omega) (by omega), ih (n - 16) (by omega) (by omega)]
      simp only [← rotateRight_xor, rotateLeft_rotateRight_comm]

/-- **Section V (`paper.md:227`)**: if the bit-shifts in `σ₀, σ₁` were replaced by rotations,
XOR-linearised SHA-256 expansion would also be invariant under wordwise rotation. -/
theorem xorSha256RotExpand_rotateRight (M : Fin 16 → Word32) (N r : ℕ) :
    xorSha256RotExpand (fun j ↦ (M j).rotateRight r) N =
      fun i ↦ (xorSha256RotExpand M N i).rotateRight r := by
  funext i
  rcases i with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h16 : n < 16
    · simp only [xorSha256RotExpand_eq_expandWords, expandWords_lt_sixteen _ _ N ⟨n, hn⟩ h16]
    · have hge : 16 ≤ n := Nat.le_of_not_lt h16
      simp only [xorSha256RotExpand_eq_expandWords] at ih ⊢
      rw [expandWords_ge_sixteen _ _ N ⟨n, hn⟩ hge, expandWords_ge_sixteen _ _ N ⟨n, hn⟩ hge]
      simp only [xorSha256RotExpStep_eq]
      rw [ih (n - 2) (by omega) (by omega), ih (n - 7) (by omega) (by omega),
        ih (n - 15) (by omega) (by omega), ih (n - 16) (by omega) (by omega)]
      simp only [smallSigma0Rot_rotateRight, smallSigma1Rot_rotateRight, ← rotateRight_xor]

private theorem rotateRight_mod32 (x : Word32) (r : ℕ) :
    x.rotateRight r = x.rotateRight (r % 32) := by
  ext i hi
  rw [getElem_rotateRight_eq_mod x r i hi, getElem_rotateRight_eq_mod x (r % 32) i hi]
  congr 1
  omega

private theorem smallSigma0_not_comm_rotateRight (k : Fin 32) (hk : 0 < k.val) :
    ∃ x : Word32, (smallSigma0 x).rotateRight k.val ≠ smallSigma0 (x.rotateRight k.val) := by
  refine ⟨if k.val < 3 then 1#32 <<< 3 else 1#32 <<< k.val, ?_⟩
  fin_cases k
  · exact absurd hk (by decide)
  all_goals decide

/-- Right rotation of `0#32` is `0#32`. -/
theorem zero_rotateRight (r : ℕ) : (0#32 : Word32).rotateRight r = 0#32 := by
  ext i hi
  rw [getElem_rotateRight_eq_mod]
  simp

private theorem smallSigma0_zero_bv : smallSigma0 0#32 = 0#32 := by decide

private theorem smallSigma1_zero_bv : smallSigma1 0#32 = 0#32 := by decide

/-- **Section V (`paper.md:227`)**: due to the bit-shift in `σ₀`, rotating expanded message words
is NOT preserved by the XOR-linearised SHA-256 message expansion for ANY nontrivial rotation
`0 < r % 32`. -/
theorem xorSha256Expand_not_rotateRight_invariant (r : ℕ) (hr : 0 < r % 32) :
    ∃ M : Fin 16 → Word32,
      ¬ IsXorSha256Expanded (fun i : Fin 64 ↦ (xorSha256Expand M 64 i).rotateRight r) := by
  rcases smallSigma0_not_comm_rotateRight ⟨r % 32, Nat.mod_lt _ (by decide)⟩ hr with ⟨x, hx⟩
  refine ⟨fun j : Fin 16 ↦ if j = 1 then x else 0#32, fun hrot ↦ hx ?_⟩
  have h16 := hrot ⟨16, by decide⟩ (by decide)
  have hval : ∀ (n : ℕ) (hn : n < 16),
      xorSha256Expand (fun k : Fin 16 ↦ if k = 1 then x else 0#32) 64 ⟨n, by omega⟩ =
        if (⟨n, hn⟩ : Fin 16) = 1 then x else 0#32 :=
    fun n hn ↦ expandWords_lt_sixteen xorSha256ExpStep _ 64 ⟨n, by omega⟩ hn
  have h16_lhs : xorSha256Expand (fun k : Fin 16 ↦ if k = 1 then x else 0#32) 64 ⟨16, by decide⟩ =
      smallSigma0 x := by
    rw [xorSha256Expand_eq_expandWords, expandWords_ge_sixteen _ _ 64 ⟨16, by decide⟩ (by decide)]
    simp only [xorSha256ExpStep_eq]
    change smallSigma1 (xorSha256Expand _ 64 ⟨14, by decide⟩) ^^^
      xorSha256Expand _ 64 ⟨9, by decide⟩ ^^^
      smallSigma0 (xorSha256Expand _ 64 ⟨1, by decide⟩) ^^^
      xorSha256Expand _ 64 ⟨0, by decide⟩ = smallSigma0 x
    rw [hval 14 (by decide), hval 9 (by decide), hval 1 (by decide), hval 0 (by decide)]
    simp only [show (⟨14, by decide⟩ : Fin 16) ≠ 1 by decide,
      show (⟨9, by decide⟩ : Fin 16) ≠ 1 by decide,
      show (⟨1, by decide⟩ : Fin 16) = 1 by decide,
      show (⟨0, by decide⟩ : Fin 16) ≠ 1 by decide, ↓reduceIte, smallSigma1_zero_bv,
      BitVec.zero_xor, BitVec.xor_zero]
  dsimp only at h16
  simp only [xorSha256ExpStep_eq] at h16
  rw [h16_lhs, hval 14 (by decide), hval 9 (by decide), hval 1 (by decide),
    hval 0 (by decide)] at h16
  simp only [show (⟨14, by decide⟩ : Fin 16) ≠ 1 by decide,
    show (⟨9, by decide⟩ : Fin 16) ≠ 1 by decide,
    show (⟨1, by decide⟩ : Fin 16) = 1 by decide,
    show (⟨0, by decide⟩ : Fin 16) ≠ 1 by decide, ↓reduceIte, zero_rotateRight,
    smallSigma1_zero_bv, BitVec.zero_xor, BitVec.xor_zero] at h16
  rw [rotateRight_mod32 (smallSigma0 x) r, rotateRight_mod32 x r] at h16
  exact h16

/-- Original SHA-256 message expansion is likewise not invariant under any nontrivial rotation
`0 < r % 32`. -/
theorem sha256Expand_not_rotateRight_invariant (r : ℕ) (hr : 0 < r % 32) :
    ∃ M : Fin 16 → Word32,
      ¬ IsSha256Expanded (fun i : Fin 64 ↦ (sha256Expand M 64 i).rotateRight r) := by
  rcases smallSigma0_not_comm_rotateRight ⟨r % 32, Nat.mod_lt _ (by decide)⟩ hr with ⟨x, hx⟩
  refine ⟨fun j : Fin 16 ↦ if j = 1 then x else 0#32, fun hrot ↦ hx ?_⟩
  have h16 := hrot ⟨16, by decide⟩ (by decide)
  have hval : ∀ (n : ℕ) (hn : n < 16),
      sha256Expand (fun k : Fin 16 ↦ if k = 1 then x else 0#32) 64 ⟨n, by omega⟩ =
        if (⟨n, hn⟩ : Fin 16) = 1 then x else 0#32 :=
    fun n hn ↦ expandWords_lt_sixteen sha256ExpStep _ 64 ⟨n, by omega⟩ hn
  have h16_lhs : sha256Expand (fun k : Fin 16 ↦ if k = 1 then x else 0#32) 64 ⟨16, by decide⟩ =
      smallSigma0 x := by
    rw [sha256Expand_eq_expandWords, expandWords_ge_sixteen _ _ 64 ⟨16, by decide⟩ (by decide)]
    simp only [sha256ExpStep_eq]
    change smallSigma1 (sha256Expand _ 64 ⟨14, by decide⟩) +
      sha256Expand _ 64 ⟨9, by decide⟩ +
      smallSigma0 (sha256Expand _ 64 ⟨1, by decide⟩) +
      sha256Expand _ 64 ⟨0, by decide⟩ = smallSigma0 x
    rw [hval 14 (by decide), hval 9 (by decide), hval 1 (by decide), hval 0 (by decide)]
    simp only [show (⟨14, by decide⟩ : Fin 16) ≠ 1 by decide,
      show (⟨9, by decide⟩ : Fin 16) ≠ 1 by decide,
      show (⟨1, by decide⟩ : Fin 16) = 1 by decide,
      show (⟨0, by decide⟩ : Fin 16) ≠ 1 by decide, ↓reduceIte, smallSigma1_zero_bv,
      BitVec.zero_add, BitVec.add_zero]
  dsimp only at h16
  simp only [sha256ExpStep_eq] at h16
  rw [h16_lhs, hval 14 (by decide), hval 9 (by decide), hval 1 (by decide),
    hval 0 (by decide)] at h16
  simp only [show (⟨14, by decide⟩ : Fin 16) ≠ 1 by decide,
    show (⟨9, by decide⟩ : Fin 16) ≠ 1 by decide,
    show (⟨1, by decide⟩ : Fin 16) = 1 by decide,
    show (⟨0, by decide⟩ : Fin 16) ≠ 1 by decide, ↓reduceIte, zero_rotateRight,
    smallSigma1_zero_bv, BitVec.zero_add, BitVec.add_zero] at h16
  rw [rotateRight_mod32 (smallSigma0 x) r, rotateRight_mod32 x r] at h16
  exact h16

/-! ### Section VI: Binary Linear Code for XOR-Linearised SHA-256 (`paper.md:251–253`) -/

/-- `xorSha256Expand` is linear with respect to bitwise XOR. -/
theorem xorSha256Expand_xor (M₁ M₂ : Fin 16 → Word32) (N : ℕ) :
    xorSha256Expand (fun j ↦ M₁ j ^^^ M₂ j) N =
      fun i ↦ xorSha256Expand M₁ N i ^^^ xorSha256Expand M₂ N i := by
  funext i
  rcases i with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h16 : n < 16
    · simp only [xorSha256Expand_eq_expandWords, expandWords_lt_sixteen _ _ N ⟨n, hn⟩ h16]
    · have hge : 16 ≤ n := Nat.le_of_not_lt h16
      simp only [xorSha256Expand_eq_expandWords] at ih ⊢
      rw [expandWords_ge_sixteen _ _ N ⟨n, hn⟩ hge, expandWords_ge_sixteen _ _ N ⟨n, hn⟩ hge,
        expandWords_ge_sixteen _ _ N ⟨n, hn⟩ hge]
      simp only [xorSha256ExpStep_eq]
      rw [ih (n - 2) (by omega) (by omega), ih (n - 7) (by omega) (by omega),
        ih (n - 15) (by omega) (by omega), ih (n - 16) (by omega) (by omega),
        smallSigma1_xor, smallSigma0_xor]
      ext b hb
      simp only [BitVec.getElem_xor]
      cases (smallSigma1 (expandWords xorSha256ExpStep M₁ N ⟨n - 2, by omega⟩))[b] <;>
        cases (smallSigma1 (expandWords xorSha256ExpStep M₂ N ⟨n - 2, by omega⟩))[b] <;>
        cases (expandWords xorSha256ExpStep M₁ N ⟨n - 7, by omega⟩)[b] <;>
        cases (expandWords xorSha256ExpStep M₂ N ⟨n - 7, by omega⟩)[b] <;>
        cases (smallSigma0 (expandWords xorSha256ExpStep M₁ N ⟨n - 15, by omega⟩))[b] <;>
        cases (smallSigma0 (expandWords xorSha256ExpStep M₂ N ⟨n - 15, by omega⟩))[b] <;>
        cases (expandWords xorSha256ExpStep M₁ N ⟨n - 16, by omega⟩)[b] <;>
        cases (expandWords xorSha256ExpStep M₂ N ⟨n - 16, by omega⟩)[b] <;> rfl

/-- `xorSha256Expand` maps the zero message to the zero expanded vector. -/
theorem xorSha256Expand_zero (N : ℕ) :
    xorSha256Expand (fun _ : Fin 16 ↦ 0#32) N = fun _ ↦ 0#32 := by
  funext i
  rcases i with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h16 : n < 16
    · simp only [xorSha256Expand_eq_expandWords, expandWords_lt_sixteen _ _ N ⟨n, hn⟩ h16]
    · have hge : 16 ≤ n := Nat.le_of_not_lt h16
      simp only [xorSha256Expand_eq_expandWords] at ih ⊢
      rw [expandWords_ge_sixteen _ _ N ⟨n, hn⟩ hge]
      simp only [xorSha256ExpStep_eq]
      rw [ih (n - 2) (by omega) (by omega), ih (n - 7) (by omega) (by omega),
        ih (n - 15) (by omega) (by omega), ih (n - 16) (by omega) (by omega),
        smallSigma1_zero_bv, smallSigma0_zero_bv]
      rfl

private theorem bitsToWords_add {N : ℕ} (u v : Fin (32 * N) → ZMod 2) :
    bitsToWords (u + v) = fun i ↦ bitsToWords u i ^^^ bitsToWords v i := by
  have h := wordsToBits_xor (bitsToWords u) (bitsToWords v)
  rw [wordsToBits_bitsToWords, wordsToBits_bitsToWords] at h
  have h2 := congr_arg bitsToWords h.symm
  rw [bitsToWords_wordsToBits] at h2
  exact h2

private theorem bitsToWords_zero {N : ℕ} :
    bitsToWords (0 : Fin (32 * N) → ZMod 2) = fun _ ↦ 0#32 := by
  have h := congr_arg bitsToWords (wordsToBits_zero (N := N))
  rw [bitsToWords_wordsToBits] at h
  exact h.symm

/-- The `ZMod 2`-linear encoding map `(Fin 512 → ZMod 2) →ₗ[ZMod 2] (Fin (32 * N) → ZMod 2)`
for the `N`-step XOR-linearised SHA-256 message expansion (`paper.md:251`). -/
def xorSha256EncodeLin (N : ℕ) :
    (Fin 512 → ZMod 2) →ₗ[ZMod 2] (Fin (32 * N) → ZMod 2) where
  toFun v := wordsToBits (xorSha256Expand (bitsToWords (N := 16) v) N)
  map_add' u v := by
    rw [bitsToWords_add, xorSha256Expand_xor, wordsToBits_xor]
  map_smul' c v := by
    have hc : c = 0 ∨ c = 1 := by
      have hlt : c.val < 2 := ZMod.val_lt c
      have hcases : c.val = 0 ∨ c.val = 1 := by omega
      rcases hcases with h0 | h1
      · left; exact (ZMod.val_eq_zero _).mp h0
      · right
        have hcast := ZMod.natCast_zmod_val c
        rw [h1, Nat.cast_one] at hcast
        exact hcast.symm
    rcases hc with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply, bitsToWords_zero, xorSha256Expand_zero]
      exact wordsToBits_zero
    · simp only [one_smul, RingHom.id_apply]

/-- The `N`-step XOR-linearised SHA-256 message expansion code over `ZMod 2` as a canonical
`TauCeti.LinearCode (ZMod 2) (Fin (32 * N))` (`paper.md:251`). -/
def xorSha256Code (N : ℕ) : TauCeti.LinearCode (ZMod 2) (Fin (32 * N)) :=
  LinearMap.range (xorSha256EncodeLin N)

/-- The `512 × 32N` generator matrix `G` of `xorSha256Code N` (`paper.md:251`). -/
def xorSha256GeneratorMatrix (N : ℕ) : Matrix (Fin 512) (Fin (32 * N)) (ZMod 2) :=
  Matrix.of fun r c ↦ xorSha256EncodeLin N (Pi.single r 1) c

/-- **Section VI (`paper.md:251`)**: `xorSha256GeneratorMatrix N` is a generator matrix of
`xorSha256Code N` in the canonical `TauCeti.LinearCode.IsGeneratorMatrix` sense. -/
theorem xorSha256Code_isGeneratorMatrix (N : ℕ) :
    (xorSha256Code N).IsGeneratorMatrix (xorSha256GeneratorMatrix N) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def]
  ext x
  rw [Matrix.mem_generatedBy_iff]
  simp only [xorSha256Code, LinearMap.mem_range]
  have hmul : ∀ a : Fin 512 → ZMod 2, a ᵥ* xorSha256GeneratorMatrix N = xorSha256EncodeLin N a := by
    intro a
    have ha : a = ∑ r : Fin 512, a r • Pi.single r (1 : ZMod 2) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    conv_rhs => rw [ha, map_sum]
    funext c
    simp only [Matrix.vecMul, dotProduct, xorSha256GeneratorMatrix, Matrix.of_apply,
      Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, (hmul a).symm⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, hmul a⟩

/-- For `16 ≤ N`, `xorSha256EncodeLin N` is injective. -/
theorem xorSha256EncodeLin_injective {N : ℕ} (hN : 16 ≤ N) :
    Function.Injective (xorSha256EncodeLin N) := by
  intro u v h
  have hhead : ∀ i : Fin 16, bitsToWords (N := 16) u i = bitsToWords (N := 16) v i := by
    intro i
    have hw := congr_arg bitsToWords h
    simp only [xorSha256EncodeLin, LinearMap.coe_mk, AddHom.coe_mk, bitsToWords_wordsToBits] at hw
    have hi := congr_fun hw ⟨i.val, by omega⟩
    rw [xorSha256Expand_eq_expandWords, expandWords_lt_sixteen _ _ N ⟨i.val, by omega⟩ i.is_lt,
      xorSha256Expand_eq_expandWords, expandWords_lt_sixteen _ _ N ⟨i.val, by omega⟩ i.is_lt] at hi
    exact hi
  have hfun : bitsToWords (N := 16) u = bitsToWords (N := 16) v := funext hhead
  have hback := congr_arg wordsToBits hfun
  rw [wordsToBits_bitsToWords, wordsToBits_bitsToWords] at hback
  exact hback

/-- **Section VI (`paper.md:251`)**: for every `N ≥ 16`, `xorSha256Code N` has `ZMod 2`-dimension
`512`. -/
theorem xorSha256Code_finrank {N : ℕ} (hN : 16 ≤ N) :
    Module.finrank (ZMod 2) (xorSha256Code N) = 512 := by
  rw [xorSha256Code, LinearMap.finrank_range_of_inj (xorSha256EncodeLin_injective hN),
    Module.finrank_fin_fun]

/-- Membership characterization: a binary word `wordsToBits W` lies in `xorSha256Code N` iff `W`
satisfies the XOR-linearised SHA-256 recurrence. -/
theorem mem_xorSha256Code_iff {N : ℕ} (hN : 16 ≤ N) (W : Fin N → Word32) :
    wordsToBits W ∈ xorSha256Code N ↔ IsXorSha256Expanded W := by
  constructor
  · rintro ⟨v, hv⟩
    have hW : xorSha256Expand (bitsToWords (N := 16) v) N = W := by
      have h := congr_arg bitsToWords hv
      simpa only [xorSha256EncodeLin, LinearMap.coe_mk, AddHom.coe_mk,
        bitsToWords_wordsToBits] using h
    rw [← hW]
    exact isRecurrence_expandWords xorSha256ExpStep _ N
  · intro hW
    refine ⟨wordsToBits (fun i : Fin 16 ↦ W ⟨i.val, by omega⟩), ?_⟩
    simp only [xorSha256EncodeLin, LinearMap.coe_mk, AddHom.coe_mk, bitsToWords_wordsToBits]
    congr 1
    exact (eq_expandWords_of_isRecurrence xorSha256ExpStep hN hW).symm

/-- **Section VI (`paper.md:253`)**: every bitwise XOR difference of two XOR-linearised expanded
messages is a codeword in `xorSha256Code N`. -/
theorem xorSha256_diff_mem_code (M₁ M₂ : Fin 16 → Word32) (N : ℕ) :
    wordsToBits (fun i ↦ xorSha256Expand M₁ N i ^^^ xorSha256Expand M₂ N i) ∈
      xorSha256Code N := by
  refine ⟨wordsToBits (fun j ↦ M₁ j ^^^ M₂ j), ?_⟩
  simp only [xorSha256EncodeLin, LinearMap.coe_mk, AddHom.coe_mk, bitsToWords_wordsToBits,
    xorSha256Expand_xor]

/-- **Section VI (`paper.md:251`)**: due to the nonlinear modular addition, the original SHA-256
message expansion is NOT a linear code over `ZMod 2` (it is not closed under bitwise XOR). -/
theorem sha256_not_xor_linear :
    ∃ M₁ M₂ : Fin 16 → Word32,
      ¬ IsSha256Expanded (fun i : Fin 64 ↦ sha256Expand M₁ 64 i ^^^ sha256Expand M₂ 64 i) := by
  let M₁ : Fin 16 → Word32 := fun j ↦ if j = 0 ∨ j = 9 then 1#32 else 0#32
  let M₂ : Fin 16 → Word32 := fun j ↦ if j = 0 then 1#32 else 0#32
  refine ⟨M₁, M₂, fun h ↦ ?_⟩
  have h16 := h ⟨16, by decide⟩ (by decide)
  exact absurd h16 (by decide)

end Papers.arxiv_1402_1314
