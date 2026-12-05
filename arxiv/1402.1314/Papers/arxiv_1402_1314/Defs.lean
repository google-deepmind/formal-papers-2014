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

public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.BitVec
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for SHA-256 Building-Block Analysis (`arXiv:1402.1314`)

This module defines the SHA-256 compression function, Boolean round functions (`maj`, `ch`),
S-boxes (`Σ₀`, `Σ₁`, `σ₀`, `σ₁`), message-expansion recurrences (standard SHA-256, ADD-linear,
XOR-linear, and SHA-1 comparison variants), delay operators (`Delay^a`, `Delay_n^a`), and
Hamming-weight / bit-encoding bridges corresponding to Sections II--VI of
Selvakumar & Ratastogi, *"Study the function of building blocks in SHA Family"*
(`arXiv:1402.1314`).

## Upstream reuse

- `Cslib.Crypto.SHA2.Word32`, `Cslib.Crypto.SHA2.SHA256State`, and
  `Cslib.Crypto.SHA2.sha256Constants` from `CslibFrontier.Crypto.Primitives.Hash.SHA2`.
- `Cslib.BitString.weight` and `Cslib.BitString.equivBitVec` from
  `CslibFrontier.Foundations.Data.BitString.{Weight,BitVec}`.
- `hammingNorm` from `Mathlib.InformationTheory.Hamming` and `CommRing (BitVec w)` from
  `Mathlib.Data.BitVec`.

## Main definitions

- `ChainingVars`: eight chaining registers `(A, B, C, D, E, F, G, H)` with equivalence to
  `Cslib.Crypto.SHA2.SHA256State`.
- `maj`, `ch`, `majBit`, `chBit`: bitwise and single-bit SHA-256 Boolean functions.
- `bigSigma0`, `bigSigma1`, `smallSigma0`, `smallSigma1`, `smallSigma0Rot`, `smallSigma1Rot`:
  SHA-256 S-boxes and three-rotation comparison functions.
- `expandWords`, `IsRecurrence`, `sha256Expand`, `addLinearExpand`, `xorSha256Expand`,
  `xorSha256RotExpand`, `sha1Expand`, `addSha1Expand`: linear-time computable message expansions.
- `sha256StepWith`, `sha256CompressN`, `addLinearStep`, `addLinearRun`, `addLinearCompress`,
  `noSboxStep`, `noSboxCompress`: parameterized compression functions.
- `delay`, `delayTrunc`: zero-prefix delay operators from Section III.
- `wordWeight`, `wordsWeight`, `wordsToBits`, `bitsToWords`: Hamming weight and `ZMod 2` encoding.
-/

public section

namespace Papers.arxiv_1402_1314

open Cslib.Crypto.SHA2

/-! ### Chaining Variables -/

/-- The eight chaining variables `(A, B, C, D, E, F, G, H)` of a SHA-256-type compression
function over an arbitrary register type `R` (`paper.md`, Section II, line 28). -/
@[ext]
structure ChainingVars (R : Type*) where
  /-- Register `A`. -/
  a : R
  /-- Register `B`. -/
  b : R
  /-- Register `C`. -/
  c : R
  /-- Register `D`. -/
  d : R
  /-- Register `E`. -/
  e : R
  /-- Register `F`. -/
  f : R
  /-- Register `G`. -/
  g : R
  /-- Register `H`. -/
  h : R
  deriving DecidableEq, Repr

namespace ChainingVars

section Algebraic

variable {R : Type*}

instance [Zero R] : Zero (ChainingVars R) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance [Add R] : Add (ChainingVars R) :=
  ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d,
    x.e + y.e, x.f + y.f, x.g + y.g, x.h + y.h⟩⟩

instance [Neg R] : Neg (ChainingVars R) :=
  ⟨fun x ↦ ⟨-x.a, -x.b, -x.c, -x.d, -x.e, -x.f, -x.g, -x.h⟩⟩

instance [Sub R] : Sub (ChainingVars R) :=
  ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d,
    x.e - y.e, x.f - y.f, x.g - y.g, x.h - y.h⟩⟩

instance [AddCommGroup R] : AddCommGroup (ChainingVars R) where
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  add_comm x y := by ext <;> exact add_comm _ _

@[simp] theorem zero_a [Zero R] : (0 : ChainingVars R).a = 0 := rfl
@[simp] theorem zero_b [Zero R] : (0 : ChainingVars R).b = 0 := rfl
@[simp] theorem zero_c [Zero R] : (0 : ChainingVars R).c = 0 := rfl
@[simp] theorem zero_d [Zero R] : (0 : ChainingVars R).d = 0 := rfl
@[simp] theorem zero_e [Zero R] : (0 : ChainingVars R).e = 0 := rfl
@[simp] theorem zero_f [Zero R] : (0 : ChainingVars R).f = 0 := rfl
@[simp] theorem zero_g [Zero R] : (0 : ChainingVars R).g = 0 := rfl
@[simp] theorem zero_h [Zero R] : (0 : ChainingVars R).h = 0 := rfl

@[simp] theorem add_a [Add R] (x y : ChainingVars R) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b [Add R] (x y : ChainingVars R) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c [Add R] (x y : ChainingVars R) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_d [Add R] (x y : ChainingVars R) : (x + y).d = x.d + y.d := rfl
@[simp] theorem add_e [Add R] (x y : ChainingVars R) : (x + y).e = x.e + y.e := rfl
@[simp] theorem add_f [Add R] (x y : ChainingVars R) : (x + y).f = x.f + y.f := rfl
@[simp] theorem add_g [Add R] (x y : ChainingVars R) : (x + y).g = x.g + y.g := rfl
@[simp] theorem add_h [Add R] (x y : ChainingVars R) : (x + y).h = x.h + y.h := rfl

@[simp] theorem sub_a [Sub R] (x y : ChainingVars R) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b [Sub R] (x y : ChainingVars R) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c [Sub R] (x y : ChainingVars R) : (x - y).c = x.c - y.c := rfl
@[simp] theorem sub_d [Sub R] (x y : ChainingVars R) : (x - y).d = x.d - y.d := rfl
@[simp] theorem sub_e [Sub R] (x y : ChainingVars R) : (x - y).e = x.e - y.e := rfl
@[simp] theorem sub_f [Sub R] (x y : ChainingVars R) : (x - y).f = x.f - y.f := rfl
@[simp] theorem sub_g [Sub R] (x y : ChainingVars R) : (x - y).g = x.g - y.g := rfl
@[simp] theorem sub_h [Sub R] (x y : ChainingVars R) : (x - y).h = x.h - y.h := rfl

/-- Coordinatewise scalar multiplication on chaining variables. -/
def smul {S : Type*} [SMul S R] (c : S) (x : ChainingVars R) : ChainingVars R :=
  ⟨c • x.a, c • x.b, c • x.c, c • x.d, c • x.e, c • x.f, c • x.g, c • x.h⟩

@[simp] theorem smul_a {S : Type*} [SMul S R] (c : S) (x : ChainingVars R) :
    (smul c x).a = c • x.a := by rfl
@[simp] theorem smul_b {S : Type*} [SMul S R] (c : S) (x : ChainingVars R) :
    (smul c x).b = c • x.b := by rfl
@[simp] theorem smul_c {S : Type*} [SMul S R] (c : S) (x : ChainingVars R) :
    (smul c x).c = c • x.c := by rfl
@[simp] theorem smul_d {S : Type*} [SMul S R] (c : S) (x : ChainingVars R) :
    (smul c x).d = c • x.d := by rfl
@[simp] theorem smul_e {S : Type*} [SMul S R] (c : S) (x : ChainingVars R) :
    (smul c x).e = c • x.e := by rfl
@[simp] theorem smul_f {S : Type*} [SMul S R] (c : S) (x : ChainingVars R) :
    (smul c x).f = c • x.f := by rfl
@[simp] theorem smul_g {S : Type*} [SMul S R] (c : S) (x : ChainingVars R) :
    (smul c x).g = c • x.g := by rfl
@[simp] theorem smul_h {S : Type*} [SMul S R] (c : S) (x : ChainingVars R) :
    (smul c x).h = c • x.h := by rfl

/-- Equivalence between `ChainingVars Word32` and the upstream `Cslib.Crypto.SHA2.SHA256State`. -/
def equivSHA256State : ChainingVars Word32 ≃ SHA256State where
  toFun s := #v[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]
  invFun v := ⟨v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]⟩
  left_inv s := by cases s; rfl
  right_inv v := by
    ext i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega

end Algebraic

end ChainingVars

/-! ### Bitwise Boolean Functions and SHA-256 S-Boxes (Section II) -/

/-- Single-bit majority function `(a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)`. -/
@[expose] def majBit (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- Single-bit choice function `(e ∧ f) ∨ (¬e ∧ g)`. -/
@[expose] def chBit (e f g : Bool) : Bool :=
  (e && f) || ((!e) && g)

/-- Bitwise majority function on 32-bit words (`paper.md`, Section II, line 31):
`Maj(A, B, C) = (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)`. -/
@[expose] def maj (a b c : Word32) : Word32 :=
  (a &&& b) ||| (a &&& c) ||| (b &&& c)

/-- Bitwise choice function on 32-bit words (`paper.md`, Section II, line 32):
`Ch(E, F, G) = (E ∧ F) ∨ (¬E ∧ G)`. -/
@[expose] def ch (e f g : Word32) : Word32 :=
  (e &&& f) ||| ((~~~ e) &&& g)

/-- Equivalence between the OR-form and FIPS 180-2 XOR-form of `majBit`. -/
theorem majBit_eq_xor (a b c : Bool) :
    majBit a b c = xor (xor (a && b) (a && c)) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Equivalence between the OR-form and FIPS 180-2 XOR-form of `chBit`. -/
theorem chBit_eq_xor (e f g : Bool) :
    chBit e f g = xor (e && f) ((!e) && g) := by
  cases e <;> cases f <;> cases g <;> rfl

/-- Equivalence between the paper's OR-form and the FIPS 180-2 / `Cslib.Crypto.SHA2` XOR-form
of `maj`. -/
theorem maj_eq_xor (a b c : Word32) :
    maj a b c = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  ext i hi
  simp only [maj, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_xor]
  exact majBit_eq_xor a[i] b[i] c[i]

/-- Equivalence between the paper's OR-form and the FIPS 180-2 / `Cslib.Crypto.SHA2` XOR-form
of `ch`. -/
theorem ch_eq_xor (e f g : Word32) :
    ch e f g = (e &&& f) ^^^ ((~~~ e) &&& g) := by
  ext i hi
  simp only [ch, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor]
  exact chBit_eq_xor e[i] f[i] g[i]

/-- Bit-level projection of `maj`. -/
theorem getElem_maj (a b c : Word32) (i : ℕ) (hi : i < 32) :
    (maj a b c)[i] = majBit a[i] b[i] c[i] := by
  simp only [maj, majBit, BitVec.getElem_or, BitVec.getElem_and]

/-- Bit-level projection of `ch`. -/
theorem getElem_ch (e f g : Word32) (i : ℕ) (hi : i < 32) :
    (ch e f g)[i] = chBit e[i] f[i] g[i] := by
  simp only [ch, chBit, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]

/-- SHA-256 compression S-box `Σ₀(x) = ROTR²(x) ⊕ ROTR¹³(x) ⊕ ROTR²²(x)`
(`paper.md`, Section II, line 38). -/
@[expose] def bigSigma0 (x : Word32) : Word32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

/-- SHA-256 compression S-box `Σ₁(x) = ROTR⁶(x) ⊕ ROTR¹¹(x) ⊕ ROTR²⁵(x)`
(`paper.md`, Section II, line 39). -/
@[expose] def bigSigma1 (x : Word32) : Word32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- SHA-256 message-expansion S-box `σ₀(x) = ROTR⁷(x) ⊕ ROTR¹⁸(x) ⊕ SHR³(x)`
(`paper.md`, Section II, line 57). -/
@[expose] def smallSigma0 (x : Word32) : Word32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

/-- SHA-256 message-expansion S-box `σ₁(x) = ROTR¹⁷(x) ⊕ ROTR¹⁹(x) ⊕ SHR¹⁰(x)`
(`paper.md`, Section II, line 57). -/
@[expose] def smallSigma1 (x : Word32) : Word32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-- Three-rotation variant of `σ₀` replacing `SHR³` by `ROTR³` (Section V, `paper.md:226`). -/
@[expose] def smallSigma0Rot (x : Word32) : Word32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x.rotateRight 3

/-- Three-rotation variant of `σ₁` replacing `SHR¹⁰` by `ROTR¹⁰` (Section V, `paper.md:226`). -/
@[expose] def smallSigma1Rot (x : Word32) : Word32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x.rotateRight 10

/-- `BitVec.rotateRight` distributes over bitwise XOR. -/
theorem rotateRight_xor {w : ℕ} (x y : BitVec w) (r : ℕ) :
    (x ^^^ y).rotateRight r = x.rotateRight r ^^^ y.rotateRight r := by
  ext i hi
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_xor]
  split <;> rfl

/-- `BitVec.rotateLeft` distributes over bitwise XOR. -/
theorem rotateLeft_xor {w : ℕ} (x y : BitVec w) (r : ℕ) :
    (x ^^^ y).rotateLeft r = x.rotateLeft r ^^^ y.rotateLeft r := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  split <;> rfl

/-- Right logical shift distributes over bitwise XOR. -/
theorem ushiftRight_xor {w : ℕ} (x y : BitVec w) (r : ℕ) :
    (x ^^^ y) >>> r = (x >>> r) ^^^ (y >>> r) := by
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_xor, BitVec.getLsbD_xor]

/-- Bit `i` of `x.rotateRight r` is bit `(i + r) % w` of `x`. -/
theorem getElem_rotateRight_eq_mod {w : ℕ} (x : BitVec w) (r i : ℕ) (hi : i < w) :
    (x.rotateRight r)[i] = x[(i + r) % w]'(Nat.mod_lt _ (by omega)) := by
  rw [BitVec.getElem_rotateRight]
  have hw : 0 < w := by omega
  have hrm : r % w < w := Nat.mod_lt r hw
  split_ifs with h
  · congr 1
    have h1 : i + r % w < w := by omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt h1]
    omega
  · congr 1
    have h1 : i + r % w = w + (i - (w - r % w)) := by omega
    have h2 : i - (w - r % w) < w := by omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi, h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]

/-- Successive right rotations compose additively. -/
theorem rotateRight_rotateRight {w : ℕ} (x : BitVec w) (r s : ℕ) :
    (x.rotateRight r).rotateRight s = x.rotateRight (r + s) := by
  ext i hi
  have hw : 0 < w := by omega
  rw [getElem_rotateRight_eq_mod _ s i hi,
    getElem_rotateRight_eq_mod x r ((i + s) % w) (Nat.mod_lt _ hw),
    getElem_rotateRight_eq_mod x (r + s) i hi]
  congr 1
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm s r]

/-- `smallSigma0` expansion in terms of right rotations and logical shift. -/
theorem smallSigma0_eq (x : Word32) :
    smallSigma0 x = x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3) := rfl

/-- `smallSigma1` expansion in terms of right rotations and logical shift. -/
theorem smallSigma1_eq (x : Word32) :
    smallSigma1 x = x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10) := rfl

/-- `smallSigma0` is linear over bitwise XOR. -/
theorem smallSigma0_xor (x y : Word32) :
    smallSigma0 (x ^^^ y) = smallSigma0 x ^^^ smallSigma0 y := by
  ext i hi
  simp only [smallSigma0, rotateRight_xor, ushiftRight_xor, BitVec.getElem_xor]
  cases (x.rotateRight 7)[i] <;> cases (y.rotateRight 7)[i] <;>
    cases (x.rotateRight 18)[i] <;> cases (y.rotateRight 18)[i] <;>
    cases (x >>> 3)[i] <;> cases (y >>> 3)[i] <;> rfl

/-- `smallSigma1` is linear over bitwise XOR. -/
theorem smallSigma1_xor (x y : Word32) :
    smallSigma1 (x ^^^ y) = smallSigma1 x ^^^ smallSigma1 y := by
  ext i hi
  simp only [smallSigma1, rotateRight_xor, ushiftRight_xor, BitVec.getElem_xor]
  cases (x.rotateRight 17)[i] <;> cases (y.rotateRight 17)[i] <;>
    cases (x.rotateRight 19)[i] <;> cases (y.rotateRight 19)[i] <;>
    cases (x >>> 10)[i] <;> cases (y >>> 10)[i] <;> rfl

@[simp] theorem smallSigma0_zero : smallSigma0 0#32 = 0#32 := by decide
@[simp] theorem smallSigma1_zero : smallSigma1 0#32 = 0#32 := by decide
@[simp] theorem smallSigma0Rot_zero : smallSigma0Rot 0#32 = 0#32 := by decide
@[simp] theorem smallSigma1Rot_zero : smallSigma1Rot 0#32 = 0#32 := by decide

/-- `smallSigma0Rot` commutes with `rotateRight`. -/
theorem smallSigma0Rot_rotateRight (x : Word32) (r : ℕ) :
    smallSigma0Rot (x.rotateRight r) = (smallSigma0Rot x).rotateRight r := by
  simp only [smallSigma0Rot, rotateRight_xor, rotateRight_rotateRight, Nat.add_comm]

/-- `smallSigma1Rot` commutes with `rotateRight`. -/
theorem smallSigma1Rot_rotateRight (x : Word32) (r : ℕ) :
    smallSigma1Rot (x.rotateRight r) = (smallSigma1Rot x).rotateRight r := by
  simp only [smallSigma1Rot, rotateRight_xor, rotateRight_rotateRight, Nat.add_comm]

/-! ### Message Expansions and Recurrence Predicates (Equation (1)) -/

/-- A sequence `W : Fin N → α` satisfies the 4-tap SHA-256-shaped recurrence determined by `step`
(`paper.md`, Equation (1), line 48). -/
@[expose] def IsRecurrence {α : Type*} (step : α → α → α → α → α) {N : ℕ} (W : Fin N → α) : Prop :=
  ∀ i : Fin N, (hi : 16 ≤ i.val) →
    W i = step (W ⟨i.val - 2, by omega⟩) (W ⟨i.val - 7, by omega⟩)
      (W ⟨i.val - 15, by omega⟩) (W ⟨i.val - 16, by omega⟩)

/-- Linear-time memoized vector builder for the 4-tap SHA-256 recurrence. -/
@[expose] def expandVectorAux {α : Type*} (step : α → α → α → α → α)
    (M : Fin 16 → α) : (k : ℕ) → Vector α (16 + k)
  | 0 => Vector.ofFn M
  | k + 1 =>
    let prev := expandVectorAux step M k
    let next := step
      (prev[16 + k - 2]'(by omega))
      (prev[16 + k - 7]'(by omega))
      (prev[16 + k - 15]'(by omega))
      (prev[16 + k - 16]'(by omega))
    prev.push next

private theorem expandVectorAux_getElem_of_lt {α : Type*} (step : α → α → α → α → α)
    (M : Fin 16 → α) :
    ∀ (k k' i : ℕ) (hi : i < 16 + k) (hk : i < 16 + k'),
      k ≤ k' → (expandVectorAux step M k')[i] = (expandVectorAux step M k)[i] := by
  intro k k' i hi hk hle
  induction hle with
  | refl => rfl
  | @step m hkm ih =>
    have hm : i < 16 + m := Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hkm 16)
    calc
      (expandVectorAux step M (m + 1))[i] = (expandVectorAux step M m)[i] := by
        simp only [expandVectorAux, Vector.getElem_push_lt hm]
      _ = (expandVectorAux step M k)[i] := ih hm

/-- Expand a 16-word message block `M` to `N` words according to the 4-tap recurrence `step`
(`paper.md`, Equation (1), line 48). -/
@[expose] def expandWords {α : Type*} (step : α → α → α → α → α)
    (M : Fin 16 → α) (N : ℕ) : Fin N → α :=
  let v := expandVectorAux step M (N - 16)
  fun i ↦ v[i.val]'(by omega)

/-- The first 16 words of `expandWords` equal the input message block `M`. -/
theorem expandWords_lt_sixteen {α : Type*} (step : α → α → α → α → α)
    (M : Fin 16 → α) (N : ℕ) (i : Fin N) (hi : i.val < 16) :
    expandWords step M N i = M ⟨i.val, hi⟩ := by
  dsimp only [expandWords]
  have h0 := expandVectorAux_getElem_of_lt step M 0 (N - 16) i.val (by omega) (by omega)
    (Nat.zero_le _)
  rw [h0]
  simp [expandVectorAux]

/-- For `16 ≤ i`, `expandWords` satisfies the defining recurrence (1). -/
theorem expandWords_ge_sixteen {α : Type*} (step : α → α → α → α → α)
    (M : Fin 16 → α) (N : ℕ) (i : Fin N) (hi : 16 ≤ i.val) :
    expandWords step M N i =
      step (expandWords step M N ⟨i.val - 2, by omega⟩)
        (expandWords step M N ⟨i.val - 7, by omega⟩)
        (expandWords step M N ⟨i.val - 15, by omega⟩)
        (expandWords step M N ⟨i.val - 16, by omega⟩) := by
  dsimp only [expandWords]
  set k := i.val - 16 with hk_def
  have h16k : 16 + k = i.val := by omega
  have hstep : (expandVectorAux step M (N - 16))[i.val]'(by omega) =
      (expandVectorAux step M (k + 1))[i.val]'(by omega) :=
    expandVectorAux_getElem_of_lt step M (k + 1) (N - 16) i.val (by omega) (by omega) (by omega)
  rw [hstep]
  have hpush : (expandVectorAux step M (k + 1))[i.val]'(by omega) =
      step ((expandVectorAux step M k)[i.val - 2]'(by omega))
        ((expandVectorAux step M k)[i.val - 7]'(by omega))
        ((expandVectorAux step M k)[i.val - 15]'(by omega))
        ((expandVectorAux step M k)[i.val - 16]'(by omega)) := by
    simp only [expandVectorAux, Vector.getElem_push]
    simp only [← h16k, lt_self_iff_false, ↓reduceDIte]
  rw [hpush]
  congr 1
  · exact (expandVectorAux_getElem_of_lt step M k (N - 16) (i.val - 2)
      (by omega) (by omega) (by omega)).symm
  · exact (expandVectorAux_getElem_of_lt step M k (N - 16) (i.val - 7)
      (by omega) (by omega) (by omega)).symm
  · exact (expandVectorAux_getElem_of_lt step M k (N - 16) (i.val - 15)
      (by omega) (by omega) (by omega)).symm
  · exact (expandVectorAux_getElem_of_lt step M k (N - 16) (i.val - 16)
      (by omega) (by omega) (by omega)).symm

/-- `expandWords` satisfies `IsRecurrence`. -/
theorem isRecurrence_expandWords {α : Type*} (step : α → α → α → α → α)
    (M : Fin 16 → α) (N : ℕ) : IsRecurrence step (expandWords step M N) :=
  fun i hi ↦ expandWords_ge_sixteen step M N i hi

/-- Uniqueness: any sequence satisfying `IsRecurrence` equals `expandWords` of its first 16
words. -/
theorem eq_expandWords_of_isRecurrence {α : Type*} (step : α → α → α → α → α)
    {N : ℕ} (hN : 16 ≤ N) {W : Fin N → α} (hW : IsRecurrence step W) :
    W = expandWords step (fun i : Fin 16 ↦ W ⟨i.val, by omega⟩) N := by
  funext i
  rcases i with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h16 : n < 16
    · rw [expandWords_lt_sixteen step _ N ⟨n, hn⟩ h16]
    · have hge : 16 ≤ n := Nat.le_of_not_lt h16
      rw [hW ⟨n, hn⟩ hge, expandWords_ge_sixteen step _ N ⟨n, hn⟩ hge]
      rw [ih (n - 2) (by omega) (by omega), ih (n - 7) (by omega) (by omega),
        ih (n - 15) (by omega) (by omega), ih (n - 16) (by omega) (by omega)]

/-- Original SHA-256 message-expansion step (`paper.md`, Equation (1), line 48). -/
@[expose] def sha256ExpStep (w2 w7 w15 w16 : Word32) : Word32 :=
  smallSigma1 w2 + w7 + smallSigma0 w15 + w16

/-- ADD-linear message-expansion step `W_{i-2} + W_{i-7} + W_{i-15} + W_{i-16}` over any additive
group (`paper.md`, Equations (1)--(2)). -/
@[expose] def addLinearExpStep {R : Type*} [Add R] (w2 w7 w15 w16 : R) : R :=
  w2 + w7 + w15 + w16

/-- XOR-linearised SHA-256 message-expansion step (`paper.md`, Section VI, line 233). -/
@[expose] def xorSha256ExpStep (w2 w7 w15 w16 : Word32) : Word32 :=
  smallSigma1 w2 ^^^ w7 ^^^ smallSigma0 w15 ^^^ w16

/-- Three-rotation XOR-linearised SHA-256 step (`SHR` replaced by `ROTR`, Section V). -/
@[expose] def xorSha256RotExpStep (w2 w7 w15 w16 : Word32) : Word32 :=
  smallSigma1Rot w2 ^^^ w7 ^^^ smallSigma0Rot w15 ^^^ w16

/-- Original SHA-256 message expansion to `N` words. -/
@[expose] def sha256Expand (M : Fin 16 → Word32) (N : ℕ) : Fin N → Word32 :=
  expandWords sha256ExpStep M N

/-- ADD-linear SHA-256 message expansion to `N` words over any additive group `R`. -/
@[expose] def addLinearExpand {R : Type*} [Add R] (M : Fin 16 → R) (N : ℕ) : Fin N → R :=
  expandWords addLinearExpStep M N

/-- XOR-linearised SHA-256 message expansion to `N` words. -/
@[expose] def xorSha256Expand (M : Fin 16 → Word32) (N : ℕ) : Fin N → Word32 :=
  expandWords xorSha256ExpStep M N

/-- Three-rotation XOR-linearised SHA-256 message expansion to `N` words. -/
@[expose] def xorSha256RotExpand (M : Fin 16 → Word32) (N : ℕ) : Fin N → Word32 :=
  expandWords xorSha256RotExpStep M N

theorem sha256ExpStep_eq (w2 w7 w15 w16 : Word32) :
    sha256ExpStep w2 w7 w15 w16 = smallSigma1 w2 + w7 + smallSigma0 w15 + w16 := rfl

theorem addLinearExpStep_eq {R : Type*} [Add R] (w2 w7 w15 w16 : R) :
    addLinearExpStep w2 w7 w15 w16 = w2 + w7 + w15 + w16 := rfl

theorem xorSha256ExpStep_eq (w2 w7 w15 w16 : Word32) :
    xorSha256ExpStep w2 w7 w15 w16 = smallSigma1 w2 ^^^ w7 ^^^ smallSigma0 w15 ^^^ w16 := rfl

theorem xorSha256RotExpStep_eq (w2 w7 w15 w16 : Word32) :
    xorSha256RotExpStep w2 w7 w15 w16 =
      smallSigma1Rot w2 ^^^ w7 ^^^ smallSigma0Rot w15 ^^^ w16 := rfl

theorem sha256Expand_eq_expandWords (M : Fin 16 → Word32) (N : ℕ) :
    sha256Expand M N = expandWords sha256ExpStep M N := rfl

theorem xorSha256Expand_eq_expandWords (M : Fin 16 → Word32) (N : ℕ) :
    xorSha256Expand M N = expandWords xorSha256ExpStep M N := rfl

theorem xorSha256RotExpand_eq_expandWords (M : Fin 16 → Word32) (N : ℕ) :
    xorSha256RotExpand M N = expandWords xorSha256RotExpStep M N := rfl

/-- Predicate: `W` is a valid ADD-linear expanded message of length `N`. -/
abbrev IsAddLinearExpanded {R : Type*} [Add R] {N : ℕ} (W : Fin N → R) : Prop :=
  IsRecurrence addLinearExpStep W

/-- Predicate: `W` is a valid XOR-linearised SHA-256 expanded message of length `N`. -/
abbrev IsXorSha256Expanded {N : ℕ} (W : Fin N → Word32) : Prop :=
  IsRecurrence xorSha256ExpStep W

/-- Predicate: `W` is a valid original SHA-256 expanded message of length `N`. -/
abbrev IsSha256Expanded {N : ℕ} (W : Fin N → Word32) : Prop :=
  IsRecurrence sha256ExpStep W

/-- Linear-time memoized vector builder for SHA-1 message expansions (`taps -3, -8, -14, -16`). -/
@[expose] def expandSha1VectorAux (step : Word32 → Word32 → Word32 → Word32 → Word32)
    (M : Fin 16 → Word32) : (k : ℕ) → Vector Word32 (16 + k)
  | 0 => Vector.ofFn M
  | k + 1 =>
    let prev := expandSha1VectorAux step M k
    let next := step
      (prev[16 + k - 3]'(by omega))
      (prev[16 + k - 8]'(by omega))
      (prev[16 + k - 14]'(by omega))
      (prev[16 + k - 16]'(by omega))
    prev.push next

/-- Generic SHA-1-shaped message expansion to `N` words (`paper.md`, Table 4, line 233). -/
@[expose] def expandSha1Words (step : Word32 → Word32 → Word32 → Word32 → Word32)
    (M : Fin 16 → Word32) (N : ℕ) : Fin N → Word32 :=
  let v := expandSha1VectorAux step M (N - 16)
  fun i ↦ v[i.val]'(by omega)

/-- Original SHA-1 message expansion step `ROTL¹(W_{i-3} ⊕ W_{i-8} ⊕ W_{i-14} ⊕ W_{i-16})`. -/
@[expose] def sha1ExpStep (w3 w8 w14 w16 : Word32) : Word32 :=
  (w3 ^^^ w8 ^^^ w14 ^^^ w16).rotateLeft 1

/-- Modified SHA-1 message expansion step with modular addition modulo `2^32`
(`paper.md`, Section VI, line 233). -/
@[expose] def addSha1ExpStep (w3 w8 w14 w16 : Word32) : Word32 :=
  (w3 + w8 + w14 + w16).rotateLeft 1

/-- Original SHA-1 message expansion to `N` words. -/
@[expose] def sha1Expand (M : Fin 16 → Word32) (N : ℕ) : Fin N → Word32 :=
  expandSha1Words sha1ExpStep M N

/-- Modified (ADD) SHA-1 message expansion to `N` words. -/
@[expose] def addSha1Expand (M : Fin 16 → Word32) (N : ℕ) : Fin N → Word32 :=
  expandSha1Words addSha1ExpStep M N

private theorem expandSha1VectorAux_getElem_of_lt
    (step : Word32 → Word32 → Word32 → Word32 → Word32) (M : Fin 16 → Word32) :
    ∀ (k k' i : ℕ) (hi : i < 16 + k) (hk : i < 16 + k'),
      k ≤ k' → (expandSha1VectorAux step M k')[i] = (expandSha1VectorAux step M k)[i] := by
  intro k k' i hi hk hle
  induction hle with
  | refl => rfl
  | @step m hkm ih =>
    have hm : i < 16 + m := Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hkm 16)
    calc
      (expandSha1VectorAux step M (m + 1))[i] = (expandSha1VectorAux step M m)[i] := by
        simp only [expandSha1VectorAux, Vector.getElem_push_lt hm]
      _ = (expandSha1VectorAux step M k)[i] := ih hm

/-- First 16 words of `expandSha1Words` agree with the input block `M`. -/
theorem expandSha1Words_lt_sixteen
    (step : Word32 → Word32 → Word32 → Word32 → Word32)
    (M : Fin 16 → Word32) (N : ℕ) (i : Fin N) (hi : i.val < 16) :
    expandSha1Words step M N i = M ⟨i.val, hi⟩ := by
  dsimp only [expandSha1Words]
  have h0 := expandSha1VectorAux_getElem_of_lt step M 0 (N - 16) i.val (by omega) (by omega)
    (Nat.zero_le _)
  rw [h0]
  simp [expandSha1VectorAux]

/-- Recurrence relation satisfied by `expandSha1Words` for `i ≥ 16`. -/
theorem expandSha1Words_ge_sixteen
    (step : Word32 → Word32 → Word32 → Word32 → Word32)
    (M : Fin 16 → Word32) (N : ℕ) (i : Fin N) (hi : 16 ≤ i.val) :
    expandSha1Words step M N i =
      step (expandSha1Words step M N ⟨i.val - 3, by omega⟩)
        (expandSha1Words step M N ⟨i.val - 8, by omega⟩)
        (expandSha1Words step M N ⟨i.val - 14, by omega⟩)
        (expandSha1Words step M N ⟨i.val - 16, by omega⟩) := by
  dsimp only [expandSha1Words]
  set k := i.val - 16 with hk_def
  have h16k : 16 + k = i.val := by omega
  have hstep := expandSha1VectorAux_getElem_of_lt step M (k + 1) (N - 16) i.val
    (by omega) (by omega) (by omega)
  rw [hstep]
  have hpush : (expandSha1VectorAux step M (k + 1))[i.val]'(by omega) =
      step ((expandSha1VectorAux step M k)[i.val - 3]'(by omega))
        ((expandSha1VectorAux step M k)[i.val - 8]'(by omega))
        ((expandSha1VectorAux step M k)[i.val - 14]'(by omega))
        ((expandSha1VectorAux step M k)[i.val - 16]'(by omega)) := by
    simp only [expandSha1VectorAux, Vector.getElem_push]
    simp only [← h16k, lt_self_iff_false, ↓reduceDIte]
  rw [hpush]
  congr 1
  · exact (expandSha1VectorAux_getElem_of_lt step M k (N - 16) (i.val - 3)
      (by omega) (by omega) (by omega)).symm
  · exact (expandSha1VectorAux_getElem_of_lt step M k (N - 16) (i.val - 8)
      (by omega) (by omega) (by omega)).symm
  · exact (expandSha1VectorAux_getElem_of_lt step M k (N - 16) (i.val - 14)
      (by omega) (by omega) (by omega)).symm
  · exact (expandSha1VectorAux_getElem_of_lt step M k (N - 16) (i.val - 16)
      (by omega) (by omega) (by omega)).symm

theorem sha1ExpStep_eq (w3 w8 w14 w16 : Word32) :
    sha1ExpStep w3 w8 w14 w16 = (w3 ^^^ w8 ^^^ w14 ^^^ w16).rotateLeft 1 := rfl

theorem addSha1ExpStep_eq (w3 w8 w14 w16 : Word32) :
    addSha1ExpStep w3 w8 w14 w16 = (w3 + w8 + w14 + w16).rotateLeft 1 := rfl

theorem sha1Expand_eq_expandSha1Words (M : Fin 16 → Word32) (N : ℕ) :
    sha1Expand M N = expandSha1Words sha1ExpStep M N := rfl

theorem addSha1Expand_eq_expandSha1Words (M : Fin 16 → Word32) (N : ℕ) :
    addSha1Expand M N = expandSha1Words addSha1ExpStep M N := rfl

/-! ### Delay Operators (Section III, lines 101--108) -/

/-- `Delay^a(s)`: prepends `a` zero elements to `s : Fin n → α` (`paper.md:103`). -/
@[expose] def delay {α : Type*} [Zero α] (a : ℕ) {n : ℕ} (s : Fin n → α) : Fin (n + a) → α :=
  fun i ↦ if h : i.val < a then 0 else s ⟨i.val - a, by omega⟩

/-- `Delay_m^a(s)`: prepends `a` zero elements to `s` and truncates to the first `m` entries
(`paper.md:107`). -/
@[expose] def delayTrunc {α : Type*} [Zero α] (m a : ℕ) {n : ℕ} (s : Fin n → α) : Fin m → α :=
  fun i ↦ if h : a ≤ i.val ∧ i.val - a < n then s ⟨i.val - a, h.2⟩ else 0

@[simp] theorem delay_lt {α : Type*} [Zero α] (a : ℕ) {n : ℕ} (s : Fin n → α)
    (i : Fin (n + a)) (hi : i.val < a) : delay a s i = 0 := by
  simp [delay, hi]

@[simp] theorem delay_ge {α : Type*} [Zero α] (a : ℕ) {n : ℕ} (s : Fin n → α)
    (i : Fin (n + a)) (hi : a ≤ i.val) : delay a s i = s ⟨i.val - a, by omega⟩ := by
  have h : ¬ i.val < a := by omega
  simp [delay, h]

@[simp] theorem delayTrunc_lt {α : Type*} [Zero α] (m a : ℕ) {n : ℕ} (s : Fin n → α)
    (i : Fin m) (hi : i.val < a) : delayTrunc m a s i = 0 := by
  have h : ¬ (a ≤ i.val ∧ i.val - a < n) := by omega
  simp [delayTrunc, h]

@[simp] theorem delayTrunc_ge {α : Type*} [Zero α] (m a : ℕ) {n : ℕ} (s : Fin n → α)
    (i : Fin m) (h1 : a ≤ i.val) (h2 : i.val - a < n) :
    delayTrunc m a s i = s ⟨i.val - a, h2⟩ := by
  simp [delayTrunc, h1, h2]

@[simp] theorem delayTrunc_zero {α : Type*} [Zero α] (n : ℕ) (s : Fin n → α) :
    delayTrunc n 0 s = s := by
  funext i
  simp [delayTrunc]

/-! ### Parameterized Compression Function (Sections II--IV) -/

/-- One step of a SHA-256-type compression function parameterized by S-boxes `S0, S1` and
round functions `majFn, chFn` (`paper.md`, Figure 1 / Section II). -/
@[expose] def sha256StepWith {R : Type*} [Add R]
    (S0 S1 : R → R) (majFn chFn : R → R → R → R)
    (s : ChainingVars R) (k w : R) : ChainingVars R :=
  let t1 := s.h + S1 s.e + chFn s.e s.f s.g + k + w
  let t2 := S0 s.a + majFn s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- Iterate `N` steps of a compression step function on schedules `K` and `W`. -/
@[expose] def runStepsAux {R : Type*}
    (stepFn : ChainingVars R → R → R → ChainingVars R)
    {N : ℕ} (K W : Fin N → R) (init : ChainingVars R) : (m : ℕ) → m ≤ N → ChainingVars R
  | 0, _ => init
  | m + 1, hm =>
    stepFn (runStepsAux stepFn K W init m (by omega)) (K ⟨m, hm⟩) (W ⟨m, hm⟩)

/-- Execute all `N` steps of a SHA-256-type compression function (working registers before
feed-forward). -/
@[expose] def runSteps {R : Type*}
    (stepFn : ChainingVars R → R → R → ChainingVars R)
    {N : ℕ} (K W : Fin N → R) (init : ChainingVars R) : ChainingVars R :=
  runStepsAux stepFn K W init N le_rfl

/-- One step of standard SHA-256 (`paper.md`, Section II). -/
@[expose] def sha256Step (s : ChainingVars Word32) (k w : Word32) : ChainingVars Word32 :=
  sha256StepWith bigSigma0 bigSigma1 maj ch s k w

/-- One step of the ADD-linearised SHA-256 variant (`paper.md`, Equations (2)--(3)):
`Σ₀ = Σ₁ = id` and `Maj(x, y, z) = Ch(x, y, z) = x + y + z`. -/
@[expose] def addLinearStep {R : Type*} [Add R]
    (s : ChainingVars R) (k w : R) : ChainingVars R :=
  sha256StepWith id id (fun x y z ↦ x + y + z) (fun x y z ↦ x + y + z) s k w

/-- Full `N`-step ADD-linear compression function (with feed-forward addition of `init`) taking
a 16-word message block `M`. -/
@[expose] def addLinearCompress {R : Type*} [Add R] {N : ℕ}
    (K : Fin N → R) (init : ChainingVars R) (M : Fin 16 → R) : ChainingVars R :=
  init + runSteps addLinearStep K (addLinearExpand M N) init

theorem runSteps_eq_aux {R : Type*}
    (stepFn : ChainingVars R → R → R → ChainingVars R)
    {N : ℕ} (K W : Fin N → R) (init : ChainingVars R) :
    runSteps stepFn K W init = runStepsAux stepFn K W init N le_rfl := rfl

theorem runStepsAux_zero {R : Type*}
    (stepFn : ChainingVars R → R → R → ChainingVars R)
    {N : ℕ} (K W : Fin N → R) (init : ChainingVars R) (hm : 0 ≤ N) :
    runStepsAux stepFn K W init 0 hm = init := rfl

theorem runStepsAux_succ {R : Type*}
    (stepFn : ChainingVars R → R → R → ChainingVars R)
    {N : ℕ} (K W : Fin N → R) (init : ChainingVars R) (m : ℕ) (hm : m + 1 ≤ N) :
    runStepsAux stepFn K W init (m + 1) hm =
      stepFn (runStepsAux stepFn K W init m (by omega)) (K ⟨m, hm⟩) (W ⟨m, hm⟩) := rfl

theorem addLinearStep_eq {R : Type*} [Add R] (s : ChainingVars R) (k w : R) :
    addLinearStep s k w =
      let t1 := s.h + s.e + (s.e + s.f + s.g) + k + w
      let t2 := s.a + (s.a + s.b + s.c)
      ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩ := rfl

theorem addLinearCompress_eq {R : Type*} [Add R] {N : ℕ}
    (K : Fin N → R) (init : ChainingVars R) (M : Fin 16 → R) :
    addLinearCompress K init M = init + runSteps addLinearStep K (addLinearExpand M N) init := rfl

/-- One step of the S-box-free SHA-256 variant (`paper.md`, Section IV, line 164):
`Σ₀ = Σ₁ = id`, with the actual bitwise Boolean functions `maj` and `ch` in place. -/
@[expose] def noSboxStep (s : ChainingVars Word32) (k w : Word32) : ChainingVars Word32 :=
  sha256StepWith id id maj ch s k w

/-- Full 64-step S-box-free SHA-256 compression function with feed-forward. -/
@[expose] def noSboxCompress (K : Fin 64 → Word32) (init : ChainingVars Word32)
    (M : Fin 16 → Word32) : ChainingVars Word32 :=
  init + runSteps noSboxStep K (addLinearExpand M 64) init

/-- The 64 standard FIPS 180-2 round constants indexed by `Fin 64`, sourced directly from
`Cslib.Crypto.SHA2.sha256Constants`. -/
def sha256RoundConstants : Fin 64 → Word32 :=
  fun i ↦ sha256Constants.getD i.val 0

/-! ### Hamming Weight and `ZMod 2` Bit-Vector Encodings (Sections V--VI) -/

/-- Hamming weight of a 32-bit word, defined directly via `Cslib.BitString.weight` and
`Cslib.BitString.equivBitVec`. -/
@[expose] def wordWeight (x : Word32) : ℕ :=
  Cslib.BitString.weight (Cslib.BitString.equivBitVec.symm x)

/-- Total Hamming weight of an `N`-word sequence `W : Fin N → Word32`. -/
@[expose] def wordsWeight {N : ℕ} (W : Fin N → Word32) : ℕ :=
  ∑ i : Fin N, wordWeight (W i)

theorem wordsWeight_eq_sum {N : ℕ} (W : Fin N → Word32) :
    wordsWeight W = ∑ i : Fin N, wordWeight (W i) := rfl

/-- Explicit sum formula for `wordWeight` over `Fin 32`. -/
theorem wordWeight_eq_sum (x : Word32) :
    wordWeight x = ∑ i : Fin 32, (x[i.val]).toNat := by
  rw [wordWeight, Cslib.BitString.weight_eq_sum_toNat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Cslib.BitString.equivBitVec_symm_apply]

/-- Fast computable bit-count equal to `wordWeight`. -/
@[expose] def wordPopcount (x : Word32) : ℕ :=
  (List.finRange 32).countP (fun i ↦ x[i.val])

/-- `wordWeight` equals `wordPopcount`. -/
theorem wordWeight_eq_wordPopcount (x : Word32) :
    wordWeight x = wordPopcount x := by
  rw [wordWeight, ← Cslib.BitString.count_true_ofFn, wordPopcount]
  rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map]
  refine List.countP_congr fun i _ ↦ ?_
  simp only [Function.comp_apply, Cslib.BitString.equivBitVec_symm_apply, beq_true]

/-- Encode an `N`-word sequence `W : Fin N → Word32` as a binary vector in `Fin (32 * N) → ZMod 2`
(word `i`, bit `b` mapped to index `32 * i + b`). -/
@[expose] def wordsToBits {N : ℕ} (W : Fin N → Word32) : Fin (32 * N) → ZMod 2 :=
  fun k ↦ if (W ⟨k.val / 32, by omega⟩)[k.val % 32]'(Nat.mod_lt _ (by decide)) then 1 else 0

theorem wordsToBits_apply {N : ℕ} (W : Fin N → Word32) (k : Fin (32 * N)) :
    wordsToBits W k =
      if (W ⟨k.val / 32, by omega⟩)[k.val % 32]'(Nat.mod_lt _ (by decide)) then 1 else 0 := rfl

/-- Decode a binary vector in `Fin (32 * N) → ZMod 2` back to an `N`-word sequence. -/
@[expose] def bitsToWords {N : ℕ} (v : Fin (32 * N) → ZMod 2) : Fin N → Word32 :=
  fun i ↦ Cslib.BitString.equivBitVec fun b : Fin 32 ↦ decide (v ⟨32 * i.val + b.val, by omega⟩ = 1)

/-- `bitsToWords` is a left inverse of `wordsToBits`. -/
theorem bitsToWords_wordsToBits {N : ℕ} (W : Fin N → Word32) :
    bitsToWords (wordsToBits W) = W := by
  funext i
  ext b hb
  simp only [bitsToWords, Cslib.BitString.getElem_equivBitVec, wordsToBits]
  have hdiv : (32 * i.val + b) / 32 = i.val := by omega
  have hmod : (32 * i.val + b) % 32 = b := by omega
  simp only [hdiv, hmod]
  cases (W i)[b] <;> decide

/-- `wordsToBits` is a left inverse of `bitsToWords`. -/
theorem wordsToBits_bitsToWords {N : ℕ} (v : Fin (32 * N) → ZMod 2) :
    wordsToBits (bitsToWords v) = v := by
  funext k
  simp only [wordsToBits, bitsToWords, Cslib.BitString.getElem_equivBitVec]
  have hidx : 32 * (k.val / 32) + k.val % 32 = k.val := Nat.div_add_mod k.val 32
  have hfin : (⟨32 * (k.val / 32) + k.val % 32, by omega⟩ : Fin (32 * N)) = k := Fin.ext hidx
  rw [hfin]
  have hv : v k = 0 ∨ v k = 1 := by
    have hlt : (v k).val < 2 := ZMod.val_lt (v k)
    have hcases : (v k).val = 0 ∨ (v k).val = 1 := by omega
    rcases hcases with h0 | h1
    · left; exact (ZMod.val_eq_zero _).mp h0
    · right
      have hcast := ZMod.natCast_zmod_val (v k)
      rw [h1, Nat.cast_one] at hcast
      exact hcast.symm
  rcases hv with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-- `wordsToBits` maps bitwise XOR to addition in `Fin (32 * N) → ZMod 2`. -/
theorem wordsToBits_xor {N : ℕ} (U V : Fin N → Word32) :
    wordsToBits (fun i ↦ U i ^^^ V i) = wordsToBits U + wordsToBits V := by
  funext k
  simp only [wordsToBits, Pi.add_apply, BitVec.getElem_xor]
  cases (U ⟨k.val / 32, by omega⟩)[k.val % 32]'(Nat.mod_lt _ (by decide)) <;>
    cases (V ⟨k.val / 32, by omega⟩)[k.val % 32]'(Nat.mod_lt _ (by decide)) <;> decide

/-- `wordsToBits` maps the all-zero word vector to `0`. -/
@[simp] theorem wordsToBits_zero {N : ℕ} :
    wordsToBits (fun _ : Fin N ↦ 0#32) = 0 := by
  funext k
  simp [wordsToBits]

/-- `hammingNorm` of `wordsToBits W` equals `wordsWeight W`. -/
theorem hammingNorm_wordsToBits {N : ℕ} (W : Fin N → Word32) :
    hammingNorm (wordsToBits W) = wordsWeight W := by
  rw [hammingNorm, wordsWeight]
  have hcard :
      (Finset.univ.filter fun k : Fin (32 * N) ↦ wordsToBits W k ≠ 0).card =
        ∑ k : Fin (32 * N), if wordsToBits W k ≠ 0 then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hcard]
  let e : Fin N × Fin 32 ≃ Fin (32 * N) :=
    { toFun := fun p ↦ ⟨32 * p.1.val + p.2.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 32, by omega⟩, ⟨k.val % 32, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨i, b⟩ ↦ by
        ext <;> dsimp <;> omega
      right_inv := fun k ↦ by
        ext
        dsimp
        exact Nat.div_add_mod k.val 32 }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wordWeight_eq_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hdiv : (32 * i.val + b.val) / 32 = i.val := by omega
  have hmod : (32 * i.val + b.val) % 32 = b.val := by omega
  simp only [e, Equiv.coe_fn_mk, wordsToBits, hdiv, hmod]
  cases (W i)[b.val] <;> decide

end Papers.arxiv_1402_1314
