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

public import Papers.arxiv_1402_1314.AddLinearKernel
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section IV: Incorporating Boolean Functions `Maj` and `Ch` (`arXiv:1402.1314`)

This module formalizes Section IV of Selvakumar & Ratastogi, *"Study the function of building
blocks in SHA Family"* (`arXiv:1402.1314`, `paper.md:162–218`):

1. **Equation (10)** (`paper.md:164–170`): multiplying `paperEq9Vector` by `8` yields an MSB-only
   64-word sequence `Δ*` whose 64 MSBs match Equation (10) verbatim and have Hamming weight `27`.
   We also compute the MSB pattern of the valid kernel vector `trueDisturbance` (weight `28`).
2. **Table 2** (`paper.md:173–188`): exact output-difference probabilities (`1` at `(0, 1, 1)` for
   `Ch` and `(1, 1, 1)` for `Maj`; `1/2` for all other nonzero input differences) and exact
   characterizing affine conditions — including a compiling counterexample and sharp repair for the
   condition at `(1, 0, 1)` for `Ch` (`paper.md:183` writes `x + y = 0`; the exact condition is
   `x + y + z = 1`, while the probability remains `1/2`).
3. **Equation (11) & Table 3** (`paper.md:189–217`):
   - Under the idealized active-Boolean-propagates-MSB step model, a single MSB disturbance at step
     `i` is cancelled by `{0, 0, 1, 1, 0, 0, 0, 1}` at steps `i + 1 .. i + 8`.
   - All 64 rows of Table 3 are verified against the superposed register differences of Equation
     (10), summing to `84` over all 64 steps (`2^-84`) and `64` over steps `16..63` (`2^-64`).
   - On `trueDisturbance`, the analogous sums are `88` (`2^-88`) and `63` (`2^-63`).
4. **Formalization Notes (exact bitwise obstructions & positive 9-step witness)**:
   - `paper_eq10_booleanCharacteristic_not_expanded`: the Equation (11) linear combination applied
     to Equation (10) is NOT a valid 64-word expansion (fails at step `17`), whereas applied to
     `trueDisturbance` it IS a valid 64-word expansion.
   - `eq11_single_disturbance_ch_inconsistent`: under exact bitwise `Ch` sharing registers
     `(E_s, F_s, G_s) = (e_s, e_{s-1}, e_{s-2})`, no bit trajectory satisfies all 7 active `Ch`
     transitions of the idealized single-disturbance trail (steps `i + 2, i + 4, i + 5` conflict).
   - `paper_eq10_superposition_impossible_step45`: linear superposition of the single-disturbance
     `Ch` differences on Equation (10) demands `ΔCh = 0` at steps `45` and `49` where
     `(ΔE, ΔF, ΔG) = (0, 1, 1)` forces `ΔCh = 1` identically.
   - `real_noSbox_local_collision_eq11`: nonetheless, the correction schedule `{0, 0, 1, 1, 0, 0, 0,
     1}` admits a concrete 9-step local collision on the actual `noSboxStep` compression function
     (via an alternative internal trail where `ΔCh` is not identically `1`).

## Main results

- `paperEq10_from_eq9`, `paperEq10_bitWeight`, `paperEq10_wordsWeight`,
  `trueDisturbance_msb_only`, `trueDisturbance_bitWeight`, `trueDisturbance_wordsWeight`.
- `table2_ch_probs`, `table2_maj_probs`, `table2_probs_ge_half`, `table2_maj_conditions`,
  `table2_ch_conditions`, `table2_ch_101_counterexample`, `table2_ch_101_iff`.
- `eq11_single_disturbance_cancels`, `table3_matches_paper`, `table3_sum_all`,
  `table3_sum_from_16`, `table3_trueDisturbance_sums`.
- `paper_eq10_booleanCharacteristic_not_expanded`,
  `trueDisturbance_booleanCharacteristic_isExpanded`, `eq11_single_disturbance_ch_inconsistent`,
  `paper_eq10_superposition_impossible_step45`, `real_noSbox_local_collision_eq11`.
-/

public section

namespace Papers.arxiv_1402_1314

open Cslib.Crypto.SHA2

/-! ### Equation (10): MSB-Only Disturbance Patterns -/

/-- The 64-bit MSB pattern of Equation (10) (`paper.md:167–168`):
first 32 bits `0x806bb9a6`, last 32 bits `0x072fb800`. -/
@[expose] def paperEq10MSBs (i : Fin 64) : Bool :=
  if h : i.val < 32 then
    (0x806bb9a6#32)[31 - i.val]'(by omega)
  else
    (0x072fb800#32)[63 - i.val]'(by omega)

/-- Multiplying `paperEq9Vector` by `8` produces an MSB-only expanded vector matching
Equation (10) at every one of the 64 positions (`paper.md:164–170`). -/
theorem paperEq10_from_eq9 (i : Fin 64) :
    addLinearExpand (fun j ↦ 8#32 * paperEq9Vector j) 64 i =
      if paperEq10MSBs i then 0x80000000#32 else 0#32 := by
  let W : Fin 64 → Word32 := fun k ↦ if paperEq10MSBs k then 0x80000000#32 else 0#32
  have hrec : IsAddLinearExpanded W := by
    have h : ∀ k : Fin 64, 16 ≤ k.val →
        W k = addLinearExpStep (W ⟨k.val - 2, by omega⟩) (W ⟨k.val - 7, by omega⟩)
          (W ⟨k.val - 15, by omega⟩) (W ⟨k.val - 16, by omega⟩) := by decide
    exact h
  have hhead : (fun j : Fin 16 ↦ W ⟨j.val, by omega⟩) = fun j ↦ 8#32 * paperEq9Vector j := by
    funext j; revert j; decide
  have heq : W = addLinearExpand (fun j ↦ 8#32 * paperEq9Vector j) 64 := by
    rw [← hhead]
    exact eq_expandWords_of_isRecurrence addLinearExpStep (by decide) hrec
  exact (congr_fun heq i).symm

/-- Equation (10) has Hamming weight `27` (`paper.md:171`). -/
theorem paperEq10_bitWeight : Cslib.BitString.weight paperEq10MSBs = 27 := by
  rw [Cslib.BitString.weight_eq_sum_toNat]
  decide

/-- The 64-word expanded vector `E(8 · Δ_M)` has total Hamming weight `27`. -/
theorem paperEq10_wordsWeight :
    wordsWeight (addLinearExpand (fun j ↦ 8#32 * paperEq9Vector j) 64) = 27 := by
  rw [wordsWeight_eq_sum]
  have hterm : ∀ i : Fin 64,
      wordWeight (addLinearExpand (fun j ↦ 8#32 * paperEq9Vector j) 64 i) =
        (paperEq10MSBs i).toNat := by
    intro i
    rw [paperEq10_from_eq9 i, wordWeight_eq_wordPopcount]
    cases paperEq10MSBs i <;> decide
  simp_rw [hterm]
  decide

/-- The 64-bit MSB pattern of the valid Theorem III.B kernel vector `trueDisturbance`:
first 32 bits `0xa0545fa9`, last 32 bits `0xc39b9600`. -/
@[expose] def trueDisturbanceMSBs (i : Fin 64) : Bool :=
  if h : i.val < 32 then
    (0xa0545fa9#32)[31 - i.val]'(by omega)
  else
    (0xc39b9600#32)[63 - i.val]'(by omega)

/-- Every word of `E(trueDisturbance)` is already MSB-only (`∈ {0, 0x80000000}`), matching
`trueDisturbanceMSBs` at every position. -/
theorem trueDisturbance_msb_only (i : Fin 64) :
    addLinearExpand trueDisturbance 64 i =
      if trueDisturbanceMSBs i then 0x80000000#32 else 0#32 := by
  let W : Fin 64 → Word32 := fun k ↦ if trueDisturbanceMSBs k then 0x80000000#32 else 0#32
  have hrec : IsAddLinearExpanded W := by
    have h : ∀ k : Fin 64, 16 ≤ k.val →
        W k = addLinearExpStep (W ⟨k.val - 2, by omega⟩) (W ⟨k.val - 7, by omega⟩)
          (W ⟨k.val - 15, by omega⟩) (W ⟨k.val - 16, by omega⟩) := by decide
    exact h
  have hhead : (fun j : Fin 16 ↦ W ⟨j.val, by omega⟩) = trueDisturbance := by
    funext j; revert j; decide
  have heq : W = addLinearExpand trueDisturbance 64 := by
    rw [← hhead]
    exact eq_expandWords_of_isRecurrence addLinearExpStep (by decide) hrec
  exact (congr_fun heq i).symm

/-- `trueDisturbanceMSBs` has Hamming weight `28`. -/
theorem trueDisturbance_bitWeight : Cslib.BitString.weight trueDisturbanceMSBs = 28 := by
  rw [Cslib.BitString.weight_eq_sum_toNat]
  decide

/-- `E(trueDisturbance)` has total Hamming weight `28`. -/
theorem trueDisturbance_wordsWeight :
    wordsWeight (addLinearExpand trueDisturbance 64) = 28 := by
  rw [wordsWeight_eq_sum]
  have hterm : ∀ i : Fin 64,
      wordWeight (addLinearExpand trueDisturbance 64 i) = (trueDisturbanceMSBs i).toNat := by
    intro i
    rw [trueDisturbance_msb_only i, wordWeight_eq_wordPopcount]
    cases trueDisturbanceMSBs i <;> decide
  simp_rw [hterm]
  decide

/-! ### Table 2: Boolean Output-Difference Probabilities and Conditions -/

/-- Number of inputs `(x, y, z) ∈ Bool³` for which flipping `(dx, dy, dz)` flips `chBit`. -/
@[expose] def chDiffCount (dx dy dz : Bool) : ℕ :=
  (Finset.univ.filter fun p : Bool × Bool × Bool ↦
    xor (chBit (xor p.1 dx) (xor p.2.1 dy) (xor p.2.2 dz))
      (chBit p.1 p.2.1 p.2.2) = true).card

/-- Number of inputs `(x, y, z) ∈ Bool³` for which flipping `(dx, dy, dz)` flips `majBit`. -/
@[expose] def majDiffCount (dx dy dz : Bool) : ℕ :=
  (Finset.univ.filter fun p : Bool × Bool × Bool ↦
    xor (majBit (xor p.1 dx) (xor p.2.1 dy) (xor p.2.2 dz))
      (majBit p.1 p.2.1 p.2.2) = true).card

/-- Uniform-input probability that `Ch` produces a nonzero output difference for input difference
`(dx, dy, dz)` (`paper.md`, Table 2, lines 173–188). -/
@[expose] def chDiffProb (dx dy dz : Bool) : ℚ :=
  (chDiffCount dx dy dz : ℚ) / 8

/-- Uniform-input probability that `Maj` produces a nonzero output difference for input difference
`(dx, dy, dz)` (`paper.md`, Table 2, lines 173–188). -/
@[expose] def majDiffProb (dx dy dz : Bool) : ℚ :=
  (majDiffCount dx dy dz : ℚ) / 8

/-- **Table 2 (`Ch` probabilities, `paper.md:179–185`)**: the output-difference probability of `Ch`
is `1` at `(0, 1, 1)`, `0` at `(0, 0, 0)`, and `1/2` at all other 6 nonzero input differences. -/
theorem table2_ch_probs (dx dy dz : Bool) :
    chDiffProb dx dy dz =
      if (dx, dy, dz) = (false, false, false) then 0
      else if (dx, dy, dz) = (false, true, true) then 1
      else 1 / 2 := by
  have hc : chDiffCount dx dy dz =
      if (dx, dy, dz) = (false, false, false) then 0
      else if (dx, dy, dz) = (false, true, true) then 8
      else 4 := by
    cases dx <;> cases dy <;> cases dz <;> decide
  simp only [chDiffProb, hc]
  cases dx <;> cases dy <;> cases dz <;> norm_num

/-- **Table 2 (`Maj` probabilities, `paper.md:179–185`)**: the output-difference probability of
`Maj` is `1` at `(1, 1, 1)`, `0` at `(0, 0, 0)`, and `1/2` at all other 6 nonzero input
differences. -/
theorem table2_maj_probs (dx dy dz : Bool) :
    majDiffProb dx dy dz =
      if (dx, dy, dz) = (false, false, false) then 0
      else if (dx, dy, dz) = (true, true, true) then 1
      else 1 / 2 := by
  have hc : majDiffCount dx dy dz =
      if (dx, dy, dz) = (false, false, false) then 0
      else if (dx, dy, dz) = (true, true, true) then 8
      else 4 := by
    cases dx <;> cases dy <;> cases dz <;> decide
  simp only [majDiffProb, hc]
  cases dx <;> cases dy <;> cases dz <;> norm_num

/-- Both `Ch` and `Maj` produce a nonzero output difference with probability at least `1/2` for
every nonzero input difference (`paper.md:171`). -/
theorem table2_probs_ge_half {dx dy dz : Bool} (hne : (dx, dy, dz) ≠ (false, false, false)) :
    (1 / 2 : ℚ) ≤ chDiffProb dx dy dz ∧ (1 / 2 : ℚ) ≤ majDiffProb dx dy dz := by
  rw [table2_ch_probs, table2_maj_probs]
  cases dx <;> cases dy <;> cases dz
  · exact absurd rfl hne
  all_goals norm_num

/-- **Table 2 (`Maj` conditions, `paper.md:179–185`)**: exact necessary-and-sufficient Boolean
conditions for `Maj(x ⊕ dx, y ⊕ dy, z ⊕ dz) ⊕ Maj(x, y, z) = 1` on all 7 nonzero rows. -/
theorem table2_maj_conditions (x y z : Bool) :
    (xor (majBit (xor x true) y z) (majBit x y z) = true ↔ xor y z = true) ∧
    (xor (majBit x (xor y true) z) (majBit x y z) = true ↔ xor x z = true) ∧
    (xor (majBit x y (xor z true)) (majBit x y z) = true ↔ xor x y = true) ∧
    (xor (majBit (xor x true) (xor y true) z) (majBit x y z) = true ↔ xor x y = false) ∧
    (xor (majBit (xor x true) y (xor z true)) (majBit x y z) = true ↔ xor x z = false) ∧
    (xor (majBit x (xor y true) (xor z true)) (majBit x y z) = true ↔ xor y z = false) ∧
    (xor (majBit (xor x true) (xor y true) (xor z true)) (majBit x y z) = true) := by
  cases x <;> cases y <;> cases z <;> decide

/-- **Table 2 (`Ch` conditions, `paper.md:179–185`, with row `(1, 0, 1)` repaired)**: exact
necessary-and-sufficient Boolean conditions for `Ch(x ⊕ dx, y ⊕ dy, z ⊕ dz) ⊕ Ch(x, y, z) = 1`
on all 7 nonzero rows. -/
theorem table2_ch_conditions (x y z : Bool) :
    (xor (chBit (xor x true) y z) (chBit x y z) = true ↔ xor y z = true) ∧
    (xor (chBit x (xor y true) z) (chBit x y z) = true ↔ x = true) ∧
    (xor (chBit x y (xor z true)) (chBit x y z) = true ↔ x = false) ∧
    (xor (chBit (xor x true) (xor y true) z) (chBit x y z) = true ↔
      xor (xor x y) z = false) ∧
    (xor (chBit (xor x true) y (xor z true)) (chBit x y z) = true ↔
      xor (xor x y) z = true) ∧
    (xor (chBit x (xor y true) (xor z true)) (chBit x y z) = true) ∧
    (xor (chBit (xor x true) (xor y true) (xor z true)) (chBit x y z) = true ↔
      xor y z = false) := by
  cases x <;> cases y <;> cases z <;> decide

/-- **Counterexample (Formalization Note on Table 2, row `(1, 0, 1)` for `Ch`, `paper.md:183`)**:
`paper.md:183` lists the condition `x + y = 0`, which holds at `(x, y, z) = (0, 0, 0)` even though
`Ch(1, 0, 1) ⊕ Ch(0, 0, 0) = 0 ≠ 1`. The exact condition is `x + y + z = 1` (see
`table2_ch_101_iff`). -/
theorem table2_ch_101_counterexample :
    xor false false = false ∧
      xor (chBit (xor false true) false (xor false true)) (chBit false false false) = false := by
  decide

/-- Repaired exact characterization of row `(1, 0, 1)` for `Ch`: `x + y + z = 1`. -/
theorem table2_ch_101_iff (x y z : Bool) :
    xor (chBit (xor x true) y (xor z true)) (chBit x y z) = true ↔
      xor (xor x y) z = true :=
  (table2_ch_conditions x y z).2.2.2.2.1

/-! ### Equation (11) Single-Disturbance Model and Table 3 -/

/-- Idealized single-bit MSB transition model of Section IV (`paper.md:171, 189`):
`Maj` and `Ch` each output `true` whenever at least one of their three input differences is `true`,
and `false` when all three input differences are `false`. -/
@[expose] def idealBooleanStep (s : ChainingVars Bool) (dw : Bool) : ChainingVars Bool :=
  let dMaj := s.a || s.b || s.c
  let dCh := s.e || s.f || s.g
  let t1 := xor (xor (xor s.h s.e) dCh) dw
  let t2 := xor s.a dMaj
  ⟨xor t1 t2, s.a, s.b, s.c, xor s.d t1, s.e, s.f, s.g⟩

/-- The 9-step MSB disturbance-correction sequence of Equation (11) (`paper.md:189–192`):
initial disturbance `1` at step `i`, followed by `{0, 0, 1, 1, 0, 0, 0, 1}` at `i + 1 .. i + 8`. -/
@[expose] def eq11Correction (k : Fin 9) : Bool :=
  match k.val with
  | 0 | 3 | 4 | 8 => true
  | _ => false

/-- Iterated application of `idealBooleanStep` for `m ≤ 9` rounds from the all-false initial
state. -/
@[expose] def runIdealSteps (w : Fin 9 → Bool) : (m : ℕ) → m ≤ 9 → ChainingVars Bool
  | 0, _ => ⟨false, false, false, false, false, false, false, false⟩
  | m + 1, hm => idealBooleanStep (runIdealSteps w m (by omega)) (w ⟨m, hm⟩)

/-- **Equation (11) single-disturbance cancellation (`paper.md:189–190`)**: under the idealized
active-Boolean-outputs-1 model, the sequence `[1, 0, 0, 1, 1, 0, 0, 0, 1]` returns the chaining
differences to all-false after 9 steps. -/
theorem eq11_single_disturbance_cancels :
    runIdealSteps eq11Correction 9 le_rfl =
      ⟨false, false, false, false, false, false, false, false⟩ := by
  ext <;> decide

/-- Look up bit `k` of a 64-bit disturbance pattern `D` (returning `false` out of range). -/
@[expose] def getDisturbanceBit (D : Fin 64 → Bool) (k : ℤ) : Bool :=
  if h : 0 ≤ k ∧ k < 64 then D ⟨k.toNat, by omega⟩ else false

/-- Superposed register difference `(ΔA_s, ΔB_s, ΔC_s)` entering `Maj` at step `s`, obtained by
linearly superposing the single-disturbance trail `ΔA_{i+1} = 1` over `D`. -/
@[expose] def superposedMajInput (D : Fin 64 → Bool) (s : Fin 64) : Bool × Bool × Bool :=
  (getDisturbanceBit D (s.val - 1),
    getDisturbanceBit D (s.val - 2),
    getDisturbanceBit D (s.val - 3))

/-- Superposed register difference `ΔE_s` at step `s`, obtained by linearly superposing the
single-disturbance trail `ΔE_{i+1} = ΔE_{i+3} = ΔE_{i+4} = ΔE_{i+5} = 1` over `D`. -/
@[expose] def superposedE (D : Fin 64 → Bool) (k : ℤ) : Bool :=
  xor (xor (xor (getDisturbanceBit D (k - 1)) (getDisturbanceBit D (k - 3)))
    (getDisturbanceBit D (k - 4))) (getDisturbanceBit D (k - 5))

/-- Superposed register difference `(ΔE_s, ΔF_s, ΔG_s)` entering `Ch` at step `s`. -/
@[expose] def superposedChInput (D : Fin 64 → Bool) (s : Fin 64) : Bool × Bool × Bool :=
  (superposedE D s.val, superposedE D (s.val - 1), superposedE D (s.val - 2))

/-- Negative base-2 log probability `e_s ∈ {0, 1, 2}` contributed at step `s` in Table 3
(`paper.md:194–217`): `1` for `Maj` unless `(0,0,0)` or `(1,1,1)`, plus `1` for `Ch` unless
`(0,0,0)` or `(0,1,1)`. -/
@[expose] def table3Exponent (D : Fin 64 → Bool) (s : Fin 64) : ℕ :=
  let m := superposedMajInput D s
  let c := superposedChInput D s
  (if m = (false, false, false) ∨ m = (true, true, true) then 0 else 1) +
    (if c = (false, false, false) ∨ c = (false, true, true) then 0 else 1)

/-- Verbatim Table 3 entry at step `s ∈ Fin 64` from `paper.md:200–215`. -/
@[expose] def paperTable3Row (s : Fin 64) :
    (Bool × Bool × Bool) × (Bool × Bool × Bool) × ℕ :=
  let col0 : Vector ((Bool × Bool × Bool) × (Bool × Bool × Bool) × ℕ) 16 := #v[
    ((false, false, false), (false, false, false), 0),
    ((true, false, false), (true, false, false), 2),
    ((false, true, false), (false, true, false), 2),
    ((false, false, true), (true, false, true), 2),
    ((false, false, false), (true, true, false), 1),
    ((false, false, false), (true, true, true), 1),
    ((false, false, false), (false, true, true), 0),
    ((false, false, false), (false, false, true), 1),
    ((false, false, false), (false, false, false), 0),
    ((false, false, false), (false, false, false), 0),
    ((true, false, false), (true, false, false), 2),
    ((true, true, false), (true, true, false), 2),
    ((false, true, true), (true, true, true), 2),
    ((true, false, true), (true, true, true), 2),
    ((false, true, false), (false, true, true), 1),
    ((true, false, true), (true, false, true), 2)]
  let col1 : Vector ((Bool × Bool × Bool) × (Bool × Bool × Bool) × ℕ) 16 := #v[
    ((true, true, false), (false, true, false), 2),
    ((true, true, true), (true, false, true), 1),
    ((false, true, true), (false, true, false), 2),
    ((true, false, true), (false, false, true), 2),
    ((true, true, false), (true, false, false), 2),
    ((true, true, true), (true, true, false), 1),
    ((false, true, true), (false, true, true), 1),
    ((false, false, true), (true, false, true), 2),
    ((true, false, false), (true, true, false), 2),
    ((true, true, false), (false, true, true), 1),
    ((false, true, true), (true, false, true), 2),
    ((true, false, true), (true, true, false), 2),
    ((false, true, false), (false, true, true), 1),
    ((false, false, true), (false, false, true), 2),
    ((true, false, false), (false, false, false), 1),
    ((true, true, false), (false, false, false), 1)]
  let col2 : Vector ((Bool × Bool × Bool) × (Bool × Bool × Bool) × ℕ) 16 := #v[
    ((false, true, true), (true, false, false), 2),
    ((false, false, true), (false, true, false), 2),
    ((false, false, false), (false, false, true), 1),
    ((false, false, false), (true, false, false), 1),
    ((false, false, false), (false, true, false), 1),
    ((false, false, false), (false, false, true), 1),
    ((true, false, false), (true, false, false), 2),
    ((true, true, false), (true, true, false), 2),
    ((true, true, true), (false, true, true), 0),
    ((false, true, true), (false, false, true), 2),
    ((false, false, true), (true, false, false), 2),
    ((true, false, false), (true, true, false), 2),
    ((false, true, false), (true, true, true), 2),
    ((true, false, true), (false, true, true), 1),
    ((true, true, false), (false, false, true), 2),
    ((true, true, true), (true, false, false), 1)]
  let col3 : Vector ((Bool × Bool × Bool) × (Bool × Bool × Bool) × ℕ) 16 := #v[
    ((true, true, true), (true, true, false), 1),
    ((true, true, true), (false, true, true), 0),
    ((false, true, true), (true, false, true), 2),
    ((true, false, true), (false, true, false), 2),
    ((true, true, false), (true, false, true), 2),
    ((true, true, true), (true, true, false), 1),
    ((false, true, true), (false, true, true), 1),
    ((false, false, true), (true, false, true), 2),
    ((false, false, false), (false, true, false), 1),
    ((false, false, false), (true, false, true), 1),
    ((false, false, false), (false, true, false), 1),
    ((false, false, false), (false, false, true), 1),
    ((false, false, false), (false, false, false), 0),
    ((false, false, false), (false, false, false), 0),
    ((false, false, false), (false, false, false), 0),
    ((false, false, false), (false, false, false), 0)]
  if h0 : s.val < 16 then col0[s.val]
  else if h1 : s.val < 32 then col1[s.val - 16]
  else if h2 : s.val < 48 then col2[s.val - 32]
  else col3[s.val - 48]

/-- **Table 3 exact row verification (`paper.md:200–215`)**: every single one of the 64 rows
`(Maj, Ch, e)` in Table 3 agrees with the superposed register differences of `paperEq10MSBs`. -/
theorem table3_matches_paper (s : Fin 64) :
    (superposedMajInput paperEq10MSBs s, superposedChInput paperEq10MSBs s,
      table3Exponent paperEq10MSBs s) = paperTable3Row s := by
  fin_cases s <;> decide

/-- **Table 3 full 64-step sum (`paper.md:196`)**: the exponents in Table 3 sum to `84`, giving
independent-step product probability `2^-84`. -/
theorem table3_sum_all :
    ∑ s : Fin 64, table3Exponent paperEq10MSBs s = 84 := by
  decide

/-- **Table 3 message-modification sum (`paper.md:196`)**: assuming the conditions for steps
`0..15` are satisfied, the remaining exponents for steps `16..63` sum to `64`, giving `2^-64`. -/
theorem table3_sum_from_16 :
    ∑ s ∈ Finset.univ.filter (fun s : Fin 64 ↦ 16 ≤ s.val),
      table3Exponent paperEq10MSBs s = 64 := by
  decide

/-- Analogous Table 3 exponent sums for the valid kernel vector `trueDisturbanceMSBs`: `88` over
all 64 steps (`2^-88`) and `63` over steps `16..63` (`2^-63`). -/
theorem table3_trueDisturbance_sums :
    (∑ s : Fin 64, table3Exponent trueDisturbanceMSBs s = 88) ∧
      (∑ s ∈ Finset.univ.filter (fun s : Fin 64 ↦ 16 ≤ s.val),
        table3Exponent trueDisturbanceMSBs s = 63) := by
  constructor <;> decide

/-! ### Formalization Notes: Exact Bitwise Obstructions & Positive 9-Step Witness -/

/-- The Section IV message-difference characteristic constructed from a disturbance pattern `Δ`
using the Equation (11) coefficients `{0, 0, 1, 1, 0, 0, 0, 1}` (`paper.md:192`). -/
@[expose] def booleanCharacteristic (Δ : Fin 64 → Word32) : Fin 64 → Word32 :=
  Δ + delayTrunc 64 3 Δ + delayTrunc 64 4 Δ + delayTrunc 64 8 Δ

/-- **Obstruction 1 (Formalization Note on Section IV, `paper.md:192`)**: the Equation (11)
characteristic built from `E(8 · paperEq9Vector)` (Equation (10)) is NOT a valid 64-word expanded
message (it fails recurrence (1) at step `17` because `Delay^8_64` fails Equation (7)). -/
theorem paper_eq10_booleanCharacteristic_not_expanded :
    ¬ IsAddLinearExpanded
        (booleanCharacteristic (addLinearExpand (fun j ↦ 8#32 * paperEq9Vector j) 64)) := by
  have heq : addLinearExpand (fun j ↦ 8#32 * paperEq9Vector j) 64 =
      fun i ↦ if paperEq10MSBs i then 0x80000000#32 else 0#32 :=
    funext paperEq10_from_eq9
  rw [heq]
  intro h
  have h17 := h ⟨17, by decide⟩ (by decide)
  exact absurd h17 (by decide)

/-- By contrast, the Equation (11) characteristic built from the valid Theorem III.B kernel vector
`trueDisturbance` IS a valid 64-word expanded message. -/
theorem trueDisturbance_booleanCharacteristic_isExpanded :
    IsAddLinearExpanded (booleanCharacteristic (addLinearExpand trueDisturbance 64)) := by
  have hdel8 := (delay8_isAddLinearExpanded_iff trueDisturbance).mpr
    trueDisturbance_solves_eq6_eq7.2
  have h0 : IsAddLinearExpanded (addLinearExpand trueDisturbance 64) :=
    isRecurrence_expandWords addLinearExpStep trueDisturbance 64
  have h3 := lemma_iii_a_64 (by decide : 3 ≤ 8) hdel8
  have h4 := lemma_iii_a_64 (by decide : 4 ≤ 8) hdel8
  have h8 := lemma_iii_a_64 (by decide : 8 ≤ 8) hdel8
  exact isAddLinearExpanded_add (isAddLinearExpanded_add (isAddLinearExpanded_add h0 h3) h4) h8

/-- **Obstruction 2 (Formalization Note on Section IV, `paper.md:189–196`)**: under exact bitwise
`Ch` with shared chaining registers `E_s = e_s, F_s = e_{s-1}, G_s = e_{s-2}`, NO sequence of
consecutive MSB bits `e : Fin 9 → Bool` (`e 0 = e_{i-1}, ..., e 8 = e_{i+7}`) simultaneously
satisfies all 7 active `Ch` transitions of the single-disturbance `{0, 0, 1, 1, 0, 0, 0, 1}`
trail. Already steps `i + 2`, `i + 4`, and `i + 5` are inconsistent (`e_{i+2} = 1`,
`e_{i+4} ⊕ e_{i+3} ⊕ e_{i+2} = 0`, and `e_{i+4} ⊕ e_{i+3} = 0`). -/
theorem eq11_single_disturbance_ch_inconsistent (e : Fin 9 → Bool) :
    ¬ (xor (chBit (e 3) (xor (e 2) true) (e 1)) (chBit (e 3) (e 2) (e 1)) = true ∧
        xor (chBit (xor (e 5) true) (xor (e 4) true) (e 3)) (chBit (e 5) (e 4) (e 3)) = true ∧
        xor (chBit (xor (e 6) true) (xor (e 5) true) (xor (e 4) true))
          (chBit (e 6) (e 5) (e 4)) = true) := by
  rintro ⟨h2, h4, h5⟩
  have he3 : e 3 = true := (table2_ch_conditions (e 3) (e 2) (e 1)).2.1.mp h2
  have he543 : xor (xor (e 5) (e 4)) (e 3) = false :=
    (table2_ch_conditions (e 5) (e 4) (e 3)).2.2.2.1.mp h4
  have he54 : xor (e 5) (e 4) = false :=
    (table2_ch_conditions (e 6) (e 5) (e 4)).2.2.2.2.2.2.mp h5
  rw [he54, he3] at he543
  exact absurd he543 (by decide)

/-- Linearly superposed `Ch` output difference required at step `s` by superposing the
single-disturbance trail (`dCh = 1` for steps `i + 1 .. i + 7`). -/
@[expose] def superposedChOutputReq (D : Fin 64 → Bool) (s : Fin 64) : Bool :=
  xor (xor (xor (xor (xor (xor (getDisturbanceBit D (s.val - 1))
    (getDisturbanceBit D (s.val - 2)))
    (getDisturbanceBit D (s.val - 3)))
    (getDisturbanceBit D (s.val - 4)))
    (getDisturbanceBit D (s.val - 5)))
    (getDisturbanceBit D (s.val - 6)))
    (getDisturbanceBit D (s.val - 7))

/-- **Obstruction 3 (Formalization Note on Section IV, Table 3)**: at steps `s = 45` and `s = 49`,
`superposedChInput paperEq10MSBs s = (0, 1, 1)` (where `chBit` forces output difference `1` for
all inputs `(x, y, z)`), whereas linear superposition of the single-disturbance `Ch` output
differences requires output difference `0`. -/
theorem paper_eq10_superposition_impossible_step45 :
    (superposedChInput paperEq10MSBs ⟨45, by decide⟩ = (false, true, true) ∧
      superposedChOutputReq paperEq10MSBs ⟨45, by decide⟩ = false) ∧
    (superposedChInput paperEq10MSBs ⟨49, by decide⟩ = (false, true, true) ∧
      superposedChOutputReq paperEq10MSBs ⟨49, by decide⟩ = false) ∧
    (∀ x y z : Bool, xor (chBit x (xor y true) (xor z true)) (chBit x y z) = true) := by
  refine ⟨by decide, by decide, fun x y z ↦ (table2_ch_conditions x y z).2.2.2.2.2.1⟩

/-- Concrete 9-step MSB message difference vector for Equation (11) on `Word32`. -/
@[expose] def eq11WordCorrection (k : Fin 9) : Word32 :=
  if eq11Correction k then 0x80000000#32 else 0#32

private def unpackMsbState (mask : ℕ) : ChainingVars Word32 :=
  let bit (j : ℕ) : Word32 := if Nat.testBit mask j then 0x80000000#32 else 0#32
  ⟨bit 0, bit 1, bit 2, bit 3, bit 4, bit 5, bit 6, bit 7⟩

private def localCollW (k : Fin 9) : Word32 :=
  match k.val with
  | 1 | 3 | 4 | 5 | 6 => 0x80000000#32
  | _ => 0#32

private def localCollTrace1 : Vector ℕ 10 :=
  #v[0x38, 0x70, 0xf1, 0xf2, 0xe4, 0xd9, 0xa2, 0x44, 0x99, 0x33]

private def localCollTrace2 : Vector ℕ 10 :=
  #v[0x38, 0x61, 0xc3, 0x86, 0x1c, 0x29, 0x42, 0x84, 0x19, 0x33]

private theorem localCollTrace1_step (m : Fin 9) :
    noSboxStep (unpackMsbState localCollTrace1[m.val]) 0#32 (localCollW m) =
      unpackMsbState localCollTrace1[m.val + 1] := by
  refine ChainingVars.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (revert m; decide)

private theorem localCollTrace2_step (m : Fin 9) :
    noSboxStep (unpackMsbState localCollTrace2[m.val]) 0#32
        (localCollW m + eq11WordCorrection m) =
      unpackMsbState localCollTrace2[m.val + 1] := by
  refine ChainingVars.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (revert m; decide)

private theorem runStepsAux_localColl1 :
    ∀ (m : ℕ) (hm : m ≤ 9),
      runStepsAux noSboxStep (0 : Fin 9 → Word32) localCollW (unpackMsbState 0x38) m hm =
        unpackMsbState (localCollTrace1[m]'(by omega))
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [runStepsAux_succ, Pi.zero_apply]
    rw [runStepsAux_localColl1 m (by omega)]
    exact localCollTrace1_step ⟨m, hm⟩

private theorem runStepsAux_localColl2 :
    ∀ (m : ℕ) (hm : m ≤ 9),
      runStepsAux noSboxStep (0 : Fin 9 → Word32) (localCollW + eq11WordCorrection)
          (unpackMsbState 0x38) m hm =
        unpackMsbState (localCollTrace2[m]'(by omega))
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [runStepsAux_succ, Pi.zero_apply, Pi.add_apply]
    rw [runStepsAux_localColl2 m (by omega)]
    exact localCollTrace2_step ⟨m, hm⟩

/-- Positive witness: although the idealized all-active `Ch` trail is impossible, the actual
S-box-free SHA-256 step function `noSboxStep` (with real `maj`, `ch`, and addition mod `2^32`)
DOES admit a concrete 9-step local collision with message difference `eq11WordCorrection` (where
states genuinely diverge after step `0` and reconverge after step `8`). -/
theorem real_noSbox_local_collision_eq11 :
    ∃ (init : ChainingVars Word32) (W : Fin 9 → Word32),
      noSboxStep init 0#32 (W 0 + eq11WordCorrection 0) ≠ noSboxStep init 0#32 (W 0) ∧
      runSteps noSboxStep (0 : Fin 9 → Word32) (W + eq11WordCorrection) init =
        runSteps noSboxStep (0 : Fin 9 → Word32) W init := by
  refine ⟨unpackMsbState 0x38, localCollW,
    fun h ↦ absurd (congr_arg ChainingVars.a h) (by decide), ?_⟩
  rw [runSteps_eq_aux, runSteps_eq_aux, runStepsAux_localColl2 9 le_rfl,
    runStepsAux_localColl1 9 le_rfl]
  rfl

end Papers.arxiv_1402_1314
