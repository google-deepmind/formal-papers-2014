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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_1402_1314.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section III (Theory): ADD-Linear Variant of SHA-256, Lemma III.A, and Theorem III.B

This module formalizes the general ring-theoretic part of Section III of Selvakumar & Ratastogi,
*"Study the function of building blocks in SHA Family"* (`arXiv:1402.1314`, `paper.md:59–151`):

1. **Table 1 & Equation (4)** (`paper.md:74–100`): symbolic verification over any commutative ring
   that a single disturbance `δ` at step `i` is cancelled by `{-4δ, 2δ, 2δ, 4δ, 2δ, δ, 0, -δ}`.
2. **Lemma III.A / Lemma 3.1** (`paper.md:110–115, 146`): if `Delay^a(W)` satisfies recurrence
   (1) of length `N + a`, then `Delay_N^b(W)` satisfies recurrence (1) of length `N` for all
   `0 ≤ b ≤ a`.
3. **Expansion matrices `S`, `A`, `A⁻¹`, `E`** (`paper.md:116, 151`): invertibility of `A = S^16`
   over any commutative ring and Equation (5) (`E *ᵥ M = addLinearExpand M 64`).
4. **Theorem III.B** (`paper.md:118–150`): Equations (6) and (7) guarantee that `Delay^8(Δ)` is a
   valid 72-word expansion (noting the minor typo `N = 68` for `N = 72` at `paper.md:148`), the
   Equation (8) characteristic `C` is a valid 64-word expansion, and `M' = M + C[:16]` collides
   with `M` under ADD-linearised SHA-256.

The exact `Word32` kernel classification and Formalization Note counterexamples on Equation (9)
live in `Papers.arxiv_1402_1314.AddLinearKernel`.
-/

public section

namespace Papers.arxiv_1402_1314

open Cslib.Crypto.SHA2
open scoped Matrix

/-! ### Helper: Unrolling `Fin 16` Sums -/

/-- Unroll a finite sum over `Fin 16` into 16 explicit summands. -/
theorem sum_univ_sixteen {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ i : Fin 16, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  repeat rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_zero, zero_add]
  rfl

/-- API lemma: the first 16 words of `addLinearExpand M N` equal `M`. -/
theorem addLinearExpand_lt_sixteen {R : Type*} [Add R] (M : Fin 16 → R) (N : ℕ)
    (i : Fin N) (hi : i.val < 16) :
    addLinearExpand M N i = M ⟨i.val, hi⟩ :=
  expandWords_lt_sixteen addLinearExpStep M N i hi

/-- API lemma: for `16 ≤ i`, `addLinearExpand M N` satisfies recurrence (1). -/
theorem addLinearExpand_ge_sixteen {R : Type*} [Add R] (M : Fin 16 → R) (N : ℕ)
    (i : Fin N) (hi : 16 ≤ i.val) :
    addLinearExpand M N i =
      addLinearExpand M N ⟨i.val - 2, by omega⟩ +
      addLinearExpand M N ⟨i.val - 7, by omega⟩ +
      addLinearExpand M N ⟨i.val - 15, by omega⟩ +
      addLinearExpand M N ⟨i.val - 16, by omega⟩ :=
  expandWords_ge_sixteen addLinearExpStep M N i hi

/-! ### ADD-Linearity of Compression and Message Expansion -/

section AddLinearity

variable {R : Type*} [CommRing R]

/-- Difference of two ADD-linear steps equals a zero-constant step on the difference. -/
theorem addLinearStep_sub (s' s : ChainingVars R) (k w' w : R) :
    addLinearStep s' k w' - addLinearStep s k w = addLinearStep (s' - s) 0 (w' - w) := by
  ext <;> simp only [addLinearStep_eq, ChainingVars.sub_a, ChainingVars.sub_b,
    ChainingVars.sub_c, ChainingVars.sub_d, ChainingVars.sub_e, ChainingVars.sub_f,
    ChainingVars.sub_g, ChainingVars.sub_h] <;> ring

/-- Zero-constant ADD-linear step preserves zero. -/
@[simp] theorem addLinearStep_zero :
    addLinearStep (0 : ChainingVars R) 0 0 = 0 := by
  ext <;> simp [addLinearStep_eq]

/-- Zero-constant ADD-linear step is additive. -/
theorem addLinearStep_add (s₁ s₂ : ChainingVars R) (w₁ w₂ : R) :
    addLinearStep (s₁ + s₂) 0 (w₁ + w₂) =
      addLinearStep s₁ 0 w₁ + addLinearStep s₂ 0 w₂ := by
  ext <;> simp only [addLinearStep_eq, ChainingVars.add_a, ChainingVars.add_b,
    ChainingVars.add_c, ChainingVars.add_d, ChainingVars.add_e, ChainingVars.add_f,
    ChainingVars.add_g, ChainingVars.add_h] <;> ring

/-- Zero-constant ADD-linear step commutes with `ChainingVars.smul`. -/
theorem addLinearStep_smul (c : R) (s : ChainingVars R) (w : R) :
    addLinearStep (ChainingVars.smul c s) 0 (c * w) =
      ChainingVars.smul c (addLinearStep s 0 w) := by
  ext <;> simp only [addLinearStep_eq, ChainingVars.smul_a,
    ChainingVars.smul_b, ChainingVars.smul_c, ChainingVars.smul_d, ChainingVars.smul_e,
    ChainingVars.smul_f, ChainingVars.smul_g, ChainingVars.smul_h, smul_eq_mul] <;> ring

private theorem runStepsAux_addLinear_sub {N : ℕ} (K W' W : Fin N → R) (s' s : ChainingVars R) :
    ∀ (m : ℕ) (hm : m ≤ N),
      runStepsAux addLinearStep K W' s' m hm - runStepsAux addLinearStep K W s m hm =
        runStepsAux addLinearStep 0 (W' - W) (s' - s) m hm
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [runStepsAux, Pi.zero_apply, Pi.sub_apply]
    rw [addLinearStep_sub, runStepsAux_addLinear_sub K W' W s' s m (by omega)]

/-- The difference of two `N`-step ADD-linear compression runs equals a zero-constant run on the
difference of states and expanded messages. -/
theorem runSteps_addLinear_sub {N : ℕ} (K W' W : Fin N → R) (s' s : ChainingVars R) :
    runSteps addLinearStep K W' s' - runSteps addLinearStep K W s =
      runSteps addLinearStep 0 (W' - W) (s' - s) :=
  runStepsAux_addLinear_sub K W' W s' s N le_rfl

private theorem runStepsAux_addLinear_zero {N : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ N),
      runStepsAux (addLinearStep (R := R)) 0 0 0 m hm = 0
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [runStepsAux, Pi.zero_apply]
    rw [runStepsAux_addLinear_zero m (by omega), addLinearStep_zero]

/-- Zero-constant ADD-linear run on zero inputs returns zero. -/
@[simp] theorem runSteps_addLinear_zero {N : ℕ} :
    runSteps (addLinearStep (R := R)) (0 : Fin N → R) 0 0 = 0 :=
  runStepsAux_addLinear_zero N le_rfl

private theorem runStepsAux_addLinear_add {N : ℕ} (W₁ W₂ : Fin N → R) (s₁ s₂ : ChainingVars R) :
    ∀ (m : ℕ) (hm : m ≤ N),
      runStepsAux addLinearStep 0 (W₁ + W₂) (s₁ + s₂) m hm =
        runStepsAux addLinearStep 0 W₁ s₁ m hm + runStepsAux addLinearStep 0 W₂ s₂ m hm
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [runStepsAux, Pi.zero_apply, Pi.add_apply]
    rw [runStepsAux_addLinear_add W₁ W₂ s₁ s₂ m (by omega), addLinearStep_add]

/-- Zero-constant ADD-linear run is additive in `(W, s)`. -/
theorem runSteps_addLinear_add {N : ℕ} (W₁ W₂ : Fin N → R) (s₁ s₂ : ChainingVars R) :
    runSteps addLinearStep 0 (W₁ + W₂) (s₁ + s₂) =
      runSteps addLinearStep 0 W₁ s₁ + runSteps addLinearStep 0 W₂ s₂ :=
  runStepsAux_addLinear_add W₁ W₂ s₁ s₂ N le_rfl

/-- Zero-constant ADD-linear run distributes over finite sums of message schedules. -/
theorem runSteps_addLinear_sum {N : ℕ} {ι : Type*} (t : Finset ι) (f : ι → Fin N → R) :
    runSteps addLinearStep 0 (∑ i ∈ t, f i) 0 =
      ∑ i ∈ t, runSteps addLinearStep 0 (f i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : (0 : ChainingVars R) = 0 + 0 := (add_zero 0).symm
    conv_lhs => rw [h0]
    rw [runSteps_addLinear_add, ih]

/-- `addLinearExpand` is additive in the 16-word input message. -/
theorem addLinearExpand_add (M₁ M₂ : Fin 16 → R) (N : ℕ) :
    addLinearExpand (M₁ + M₂) N = addLinearExpand M₁ N + addLinearExpand M₂ N := by
  funext i
  rcases i with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h16 : n < 16
    · simp only [Pi.add_apply, addLinearExpand_lt_sixteen _ N ⟨n, hn⟩ h16]
    · have hge : 16 ≤ n := Nat.le_of_not_lt h16
      simp only [Pi.add_apply]
      rw [addLinearExpand_ge_sixteen (M₁ + M₂) N ⟨n, hn⟩ hge,
        addLinearExpand_ge_sixteen M₁ N ⟨n, hn⟩ hge,
        addLinearExpand_ge_sixteen M₂ N ⟨n, hn⟩ hge]
      have i2 := ih (n - 2) (by omega) (by omega)
      have i7 := ih (n - 7) (by omega) (by omega)
      have i15 := ih (n - 15) (by omega) (by omega)
      have i16 := ih (n - 16) (by omega) (by omega)
      simp only [Pi.add_apply] at i2 i7 i15 i16
      rw [i2, i7, i15, i16]
      ring

/-- `addLinearExpand` respects subtraction. -/
theorem addLinearExpand_sub (M₁ M₂ : Fin 16 → R) (N : ℕ) :
    addLinearExpand (M₁ - M₂) N = addLinearExpand M₁ N - addLinearExpand M₂ N := by
  have h := addLinearExpand_add (M₁ - M₂) M₂ N
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- `IsAddLinearExpanded` is closed under addition. -/
theorem isAddLinearExpanded_add {N : ℕ} {U V : Fin N → R}
    (hU : IsAddLinearExpanded U) (hV : IsAddLinearExpanded V) :
    IsAddLinearExpanded (U + V) := by
  intro i hi
  simp only [Pi.add_apply, addLinearExpStep_eq, hU i hi, hV i hi]
  ring

/-- `IsAddLinearExpanded` is closed under subtraction. -/
theorem isAddLinearExpanded_sub {N : ℕ} {U V : Fin N → R}
    (hU : IsAddLinearExpanded U) (hV : IsAddLinearExpanded V) :
    IsAddLinearExpanded (U - V) := by
  intro i hi
  simp only [Pi.sub_apply, addLinearExpStep_eq, hU i hi, hV i hi]
  ring

/-- `IsAddLinearExpanded` is closed under scalar multiplication. -/
theorem isAddLinearExpanded_smul {N : ℕ} (c : R) {U : Fin N → R}
    (hU : IsAddLinearExpanded U) :
    IsAddLinearExpanded (c • U) := by
  intro i hi
  simp only [Pi.smul_apply, smul_eq_mul, addLinearExpStep_eq, hU i hi]
  ring

/-- Two messages collide under `addLinearCompress` iff their expanded difference yields zero
working-register difference. -/
theorem addLinearCompress_eq_iff {N : ℕ} (K : Fin N → R) (init : ChainingVars R)
    (M' M : Fin 16 → R) :
    addLinearCompress K init M' = addLinearCompress K init M ↔
      runSteps addLinearStep 0 (addLinearExpand (M' - M) N) 0 = 0 := by
  simp only [addLinearCompress_eq, add_right_inj]
  rw [← sub_eq_zero, runSteps_addLinear_sub, sub_self, addLinearExpand_sub]

end AddLinearity

/-! ### Table 1 and Equation (4): Single-Disturbance Correction -/

section Table1

variable {R : Type*} [CommRing R]

/-- The 9-step single-disturbance message difference schedule from Equation (4)
(`paper.md:76`): `[δ, -4δ, 2δ, 2δ, 4δ, 2δ, δ, 0, -δ]`. -/
@[expose] def addLinearCorrection (δ : R) (k : Fin 9) : R :=
  match k.val with
  | 0 => δ
  | 1 => -(4 * δ)
  | 2 => 2 * δ
  | 3 => 2 * δ
  | 4 => 4 * δ
  | 5 => 2 * δ
  | 6 => δ
  | 7 => 0
  | _ => -δ

/-- All 10 chaining-variable difference rows of Table 1 (`paper.md:85–95`), from step `i`
through step `i + 9`. -/
@[expose] def table1States (δ : R) (k : Fin 10) : ChainingVars R :=
  match k.val with
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨δ, 0, 0, 0, δ, 0, 0, 0⟩
  | 2 => ⟨0, δ, 0, 0, -(2 * δ), δ, 0, 0⟩
  | 3 => ⟨0, 0, δ, 0, -δ, -(2 * δ), δ, 0⟩
  | 4 => ⟨0, 0, 0, δ, -δ, -δ, -(2 * δ), δ⟩
  | 5 => ⟨0, 0, 0, 0, δ, -δ, -δ, -(2 * δ)⟩
  | 6 => ⟨0, 0, 0, 0, 0, δ, -δ, -δ⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, δ, -δ⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, δ⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Every transition in Table 1 (`paper.md:85–95`) holds symbolically over any commutative ring
`R` and arbitrary disturbance `δ : R`. -/
theorem table1_step (δ : R) (k : Fin 9) :
    addLinearStep (table1States δ ⟨k.val, by omega⟩) 0 (addLinearCorrection δ k) =
      table1States δ ⟨k.val + 1, by omega⟩ := by
  fin_cases k <;> ext <;>
    simp only [table1States, addLinearCorrection, addLinearStep_eq] <;> ring

/-- Table 1 cancellation (`paper.md:74–100`): applying the 9-step sequence
`[δ, -4δ, 2δ, 2δ, 4δ, 2δ, δ, 0, -δ]` to the zero state returns to the zero state. -/
theorem table1_cancels (δ : R) :
    runSteps addLinearStep 0 (addLinearCorrection δ) 0 = 0 := by
  have h : ∀ (m : ℕ) (hm : m ≤ 9),
      runStepsAux addLinearStep 0 (addLinearCorrection δ) 0 m hm =
        table1States δ ⟨m, by omega⟩ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [runStepsAux_succ, Pi.zero_apply]
      rw [ih (by omega)]
      exact table1_step δ ⟨m, hm⟩
  exact h 9 le_rfl

/-- Single-disturbance correction pattern placed at step `i` within a 64-step schedule. -/
@[expose] def singleDisturbanceSchedule (i : Fin 64) (δ : R) : Fin 64 → R :=
  fun s ↦ if h : i.val ≤ s.val ∧ s.val - i.val < 9 then
    addLinearCorrection δ ⟨s.val - i.val, h.2⟩
  else 0

/-- Any single disturbance placed at step `i < 56` with its 8 corrections in `i + 1 .. i + 8`
cancels completely to zero by step 64 (`paper.md:133`). -/
theorem runSteps_singleDisturbanceSchedule (i : Fin 64) (hi : i.val < 56) (δ : R) :
    runSteps addLinearStep 0 (singleDisturbanceSchedule i δ) 0 = 0 := by
  have hstate : ∀ (m : ℕ) (hm : m ≤ 64),
      runStepsAux addLinearStep 0 (singleDisturbanceSchedule i δ) 0 m hm =
        if h : i.val ≤ m ∧ m - i.val < 10 then table1States δ ⟨m - i.val, h.2⟩ else 0 := by
    intro m hm
    induction m with
    | zero =>
      rw [runStepsAux_zero]
      split_ifs with h
      · have h0 : 0 - i.val = 0 := Nat.zero_sub _
        simp only [h0, table1States]
        rfl
      · rfl
    | succ m ih =>
      simp only [runStepsAux_succ, Pi.zero_apply]
      rw [ih (by omega)]
      by_cases hlt : m < i.val
      · have h1 : ¬ (i.val ≤ m ∧ m - i.val < 10) := by omega
        have h2 : ¬ (i.val ≤ m ∧ m - i.val < 9) := by omega
        simp only [h1, ↓reduceDIte]
        have hsched : singleDisturbanceSchedule i δ ⟨m, hm⟩ = 0 := by
          simp only [singleDisturbanceSchedule, h2, ↓reduceDIte]
        rw [hsched, addLinearStep_zero]
        by_cases heq : i.val = m + 1
        · have h3 : i.val ≤ m + 1 ∧ m + 1 - i.val < 10 := by omega
          simp only [h3, and_self, ↓reduceDIte]
          have hsub : m + 1 - i.val = 0 := by omega
          simp only [hsub, table1States]
          rfl
        · have h3 : ¬ (i.val ≤ m + 1 ∧ m + 1 - i.val < 10) := by omega
          simp only [h3, ↓reduceDIte]
      · by_cases hmid : m - i.val < 9
        · have h1 : i.val ≤ m ∧ m - i.val < 10 := by omega
          have h2 : i.val ≤ m ∧ m - i.val < 9 := by omega
          have h3 : i.val ≤ m + 1 ∧ m + 1 - i.val < 10 := by omega
          simp only [h1, h3, and_self, ↓reduceDIte]
          have hsched : singleDisturbanceSchedule i δ ⟨m, hm⟩ =
              addLinearCorrection δ ⟨m - i.val, hmid⟩ := by
            simp only [singleDisturbanceSchedule, h2, and_self, ↓reduceDIte]
          rw [hsched]
          have hstep := table1_step δ ⟨m - i.val, hmid⟩
          have hsub : m + 1 - i.val = m - i.val + 1 := by omega
          simpa only [hsub] using hstep
        · have h2 : ¬ (i.val ≤ m ∧ m - i.val < 9) := by omega
          have h3 : ¬ (i.val ≤ m + 1 ∧ m + 1 - i.val < 10) := by omega
          simp only [h3, ↓reduceDIte]
          have hsched : singleDisturbanceSchedule i δ ⟨m, hm⟩ = 0 := by
            simp only [singleDisturbanceSchedule, h2, ↓reduceDIte]
          rw [hsched]
          split_ifs with h1
          · have h9 : m - i.val = 9 := by omega
            simp only [h9, table1States]
            exact addLinearStep_zero
          · exact addLinearStep_zero
  have h64 := hstate 64 le_rfl
  split_ifs at h64 with h
  · have h9 : 64 - i.val = 9 := by omega
    simp only [h9, table1States] at h64
    exact h64
  · exact h64

/-- The complete differential characteristic `C` of Equation (8) (`paper.md:138–140`):
`C = Δ - 4 Delay^1_64(Δ) + 2 Delay^2_64(Δ) + 2 Delay^3_64(Δ) + 4 Delay^4_64(Δ)`
`  + 2 Delay^5_64(Δ) + Delay^6_64(Δ) - Delay^8_64(Δ)`. -/
@[expose] def addLinearCharacteristic (Δ : Fin 64 → R) : Fin 64 → R :=
  Δ - (4 : R) • delayTrunc 64 1 Δ + (2 : R) • delayTrunc 64 2 Δ +
    (2 : R) • delayTrunc 64 3 Δ + (4 : R) • delayTrunc 64 4 Δ +
    (2 : R) • delayTrunc 64 5 Δ + delayTrunc 64 6 Δ - delayTrunc 64 8 Δ

theorem addLinearCharacteristic_apply (Δ : Fin 64 → R) (i : Fin 64) :
    addLinearCharacteristic Δ i =
      Δ i - 4 * delayTrunc 64 1 Δ i + 2 * delayTrunc 64 2 Δ i +
      2 * delayTrunc 64 3 Δ i + 4 * delayTrunc 64 4 Δ i +
      2 * delayTrunc 64 5 Δ i + delayTrunc 64 6 Δ i - delayTrunc 64 8 Δ i := rfl

/-- Equation (8) decomposes identically as the sum of single-disturbance correction schedules
over all 64 steps (`paper.md:142`). -/
theorem addLinearCharacteristic_eq_sum_single (Δ : Fin 64 → R) :
    addLinearCharacteristic Δ = ∑ i : Fin 64, singleDisturbanceSchedule i (Δ i) := by
  funext s
  rw [Finset.sum_apply]
  have hsplit : ∀ (k : Fin 9),
      (∑ i : Fin 64, if i.val + k.val = s.val then addLinearCorrection (Δ i) k else 0) =
        if hks : k.val ≤ s.val then addLinearCorrection (Δ ⟨s.val - k.val, by omega⟩) k
        else 0 := by
    intro k
    split_ifs with hks
    · rw [Finset.sum_eq_single ⟨s.val - k.val, by omega⟩]
      · simp only [Nat.sub_add_cancel hks, ↓reduceIte]
      · intro b _ hb
        have hne : b.val + k.val ≠ s.val := by
          intro heq
          apply hb
          apply Fin.ext
          dsimp only
          omega
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : b.val + k.val ≠ s.val := by omega
      simp [hne]
  have hterm : ∀ i : Fin 64,
      singleDisturbanceSchedule i (Δ i) s =
        ∑ k : Fin 9, if i.val + k.val = s.val then addLinearCorrection (Δ i) k else 0 := by
    intro i
    simp only [singleDisturbanceSchedule]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨s.val - i.val, h.2⟩]
      · simp only [Nat.add_sub_of_le h.1, ↓reduceIte]
      · intro b _ hb
        have hne : i.val + b.val ≠ s.val := by
          intro heq
          apply hb
          apply Fin.ext
          dsimp only
          omega
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · symm
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : i.val + b.val ≠ s.val := by omega
      simp [hne]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [hsplit]
  have hsum9 : ∀ f : Fin 9 → R,
      ∑ k : Fin 9, f k =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
    intro f
    repeat rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_zero, zero_add]
    rfl
  rw [hsum9]
  have hdt : ∀ (k : ℕ) (c : R),
      (if hk : k ≤ s.val then c * Δ ⟨s.val - k, by omega⟩ else 0) = c * delayTrunc 64 k Δ s := by
    intro k c
    split_ifs with hk
    · rw [delayTrunc_ge 64 k Δ s hk (by omega)]
    · rw [delayTrunc_lt 64 k Δ s (by omega), mul_zero]
  have hdt1 : ∀ (k : ℕ),
      (if hk : k ≤ s.val then Δ ⟨s.val - k, by omega⟩ else 0) = delayTrunc 64 k Δ s := by
    intro k
    simpa only [one_mul] using hdt k 1
  have hdt_neg : ∀ (k : ℕ) (c : R),
      (if hk : k ≤ s.val then -(c * Δ ⟨s.val - k, by omega⟩) else 0) =
        -(c * delayTrunc 64 k Δ s) := by
    intro k c
    split_ifs with hk
    · rw [delayTrunc_ge 64 k Δ s hk (by omega)]
    · rw [delayTrunc_lt 64 k Δ s (by omega), mul_zero, neg_zero]
  have hdt_neg1 : ∀ (k : ℕ),
      (if hk : k ≤ s.val then -Δ ⟨s.val - k, by omega⟩ else 0) = -delayTrunc 64 k Δ s := by
    intro k
    simpa only [one_mul] using hdt_neg k 1
  simp only [addLinearCharacteristic, addLinearCorrection, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 9).val = 3 by rfl, show (4 : Fin 9).val = 4 by rfl,
    show (5 : Fin 9).val = 5 by rfl, show (6 : Fin 9).val = 6 by rfl,
    show (7 : Fin 9).val = 7 by rfl, show (8 : Fin 9).val = 8 by rfl, dite_eq_ite, ite_self]
  rw [hdt1 0, delayTrunc_zero, hdt_neg 1 4, hdt 2 2, hdt 3 2, hdt 4 4, hdt 5 2, hdt1 6,
    hdt_neg1 8]
  ring

/-- If the last 8 words of `Δ` vanish (`Δ 56 = ... = Δ 63 = 0`), then feeding
`addLinearCharacteristic Δ` into the zero-constant ADD-linear compression function produces zero
output state difference (`paper.md:133, 142`). -/
theorem runSteps_addLinearCharacteristic_eq_zero {Δ : Fin 64 → R}
    (hlast : ∀ i : Fin 64, 56 ≤ i.val → Δ i = 0) :
    runSteps addLinearStep 0 (addLinearCharacteristic Δ) 0 = 0 := by
  rw [addLinearCharacteristic_eq_sum_single, runSteps_addLinear_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i.val < 56
  · exact runSteps_singleDisturbanceSchedule i hi (Δ i)
  · have hzero : Δ i = 0 := hlast i (Nat.le_of_not_lt hi)
    have hsched : singleDisturbanceSchedule i (Δ i) = 0 := by
      funext s
      simp only [singleDisturbanceSchedule, hzero, Pi.zero_apply]
      split_ifs with h
      · generalize hk : (⟨s.val - i.val, h.2⟩ : Fin 9) = k
        fin_cases k <;> simp [addLinearCorrection]
      · rfl
    rw [hsched, runSteps_addLinear_zero]

/-- The first 16 words of `addLinearCharacteristic Δ` vanish iff the first 16 words of `Δ`
vanish (lower-triangular Toeplitz invertibility). -/
theorem addLinearCharacteristic_head_eq_zero_iff (Δ : Fin 64 → R) :
    (∀ i : Fin 16, addLinearCharacteristic Δ ⟨i.val, by omega⟩ = 0) ↔
      (∀ i : Fin 16, Δ ⟨i.val, by omega⟩ = 0) := by
  constructor
  · intro hC i
    rcases i with ⟨n, hn⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hCn := hC ⟨n, hn⟩
      have hterm : ∀ k : ℕ, 1 ≤ k → k ≤ 8 →
          delayTrunc 64 k Δ ⟨n, by omega⟩ = 0 := by
        intro k hk1 _
        by_cases hkn : k ≤ n
        · rw [delayTrunc_ge 64 k Δ ⟨n, by omega⟩ hkn (by omega)]
          exact ih (n - k) (by omega) (by omega)
        · exact delayTrunc_lt 64 k Δ ⟨n, by omega⟩ (show n < k by omega)
      simp only [addLinearCharacteristic, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hterm 1 (by decide) (by decide), hterm 2 (by decide) (by decide),
        hterm 3 (by decide) (by decide), hterm 4 (by decide) (by decide),
        hterm 5 (by decide) (by decide), hterm 6 (by decide) (by decide),
        hterm 8 (by decide) (by decide), mul_zero, sub_zero, add_zero] at hCn
      exact hCn
  · intro hΔ i
    have hterm : ∀ k : ℕ, k ≤ 8 → delayTrunc 64 k Δ ⟨i.val, by omega⟩ = 0 := by
      intro k _
      by_cases hki : k ≤ i.val
      · rw [delayTrunc_ge 64 k Δ ⟨i.val, by omega⟩ hki (by omega)]
        exact hΔ ⟨i.val - k, by omega⟩
      · exact delayTrunc_lt 64 k Δ ⟨i.val, by omega⟩ (show i.val < k by omega)
    simp only [addLinearCharacteristic, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hΔ i, hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide), hterm 4 (by decide),
      hterm 5 (by decide), hterm 6 (by decide), hterm 8 (by decide),
      mul_zero, sub_zero, add_zero]

end Table1

/-! ### Lemma III.A (also cited as Lemma 3.1): Delay-Truncation Invariance -/

/-- **Lemma III.A** (`paper.md:110–115`, also referenced as Lemma 3.1 at `paper.md:146`):
For any 4-tap recurrence `step` (including original SHA-256, ADD-linear, and XOR-linear
expansions), if `Delay^a(W)` satisfies the recurrence of length `N + a`, then every
`Delay_N^b(W)` with `0 ≤ b ≤ a` satisfies the recurrence of length `N`. -/
theorem lemma_iii_a {α : Type*} [Zero α] (step : α → α → α → α → α)
    {N a b : ℕ} (hba : b ≤ a) {W : Fin N → α}
    (hW : IsRecurrence step (delay a W)) :
    IsRecurrence step (delayTrunc N b W) := by
  have hshift : ∀ (j : ℕ) (hj : j < N),
      delayTrunc N b W ⟨j, hj⟩ = delay a W ⟨a - b + j, by omega⟩ := by
    intro j hj
    by_cases hjb : j < b
    · rw [delayTrunc_lt N b W ⟨j, hj⟩ hjb,
        delay_lt a W ⟨a - b + j, by omega⟩ (show a - b + j < a by omega)]
    · have h1 : b ≤ j := Nat.le_of_not_lt hjb
      rw [delayTrunc_ge N b W ⟨j, hj⟩ h1 (by omega),
        delay_ge a W ⟨a - b + j, by omega⟩ (show a ≤ a - b + j by omega)]
      congr 1
      ext
      dsimp
      omega
  intro i hi
  rw [hshift i.val i.is_lt, hW ⟨a - b + i.val, by omega⟩ (show 16 ≤ a - b + i.val by omega)]
  have h2 : a - b + i.val - 2 = a - b + (i.val - 2) := by omega
  have h7 : a - b + i.val - 7 = a - b + (i.val - 7) := by omega
  have h15 : a - b + i.val - 15 = a - b + (i.val - 15) := by omega
  have h16 : a - b + i.val - 16 = a - b + (i.val - 16) := by omega
  rw [hshift (i.val - 2) (by omega), hshift (i.val - 7) (by omega),
    hshift (i.val - 15) (by omega), hshift (i.val - 16) (by omega)]
  simp only [h2, h7, h15, h16]

/-- Specialization of Lemma III.A to `N = 64` for the ADD-linear expansion. -/
theorem lemma_iii_a_64 {R : Type*} [Add R] [Zero R] {a b : ℕ} (hba : b ≤ a) {W : Fin 64 → R}
    (hW : IsAddLinearExpanded (delay a W)) :
    IsAddLinearExpanded (delayTrunc 64 b W) :=
  lemma_iii_a addLinearExpStep hba hW

/-! ### Linear Expansion Matrices `S`, `A`, `A⁻¹`, `E` and Theorem III.B -/

section MatricesAndTheoremIIIB

/-- Single-step `16 × 16` companion matrix `S` advancing a 16-word sliding window by one step
under the ADD-linear recurrence `W_i = W_{i-2} + W_{i-7} + W_{i-15} + W_{i-16}`. -/
@[expose] def stepMatrix (R : Type*) [CommRing R] : Matrix (Fin 16) (Fin 16) R :=
  Matrix.of fun i j ↦
    if i.val < 15 then
      if j.val = i.val + 1 then 1 else 0
    else
      if j.val = 0 ∨ j.val = 1 ∨ j.val = 9 ∨ j.val = 14 then 1 else 0

theorem stepMatrix_apply (R : Type*) [CommRing R] (i j : Fin 16) :
    stepMatrix R i j =
      if i.val < 15 then
        if j.val = i.val + 1 then 1 else 0
      else
        if j.val = 0 ∨ j.val = 1 ∨ j.val = 9 ∨ j.val = 14 then 1 else 0 := rfl

/-- Exact inverse `S⁻¹` of `stepMatrix`, stepping a 16-word window backward by one position via
`W_{i-16} = W_i - W_{i-15} - W_{i-7} - W_{i-2}`. -/
@[expose] def stepMatrixInv (R : Type*) [CommRing R] : Matrix (Fin 16) (Fin 16) R :=
  Matrix.of fun i j ↦
    if i.val = 0 then
      if j.val = 15 then 1
      else if j.val = 0 ∨ j.val = 8 ∨ j.val = 13 then -1
      else 0
    else
      if j.val + 1 = i.val then 1 else 0

/-- Single-step forward window shift corresponding to `stepMatrix *ᵥ v`. -/
@[expose] def fwdWindowStep {R : Type*} [CommRing R] (v : Fin 16 → R) : Fin 16 → R :=
  fun i ↦ if h : i.val < 15 then v ⟨i.val + 1, by omega⟩ else v 14 + v 9 + v 1 + v 0

/-- Single-step backward window shift corresponding to `stepMatrixInv *ᵥ v`. -/
@[expose] def bwdWindowStep {R : Type*} [CommRing R] (v : Fin 16 → R) : Fin 16 → R :=
  fun i ↦ if h : i.val = 0 then v 15 - v 13 - v 8 - v 0 else v ⟨i.val - 1, by omega⟩

/-- `stepMatrix R *ᵥ v = fwdWindowStep v`. -/
theorem stepMatrix_mulVec {R : Type*} [CommRing R] (v : Fin 16 → R) :
    stepMatrix R *ᵥ v = fwdWindowStep v := by
  funext i
  fin_cases i
  all_goals
    simp only [Matrix.mulVec, dotProduct, sum_univ_sixteen, stepMatrix, Matrix.of_apply,
      fwdWindowStep, Fin.isValue]
    norm_num
  ring

/-- `stepMatrixInv R *ᵥ v = bwdWindowStep v`. -/
theorem stepMatrixInv_mulVec {R : Type*} [CommRing R] (v : Fin 16 → R) :
    stepMatrixInv R *ᵥ v = bwdWindowStep v := by
  funext i
  fin_cases i
  all_goals
    simp only [Matrix.mulVec, dotProduct, sum_univ_sixteen, stepMatrixInv, Matrix.of_apply,
      bwdWindowStep, Fin.isValue]
    norm_num
  ring

/-- `fwdWindowStep` and `bwdWindowStep` are mutually inverse. -/
theorem fwdWindowStep_bwdWindowStep {R : Type*} [CommRing R] (v : Fin 16 → R) :
    fwdWindowStep (bwdWindowStep v) = v := by
  funext i
  fin_cases i
  all_goals
    simp only [fwdWindowStep, bwdWindowStep, Fin.isValue]
    norm_num

/-- `bwdWindowStep` and `fwdWindowStep` are mutually inverse. -/
theorem bwdWindowStep_fwdWindowStep {R : Type*} [CommRing R] (v : Fin 16 → R) :
    bwdWindowStep (fwdWindowStep v) = v := by
  funext i
  fin_cases i
  all_goals
    simp only [fwdWindowStep, bwdWindowStep, Fin.isValue]
    norm_num
  ring

/-- `stepMatrix R * stepMatrixInv R = 1`. -/
theorem stepMatrix_mul_inv (R : Type*) [CommRing R] :
    stepMatrix R * stepMatrixInv R = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, stepMatrixInv_mulVec, stepMatrix_mulVec,
    fwdWindowStep_bwdWindowStep]

/-- `stepMatrixInv R * stepMatrix R = 1`. -/
theorem stepMatrix_inv_mul (R : Type*) [CommRing R] :
    stepMatrixInv R * stepMatrix R = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, stepMatrix_mulVec, stepMatrixInv_mulVec,
    bwdWindowStep_fwdWindowStep]

/-- The `16 × 16` block expansion matrix `A = S^16` producing 16 new words from 16 old words
(`paper.md:116`). -/
@[expose] def blockMatrix (R : Type*) [CommRing R] : Matrix (Fin 16) (Fin 16) R :=
  stepMatrix R ^ 16

/-- The exact inverse `A⁻¹ = (S⁻¹)^16` of `blockMatrix` (`paper.md:124, 151`). -/
@[expose] def blockMatrixInv (R : Type*) [CommRing R] : Matrix (Fin 16) (Fin 16) R :=
  stepMatrixInv R ^ 16

private theorem pow_mul_pow_eq_one {M : Type*} [Monoid M] {a b : M} (h : a * b = 1) (n : ℕ) :
    a ^ n * b ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a b, h, one_mul, ih]

/-- `A * A⁻¹ = I_16` over any commutative ring (`paper.md:151`). -/
theorem blockMatrix_mul_inv (R : Type*) [CommRing R] :
    blockMatrix R * blockMatrixInv R = 1 :=
  pow_mul_pow_eq_one (stepMatrix_mul_inv R) 16

/-- `A⁻¹ * A = I_16` over any commutative ring (`paper.md:151`). -/
theorem blockMatrix_inv_mul (R : Type*) [CommRing R] :
    blockMatrixInv R * blockMatrix R = 1 :=
  pow_mul_pow_eq_one (stepMatrix_inv_mul R) 16

/-- `A` acts bijectively on `Fin 16 → R` (`paper.md:151`, "since `A` is a bijection"). -/
theorem blockMatrix_bijective (R : Type*) [CommRing R] :
    Function.Bijective (blockMatrix R).mulVec :=
  Function.bijective_iff_has_inverse.mpr ⟨(blockMatrixInv R).mulVec,
    fun v ↦ by rw [Matrix.mulVec_mulVec, blockMatrix_inv_mul, Matrix.one_mulVec],
    fun v ↦ by rw [Matrix.mulVec_mulVec, blockMatrix_mul_inv, Matrix.one_mulVec]⟩

/-- Iterated power of `stepMatrix` equals iterated `fwdWindowStep`. -/
theorem stepMatrix_pow_mulVec {R : Type*} [CommRing R] (k : ℕ) (v : Fin 16 → R) :
    (stepMatrix R ^ k) *ᵥ v = fwdWindowStep^[k] v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, stepMatrix_mulVec, Function.iterate_succ_apply']

/-- Iterated power of `stepMatrixInv` equals iterated `bwdWindowStep`. -/
theorem stepMatrixInv_pow_mulVec {R : Type*} [CommRing R] (k : ℕ) (v : Fin 16 → R) :
    (stepMatrixInv R ^ k) *ᵥ v = bwdWindowStep^[k] v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, stepMatrixInv_mulVec, Function.iterate_succ_apply']

/-- `stepMatrix^k *ᵥ M` gives the 16-word window starting at index `k` of `addLinearExpand M N`. -/
theorem stepMatrix_pow_mulVec_eq_expand {R : Type*} [CommRing R] (M : Fin 16 → R) (N k : ℕ)
    (hk : 16 + k ≤ N) :
    ∀ j : Fin 16, ((stepMatrix R ^ k) *ᵥ M) j = addLinearExpand M N ⟨k + j.val, by omega⟩ := by
  induction k with
  | zero =>
    intro j
    simp only [pow_zero, Matrix.one_mulVec, Nat.zero_add]
    exact (addLinearExpand_lt_sixteen M N ⟨j.val, by omega⟩ j.is_lt).symm
  | succ k ih =>
    intro j
    rw [pow_succ', ← Matrix.mulVec_mulVec, stepMatrix_mulVec, fwdWindowStep]
    split_ifs with hj
    · rw [ih (by omega) ⟨j.val + 1, by omega⟩]
      congr 1; ext; dsimp; omega
    · have hj15 : j.val = 15 := by omega
      have hge : 16 ≤ k + 1 + j.val := by omega
      rw [addLinearExpand_ge_sixteen M N ⟨k + 1 + j.val, by omega⟩ hge]
      rw [ih (by omega) 14, ih (by omega) 9, ih (by omega) 1, ih (by omega) 0]
      have e2 : (⟨k + (14 : Fin 16).val, by omega⟩ : Fin N) = ⟨k + 1 + j.val - 2, by omega⟩ := by
        ext; dsimp; omega
      have e7 : (⟨k + (9 : Fin 16).val, by omega⟩ : Fin N) = ⟨k + 1 + j.val - 7, by omega⟩ := by
        ext; dsimp; omega
      have e15 : (⟨k + (1 : Fin 16).val, by omega⟩ : Fin N) = ⟨k + 1 + j.val - 15, by omega⟩ := by
        ext; dsimp; omega
      have e16 : (⟨k + (0 : Fin 16).val, by omega⟩ : Fin N) = ⟨k + 1 + j.val - 16, by omega⟩ := by
        ext; dsimp; omega
      rw [e2, e7, e15, e16]

/-- `blockMatrix^t *ᵥ M` equals the `t`-th 16-word block of `addLinearExpand M N`. -/
theorem blockMatrix_pow_mulVec_eq_expand {R : Type*} [CommRing R] (M : Fin 16 → R) (N t : ℕ)
    (ht : 16 * (t + 1) ≤ N) (j : Fin 16) :
    ((blockMatrix R ^ t) *ᵥ M) j = addLinearExpand M N ⟨16 * t + j.val, by omega⟩ := by
  rw [blockMatrix, ← pow_mul]
  exact stepMatrix_pow_mulVec_eq_expand M N (16 * t) (by omega) j

/-- The `64 × 16` expansion matrix `E = [I_16; A; A^2; A^3]` (Equation (5), `paper.md:116, 133`). -/
@[expose] def expansionMatrix (R : Type*) [CommRing R] : Matrix (Fin 64) (Fin 16) R :=
  Matrix.of fun i j ↦ (blockMatrix R ^ (i.val / 16)) ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ j

/-- The last 8 rows `M[8..15]` of a `16 × 16` matrix (written `M[8::16]` in `paper.md:123–127`). -/
@[expose] def lastEightRows {R : Type*} (M : Matrix (Fin 16) (Fin 16) R) :
    Matrix (Fin 8) (Fin 16) R :=
  Matrix.of fun i j ↦ M ⟨i.val + 8, by omega⟩ j

theorem lastEightRows_apply {R : Type*} (M : Matrix (Fin 16) (Fin 16) R) (i : Fin 8) (j : Fin 16) :
    lastEightRows M i j = M ⟨i.val + 8, by omega⟩ j := rfl

/-- The first 8 rows `M[0..7]` of a `16 × 16` matrix (used to analyse the mismatched system solved
for Equation (9)). -/
@[expose] def firstEightRows {R : Type*} (M : Matrix (Fin 16) (Fin 16) R) :
    Matrix (Fin 8) (Fin 16) R :=
  Matrix.of fun i j ↦ M ⟨i.val, by omega⟩ j

theorem firstEightRows_apply {R : Type*} (M : Matrix (Fin 16) (Fin 16) R) (i : Fin 8) (j : Fin 16) :
    firstEightRows M i j = M ⟨i.val, by omega⟩ j := rfl

variable {R : Type*} [CommRing R]

/-- `E *ᵥ M = addLinearExpand M 64` (Equation (5)). -/
theorem expansionMatrix_mulVec (M : Fin 16 → R) :
    expansionMatrix R *ᵥ M = addLinearExpand M 64 := by
  funext i
  have h1 : (expansionMatrix R *ᵥ M) i =
      ((blockMatrix R ^ (i.val / 16)) *ᵥ M) ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ := by
    simp only [Matrix.mulVec, dotProduct, expansionMatrix, Matrix.of_apply]
  rw [h1, blockMatrix_pow_mulVec_eq_expand M 64 (i.val / 16) (by omega)]
  congr 1
  ext
  dsimp
  exact Nat.div_add_mod i.val 16

/-- Equation (6) holds iff the last 8 words `Δ_56, ..., Δ_63` of `Δ = E *ᵥ Δ_M` are zero
(`paper.md:123, 133`). -/
theorem eq6_iff_last_eight_zero (ΔM : Fin 16 → R) :
    lastEightRows (blockMatrix R ^ 3) *ᵥ ΔM = 0 ↔
      ∀ i : Fin 64, 56 ≤ i.val → addLinearExpand ΔM 64 i = 0 := by
  constructor
  · intro h i hi
    have hj := congr_fun h ⟨i.val - 56, by omega⟩
    simp only [Matrix.mulVec, dotProduct, lastEightRows, Matrix.of_apply, Pi.zero_apply] at hj
    have hblk := blockMatrix_pow_mulVec_eq_expand ΔM 64 3 (by omega) ⟨i.val - 56 + 8, by omega⟩
    have hidx : (⟨16 * 3 + (i.val - 56 + 8), by omega⟩ : Fin 64) = i := by ext; dsimp; omega
    rw [hidx] at hblk
    rw [← hblk]
    exact hj
  · intro h
    funext r
    simp only [Matrix.mulVec, dotProduct, lastEightRows, Matrix.of_apply, Pi.zero_apply]
    have hblk := blockMatrix_pow_mulVec_eq_expand ΔM 64 3 (by omega) ⟨r.val + 8, by omega⟩
    change ((blockMatrix R ^ 3) *ᵥ ΔM) ⟨r.val + 8, by omega⟩ = 0
    rw [hblk]
    exact h ⟨16 * 3 + (r.val + 8), by omega⟩ (show 56 ≤ 16 * 3 + (r.val + 8) by omega)

private theorem delay8_isAddLinearExpanded_iff_core (ΔM u : Fin 16 → R)
    (W80 : Fin 80 → R) (W64 : Fin 64 → R)
    (hW80_lt : ∀ (i : Fin 80) (hi : i.val < 16), W80 i = u ⟨i.val, hi⟩)
    (hW80_ge : IsAddLinearExpanded W80)
    (hW80_16 : ∀ (j : Fin 16), W80 ⟨16 + j.val, by omega⟩ = ΔM j)
    (hW64_lt : ∀ (i : Fin 64) (hi : i.val < 16), W64 i = ΔM ⟨i.val, hi⟩)
    (hW64_ge : IsAddLinearExpanded W64) :
    IsAddLinearExpanded (delay 8 W64) ↔ ∀ r : Fin 8, u ⟨r.val + 8, by omega⟩ = 0 := by
  have hexp80 : ∀ (n : ℕ) (hn : n < 64),
      W80 ⟨16 + n, by omega⟩ = W64 ⟨n, hn⟩ := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h16 : n < 16
      · rw [hW80_16 ⟨n, h16⟩, hW64_lt ⟨n, hn⟩ h16]
      · have hge : 16 ≤ n := Nat.le_of_not_lt h16
        have h1 := hW80_ge ⟨16 + n, by omega⟩ (show 16 ≤ 16 + n by omega)
        have h2 := hW64_ge ⟨n, hn⟩ hge
        simp only [addLinearExpStep_eq] at h1 h2
        rw [h1, h2]
        have s2 : 16 + n - 2 = 16 + (n - 2) := by omega
        have s7 : 16 + n - 7 = 16 + (n - 7) := by omega
        have s15 : 16 + n - 15 = 16 + (n - 15) := by omega
        have s16 : 16 + n - 16 = 16 + (n - 16) := by omega
        simp only [s2, s7, s15, s16]
        rw [ih (n - 2) (by omega) (by omega), ih (n - 7) (by omega) (by omega),
          ih (n - 15) (by omega) (by omega), ih (n - 16) (by omega) (by omega)]
  constructor
  · intro hdel
    have hu_zero : ∀ (t : ℕ) (ht : t < 8), u ⟨15 - t, by omega⟩ = 0 := by
      intro t ht
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        have hrec_u := hW80_ge ⟨31 - t, by omega⟩ (show 16 ≤ 31 - t by omega)
        have hrec_d := hdel ⟨23 - t, by omega⟩ (show 16 ≤ 23 - t by omega)
        simp only [addLinearExpStep_eq] at hrec_u hrec_d
        have hlhs : W80 ⟨31 - t, by omega⟩ = delay 8 W64 ⟨23 - t, by omega⟩ := by
          rw [delay_ge 8 _ ⟨23 - t, by omega⟩ (show 8 ≤ 23 - t by omega)]
          have h1 : (⟨31 - t, by omega⟩ : Fin 80) = ⟨16 + (15 - t), by omega⟩ := by
            ext; dsimp; omega
          have h2 : (⟨23 - t - 8, by omega⟩ : Fin 64) = ⟨15 - t, by omega⟩ := by
            ext; dsimp; omega
          rw [h1, h2]
          exact hexp80 (15 - t) (by omega)
        have hmatch_any : ∀ (idx : ℕ) (h1 : 16 - t ≤ idx) (h2 : idx < 32),
            W80 ⟨idx, by omega⟩ = delay 8 W64 ⟨idx - 8, by omega⟩ := by
          intro idx h1 h2
          by_cases hlt : idx < 16
          · rw [hW80_lt ⟨idx, by omega⟩ hlt,
              delay_lt 8 _ ⟨idx - 8, by omega⟩ (show idx - 8 < 8 by omega)]
            have hsub : 15 - (15 - idx) = idx := by omega
            have h := ih (15 - idx) (by omega) (by omega)
            simpa only [hsub] using h
          · rw [delay_ge 8 _ ⟨idx - 8, by omega⟩ (show 8 ≤ idx - 8 by omega)]
            have e1 : (⟨idx, by omega⟩ : Fin 80) = ⟨16 + (idx - 16), by omega⟩ := by
              ext; dsimp; omega
            have e2 : (⟨idx - 8 - 8, by omega⟩ : Fin 64) = ⟨idx - 16, by omega⟩ := by
              ext; dsimp; omega
            rw [e1, e2]
            exact hexp80 (idx - 16) (by omega)
        have h2 := hmatch_any (31 - t - 2) (by omega) (by omega)
        have h7 := hmatch_any (31 - t - 7) (by omega) (by omega)
        have h15 := hmatch_any (31 - t - 15) (by omega) (by omega)
        have h16_u : W80 ⟨31 - t - 16, by omega⟩ = u ⟨15 - t, by omega⟩ := by
          rw [hW80_lt ⟨31 - t - 16, by omega⟩ (show 31 - t - 16 < 16 by omega)]
          congr 1; ext; dsimp; omega
        have h16_d : delay 8 W64 ⟨23 - t - 16, by omega⟩ = 0 :=
          delay_lt 8 _ ⟨23 - t - 16, by omega⟩ (show 23 - t - 16 < 8 by omega)
        have e2 : 31 - t - 2 - 8 = 23 - t - 2 := by omega
        have e7 : 31 - t - 7 - 8 = 23 - t - 7 := by omega
        have e15 : 31 - t - 15 - 8 = 23 - t - 15 := by omega
        simp only [e2] at h2
        simp only [e7] at h7
        simp only [e15] at h15
        rw [hlhs, hrec_d, h2, h7, h15, h16_u, h16_d] at hrec_u
        linear_combination -hrec_u
    intro r
    have h := hu_zero (7 - r.val) (by omega)
    have hr : 15 - (7 - r.val) = r.val + 8 := by omega
    simpa only [hr] using h
  · intro hu_zero
    have hslice : ∀ (j : Fin 72), delay 8 W64 j = W80 ⟨8 + j.val, by omega⟩ := by
      intro j
      by_cases hj : j.val < 8
      · rw [delay_lt 8 _ j hj, hW80_lt ⟨8 + j.val, by omega⟩ (show 8 + j.val < 16 by omega)]
        have h := hu_zero ⟨j.val, hj⟩
        have heq : (⟨8 + j.val, by omega⟩ : Fin 16) = ⟨j.val + 8, by omega⟩ := by
          ext; dsimp; omega
        rw [heq, h]
      · rw [delay_ge 8 _ j (Nat.le_of_not_lt hj)]
        have heq : (⟨8 + j.val, by omega⟩ : Fin 80) = ⟨16 + (j.val - 8), by omega⟩ := by
          ext; dsimp; omega
        rw [heq]
        exact (hexp80 (j.val - 8) (by omega)).symm
    intro i hi
    have hrec := hW80_ge ⟨8 + i.val, by omega⟩ (show 16 ≤ 8 + i.val by omega)
    simp only [addLinearExpStep_eq] at hrec ⊢
    rw [hslice i, hrec]
    rw [hslice ⟨i.val - 2, by omega⟩, hslice ⟨i.val - 7, by omega⟩,
      hslice ⟨i.val - 15, by omega⟩, hslice ⟨i.val - 16, by omega⟩]
    have s2 : 8 + i.val - 2 = 8 + (i.val - 2) := by omega
    have s7 : 8 + i.val - 7 = 8 + (i.val - 7) := by omega
    have s15 : 8 + i.val - 15 = 8 + (i.val - 15) := by omega
    have s16 : 8 + i.val - 16 = 8 + (i.val - 16) := by omega
    simp only [s2, s7, s15, s16]

/-- Equation (7) (`A⁻¹[8..15] · Δ_M = 0`) is necessary and sufficient for `Delay^8(E · Δ_M)` to
be a valid 72-word ADD-linear expansion (`paper.md:124, 148–149`, noting `64 + 8 = 72` rather than
the typographical `N = 68` at `paper.md:148`). -/
theorem delay8_isAddLinearExpanded_iff (ΔM : Fin 16 → R) :
    IsAddLinearExpanded (delay 8 (addLinearExpand ΔM 64)) ↔
      lastEightRows (blockMatrixInv R) *ᵥ ΔM = 0 := by
  have hAu : blockMatrix R *ᵥ (blockMatrixInv R *ᵥ ΔM) = ΔM := by
    rw [Matrix.mulVec_mulVec, blockMatrix_mul_inv, Matrix.one_mulVec]
  have h16 : ∀ j : Fin 16, addLinearExpand (blockMatrixInv R *ᵥ ΔM) 80 ⟨16 + j.val, by omega⟩ =
      ΔM j := by
    intro j
    have hb := blockMatrix_pow_mulVec_eq_expand (blockMatrixInv R *ᵥ ΔM) 80 1 (by omega) j
    simp only [pow_one, Nat.mul_one] at hb
    rw [← hb, hAu]
  rw [delay8_isAddLinearExpanded_iff_core ΔM (blockMatrixInv R *ᵥ ΔM)
    (addLinearExpand (blockMatrixInv R *ᵥ ΔM) 80) (addLinearExpand ΔM 64)
    (fun i hi ↦ addLinearExpand_lt_sixteen _ 80 i hi)
    (isRecurrence_expandWords addLinearExpStep _ 80)
    h16
    (fun i hi ↦ addLinearExpand_lt_sixteen _ 64 i hi)
    (isRecurrence_expandWords addLinearExpStep _ 64)]
  constructor
  · intro h
    funext r
    simpa only [Matrix.mulVec, dotProduct, lastEightRows, Matrix.of_apply, Pi.zero_apply] using h r
  · intro h r
    have hr := congr_fun h r
    simpa only [Matrix.mulVec, dotProduct, lastEightRows, Matrix.of_apply, Pi.zero_apply] using hr

/-- Under Equation (7), the complete differential characteristic `C` of Equation (8) is a valid
64-word ADD-linear expanded message (`paper.md:144–150`). -/
theorem theorem_iii_b_characteristic_isExpanded (ΔM : Fin 16 → R)
    (h7 : lastEightRows (blockMatrixInv R) *ᵥ ΔM = 0) :
    IsAddLinearExpanded (addLinearCharacteristic (addLinearExpand ΔM 64)) := by
  have hdel8 := (delay8_isAddLinearExpanded_iff ΔM).mpr h7
  have hb : ∀ b ≤ 8, IsAddLinearExpanded (delayTrunc 64 b (addLinearExpand ΔM 64)) :=
    fun b hba ↦ lemma_iii_a_64 hba hdel8
  have h0 : IsAddLinearExpanded (addLinearExpand ΔM 64) :=
    isRecurrence_expandWords addLinearExpStep ΔM 64
  unfold addLinearCharacteristic
  exact isAddLinearExpanded_sub
    (isAddLinearExpanded_add
      (isAddLinearExpanded_add
        (isAddLinearExpanded_add
          (isAddLinearExpanded_add
            (isAddLinearExpanded_add
              (isAddLinearExpanded_sub h0 (isAddLinearExpanded_smul 4 (hb 1 (by decide))))
              (isAddLinearExpanded_smul 2 (hb 2 (by decide))))
            (isAddLinearExpanded_smul 2 (hb 3 (by decide))))
          (isAddLinearExpanded_smul 4 (hb 4 (by decide))))
        (isAddLinearExpanded_smul 2 (hb 5 (by decide))))
      (hb 6 (by decide)))
    (hb 8 (by decide))

/-- **Theorem III.B** (`paper.md:118–150`): If `Δ_M` satisfies Equations (6) and (7), then
`C = addLinearCharacteristic (E · Δ_M)` is a valid 64-word ADD-linear expansion whose 16-word head
`C[:16]` yields an exact collision `addLinearCompress K init (M + C[:16]) = addLinearCompress K
init M` for every initial state `init`, round-constant schedule `K`, and message block `M`. -/
theorem theorem_iii_b (ΔM : Fin 16 → R)
    (h6 : lastEightRows (blockMatrix R ^ 3) *ᵥ ΔM = 0)
    (h7 : lastEightRows (blockMatrixInv R) *ᵥ ΔM = 0)
    (K : Fin 64 → R) (init : ChainingVars R) (M : Fin 16 → R) :
    let C := addLinearCharacteristic (addLinearExpand ΔM 64)
    let C_head : Fin 16 → R := fun i ↦ C ⟨i.val, by omega⟩
    IsAddLinearExpanded C ∧
      addLinearCompress K init (M + C_head) = addLinearCompress K init M := by
  intro C C_head
  have hCexp : IsAddLinearExpanded C := theorem_iii_b_characteristic_isExpanded ΔM h7
  refine ⟨hCexp, ?_⟩
  rw [addLinearCompress_eq_iff, add_sub_cancel_left]
  have hCeq : addLinearExpand C_head 64 = C :=
    (eq_expandWords_of_isRecurrence addLinearExpStep (by decide) hCexp).symm
  rw [hCeq]
  exact runSteps_addLinearCharacteristic_eq_zero ((eq6_iff_last_eight_zero ΔM).mp h6)

end MatricesAndTheoremIIIB

end Papers.arxiv_1402_1314
