module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunghsiang S. Han, Hung-Ta Pai, Po-Ning
   Chen, Ting-Yi Wu, "Maximum-likelihood Soft-decision Decoding for Binary Linear Block Codes
   Based on Their Supercodes", arXiv:1408.1310 (v1), https://arxiv.org/abs/1408.1310v1. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Definitions for Supercode-Based ML Soft-Decision Decoding

Formalizes Section II of Han, Pai, Chen, and Wu (`arXiv:1408.1310v1`):
- Parity-check matrix decomposition `H = [H̄; P]`, linear block code `C`, and supercode `C̄`.
- Trellis `𝒯` and super-trellis `𝒯̄` state recursions, valid paths, and state projection `β`.
- Hard-decision sequence `y`, syndrome error coset `E(a)`, bit/forward/backward path metrics
  (Definition 1), and equivalence between minimum-weight coset error and ML codeword decoding.
-/

namespace Papers.arxiv_1408_1310

open scoped BigOperators
open Matrix TauCeti

public section

/-! ### 1. Supercodes and Parity-Check Matrix Decomposition (Eq. (1)) -/

/-- The composite parity-check matrix `H = [H̄; P]` of size `(m₁ + m₂) × n` over `GF(2)`. -/
def compositeParityCheck {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2)) :
    Matrix (Fin m₁ ⊕ Fin m₂) (Fin n) (ZMod 2) :=
  Matrix.fromRows Hbar P

theorem compositeParityCheck_def {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2)) :
    compositeParityCheck Hbar P = Matrix.fromRows Hbar P := by
  rw [compositeParityCheck]

/-- The `(n, k)` binary linear block code `C` defined by parity-check matrix `H = [H̄; P]`. -/
def blockCode {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2)) :
    LinearCode (ZMod 2) (Fin n) :=
  (compositeParityCheck Hbar P).checkedBy

theorem blockCode_def {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2)) :
    blockCode Hbar P = (compositeParityCheck Hbar P).checkedBy := by
  rw [blockCode]

/-- The `(n, k̄)` binary linear supercode `C̄` defined by parity-check matrix `H̄`. -/
def superCode {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) :
    LinearCode (ZMod 2) (Fin n) :=
  Hbar.checkedBy

theorem superCode_def {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) :
    superCode Hbar = Hbar.checkedBy := by
  rw [superCode]

theorem mem_blockCode_iff {m₁ m₂ n : ℕ}
    {Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)}
    {P : Matrix (Fin m₂) (Fin n) (ZMod 2)}
    {v : Fin n → ZMod 2} :
    v ∈ blockCode Hbar P ↔ Hbar *ᵥ v = 0 ∧ P *ᵥ v = 0 := by
  rw [blockCode, Matrix.mem_checkedBy_iff, compositeParityCheck, Matrix.fromRows_mulVec]
  simp [funext_iff, Sum.forall]

@[simp]
theorem mem_superCode_iff {m₁ n : ℕ}
    {Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)}
    {v : Fin n → ZMod 2} :
    v ∈ superCode Hbar ↔ Hbar *ᵥ v = 0 := by
  rw [superCode, Matrix.mem_checkedBy_iff]

/-- Every codeword of `C` belongs to its supercode `C̄`. -/
theorem blockCode_le_superCode {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2)) :
    blockCode Hbar P ≤ superCode Hbar := by
  intro v hv
  rw [mem_superCode_iff]
  exact (mem_blockCode_iff.mp hv).1

/-- Any code `C` and `C̄` admitting parity-check matrices `[H̄; P]` and `H̄` satisfy `C ≤ C̄`. -/
theorem le_of_fromRows_isParityCheckMatrix {m₁ m₂ n : ℕ}
    {C Cbar : LinearCode (ZMod 2) (Fin n)}
    {Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)}
    {P : Matrix (Fin m₂) (Fin n) (ZMod 2)}
    (hC : C.IsParityCheckMatrix (Matrix.fromRows Hbar P))
    (hCbar : Cbar.IsParityCheckMatrix Hbar) :
    C ≤ Cbar := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hC hCbar
  rw [← hC, ← hCbar]
  exact blockCode_le_superCode Hbar P

/-! ### 2. Trellis States, Paths, and State Projection `β` -/

/-- Recursive trellis state `s_{L-1}` after processing prefix `x : Fin L → ZMod 2` (`0 ≤ L ≤ n`):
`s_{-1} = 0` for `L = 0`, and `s_ℓ = s_{ℓ-1} + x_ℓ h_ℓ` for `0 ≤ ℓ ≤ n - 1`. -/
def trellisState {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2)) :
    ∀ {L : ℕ}, L ≤ n → (Fin L → ZMod 2) → (ι → ZMod 2)
  | 0, _, _ => 0
  | L + 1, hL, x =>
    trellisState H (Nat.le_of_succ_le hL) (Fin.init x) +
      x (Fin.last L) • H.col ⟨L, hL⟩

@[simp]
theorem trellisState_zero {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    (h0 : 0 ≤ n) (x : Fin 0 → ZMod 2) :
    trellisState H h0 x = 0 := by
  rw [trellisState]

theorem trellisState_succ {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    {L : ℕ} (hL : L + 1 ≤ n) (x : Fin (L + 1) → ZMod 2) :
    trellisState H hL x =
      trellisState H (Nat.le_of_succ_le hL) (Fin.init x) +
        x (Fin.last L) • H.col ⟨L, hL⟩ := by
  rw [trellisState]

@[simp]
theorem trellisState_snoc {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    {L : ℕ} (hL : L + 1 ≤ n) (x : Fin L → ZMod 2) (b : ZMod 2) :
    trellisState H hL (Fin.snoc x b) =
      trellisState H (Nat.le_of_succ_le hL) x + b • H.col ⟨L, hL⟩ := by
  simp [trellisState_succ]

/-- Closed-form expression `s_ℓ = ∑_{j=0}^ℓ x_j h_j` for the trellis state at level `ℓ = L - 1`. -/
theorem trellisState_eq_sum {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2)) :
    ∀ {L : ℕ} (hL : L ≤ n) (x : Fin L → ZMod 2),
      trellisState H hL x = ∑ j : Fin L, x j • H.col (Fin.castLE hL j)
  | 0, _, _ => by simp
  | L + 1, hL, x => by
    rw [trellisState_succ, trellisState_eq_sum H (Nat.le_of_succ_le hL) (Fin.init x),
      Fin.sum_univ_castSucc]
    simp [Fin.init, Fin.last, add_comm]

/-- At the final level `L = n` (`ℓ = n - 1`), the trellis state equals the syndrome `H *ᵥ v`. -/
theorem trellisState_full_eq_mulVec {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    trellisState H le_rfl v = H *ᵥ v := by
  rw [trellisState_eq_sum]
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- A full path `v` reaches final state `0` (`s_{n-1} = 0`) iff `v ∈ H.checkedBy`. -/
theorem mem_checkedBy_iff_trellisState_eq_zero {ι : Type*} {n : ℕ}
    (H : Matrix ι (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :
    v ∈ H.checkedBy ↔ trellisState H le_rfl v = 0 := by
  rw [Matrix.mem_checkedBy_iff, trellisState_full_eq_mulVec]

/-- Concatenation of a prefix `x : Fin L → ZMod 2` and suffix `w : Fin (n - L) → ZMod 2`. -/
def appendBits {n L : ℕ} (hL : L ≤ n)
    (x : Fin L → ZMod 2) (w : Fin (n - L) → ZMod 2) : Fin n → ZMod 2 :=
  fun j =>
    if hj : (j : ℕ) < L then
      x ⟨j, hj⟩
    else
      w ⟨(j : ℕ) - L, by omega⟩

theorem appendBits_def {n L : ℕ} (hL : L ≤ n)
    (x : Fin L → ZMod 2) (w : Fin (n - L) → ZMod 2) (j : Fin n) :
    appendBits hL x w j =
      if hj : (j : ℕ) < L then
        x ⟨j, hj⟩
      else
        w ⟨(j : ℕ) - L, by omega⟩ := by
  rw [appendBits]

theorem appendBits_of_lt {n L : ℕ} (hL : L ≤ n)
    (x : Fin L → ZMod 2) (w : Fin (n - L) → ZMod 2) (j : Fin L) :
    appendBits hL x w (Fin.castLE hL j) = x j := by
  simp [appendBits, j.isLt]

theorem appendBits_of_ge {n L : ℕ} (hL : L ≤ n)
    (x : Fin L → ZMod 2) (w : Fin (n - L) → ZMod 2) (j : Fin (n - L)) :
    appendBits hL x w ⟨L + j, by omega⟩ = w j := by
  simp [appendBits]

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {n L : ℕ} (hL : L ≤ n)
    (f : Fin n → M) :
    ∑ j : Fin n, f j =
      (∑ j : Fin L, f (Fin.castLE hL j)) +
        ∑ j : Fin (n - L), f ⟨L + j, by omega⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [Fin.sum_univ_add]
  congr 1
  refine Equiv.sum_comp (finCongr (Nat.add_sub_cancel_left L d)).symm (fun j => f ⟨L + j, by omega⟩)

/-- Final state of `appendBits hL x w` splits into prefix state plus suffix column sum. -/
theorem trellisState_appendBits {ι : Type*} {n L : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    (hL : L ≤ n) (x : Fin L → ZMod 2) (w : Fin (n - L) → ZMod 2) :
    trellisState H le_rfl (appendBits hL x w) =
      trellisState H hL x + ∑ j : Fin (n - L), w j • H.col ⟨L + j, by omega⟩ := by
  rw [trellisState_eq_sum, trellisState_eq_sum, sum_fin_split hL]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [appendBits_of_lt]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [appendBits_of_ge]
    rfl

/-- A valid path of length `L ≤ n` on trellis `𝒯` (ending at level `ℓ = L - 1`) is a prefix
of some codeword of `H.checkedBy`. -/
def IsValidTrellisPath {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    {L : ℕ} (hL : L ≤ n) (x : Fin L → ZMod 2) : Prop :=
  ∃ w : Fin (n - L) → ZMod 2, appendBits hL x w ∈ H.checkedBy

theorem isValidTrellisPath_def {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    {L : ℕ} (hL : L ≤ n) (x : Fin L → ZMod 2) :
    IsValidTrellisPath H hL x ↔
      ∃ w : Fin (n - L) → ZMod 2, appendBits hL x w ∈ H.checkedBy := by
  rw [IsValidTrellisPath]

theorem isValidTrellisPath_zero {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    (h0 : 0 ≤ n) (x : Fin 0 → ZMod 2) :
    IsValidTrellisPath H h0 x := by
  refine ⟨0, ?_⟩
  rw [Matrix.mem_checkedBy_iff, ← trellisState_full_eq_mulVec, trellisState_appendBits]
  simp

theorem isValidTrellisPath_full_iff {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    IsValidTrellisPath H le_rfl v ↔ v ∈ H.checkedBy := by
  constructor
  · rintro ⟨w, hw⟩
    have hv : appendBits le_rfl v w = v := by
      ext j
      simp [appendBits, j.isLt]
    rwa [hv] at hw
  · intro hv
    refine ⟨0, ?_⟩
    have hv' : appendBits le_rfl v 0 = v := by
      ext j
      simp [appendBits, j.isLt]
    rwa [hv']

theorem isValidTrellisPath_init {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    {L : ℕ} (hL : L + 1 ≤ n) {x : Fin (L + 1) → ZMod 2}
    (hx : IsValidTrellisPath H hL x) :
    IsValidTrellisPath H (Nat.le_of_succ_le hL) (Fin.init x) := by
  rcases hx with ⟨w, hw⟩
  refine ⟨fun j => if hj : (j : ℕ) = 0 then x (Fin.last L) else w ⟨(j : ℕ) - 1, by omega⟩, ?_⟩
  have heq : appendBits (Nat.le_of_succ_le hL) (Fin.init x)
      (fun j => if hj : (j : ℕ) = 0 then x (Fin.last L) else w ⟨(j : ℕ) - 1, by omega⟩) =
      appendBits hL x w := by
    ext j
    simp only [appendBits]
    by_cases hjL : (j : ℕ) < L
    · have hjL1 : (j : ℕ) < L + 1 := Nat.lt_succ_of_lt hjL
      simp [hjL, hjL1, Fin.init]
    · by_cases hjeq : (j : ℕ) = L
      · simp [hjeq, Fin.last]
      · have hjL1 : ¬ (j : ℕ) < L + 1 := by omega
        have hsub0 : (j : ℕ) - L ≠ 0 := by omega
        have hsub : (j : ℕ) - L - 1 = (j : ℕ) - (L + 1) := by omega
        simp [hjL, hjL1, hsub0, hsub]
  rwa [heq]

/-- A valid backward path on super-trellis `𝒯̄` from state `s̄` at level `L` to `0` at level `n`. -/
def IsValidBackwardSuperPath {ι : Type*} {n : ℕ} (Hbar : Matrix ι (Fin n) (ZMod 2))
    {L : ℕ} (hL : L ≤ n) (sbar : ι → ZMod 2) (w : Fin (n - L) → ZMod 2) : Prop :=
  sbar + ∑ j : Fin (n - L), w j • Hbar.col ⟨L + j, by omega⟩ = 0

theorem isValidBackwardSuperPath_def {ι : Type*} {n : ℕ} (Hbar : Matrix ι (Fin n) (ZMod 2))
    {L : ℕ} (hL : L ≤ n) (sbar : ι → ZMod 2) (w : Fin (n - L) → ZMod 2) :
    IsValidBackwardSuperPath Hbar hL sbar w ↔
      sbar + ∑ j : Fin (n - L), w j • Hbar.col ⟨L + j, by omega⟩ = 0 := by
  rw [IsValidBackwardSuperPath]

/-- State projection `β : (Fin m₁ ⊕ Fin m₂ → ZMod 2) → (Fin m₁ → ZMod 2)` extracting the first
`m₁ = n - k̄` components of a trellis state on `𝒯`. -/
def projState {m₁ m₂ : ℕ} (s : Fin m₁ ⊕ Fin m₂ → ZMod 2) : Fin m₁ → ZMod 2 :=
  fun i => s (Sum.inl i)

@[simp]
theorem projState_apply {m₁ m₂ : ℕ} (s : Fin m₁ ⊕ Fin m₂ → ZMod 2) (i : Fin m₁) :
    projState s i = s (Sum.inl i) := by
  rw [projState]

@[simp]
theorem projState_zero {m₁ m₂ : ℕ} :
    projState (0 : Fin m₁ ⊕ Fin m₂ → ZMod 2) = 0 := by
  ext i
  simp

@[simp]
theorem projState_add {m₁ m₂ : ℕ} (s t : Fin m₁ ⊕ Fin m₂ → ZMod 2) :
    projState (s + t) = projState s + projState t := by
  ext i
  simp

@[simp]
theorem projState_smul {m₁ m₂ : ℕ} (a : ZMod 2) (s : Fin m₁ ⊕ Fin m₂ → ZMod 2) :
    projState (a • s) = a • projState s := by
  ext i
  simp

/-- Projecting a state on `𝒯` yields the corresponding state on super-trellis `𝒯̄`. -/
theorem projState_trellisState {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2)) :
    ∀ {L : ℕ} (hL : L ≤ n) (x : Fin L → ZMod 2),
      projState (trellisState (compositeParityCheck Hbar P) hL x) =
        trellisState Hbar hL x
  | 0, _, _ => by simp
  | L + 1, hL, x => by
    rw [trellisState_succ, trellisState_succ, projState_add, projState_smul,
      projState_trellisState Hbar P (Nat.le_of_succ_le hL) (Fin.init x)]
    rfl

/-- Every valid path on `𝒯` projects to a state admitting a valid backward path on `𝒯̄`. -/
theorem exists_validBackwardSuperPath_of_valid {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    {L : ℕ} (hL : L ≤ n) {x : Fin L → ZMod 2}
    (hx : IsValidTrellisPath (compositeParityCheck Hbar P) hL x) :
    ∃ w : Fin (n - L) → ZMod 2,
      IsValidBackwardSuperPath Hbar hL
        (projState (trellisState (compositeParityCheck Hbar P) hL x)) w := by
  rcases hx with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  rw [IsValidBackwardSuperPath, projState_trellisState]
  have hw' : appendBits hL x w ∈ superCode Hbar :=
    blockCode_le_superCode Hbar P hw
  rw [mem_superCode_iff, ← trellisState_full_eq_mulVec, trellisState_appendBits] at hw'
  exact hw'

/-! ### 3. Hard-Decision, ML Path Metrics (Definition 1), and Coset Equivalence -/

/-- Hard-decision bit `y_j = 1` if `φ_j < 0`, else `0`. -/
noncomputable def hardDecisionBit (φ : ℝ) : ZMod 2 :=
  if φ < 0 then 1 else 0

theorem hardDecisionBit_def (φ : ℝ) :
    hardDecisionBit φ = if φ < 0 then 1 else 0 := by
  rw [hardDecisionBit]

/-- Hard-decision vector `y = (y_0, ..., y_{n-1})` from LLR vector `φ`. -/
noncomputable def hardDecision {n : ℕ} (φ : Fin n → ℝ) : Fin n → ZMod 2 :=
  fun j => hardDecisionBit (φ j)

@[simp]
theorem hardDecision_apply {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) :
    hardDecision φ j = hardDecisionBit (φ j) := by
  rw [hardDecision]

/-- Real-valued bit indicator `0` or `1` of a `GF(2)` element. -/
def bitToReal (b : ZMod 2) : ℝ :=
  if b = 0 then 0 else 1

@[simp]
theorem bitToReal_zero : bitToReal 0 = 0 := by simp [bitToReal]

@[simp]
theorem bitToReal_one : bitToReal 1 = 1 := by simp [bitToReal]

theorem bitToReal_nonneg (b : ZMod 2) : 0 ≤ bitToReal b := by
  rw [bitToReal]
  split_ifs <;> norm_num

/-- Bit metric `M(x_j) = (y_j ⊕ x_j) |φ_j|` (Definition 1). -/
noncomputable def bitMetric (φ : ℝ) (x : ZMod 2) : ℝ :=
  bitToReal (hardDecisionBit φ + x) * |φ|

theorem bitMetric_def (φ : ℝ) (x : ZMod 2) :
    bitMetric φ x = bitToReal (hardDecisionBit φ + x) * |φ| := by
  rw [bitMetric]

theorem bitMetric_nonneg (φ : ℝ) (x : ZMod 2) : 0 ≤ bitMetric φ x :=
  mul_nonneg (bitToReal_nonneg _) (abs_nonneg _)

@[simp]
theorem bitMetric_hardDecisionBit (φ : ℝ) :
    bitMetric φ (hardDecisionBit φ) = 0 := by
  have h : hardDecisionBit φ + hardDecisionBit φ = 0 := CharTwo.add_self_eq_zero _
  simp [bitMetric, h]

/-- Forward path metric `M(x_{(ℓ)}) = ∑_{j=0}^ℓ M(x_j)` for a path of length `L ≤ n`
(`0` when `L = 0`, corresponding to `ℓ = -1`). -/
noncomputable def forwardMetric {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n)
    (x : Fin L → ZMod 2) : ℝ :=
  ∑ j : Fin L, bitMetric (φ (Fin.castLE hL j)) (x j)

theorem forwardMetric_def {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n)
    (x : Fin L → ZMod 2) :
    forwardMetric φ hL x = ∑ j : Fin L, bitMetric (φ (Fin.castLE hL j)) (x j) := by
  rw [forwardMetric]

@[simp]
theorem forwardMetric_zero {n : ℕ} (φ : Fin n → ℝ) (h0 : 0 ≤ n) (x : Fin 0 → ZMod 2) :
    forwardMetric φ h0 x = 0 := by
  simp [forwardMetric]

@[simp]
theorem forwardMetric_snoc {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L + 1 ≤ n)
    (x : Fin L → ZMod 2) (b : ZMod 2) :
    forwardMetric φ hL (Fin.snoc x b) =
      forwardMetric φ (Nat.le_of_succ_le hL) x + bitMetric (φ ⟨L, hL⟩) b := by
  simp only [forwardMetric, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

theorem forwardMetric_nonneg {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n)
    (x : Fin L → ZMod 2) :
    0 ≤ forwardMetric φ hL x :=
  Finset.sum_nonneg fun _ _ => bitMetric_nonneg _ _

/-- Backward path metric `M(x̄_{[ℓ]}) = ∑_{j=ℓ}^{n-1} M(x̄_j)` for a suffix of length `n - L`
starting at level `L ≤ n` (Eq. (2)). -/
noncomputable def backwardMetric {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n)
    (w : Fin (n - L) → ZMod 2) : ℝ :=
  ∑ j : Fin (n - L), bitMetric (φ ⟨L + j, by omega⟩) (w j)

theorem backwardMetric_def {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n)
    (w : Fin (n - L) → ZMod 2) :
    backwardMetric φ hL w = ∑ j : Fin (n - L), bitMetric (φ ⟨L + j, by omega⟩) (w j) := by
  rw [backwardMetric]

@[simp]
theorem backwardMetric_full {n : ℕ} (φ : Fin n → ℝ) (w : Fin (n - n) → ZMod 2) :
    backwardMetric φ le_rfl w = 0 := by
  simp [backwardMetric]

theorem backwardMetric_nonneg {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n)
    (w : Fin (n - L) → ZMod 2) :
    0 ≤ backwardMetric φ hL w :=
  Finset.sum_nonneg fun _ _ => bitMetric_nonneg _ _

/-- Splitting a full codeword metric into prefix forward metric plus suffix backward metric. -/
theorem forwardMetric_appendBits {n L : ℕ} (φ : Fin n → ℝ) (hL : L ≤ n)
    (x : Fin L → ZMod 2) (w : Fin (n - L) → ZMod 2) :
    forwardMetric φ le_rfl (appendBits hL x w) =
      forwardMetric φ hL x + backwardMetric φ hL w := by
  simp only [forwardMetric, backwardMetric]
  rw [sum_fin_split hL]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [appendBits_of_lt]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [appendBits_of_ge]
    rfl

/-- Error coset `E(a) = {e : H *ᵥ e = a}` of patterns with syndrome `a`. -/
def errorCoset {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    (a : ι → ZMod 2) : Set (Fin n → ZMod 2) :=
  {e | H *ᵥ e = a}

theorem errorCoset_def {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    (a : ι → ZMod 2) :
    errorCoset H a = {e | H *ᵥ e = a} := by
  rw [errorCoset]

/-- Soft-decision error pattern weight `∑_{j=0}^{n-1} e_j |φ_j|`. -/
def errorWeight {n : ℕ} (φ : Fin n → ℝ) (e : Fin n → ZMod 2) : ℝ :=
  ∑ j : Fin n, bitToReal (e j) * |φ j|

theorem errorWeight_def {n : ℕ} (φ : Fin n → ℝ) (e : Fin n → ZMod 2) :
    errorWeight φ e = ∑ j : Fin n, bitToReal (e j) * |φ j| := by
  rw [errorWeight]

/-- A codeword `v* ∈ C` is an ML codeword if it minimizes `forwardMetric φ` over `C`. -/
noncomputable def IsMLCodeword {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (v : Fin n → ZMod 2) : Prop :=
  v ∈ H.checkedBy ∧ ∀ w ∈ H.checkedBy, forwardMetric φ le_rfl v ≤ forwardMetric φ le_rfl w

theorem isMLCodeword_def {ι : Type*} {n : ℕ} (H : Matrix ι (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (v : Fin n → ZMod 2) :
    IsMLCodeword H φ v ↔
      v ∈ H.checkedBy ∧ ∀ w ∈ H.checkedBy, forwardMetric φ le_rfl v ≤ forwardMetric φ le_rfl w := by
  rw [IsMLCodeword]

/-- Section II ML decoding equivalence: `v̂ = y ⊕ e*` minimizes `M(v)` over `C` if and only if
`e* ∈ E(H *ᵥ y)` minimizes `∑ e_j |φ_j|` over `E(H *ᵥ y)`. -/
theorem isMLCodeword_add_iff_min_errorCoset {ι : Type*} {n : ℕ}
    (H : Matrix ι (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (eStar : Fin n → ZMod 2) :
    IsMLCodeword H φ (hardDecision φ + eStar) ↔
      eStar ∈ errorCoset H (H *ᵥ hardDecision φ) ∧
        ∀ e ∈ errorCoset H (H *ᵥ hardDecision φ),
          errorWeight φ eStar ≤ errorWeight φ e := by
  have hmem : ∀ e : Fin n → ZMod 2,
      hardDecision φ + e ∈ H.checkedBy ↔ e ∈ errorCoset H (H *ᵥ hardDecision φ) := by
    intro e
    rw [Matrix.mem_checkedBy_iff, errorCoset, Set.mem_ofPred_eq, Matrix.mulVec_add, funext_iff,
      funext_iff]
    refine forall_congr' fun i => ?_
    simp only [Pi.add_apply, Pi.zero_apply]
    constructor <;> intro h
    · have := congrArg (H.mulVec (hardDecision φ) i + ·) h
      simpa [← add_assoc, CharTwo.add_self_eq_zero] using this
    · rw [← h, CharTwo.add_self_eq_zero]
  have hwt : ∀ e : Fin n → ZMod 2,
      forwardMetric φ le_rfl (hardDecision φ + e) = errorWeight φ e := by
    intro e
    simp only [forwardMetric, errorWeight, bitMetric, Fin.castLE_rfl, id_eq, Pi.add_apply,
      hardDecision_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcancel : hardDecisionBit (φ j) + (hardDecisionBit (φ j) + e j) = e j := by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [hcancel]
  constructor
  · rintro ⟨hv, hmin⟩
    refine ⟨(hmem eStar).mp hv, fun e he => ?_⟩
    rw [← hwt eStar, ← hwt e]
    exact hmin (hardDecision φ + e) ((hmem e).mpr he)
  · rintro ⟨heStar, hmin⟩
    refine ⟨(hmem eStar).mpr heStar, fun w hw => ?_⟩
    have hw_eq : w = hardDecision φ + (hardDecision φ + w) := by
      ext j
      simp only [Pi.add_apply]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have he_mem : hardDecision φ + w ∈ errorCoset H (H *ᵥ hardDecision φ) :=
      (hmem (hardDecision φ + w)).mp (hw_eq ▸ hw)
    rw [hw_eq, hwt eStar, hwt (hardDecision φ + w)]
    exact hmin (hardDecision φ + w) he_mem

end

end Papers.arxiv_1408_1310
