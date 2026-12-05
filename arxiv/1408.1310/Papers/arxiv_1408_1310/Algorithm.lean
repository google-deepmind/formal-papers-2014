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

public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_1408_1310.Defs

/-!
# Two-Phase ML Soft-Decision Decoding Algorithm and AWGN Metric Equivalence

Formalizes Sections III and V of Han, Pai, Chen, and Wu (`arXiv:1408.1310v1`):
- Phase 1: Backward Viterbi dynamic programming `c(s̄_ℓ)` over the super-trellis `𝒯̄`, with
  exact optimality over all valid backward super-trellis paths (`Eq. (2)`).
- Evaluation functions `f = g + h`, `g` (`Eq. (3)`), and `h` (`Eq. (4)`), and boundary identity
  `f(x_{(n-1)}) = g(x_{(n-1)})` on codewords of `C`.
- Phase 2: Priority-first search algorithm (`PFSAState`, `pfsaInit`, `pfsaStep`, `runPFSA`)
  over trellis `𝒯` with Open Stack, Close Table, and upper-bound pruning threshold `ρ`.
- Section V: Antipodal AWGN log-likelihood ratio `φ_j = (4 √ℰ / N_0) r_j` and ML metric
  scaling equivalence.
-/

namespace Papers.arxiv_1408_1310

open scoped BigOperators
open Matrix TauCeti

public section

/-! ### 1. Phase 1: Backward Viterbi Algorithm on Super-Trellis `𝒯̄` -/

/-- Auxiliary backward Viterbi recursion over `d = n - L` remaining trellis stages from level `L`
to the final level `n` (`s̄_{n-1} = 0`). -/
noncomputable def backwardViterbiAux {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) (φ : Fin n → ℝ) :
    ℕ → ℕ → (Fin m₁ → ZMod 2) → WithTop ℝ
  | 0, _, sbar =>
    if sbar = 0 then 0 else ⊤
  | d + 1, L, sbar =>
    if hL : L < n then
      let step (b : ZMod 2) : WithTop ℝ :=
        backwardViterbiAux Hbar φ d (L + 1) (sbar + b • Hbar.col ⟨L, hL⟩) +
          (bitMetric (φ ⟨L, hL⟩) b : WithTop ℝ)
      min (step 0) (step 1)
    else
      ⊤

/-- Backward Viterbi survivor metric `c(s̄_ℓ)` at prefix length `L = ℓ + 1 ≤ n` on
super-trellis `𝒯̄` (Phase 1, Steps 1–3). -/
noncomputable def backwardViterbiCost {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) (φ : Fin n → ℝ)
    {L : ℕ} (_hL : L ≤ n) (sbar : Fin m₁ → ZMod 2) : WithTop ℝ :=
  backwardViterbiAux Hbar φ (n - L) L sbar

theorem backwardViterbiCost_def {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) (φ : Fin n → ℝ)
    {L : ℕ} (_hL : L ≤ n) (sbar : Fin m₁ → ZMod 2) :
    backwardViterbiCost Hbar φ _hL sbar =
      backwardViterbiAux Hbar φ (n - L) L sbar := by
  rw [backwardViterbiCost]

@[simp]
theorem backwardViterbiCost_full {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) (φ : Fin n → ℝ)
    (sbar : Fin m₁ → ZMod 2) :
    backwardViterbiCost Hbar φ le_rfl sbar = if sbar = 0 then 0 else ⊤ := by
  simp [backwardViterbiCost, backwardViterbiAux]

theorem backwardViterbiCost_step {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) (φ : Fin n → ℝ)
    {L : ℕ} (hL : L + 1 ≤ n) (sbar : Fin m₁ → ZMod 2) :
    backwardViterbiCost Hbar φ (Nat.le_of_succ_le hL) sbar =
      min
        (backwardViterbiCost Hbar φ hL (sbar + (0 : ZMod 2) • Hbar.col ⟨L, hL⟩) +
          (bitMetric (φ ⟨L, hL⟩) 0 : WithTop ℝ))
        (backwardViterbiCost Hbar φ hL (sbar + (1 : ZMod 2) • Hbar.col ⟨L, hL⟩) +
          (bitMetric (φ ⟨L, hL⟩) 1 : WithTop ℝ)) := by
  have hd : n - L = (n - (L + 1)) + 1 := by omega
  have hLlt : L < n := Nat.lt_of_succ_le hL
  simp [backwardViterbiCost, hd, backwardViterbiAux, hLlt]

theorem backwardViterbiCost_le_branch {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) (φ : Fin n → ℝ)
    {L : ℕ} (hL : L + 1 ≤ n) (sbar : Fin m₁ → ZMod 2) (b : ZMod 2) :
    backwardViterbiCost Hbar φ (Nat.le_of_succ_le hL) sbar ≤
      backwardViterbiCost Hbar φ hL (sbar + b • Hbar.col ⟨L, hL⟩) +
        (bitMetric (φ ⟨L, hL⟩) b : WithTop ℝ) := by
  rw [backwardViterbiCost_step Hbar φ hL sbar]
  fin_cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

private theorem sum_fin_sub_succ {M : Type*} [AddCommMonoid M] {n L : ℕ} (hL1 : L + 1 ≤ n)
    (f : Fin (n - L) → M) :
    ∑ j : Fin (n - L), f j =
      f ⟨0, by omega⟩ + ∑ j : Fin (n - (L + 1)), f ⟨(j : ℕ) + 1, by omega⟩ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hL1
  have hk1 : n - L = k + 1 := by omega
  have hk2 : n - (L + 1) = k := by omega
  let e1 : Fin (k + 1) ≃ Fin (n - L) := finCongr hk1.symm
  let e2 : Fin k ≃ Fin (n - (L + 1)) := finCongr hk2.symm
  rw [← Equiv.sum_comp e1, Fin.sum_univ_succ, ← Equiv.sum_comp e2]
  congr 1

private theorem backwardViterbiAux_le_backwardMetric {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) (φ : Fin n → ℝ) :
    ∀ (d L : ℕ) (_hLd : L + d = n) (hL : L ≤ n) (sbar : Fin m₁ → ZMod 2)
      (w : Fin (n - L) → ZMod 2),
      IsValidBackwardSuperPath Hbar hL sbar w →
        backwardViterbiAux Hbar φ d L sbar ≤ (backwardMetric φ hL w : WithTop ℝ)
  | 0, L, hLd, hL, sbar, w, hw => by
    have hLn : L = n := by omega
    subst hLn
    rw [isValidBackwardSuperPath_def] at hw
    have hsbar : sbar = 0 := by simpa using hw
    simp [backwardViterbiAux, hsbar]
  | d + 1, L, hLd, hL, sbar, w, hw => by
    have hL1 : L + 1 ≤ n := by omega
    let w' : Fin (n - (L + 1)) → ZMod 2 := fun j => w ⟨(j : ℕ) + 1, by omega⟩
    let b0 : ZMod 2 := w ⟨0, by omega⟩
    have hw' : IsValidBackwardSuperPath Hbar hL1 (sbar + b0 • Hbar.col ⟨L, hL1⟩) w' := by
      rw [isValidBackwardSuperPath_def] at hw ⊢
      rw [sum_fin_sub_succ hL1] at hw
      have hcongr :
          (∑ j : Fin (n - (L + 1)),
            w ⟨(j : ℕ) + 1, by omega⟩ • Hbar.col ⟨L + ((j : ℕ) + 1), by omega⟩) =
          ∑ j : Fin (n - (L + 1)), w' j • Hbar.col ⟨(L + 1) + j, by omega⟩ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hidx : (⟨L + ((j : ℕ) + 1), by omega⟩ : Fin n) = ⟨(L + 1) + j, by omega⟩ := by
          ext
          simp only
          omega
        rw [hidx]
      rw [hcongr, ← add_assoc] at hw
      exact hw
    have hm_eq : backwardMetric φ hL w =
        backwardMetric φ hL1 w' + bitMetric (φ ⟨L, hL1⟩) b0 := by
      simp only [backwardMetric_def]
      rw [sum_fin_sub_succ hL1, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : (⟨L + ((j : ℕ) + 1), by omega⟩ : Fin n) = ⟨(L + 1) + j, by omega⟩ := by
        ext
        simp only
        omega
      rw [hidx]
    have ih := backwardViterbiAux_le_backwardMetric Hbar φ d (L + 1) (by omega) hL1
      (sbar + b0 • Hbar.col ⟨L, hL1⟩) w' hw'
    have hstep : backwardViterbiAux Hbar φ (d + 1) L sbar ≤
        backwardViterbiAux Hbar φ d (L + 1) (sbar + b0 • Hbar.col ⟨L, hL1⟩) +
          (bitMetric (φ ⟨L, hL1⟩) b0 : WithTop ℝ) := by
      have hcost : backwardViterbiAux Hbar φ (d + 1) L sbar =
          backwardViterbiCost Hbar φ (Nat.le_of_succ_le hL1) sbar := by
        have hd : n - L = d + 1 := by omega
        simp [backwardViterbiCost, hd]
      have hcost1 : backwardViterbiAux Hbar φ d (L + 1) (sbar + b0 • Hbar.col ⟨L, hL1⟩) =
          backwardViterbiCost Hbar φ hL1 (sbar + b0 • Hbar.col ⟨L, hL1⟩) := by
        have hd : n - (L + 1) = d := by omega
        simp [backwardViterbiCost, hd]
      rw [hcost, hcost1]
      exact backwardViterbiCost_le_branch Hbar φ hL1 sbar b0
    calc
      backwardViterbiAux Hbar φ (d + 1) L sbar
          ≤ backwardViterbiAux Hbar φ d (L + 1) (sbar + b0 • Hbar.col ⟨L, hL1⟩) +
              (bitMetric (φ ⟨L, hL1⟩) b0 : WithTop ℝ) := hstep
      _ ≤ (backwardMetric φ hL1 w' : WithTop ℝ) +
              (bitMetric (φ ⟨L, hL1⟩) b0 : WithTop ℝ) := by gcongr
      _ = (backwardMetric φ hL w : WithTop ℝ) := by
          rw [← WithTop.coe_add, ← hm_eq]

/-- Optimality lower bound of Phase 1 backward Viterbi DP: `c(s̄_ℓ)` is at most the metric of
every valid backward path from `s̄_{n-1} = 0` to `s̄_ℓ` on super-trellis `𝒯̄`. -/
theorem backwardViterbiCost_le_backwardMetric {m₁ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2)) (φ : Fin n → ℝ)
    {L : ℕ} (hL : L ≤ n) (sbar : Fin m₁ → ZMod 2)
    (w : Fin (n - L) → ZMod 2) (hw : IsValidBackwardSuperPath Hbar hL sbar w) :
    backwardViterbiCost Hbar φ hL sbar ≤ (backwardMetric φ hL w : WithTop ℝ) :=
  backwardViterbiAux_le_backwardMetric Hbar φ (n - L) L (Nat.add_sub_of_le hL) hL sbar w hw

/-- Every valid path on `𝒯` has finite backward Viterbi cost at its projected super-state. -/
theorem backwardViterbiCost_projState_lt_top {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n) {x : Fin L → ZMod 2}
    (hx : IsValidTrellisPath (compositeParityCheck Hbar P) hL x) :
    backwardViterbiCost Hbar φ hL
      (projState (trellisState (compositeParityCheck Hbar P) hL x)) < ⊤ := by
  rcases exists_validBackwardSuperPath_of_valid Hbar P hL hx with ⟨w, hw⟩
  exact lt_of_le_of_lt (backwardViterbiCost_le_backwardMetric Hbar φ hL _ w hw)
    (WithTop.coe_lt_top _)

/-! ### 2. Evaluation Functions `g` (Eq. (3)), `h` (Eq. (4)), and `f = g + h` -/

/-- Forward cost-so-far function `g(x_{(ℓ)})` (`Eq. (3)`). -/
noncomputable def gEval {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n)
    (x : Fin L → ZMod 2) : ℝ :=
  forwardMetric φ hL x

theorem gEval_def {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n)
    (x : Fin L → ZMod 2) :
    gEval φ hL x = forwardMetric φ hL x := by
  rw [gEval]

@[simp]
theorem gEval_zero {n : ℕ} (φ : Fin n → ℝ) (h0 : 0 ≤ n) (x : Fin 0 → ZMod 2) :
    gEval φ h0 x = 0 :=
  forwardMetric_zero φ h0 x

@[simp]
theorem gEval_snoc {n : ℕ} (φ : Fin n → ℝ) {L : ℕ} (hL : L + 1 ≤ n)
    (x : Fin L → ZMod 2) (b : ZMod 2) :
    gEval φ hL (Fin.snoc x b) =
      gEval φ (Nat.le_of_succ_le hL) x + bitMetric (φ ⟨L, hL⟩) b :=
  forwardMetric_snoc φ hL x b

/-- Heuristic cost-to-go function `h(x_{(ℓ)}) = c(β(s_ℓ))` (`Eq. (4)`). -/
noncomputable def hEval {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n) (x : Fin L → ZMod 2) : ℝ :=
  (backwardViterbiCost Hbar φ hL
    (projState (trellisState (compositeParityCheck Hbar P) hL x))).untopD 0

theorem hEval_def {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n) (x : Fin L → ZMod 2) :
    hEval Hbar P φ hL x =
      (backwardViterbiCost Hbar φ hL
        (projState (trellisState (compositeParityCheck Hbar P) hL x))).untopD 0 := by
  rw [hEval]

/-- Coercion of `hEval` into `WithTop ℝ` recovers `c(β(s_ℓ))` for every valid path on `𝒯`. -/
theorem coe_hEval_eq_backwardViterbiCost {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n) {x : Fin L → ZMod 2}
    (hx : IsValidTrellisPath (compositeParityCheck Hbar P) hL x) :
    (hEval Hbar P φ hL x : WithTop ℝ) =
      backwardViterbiCost Hbar φ hL
        (projState (trellisState (compositeParityCheck Hbar P) hL x)) := by
  have hlt := backwardViterbiCost_projState_lt_top Hbar P φ hL hx
  rcases WithTop.ne_top_iff_exists.mp (ne_of_lt hlt) with ⟨r, hr⟩
  simp [hEval, ← hr]

/-- Total evaluation function `f(x_{(ℓ)}) = g(x_{(ℓ)}) + h(x_{(ℓ)})` (Section III). -/
noncomputable def fEval {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n) (x : Fin L → ZMod 2) : ℝ :=
  gEval φ hL x + hEval Hbar P φ hL x

theorem fEval_def {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {L : ℕ} (hL : L ≤ n) (x : Fin L → ZMod 2) :
    fEval Hbar P φ hL x = gEval φ hL x + hEval Hbar P φ hL x := by
  rw [fEval]

/-- At the final level `L = n` (`ℓ = n - 1`), `h(v) = 0` and `f(v) = g(v) = M(v)` for every
codeword `v ∈ C` (Section III, lines 305–307). -/
theorem hEval_full_eq_zero {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {v : Fin n → ZMod 2} (hv : v ∈ blockCode Hbar P) :
    hEval Hbar P φ le_rfl v = 0 := by
  rw [blockCode_def] at hv
  have hs : trellisState (compositeParityCheck Hbar P) le_rfl v = 0 :=
    (mem_checkedBy_iff_trellisState_eq_zero _ v).mp hv
  simp [hEval, hs]

theorem fEval_full_eq_forwardMetric {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {v : Fin n → ZMod 2} (hv : v ∈ blockCode Hbar P) :
    fEval Hbar P φ le_rfl v = forwardMetric φ le_rfl v := by
  simp [fEval, gEval, hEval_full_eq_zero Hbar P φ hv]

/-! ### 3. Phase 2: Priority-First Search Algorithm over Trellis `𝒯` (Steps 1–7) -/

/-- A partial path node `(L, x)` on trellis `𝒯` stored in the Open Stack. -/
abbrev TrellisPathNode (n : ℕ) :=
  Σ L : {L : ℕ // L ≤ n}, (Fin L.1 → ZMod 2)

/-- Key `(L, s_ℓ)` stored in the Close Table recording ending level and ending state
(all paths start at the initial state `s_{-1} = 0` at level `-1`). -/
abbrev TrellisClosedKey (m₁ m₂ n : ℕ) :=
  Fin (n + 1) × (Fin m₁ ⊕ Fin m₂ → ZMod 2)

/-- State of Phase 2 priority-first search (`Open Stack`, `Close Table`, threshold `ρ`, and
incumbent codeword `x`). -/
@[ext]
structure PFSAState (m₁ m₂ n : ℕ) where
  /-- Priority queue of open partial paths ordered by ascending `fEval` values. -/
  openStack : List (TrellisPathNode n)
  /-- Set of `(level, ending state)` pairs already expanded from the Open Stack. -/
  closedTable : Finset (TrellisClosedKey m₁ m₂ n)
  /-- Current best full-path metric upper bound `ρ ∈ ℝ ∪ {∞}`. -/
  rho : WithTop ℝ
  /-- Current best codeword `x` reaching level `n - 1`, or `none` if none reached yet. -/
  bestPath : Option (Fin n → ZMod 2)

/-- Initial PFSA state after Steps 1–2 (`ρ = ∞`, `x = ∅`, Open Stack containing `s_{-1}`). -/
def pfsaInit (m₁ m₂ n : ℕ) : PFSAState m₁ m₂ n where
  openStack := [⟨⟨0, Nat.zero_le n⟩, Fin.elim0⟩]
  closedTable := ∅
  rho := ⊤
  bestPath := none

theorem pfsaInit_def (m₁ m₂ n : ℕ) :
    pfsaInit m₁ m₂ n =
      { openStack := [⟨⟨0, Nat.zero_le n⟩, Fin.elim0⟩]
        closedTable := ∅
        rho := ⊤
        bestPath := none } := by
  rw [pfsaInit]

/-- Insert a node into a list sorted by ascending `fEval` values (Step 7). -/
noncomputable def insertSortedNode {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (node : TrellisPathNode n) :
    List (TrellisPathNode n) → List (TrellisPathNode n)
  | [] => [node]
  | hd :: tl =>
    if fEval Hbar P φ node.1.2 node.2 ≤ fEval Hbar P φ hd.1.2 hd.2 then
      node :: hd :: tl
    else
      hd :: insertSortedNode Hbar P φ node tl

@[simp]
theorem insertSortedNode_nil {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (node : TrellisPathNode n) :
    insertSortedNode Hbar P φ node [] = [node] := by
  rw [insertSortedNode]

theorem insertSortedNode_cons {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (node hd : TrellisPathNode n) (tl : List (TrellisPathNode n)) :
    insertSortedNode Hbar P φ node (hd :: tl) =
      if fEval Hbar P φ node.1.2 node.2 ≤ fEval Hbar P φ hd.1.2 hd.2 then
        node :: hd :: tl
      else
        hd :: insertSortedNode Hbar P φ node tl := by
  rw [insertSortedNode]

theorem mem_insertSortedNode {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (node y : TrellisPathNode n) (l : List (TrellisPathNode n)) :
    y ∈ insertSortedNode Hbar P φ node l ↔ y = node ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSortedNode]
  | cons hd tl ih =>
    simp only [insertSortedNode]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]
      tauto

/-- Single iteration of Phase 2 priority-first search (Steps 3–7). -/
noncomputable def pfsaStep {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (st : PFSAState m₁ m₂ n) : PFSAState m₁ m₂ n := by
  classical
  exact match st.openStack with
  | [] => st
  | top :: tail =>
    let L := top.1.1
    let hL := top.1.2
    let x := top.2
    let s := trellisState (compositeParityCheck Hbar P) hL x
    let key : TrellisClosedKey m₁ m₂ n := (⟨L, Nat.lt_succ_of_le hL⟩, s)
    if key ∈ st.closedTable then
      { st with openStack := tail }
    else
      let closed' := insert key st.closedTable
      if hLn : L < n then
        let hL1 : L + 1 ≤ n := Nat.succ_le_of_lt hLn
        let cand (b : ZMod 2) : Fin (L + 1) → ZMod 2 := Fin.snoc x b
        let validCand (b : ZMod 2) : Prop :=
          IsValidTrellisPath (compositeParityCheck Hbar P) hL1 (cand b) ∧
            (fEval Hbar P φ hL1 (cand b) : WithTop ℝ) < st.rho
        if hEnd : L + 1 = n then
          let toFull (b : ZMod 2) : Fin n → ZMod 2 := fun j => cand b (Fin.cast hEnd.symm j)
          let surv : List (Fin n → ZMod 2) :=
            ([0, 1] : List (ZMod 2)).filterMap fun b =>
              if validCand b then some (toFull b) else none
          let bestPair :=
            surv.foldl
              (fun acc v =>
                if (forwardMetric φ le_rfl v : WithTop ℝ) < acc.1 then
                  (↑(forwardMetric φ le_rfl v), some v)
                else
                  acc)
              (st.rho, st.bestPath)
          { openStack := tail
            closedTable := closed'
            rho := bestPair.1
            bestPath := bestPair.2 }
        else
          let succs : List (TrellisPathNode n) :=
            ([0, 1] : List (ZMod 2)).filterMap fun b =>
              if validCand b then some ⟨⟨L + 1, hL1⟩, cand b⟩ else none
          let stack' :=
            succs.foldl (fun acc nd => insertSortedNode Hbar P φ nd acc) tail
          { st with
            openStack := stack'
            closedTable := closed' }
      else
        { st with
          openStack := tail
          closedTable := closed' }

theorem pfsaStep_nil {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {st : PFSAState m₁ m₂ n} (hempty : st.openStack = []) :
    pfsaStep Hbar P φ st = st := by
  simp [pfsaStep, hempty]

theorem pfsaStep_cons_of_mem_closed {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {st : PFSAState m₁ m₂ n}
    {top : TrellisPathNode n} {tail : List (TrellisPathNode n)}
    (hstack : st.openStack = top :: tail)
    (hmem : (⟨top.1.1, Nat.lt_succ_of_le top.1.2⟩,
      trellisState (compositeParityCheck Hbar P) top.1.2 top.2) ∈ st.closedTable) :
    pfsaStep Hbar P φ st = { st with openStack := tail } := by
  simp [pfsaStep, hstack, hmem]

theorem pfsaStep_cons_of_end {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {st : PFSAState m₁ m₂ n}
    {top : TrellisPathNode n} {tail : List (TrellisPathNode n)}
    (hstack : st.openStack = top :: tail)
    (hnotmem : (⟨top.1.1, Nat.lt_succ_of_le top.1.2⟩,
      trellisState (compositeParityCheck Hbar P) top.1.2 top.2) ∉ st.closedTable)
    (hEnd : top.1.1 + 1 = n) :
    ∃ (surv : List (Fin n → ZMod 2)),
      (∀ v ∈ surv,
        ∃ b : ZMod 2,
          IsValidTrellisPath (compositeParityCheck Hbar P) (by omega : top.1.1 + 1 ≤ n)
            (Fin.snoc top.2 b) ∧
          (fEval Hbar P φ (by omega : top.1.1 + 1 ≤ n) (Fin.snoc top.2 b) : WithTop ℝ) <
            st.rho ∧
          v = fun j : Fin n =>
            (Fin.snoc top.2 b : Fin (top.1.1 + 1) → ZMod 2) (Fin.cast hEnd.symm j)) ∧
      (∀ b : ZMod 2,
        IsValidTrellisPath (compositeParityCheck Hbar P) (by omega : top.1.1 + 1 ≤ n)
          (Fin.snoc top.2 b) →
        (fEval Hbar P φ (by omega : top.1.1 + 1 ≤ n) (Fin.snoc top.2 b) : WithTop ℝ) <
          st.rho →
        (fun j : Fin n =>
          (Fin.snoc top.2 b : Fin (top.1.1 + 1) → ZMod 2) (Fin.cast hEnd.symm j)) ∈ surv) ∧
      let bestPair :=
        surv.foldl
          (fun acc v =>
            if (forwardMetric φ le_rfl v : WithTop ℝ) < acc.1 then
              (↑(forwardMetric φ le_rfl v), some v)
            else
              acc)
          (st.rho, st.bestPath)
      pfsaStep Hbar P φ st =
        { openStack := tail
          closedTable :=
            insert (⟨top.1.1, Nat.lt_succ_of_le top.1.2⟩,
              trellisState (compositeParityCheck Hbar P) top.1.2 top.2) st.closedTable
          rho := bestPair.1
          bestPath := bestPair.2 } := by
  have hLn : top.1.1 < n := by omega
  simp only [pfsaStep, hstack, hnotmem, ↓reduceIte, hLn, hEnd]
  refine ⟨_, ?_, ?_, rfl⟩
  · intro v hv
    simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨b, _, hb⟩
    split_ifs at hb with hvc
    cases hb
    exact ⟨b, hvc.1, hvc.2, rfl⟩
  · intro b hv hlt
    simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨b, ?_, ?_⟩
    · fin_cases b
      · left; rfl
      · right; rfl
    · simp [hv, hlt]

theorem pfsaStep_cons_of_mid {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {st : PFSAState m₁ m₂ n}
    {top : TrellisPathNode n} {tail : List (TrellisPathNode n)}
    (hstack : st.openStack = top :: tail)
    (hnotmem : (⟨top.1.1, Nat.lt_succ_of_le top.1.2⟩,
      trellisState (compositeParityCheck Hbar P) top.1.2 top.2) ∉ st.closedTable)
    (hMid : top.1.1 + 1 < n) :
    ∃ (succs : List (TrellisPathNode n)),
      (∀ nd ∈ succs,
        ∃ b : ZMod 2,
          IsValidTrellisPath (compositeParityCheck Hbar P) (Nat.lt_of_lt_of_eq hMid rfl |>.le)
            (Fin.snoc top.2 b) ∧
          (fEval Hbar P φ (Nat.lt_of_lt_of_eq hMid rfl |>.le) (Fin.snoc top.2 b) : WithTop ℝ) <
            st.rho ∧
          nd = ⟨⟨top.1.1 + 1, Nat.le_of_lt hMid⟩, Fin.snoc top.2 b⟩) ∧
      (∀ b : ZMod 2,
        IsValidTrellisPath (compositeParityCheck Hbar P) (Nat.le_of_lt hMid)
          (Fin.snoc top.2 b) →
        (fEval Hbar P φ (Nat.le_of_lt hMid) (Fin.snoc top.2 b) : WithTop ℝ) <
          st.rho →
        (⟨⟨top.1.1 + 1, Nat.le_of_lt hMid⟩, Fin.snoc top.2 b⟩ : TrellisPathNode n) ∈ succs) ∧
      pfsaStep Hbar P φ st =
        { st with
          openStack := succs.foldl (fun acc nd => insertSortedNode Hbar P φ nd acc) tail
          closedTable :=
            insert (⟨top.1.1, Nat.lt_succ_of_le top.1.2⟩,
              trellisState (compositeParityCheck Hbar P) top.1.2 top.2) st.closedTable } := by
  have hLn : top.1.1 < n := by omega
  have hEnd : ¬ top.1.1 + 1 = n := by omega
  simp only [pfsaStep, hstack, hnotmem, ↓reduceIte, hLn, hEnd]
  refine ⟨_, ?_, ?_, rfl⟩
  · intro nd hnd
    simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with ⟨b, _, hb⟩
    split_ifs at hb with hvc
    cases hb
    exact ⟨b, hvc.1, hvc.2, rfl⟩
  · intro b hv hlt
    simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨b, ?_, ?_⟩
    · fin_cases b
      · left; rfl
      · right; rfl
    · simp [hv, hlt]

/-- Lexicographic termination measure `(remaining closed-table keys, open-stack length)` for
the priority-first search loop `pfsaLoop`. -/
def pfsaMeasure {m₁ m₂ n : ℕ} (st : PFSAState m₁ m₂ n) : ℕ × ℕ :=
  (Fintype.card (TrellisClosedKey m₁ m₂ n) - st.closedTable.card, st.openStack.length)

theorem pfsaMeasure_step_lt {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (st : PFSAState m₁ m₂ n) (hne : st.openStack ≠ []) :
    Prod.Lex (· < ·) (· < ·) (pfsaMeasure (pfsaStep Hbar P φ st)) (pfsaMeasure st) := by
  cases hstack : st.openStack with
  | nil => exact absurd hstack hne
  | cons top tail =>
    simp only [pfsaStep, hstack, pfsaMeasure]
    set key : TrellisClosedKey m₁ m₂ n :=
      (⟨top.1.1, Nat.lt_succ_of_le top.1.2⟩,
        trellisState (compositeParityCheck Hbar P) top.1.2 top.2)
    by_cases hmem : key ∈ st.closedTable
    · simp only [hmem, ↓reduceIte, List.length_cons]
      exact Prod.Lex.right _ (Nat.lt_succ_self _)
    · have hcard_lt : st.closedTable.card < Fintype.card (TrellisClosedKey m₁ m₂ n) := by
        have hsub : st.closedTable ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq => hmem ?_⟩
          rw [heq]
          exact Finset.mem_univ key
        simpa using Finset.card_lt_card hsub
      have hcard_ins : (insert key st.closedTable).card = st.closedTable.card + 1 :=
        Finset.card_insert_of_notMem hmem
      simp only [hmem, ↓reduceIte]
      split_ifs
      · simp only [hcard_ins]
        exact Prod.Lex.left _ _ (by omega)
      · simp only [hcard_ins]
        exact Prod.Lex.left _ _ (by omega)
      · simp only [hcard_ins]
        exact Prod.Lex.left _ _ (by omega)

/-- Complete Phase 2 priority-first search loop running `pfsaStep` until the Open Stack is
empty (`Step 3`). -/
noncomputable def pfsaLoop {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (st : PFSAState m₁ m₂ n) : PFSAState m₁ m₂ n :=
  if _hne : st.openStack = [] then
    st
  else
    pfsaLoop Hbar P φ (pfsaStep Hbar P φ st)
termination_by pfsaMeasure st
decreasing_by
  exact pfsaMeasure_step_lt Hbar P φ st _hne

theorem pfsaLoop_eq_of_nil {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {st : PFSAState m₁ m₂ n} (hempty : st.openStack = []) :
    pfsaLoop Hbar P φ st = st := by
  rw [pfsaLoop]
  simp [hempty]

theorem pfsaLoop_eq_step {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {st : PFSAState m₁ m₂ n} (hne : st.openStack ≠ []) :
    pfsaLoop Hbar P φ st = pfsaLoop Hbar P φ (pfsaStep Hbar P φ st) := by
  rw [pfsaLoop]
  simp [hne]

/-- Two-phase ML soft-decision decoding (`tpMLSD`) output for parity-check decomposition
`H = [H̄; P]` and received LLR vector `φ`. -/
noncomputable def runPFSA {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) : Option (Fin n → ZMod 2) :=
  (pfsaLoop Hbar P φ (pfsaInit m₁ m₂ n)).bestPath

theorem runPFSA_def {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) :
    runPFSA Hbar P φ = (pfsaLoop Hbar P φ (pfsaInit m₁ m₂ n)).bestPath := by
  rw [runPFSA]

/-! ### 4. Section V: Antipodal AWGN Channel LLR and Metric Equivalence -/

/-- Antipodal BPSK conditional density `Pr(r | b)` over an AWGN channel with bit energy `ℰ`
and one-sided noise power spectral density `N_0` (Section V, line 584). -/
noncomputable def awgnBitPdf (energy N0 : ℝ) (b : ZMod 2) (r : ℝ) : ℝ :=
  let sign : ℝ := if b = 0 then 1 else -1
  (1 / Real.sqrt (Real.pi * N0)) * Real.exp (-((r - sign * Real.sqrt energy) ^ 2) / N0)

/-- For antipodal AWGN channels (`ℰ > 0`, `N_0 > 0`), the log-likelihood ratio simplifies to
`φ_j = log(Pr(r_j | 0) / Pr(r_j | 1)) = (4 √ℰ / N_0) r_j` (Section V, lines 595–596). -/
theorem awgn_llr_eq {energy N0 : ℝ} (hE : 0 < energy) (hN : 0 < N0) (r : ℝ) :
    Real.log (awgnBitPdf energy N0 0 r / awgnBitPdf energy N0 1 r) =
      (4 * Real.sqrt energy / N0) * r := by
  have hpi : 0 < Real.pi * N0 := mul_pos Real.pi_pos hN
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * N0) := Real.sqrt_pos.mpr hpi
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [awgnBitPdf, ↓reduceIte, h10, one_mul, neg_one_mul, sub_neg_eq_add]
  rw [mul_div_mul_left _ _ (div_ne_zero one_ne_zero (ne_of_gt hsqrt_pos)),
    ← Real.exp_sub, Real.log_exp]
  have hsq : Real.sqrt energy ^ 2 = energy := Real.sq_sqrt (le_of_lt hE)
  field_simp [ne_of_gt hN]
  linarith [hsq]

/-- Positive scaling `φ_j = α r_j` (`α > 0`) preserves the hard-decision vector `y`. -/
theorem hardDecision_smul_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (r : Fin n → ℝ) :
    hardDecision (fun j => α * r j) = hardDecision r := by
  ext j
  simp only [hardDecision_apply, hardDecisionBit_def]
  have hiff : α * r j < 0 ↔ r j < 0 := by
    constructor <;> intro h <;> nlinarith
  simp [hiff]

/-- Positive scaling `φ_j = α r_j` (`α > 0`) scales the forward path metric by `α`
(Section V, unnumbered AWGN metric display, lines 598–601). -/
theorem forwardMetric_smul_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (r : Fin n → ℝ)
    {L : ℕ} (hL : L ≤ n) (x : Fin L → ZMod 2) :
    forwardMetric (fun j => α * r j) hL x = α * forwardMetric r hL x := by
  simp only [forwardMetric_def, bitMetric_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hbit : hardDecisionBit (α * r (Fin.castLE hL j)) =
      hardDecisionBit (r (Fin.castLE hL j)) := by
    have h := congrFun (hardDecision_smul_pos hα r) (Fin.castLE hL j)
    simpa [hardDecision_apply] using h
  rw [hbit, abs_mul, abs_of_pos hα]
  ring

/-- ML decoding under `φ_j = α r_j` (`α > 0`) is equivalent to ML decoding directly under
`r_j` (Section V, lines 595–609). -/
theorem isMLCodeword_smul_pos_iff {ι : Type*} {n : ℕ}
    (H : Matrix ι (Fin n) (ZMod 2)) {α : ℝ} (hα : 0 < α)
    (r : Fin n → ℝ) (v : Fin n → ZMod 2) :
    IsMLCodeword H (fun j => α * r j) v ↔ IsMLCodeword H r v := by
  simp only [isMLCodeword_def, forwardMetric_smul_pos hα]
  exact and_congr_right fun _ => forall₂_congr fun _ _ => mul_le_mul_iff_of_pos_left hα

end

end Papers.arxiv_1408_1310
