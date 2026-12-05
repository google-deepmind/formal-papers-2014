module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Leike, Matthias Heizmann, "Geometric
   Series as Nontermination Arguments for Linear Lasso Programs", arXiv:1405.4413,
   https://arxiv.org/abs/1405.4413. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_4413.Defs

import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness, Examples 1–2, and Integer vs. Real Nontermination

This module formalizes Section 3 and Subsection 5.2 of Jan Leike and Matthias Heizmann,
*Geometric Series as Nontermination Arguments for Linear Lasso Programs* (`arXiv:1405.4413`):

- **Theorem 1** (`thm:soundness`, `main.tex:202–228`): every geometric nontermination argument
  `N = (x₀, x₁, y, λ)` for a linear lasso program `P` yields the infinite execution
  `x₀, x₁, x₁ + y, x₁ + (1 + λ) y, x₁ + (1 + λ + λ²) y, …`.
- **Example 1** (`ex:running`, `main.tex:230–269`): verification of the sequential loop
  `while (a ≥ 7): a := b; b := a + 1` with `N = ((7, 8), (7, 8), (1, 1), 1)`, together with
  counterexamples (`example1_printed_point_fails`, `example1_printed_allows_guard_violation`)
  documenting the discrepancy in the literal matrix printed at `main.tex:243–256`.
- **Example 2** (`ex:difficult`, `main.tex:286–298`): a linear loop program
  `while (a ≥ 1 ∧ b ≥ 1): a := 2a; b := 3b` that has the infinite execution `(2^t, 3^t)_{t ≥ 0}`
  yet admits no geometric nontermination argument.
- **Subsection 5.2** (`main.tex:461–466`): soundness of integer geometric nontermination arguments
  for integer-state executions, necessity of integer parameters when `y ≠ 0`, and an example of a
  linear loop program that is nonterminating over `ℝ` while terminating over `ℤ`.
-/

public section

namespace Papers.arxiv_1405_4413

open Matrix

/-! ### Theorem 1: Soundness -/

private theorem mulVec_finset_sum {m k ι : Type*} [Fintype k] (A : Matrix m k ℝ)
    (s : Finset ι) (f : ι → k → ℝ) :
    A *ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, A *ᵥ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Matrix.mulVec_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Matrix.mulVec_add, ih]

/-- Every consecutive pair `(N.exec (t + 1), N.exec (t + 2))` of the geometric execution
satisfies `P.loop` (key step of Theorem 1, `thm:soundness`, `main.tex:220–227`). -/
theorem GeometricNonterminationArgument.loop_step {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P) (t : ℕ) :
    P.loop.holds (N.exec (t + 1)) (N.exec (t + 2)) := by
  rw [LinearTransition.holds_iff]
  rw [GeometricNonterminationArgument.exec_succ, GeometricNonterminationArgument.exec_add_two]
  rw [sumElim_add, sumElim_sum]
  have hterm :
      (∑ i ∈ Finset.range t, Sum.elim ((N.lam ^ i) • N.y) ((N.lam ^ i) • (N.lam • N.y))) =
        ∑ i ∈ Finset.range t, (N.lam ^ i) • Sum.elim N.y (N.lam • N.y) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sumElim_smul (N.lam ^ i) N.y (N.lam • N.y)
  rw [hterm, Matrix.mulVec_add, mulVec_finset_sum]
  intro j
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hpoint : (P.loop.mat *ᵥ Sum.elim N.x₁ (N.x₁ + N.y)) j ≤ P.loop.rhs j :=
    (LinearTransition.holds_iff _ _ _).mp N.point j
  have hsum_nonpos :
      (∑ i ∈ Finset.range t, N.lam ^ i * (P.loop.mat *ᵥ Sum.elim N.y (N.lam • N.y)) j) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hpow : 0 ≤ N.lam ^ i := pow_nonneg (le_of_lt N.lam_pos) i
    have hray : (P.loop.mat *ᵥ Sum.elim N.y (N.lam • N.y)) j ≤ 0 := N.ray j
    exact mul_nonpos_of_nonneg_of_nonpos hpow hray
  linarith

/-- **Theorem 1 (Soundness)** (`thm:soundness`, `main.tex:202–228`):
If a conjunctive linear lasso program `P = (stem, loop)` has a geometric nontermination argument
`N = (x₀, x₁, y, λ)`, then `N.exec` (`x₀, x₁, x₁ + y, x₁ + (1 + λ) y, x₁ + (1 + λ + λ²) y, …`)
is an infinite execution of `P`. -/
theorem GeometricNonterminationArgument.isInfiniteExecution_exec {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : GeometricNonterminationArgument P) :
    P.IsInfiniteExecution N.exec := by
  rw [LinearLassoProgram.isInfiniteExecution_iff]
  refine ⟨?_, ?_⟩
  · simpa only [exec_zero, exec_one] using N.init
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact N.loop_step k

/-- Top-level alias for Theorem 1 (`thm:soundness`, `main.tex:202–228`). -/
theorem soundness {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) :
    P.IsInfiniteExecution N.exec :=
  N.isInfiniteExecution_exec

/-! ### Example 1 (`ex:running`, `main.tex:230–269`) -/

/-- The literal matrix and right-hand side printed in Example 1 (`main.tex:243–256`).
Rows 0 and 4 have sign typos relative to the pseudocode guard `a ≥ 7` and update, and rows 3–4
reference pre-state `a` rather than post-`a := b` value `b`. -/
def example1PrintedLoop : LinearTransition 2 5 :=
  LinearTransition.ofBlocks
    (Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => -1
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => -1
      | ⟨2, _⟩, ⟨0, _⟩ => 0
      | ⟨2, _⟩, ⟨1, _⟩ => 1
      | ⟨3, _⟩, ⟨0, _⟩ => -1
      | ⟨3, _⟩, ⟨1, _⟩ => 0
      | ⟨4, _⟩, ⟨0, _⟩ => 1
      | ⟨4, _⟩, ⟨1, _⟩ => 0)
    (Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => -1
      | ⟨2, _⟩, ⟨1, _⟩ => 0
      | ⟨3, _⟩, ⟨0, _⟩ => 0
      | ⟨3, _⟩, ⟨1, _⟩ => 1
      | ⟨4, _⟩, ⟨0, _⟩ => 0
      | ⟨4, _⟩, ⟨1, _⟩ => -1)
    (fun i ↦ match i with
      | ⟨0, _⟩ => 7
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => 1
      | ⟨4, _⟩ => 1)

/-- Discrepancy witness for Example 1 (`main.tex:243–268`): for the literal printed matrix in
`main.tex:243–256`, the claimed tuple `x₁ = (7, 8), y = (1, 1)` violates the `(point)` condition
at row 4 (`-a + b' = -7 + 9 = 2 > 1`). -/
theorem example1_printed_point_fails :
    ¬ example1PrintedLoop.holds ![7, 8] (![7, 8] + ![1, 1]) := by
  intro h
  have hrow := (LinearTransition.holds_ofBlocks_iff _ _ _ _ _).mp h ⟨3, by decide⟩
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hrow
  norm_num at hrow

/-- Discrepancy witness for Example 1 (`main.tex:243–256`): row 1 (`-a ≤ 7`) of the literal
printed matrix admits states violating the pseudocode guard `a ≥ 7`, such as `(0, 0) → (0, 0)`. -/
theorem example1_printed_allows_guard_violation :
    example1PrintedLoop.holds ![0, 0] ![0, 0] := by
  rw [example1PrintedLoop, LinearTransition.holds_ofBlocks_iff]
  intro i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Faithful transition relation for the sequential pseudocode in Example 1 (`main.tex:234–238`):
`while (a ≥ 7): a := b; b := a + 1`, i.e. `a ≥ 7 ∧ a' = b ∧ b' = b + 1`. -/
def example1Loop : LinearTransition 2 5 :=
  LinearTransition.ofBlocks
    (Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => -1
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => -1
      | ⟨2, _⟩, ⟨0, _⟩ => 0
      | ⟨2, _⟩, ⟨1, _⟩ => 1
      | ⟨3, _⟩, ⟨0, _⟩ => 0
      | ⟨3, _⟩, ⟨1, _⟩ => -1
      | ⟨4, _⟩, ⟨0, _⟩ => 0
      | ⟨4, _⟩, ⟨1, _⟩ => 1)
    (Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => -1
      | ⟨2, _⟩, ⟨1, _⟩ => 0
      | ⟨3, _⟩, ⟨0, _⟩ => 0
      | ⟨3, _⟩, ⟨1, _⟩ => 1
      | ⟨4, _⟩, ⟨0, _⟩ => 0
      | ⟨4, _⟩, ⟨1, _⟩ => -1)
    (fun i ↦ match i with
      | ⟨0, _⟩ => -7
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => 1
      | ⟨4, _⟩ => -1)

/-- The linear loop program `P = (true, example1Loop)` of Example 1 (`ex:running`). -/
def example1Program : LinearLassoProgram 2 0 5 :=
  LinearLassoProgram.ofLoop example1Loop

/-- Exact guard-and-update characterization of `example1Loop`. -/
theorem example1Loop_holds_iff (x x' : Fin 2 → ℝ) :
    example1Loop.holds x x' ↔ 7 ≤ x 0 ∧ x' 0 = x 1 ∧ x' 1 = x 1 + 1 := by
  rw [example1Loop, LinearTransition.holds_ofBlocks_iff]
  constructor
  · intro h
    have h0 := h ⟨0, by decide⟩
    have h1 := h ⟨1, by decide⟩
    have h2 := h ⟨2, by decide⟩
    have h3 := h ⟨3, by decide⟩
    have h4 := h ⟨4, by decide⟩
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      at h0 h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, ha', hb'⟩ i
    fin_cases i <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] <;>
      linarith

/-- The geometric nontermination argument `N = ((7, 8), (7, 8), (1, 1), 1)` for Example 1
(`main.tex:266–268`). -/
def example1Arg : GeometricNonterminationArgument example1Program where
  x₀ := ![7, 8]
  x₁ := ![7, 8]
  y := ![1, 1]
  lam := 1
  lam_pos := by norm_num
  init := LinearTransition.holds_trueRel _ _
  point := by
    rw [example1Program, LinearLassoProgram.ofLoop_loop, example1Loop_holds_iff]
    norm_num
  ray := by
    intro i
    change (example1Loop.mat *ᵥ Sum.elim (![1, 1] : Fin 2 → ℝ) ((1 : ℝ) • ![1, 1])) i ≤ 0
    rw [example1Loop, LinearTransition.ofBlocks_mat, Matrix.fromCols_mulVec_sumElim]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The geometric execution of `example1Arg` is an infinite execution of `example1Program`. -/
theorem example1_isInfiniteExecution :
    example1Program.IsInfiniteExecution example1Arg.exec :=
  example1Arg.isInfiniteExecution_exec

/-- Closed form of the states generated by `example1Arg` (`main.tex:268`):
`(7, 8), (7, 8), (8, 9), (9, 10), (10, 11), …`. -/
theorem example1_exec_succ (t : ℕ) :
    example1Arg.exec (t + 1) = ![7 + (t : ℝ), 8 + (t : ℝ)] := by
  ext j
  simp only [GeometricNonterminationArgument.exec_succ, example1Arg, one_pow, one_smul,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Pi.add_apply, Pi.mul_apply]
  fin_cases j <;> simp

/-! ### Example 2 (`ex:difficult`, `main.tex:286–298`) -/

/-- Transition relation for Example 2 (`ex:difficult`, `main.tex:292–295`):
`while (a ≥ 1 ∧ b ≥ 1): a := 2a; b := 3b`. -/
def example2Loop : LinearTransition 2 6 :=
  LinearTransition.ofBlocks
    (Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => -1
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => -1
      | ⟨2, _⟩, ⟨0, _⟩ => -2
      | ⟨2, _⟩, ⟨1, _⟩ => 0
      | ⟨3, _⟩, ⟨0, _⟩ => 2
      | ⟨3, _⟩, ⟨1, _⟩ => 0
      | ⟨4, _⟩, ⟨0, _⟩ => 0
      | ⟨4, _⟩, ⟨1, _⟩ => -3
      | ⟨5, _⟩, ⟨0, _⟩ => 0
      | ⟨5, _⟩, ⟨1, _⟩ => 3)
    (Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 1
      | ⟨2, _⟩, ⟨1, _⟩ => 0
      | ⟨3, _⟩, ⟨0, _⟩ => -1
      | ⟨3, _⟩, ⟨1, _⟩ => 0
      | ⟨4, _⟩, ⟨0, _⟩ => 0
      | ⟨4, _⟩, ⟨1, _⟩ => 1
      | ⟨5, _⟩, ⟨0, _⟩ => 0
      | ⟨5, _⟩, ⟨1, _⟩ => -1)
    (fun i ↦ match i with
      | ⟨0, _⟩ => -1
      | ⟨1, _⟩ => -1
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => 0
      | ⟨4, _⟩ => 0
      | ⟨5, _⟩ => 0)

/-- The linear loop program `P = (true, example2Loop)` of Example 2 (`ex:difficult`). -/
def example2Program : LinearLassoProgram 2 0 6 :=
  LinearLassoProgram.ofLoop example2Loop

/-- Exact guard-and-update characterization of `example2Loop`. -/
theorem example2Loop_holds_iff (x x' : Fin 2 → ℝ) :
    example2Loop.holds x x' ↔ 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x' 0 = 2 * x 0 ∧ x' 1 = 3 * x 1 := by
  rw [example2Loop, LinearTransition.holds_ofBlocks_iff]
  constructor
  · intro h
    have h0 := h ⟨0, by decide⟩
    have h1 := h ⟨1, by decide⟩
    have h2 := h ⟨2, by decide⟩
    have h3 := h ⟨3, by decide⟩
    have h4 := h ⟨4, by decide⟩
    have h5 := h ⟨5, by decide⟩
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      at h0 h1 h2 h3 h4 h5
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, ha', hb'⟩ i
    fin_cases i <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] <;>
      linarith

/-- Example 2 (`ex:difficult`, `main.tex:287`): the sequence `(2^t, 3^t)_{t ≥ 0}` is an infinite
execution of `example2Program`. -/
theorem example2_has_infiniteExecution :
    example2Program.IsInfiniteExecution (fun t ↦ ![(2 : ℝ) ^ t, (3 : ℝ) ^ t]) := by
  rw [LinearLassoProgram.isInfiniteExecution_iff]
  refine ⟨LinearTransition.holds_trueRel _ _, fun t _ ↦ ?_⟩
  rw [example2Program, LinearLassoProgram.ofLoop_loop, example2Loop_holds_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  · simp only [Matrix.cons_val_zero, pow_succ']
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, pow_succ']

/-- Example 2 (`ex:difficult`, `main.tex:287–288`): `example2Program` does not have any geometric
nontermination argument. -/
theorem example2_no_geometricArgument :
    IsEmpty (GeometricNonterminationArgument example2Program) := by
  refine ⟨fun N ↦ ?_⟩
  have hpt := (example2Loop_holds_iff N.x₁ (N.x₁ + N.y)).mp N.point
  have hy0 : N.y 0 = N.x₁ 0 := by
    have := hpt.2.2.1
    simp only [Pi.add_apply] at this
    linarith
  have hy1 : N.y 1 = 2 * N.x₁ 1 := by
    have := hpt.2.2.2
    simp only [Pi.add_apply] at this
    linarith
  have hray : example2Loop.mat *ᵥ Sum.elim N.y (N.lam • N.y) ≤ 0 := N.ray
  rw [example2Loop, LinearTransition.ofBlocks_mat, Matrix.fromCols_mulVec_sumElim] at hray
  have hr2 := hray ⟨2, by decide⟩
  have hr3 := hray ⟨3, by decide⟩
  have hr4 := hray ⟨4, by decide⟩
  have hr5 := hray ⟨5, by decide⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply] at hr2 hr3 hr4 hr5
  have hlam2 : N.lam * N.y 0 = 2 * N.y 0 := by linarith
  have hlam3 : N.lam * N.y 1 = 3 * N.y 1 := by linarith
  have hy0_ne : N.y 0 ≠ 0 := by linarith [hpt.1]
  have hy1_ne : N.y 1 ≠ 0 := by linarith [hpt.2.1]
  have h2 : N.lam = 2 := mul_right_cancel₀ hy0_ne hlam2
  have h3 : N.lam = 3 := mul_right_cancel₀ hy1_ne hlam3
  linarith

/-! ### Subsection 5.2: Integers vs. Reals (`main.tex:461–466`) -/

/-- A state vector `x ∈ ℝ^n` is integer-valued iff every coordinate lies in `ℤ`. -/
def IsIntegerState {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∃ k : ℤ, x i = k

/-- Characterization of `IsIntegerState`. -/
theorem isIntegerState_iff {n : ℕ} (x : Fin n → ℝ) :
    IsIntegerState x ↔ ∀ i : Fin n, ∃ k : ℤ, x i = k :=
  Iff.rfl

/-- **Subsection 5.2 (Integer soundness, `main.tex:464`)**: If `x₀, x₁, y ∈ ℤ^n` and `λ ∈ ℤ`, then
every state in the geometric execution `N.exec` is integer-valued. -/
theorem integer_soundness {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P)
    (hx₀ : IsIntegerState N.x₀) (hx₁ : IsIntegerState N.x₁) (hy : IsIntegerState N.y)
    (hlam : ∃ k : ℤ, N.lam = k) :
    P.IsInfiniteExecution N.exec ∧ ∀ t : ℕ, IsIntegerState (N.exec t) := by
  refine ⟨N.isInfiniteExecution_exec, fun t ↦ ?_⟩
  cases t with
  | zero => exact hx₀
  | succ t =>
      intro j
      obtain ⟨a₁, ha₁⟩ := hx₁ j
      obtain ⟨b, hb⟩ := hy j
      obtain ⟨l, hl⟩ := hlam
      refine ⟨a₁ + ∑ i ∈ Finset.range t, l ^ i * b, ?_⟩
      simp only [GeometricNonterminationArgument.exec_succ, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ha₁, hb, hl, Int.cast_add, Int.cast_sum, Int.cast_mul,
        Int.cast_pow]

/-- **Subsection 5.2 (Necessity of integer parameters, `main.tex:464`)**: If `y ≠ 0` and every
state of the geometric execution `N.exec` is integer-valued, then `x₀, x₁, y ∈ ℤ^n` and `λ ∈ ℤ`. -/
theorem integer_params_of_integer_exec {n mStem mLoop : ℕ} {P : LinearLassoProgram n mStem mLoop}
    (N : GeometricNonterminationArgument P) (hy_ne : N.y ≠ 0)
    (hint : ∀ t : ℕ, IsIntegerState (N.exec t)) :
    IsIntegerState N.x₀ ∧ IsIntegerState N.x₁ ∧ IsIntegerState N.y ∧ ∃ k : ℤ, N.lam = k := by
  have hx₀ : IsIntegerState N.x₀ := hint 0
  have hx₁ : IsIntegerState N.x₁ := by
    simpa only [GeometricNonterminationArgument.exec_one] using hint 1
  have hy : IsIntegerState N.y := by
    intro j
    obtain ⟨a₁, ha₁⟩ := hx₁ j
    obtain ⟨a₂, ha₂⟩ := hint 2 j
    refine ⟨a₂ - a₁, ?_⟩
    have h2 : N.exec 2 j = N.x₁ j + N.y j := by
      simp only [GeometricNonterminationArgument.exec_two, Pi.add_apply]
    push_cast
    linarith
  refine ⟨hx₀, hx₁, hy, ?_⟩
  -- Pick a nonzero integer coordinate `y j = m ≠ 0`.
  have hexj : ∃ j : Fin n, N.y j ≠ 0 := Function.ne_iff.mp hy_ne
  obtain ⟨j, hj⟩ := hexj
  obtain ⟨m, hm⟩ := hy j
  have hm_ne : m ≠ 0 := by
    intro h0
    apply hj
    simp only [hm, h0, Int.cast_zero]
  -- Every term `λ^r * y j` is an integer, as the difference `exec (r + 2) - exec (r + 1)`.
  have hpow_int : ∀ r : ℕ, ∃ c : ℤ, N.lam ^ r * (m : ℝ) = c := by
    intro r
    obtain ⟨c₁, hc₁⟩ := hint (r + 1) j
    obtain ⟨c₂, hc₂⟩ := hint (r + 2) j
    refine ⟨c₂ - c₁, ?_⟩
    have hdiff : N.exec (r + 2) j - N.exec (r + 1) j = N.lam ^ r * N.y j := by
      simp only [GeometricNonterminationArgument.exec_succ, Pi.add_apply, Finset.sum_range_succ,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← hm, ← hdiff, hc₁, hc₂]
    push_cast
    ring
  -- From `r = 1`, `λ = a / m ∈ ℚ`.
  obtain ⟨a, ha⟩ := hpow_int 1
  let q : ℚ := (a : ℚ) / (m : ℚ)
  have hlam_q : N.lam = (q : ℝ) := by
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
    have h1 : N.lam * (m : ℝ) = (a : ℝ) := by simpa only [pow_one] using ha
    have hqR : (q : ℝ) = (a : ℝ) / (m : ℝ) := by
      simp only [q, Rat.cast_div, Rat.cast_intCast]
    rw [hqR, eq_div_iff hmR]
    exact h1
  -- Show `q.den = 1` because `q.den ^ r ∣ m.natAbs` for every `r : ℕ`.
  have hden_dvd : ∀ r : ℕ, q.den ^ r ∣ m.natAbs := by
    intro r
    obtain ⟨c, hc⟩ := hpow_int r
    have hq_eq : q ^ r * (m : ℚ) = (c : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, ← hlam_q] using hc
    have hnum_den : (q.num : ℚ) ^ r * (m : ℚ) = (c : ℚ) * (q.den : ℚ) ^ r := by
      have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hqrepr : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hqrepr, div_pow] at hq_eq
      have hmul := congrArg (· * (q.den : ℚ) ^ r) hq_eq
      have hpow_ne : (q.den : ℚ) ^ r ≠ 0 := pow_ne_zero r hqd
      field_simp [hpow_ne] at hmul
      linarith
    have hint_eq : q.num ^ r * m = c * (q.den : ℤ) ^ r := by
      exact_mod_cast hnum_den
    have hnat_eq : q.num.natAbs ^ r * m.natAbs = c.natAbs * q.den ^ r := by
      have h := congrArg Int.natAbs hint_eq
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h
    have hdvd_prod : q.den ^ r ∣ q.num.natAbs ^ r * m.natAbs := by
      rw [hnat_eq]
      exact dvd_mul_left _ _
    have hcop : Nat.Coprime (q.den ^ r) (q.num.natAbs ^ r) :=
      (q.reduced.symm).pow r r
    exact hcop.dvd_of_dvd_mul_left hdvd_prod
  have hden_one : q.den = 1 := by
    by_contra hne
    have hge2 : 2 ≤ q.den := by
      have hpos : 0 < q.den := q.den_pos
      omega
    have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
    have hle : q.den ^ m.natAbs ≤ m.natAbs := Nat.le_of_dvd hm_pos (hden_dvd m.natAbs)
    have hlt : m.natAbs < 2 ^ m.natAbs := Nat.lt_two_pow_self
    have hpow_le : 2 ^ m.natAbs ≤ q.den ^ m.natAbs := Nat.pow_le_pow_left hge2 m.natAbs
    omega
  refine ⟨q.num, ?_⟩
  have hqint : q = (q.num : ℚ) := by
    calc
      q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ = (q.num : ℚ) := by rw [hden_one]; simp only [Nat.cast_one, div_one]
  calc
    N.lam = (q : ℝ) := hlam_q
    _ = ((q.num : ℚ) : ℝ) := congrArg (Rat.cast : ℚ → ℝ) hqint
    _ = (q.num : ℝ) := Rat.cast_intCast q.num

/-- **Subsection 5.2 (`main.tex:463`)**: A linear loop program (with integer coefficients) may
have an infinite execution over `ℝ` while terminating (having no infinite execution) over `ℤ`. -/
theorem exists_real_nonterminating_int_terminating :
    ∃ (P : LinearLassoProgram 1 0 2),
      P.IsLoopProgram ∧
      (∃ x : ℕ → Fin 1 → ℝ, P.IsInfiniteExecution x) ∧
      ¬ ∃ x : ℕ → Fin 1 → ℝ, P.IsInfiniteExecution x ∧ ∀ t : ℕ, IsIntegerState (x t) := by
  let loop : LinearTransition 1 2 :=
    LinearTransition.ofBlocks
      (Matrix.of fun i _ ↦ match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => -2)
      (Matrix.of fun _ _ ↦ 0)
      (fun i ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1)
  let P : LinearLassoProgram 1 0 2 := LinearLassoProgram.ofLoop loop
  refine ⟨P, LinearLassoProgram.isLoopProgram_ofLoop loop, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ (1 / 2 : ℝ), ?_⟩
    rw [LinearLassoProgram.isInfiniteExecution_iff]
    refine ⟨LinearTransition.holds_trueRel _ _, fun _ _ ↦ ?_⟩
    change loop.holds _ _
    rw [LinearTransition.holds_ofBlocks_iff]
    intro i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rintro ⟨x, hexec, hint⟩
    have h1 : loop.holds (x 1) (x 2) :=
      ((LinearLassoProgram.isInfiniteExecution_iff P x).mp hexec).2 1 le_rfl
    rw [LinearTransition.holds_ofBlocks_iff] at h1
    have hle := h1 ⟨0, by decide⟩
    have hge := h1 ⟨1, by decide⟩
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      zero_mul, add_zero] at hle hge
    obtain ⟨k, hk⟩ := hint 1 0
    have h2k : (2 : ℝ) * (k : ℝ) = 1 := by linarith
    have hkZ : (2 * k : ℤ) = 1 := by exact_mod_cast h2k
    omega

end Papers.arxiv_1405_4413
