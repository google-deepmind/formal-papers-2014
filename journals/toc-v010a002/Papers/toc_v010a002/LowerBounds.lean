module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Diakonikolas, Rocco A. Servedio,
   Li-Yang Tan, and Andrew Wan, "A Regularity Lemma and Low-Weight Approximators for Low-Degree
   Polynomial Threshold Functions", toc-v010a002, DOI: https://doi.org/10.4086/toc.2014.v010a002.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
   See README.md.
-/

public import Papers.toc_v010a002.Background
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weight Lower Bounds for Approximating Degree-`d` PTFs (Section 4.3)

Formalizes Section 4.3 of Diakonikolas–Servedio–Tan–Wan (`toc-v010a002`) strictly under standard
Lean axioms:

* `Papers.toc_v010a002.lemma_4_6`: for two independent random homogeneous degree-`d` polynomials
  `a, b` with `±1` coefficients, `c = a * b` has small bias `|ĉ(∅)| ≤ (1/4) C^{-d} C(⌊n/2⌋, d)`
  and large variance `Var[c] ≥ (1/12) C(⌊n/2⌋, d)^2` with probability `1 - 2^{-Ω_d(n^d)}`.
* `Papers.toc_v010a002.theorem_4_5`: existence of `M = 2^{Ω_d(n^d)}` degree-`d` PTFs pairwise at
  distance `> C^{-d}` (hence `≥ C^{-d}`).
* `Papers.toc_v010a002.theorem_4_3`: `Ω_d(n^d / log n)` integer weight lower bound for
  degree-`K(d)` approximators at accuracy `C^{-d} / 2`.
* `Papers.toc_v010a002.theorem_4_4`: `Ω_d(n^{d-1})` integer weight lower bound for
  arbitrary-degree approximators at accuracy `C^{-d} / 2`.
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset
open scoped BigOperators

section RandomHomogeneousPoly

/-- The finset of all `d`-element subsets of `Fin n`. -/
def degSets (n d : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard d

/-- The homogeneous degree-`d` polynomial with `±1` coefficients indexed by
`σ : degSets n d → Bool`. -/
noncomputable def homPoly {n d : ℕ} (σ : degSets n d → Bool) (x : Fin n → Bool) : ℝ :=
  ∑ S : degSets n d, signVal (σ S) * chi ℝ S.1 x

/-- `homPoly σ` has degree at most `d`. -/
theorem homPoly_mem_lowDegree {n d : ℕ} (σ : degSets n d → Bool) :
    homPoly σ ∈ lowDegree ℝ (Fin n) d := by
  have heq : homPoly σ = ∑ S : degSets n d, signVal (σ S) • chi ℝ S.1 := by
    funext x; simp [homPoly, Finset.sum_apply]
  rw [heq]
  refine sum_mem_lowDegree _ fun S _ ↦ ?_
  have hcard : #S.1 = d := (Finset.mem_powersetCard.1 S.2).2
  exact Submodule.smul_mem _ _ (lowDegree_mono hcard.le (chi_mem_lowDegree S.1))

/-- Fourier coefficients of `homPoly σ`. -/
theorem fourierCoeff_homPoly {n d : ℕ} (σ : degSets n d → Bool) (T : Finset (Fin n)) :
    fourierCoeff (homPoly σ) T =
      if h : T ∈ degSets n d then signVal (σ ⟨T, h⟩) else 0 := by
  have hlin : fourierCoeff (homPoly σ) T =
      ∑ S : degSets n d, signVal (σ S) * fourierCoeff (chi ℝ S.1) T := by
    unfold homPoly
    exact fourierCoeff_sum_mul (fun S : degSets n d ↦ signVal (σ S))
      (fun S : degSets n d ↦ chi ℝ S.1) T
  rw [hlin]
  have hchi : ∀ S : degSets n d, fourierCoeff (chi ℝ S.1) T = if S.1 = T then 1 else 0 := by
    intro S
    rw [fourierCoeff, expect_chi_mul_chi]
  simp_rw [hchi]
  by_cases hT : T ∈ degSets n d
  · rw [dite_eq_left hT]
    rw [Finset.sum_eq_single ⟨T, hT⟩]
    · simp
    · intro S _ hne
      have hneq : S.1 ≠ T := fun h ↦ hne (Subtype.ext h)
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hT]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hneq : S.1 ≠ T := fun h ↦ hT (h ▸ S.2)
    simp [hneq]

/-- Fourier coefficient of the product `homPoly σ * homPoly τ` at `T`. -/
theorem fourierCoeff_homPoly_mul {n d : ℕ} (σ τ : degSets n d → Bool) (T : Finset (Fin n)) :
    fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) T =
      ∑ S : degSets n d, ∑ R : degSets n d,
        if symmDiff S.1 R.1 = T then signVal (σ S) * signVal (τ R) else 0 := by
  have hexp : (fun x ↦ homPoly σ x * homPoly τ x) =
      fun x ↦ ∑ p : degSets n d × degSets n d,
        (signVal (σ p.1) * signVal (τ p.2)) * chi ℝ (symmDiff p.1.1 p.2.1) x := by
    funext x
    unfold homPoly
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← chi_mul_chi]; ring
  rw [hexp, fourierCoeff_sum_mul]
  have hchi : ∀ p : degSets n d × degSets n d,
      fourierCoeff (chi ℝ (symmDiff p.1.1 p.2.1)) T =
        if symmDiff p.1.1 p.2.1 = T then 1 else 0 := fun p ↦ by
    rw [fourierCoeff, expect_chi_mul_chi]
  simp_rw [hchi, mul_ite, mul_one, mul_zero]
  exact Fintype.sum_prod_type _

/-- Constant term (bias) of `homPoly σ * homPoly τ`. -/
theorem fourierCoeff_homPoly_mul_empty {n d : ℕ} (σ τ : degSets n d → Bool) :
    fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) ∅ =
      ∑ S : degSets n d, signVal (σ S) * signVal (τ S) := by
  rw [fourierCoeff_homPoly_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_eq_single S]
  · simp [symmDiff_self]
  · intro R _ hne
    have hneq : symmDiff S.1 R.1 ≠ ∅ := by
      intro h
      exact hne (Subtype.ext (symmDiff_eq_bot.1 h).symm)
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every Fourier coefficient of `homPoly σ * homPoly τ` is an integer. -/
theorem exists_int_fourierCoeff_homPoly_mul {n d : ℕ} (σ τ : degSets n d → Bool)
    (T : Finset (Fin n)) :
    ∃ z : ℤ, fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) T = z := by
  rw [fourierCoeff_homPoly_mul]
  refine ⟨∑ S : degSets n d, ∑ R : degSets n d,
      if symmDiff S.1 R.1 = T then (if σ S = τ R then (1 : ℤ) else -1) else 0, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun R _ ↦ ?_
  split_ifs with h1 h2
  · rw [signVal_mul_signVal, ite_eq_left h2]
  · rw [signVal_mul_signVal, ite_eq_right h2]
  · rfl

/-- First half of coordinates `{i : Fin n | i.val < n / 2}`. -/
def firstHalf (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < n / 2

/-- Second half of coordinates `{i : Fin n | n / 2 ≤ i.val ∧ i.val < 2 * (n / 2)}`. -/
def secondHalf (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ n / 2 ≤ i.val ∧ i.val < 2 * (n / 2)

/-- `firstHalf n` has cardinality `n / 2`. -/
theorem card_firstHalf (n : ℕ) : #(firstHalf n) = n / 2 := by
  have hbij : #(firstHalf n) = #(Finset.range (n / 2)) := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    · have hk' : k < n / 2 := Finset.mem_range.1 hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- `secondHalf n` has cardinality `n / 2`. -/
theorem card_secondHalf (n : ℕ) : #(secondHalf n) = n / 2 := by
  have hbij : #(secondHalf n) = #(Finset.range (n / 2)) := by
    refine Finset.card_bij (fun i _ ↦ i.val - n / 2) (fun i hi ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun k hk ↦ ?_)
    · have h := (Finset.mem_filter.1 hi).2
      exact Finset.mem_range.2 (by omega)
    · have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      exact Fin.ext (by omega)
    · have hk' : k < n / 2 := Finset.mem_range.1 hk
      refine ⟨⟨n / 2 + k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact show n / 2 ≤ n / 2 + k ∧ n / 2 + k < 2 * (n / 2) by omega
      · dsimp only; omega
  rw [hbij, Finset.card_range]

/-- `firstHalf n` and `secondHalf n` are disjoint. -/
theorem disjoint_firstHalf_secondHalf (n : ℕ) : Disjoint (firstHalf n) (secondHalf n) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  have h1 := (Finset.mem_filter.1 hi1).2
  have h2 := (Finset.mem_filter.1 hi2).2
  omega

/-- Pure `d`-element subsets contained in `secondHalf n`. -/
def pureSets (n d : ℕ) : Finset (Finset (Fin n)) :=
  (secondHalf n).powersetCard d

/-- First-half `d`-element subsets contained in `firstHalf n`. -/
def firstSets (n d : ℕ) : Finset (Finset (Fin n)) :=
  (firstHalf n).powersetCard d

/-- Cardinality of `pureSets n d` is `Nat.choose (n / 2) d`. -/
theorem card_pureSets (n d : ℕ) : #(pureSets n d) = Nat.choose (n / 2) d := by
  rw [pureSets, Finset.card_powersetCard, card_secondHalf]

/-- Cardinality of `firstSets n d` is `Nat.choose (n / 2) d`. -/
theorem card_firstSets (n d : ℕ) : #(firstSets n d) = Nat.choose (n / 2) d := by
  rw [firstSets, Finset.card_powersetCard, card_firstHalf]

/-- Elementary lower bound on `Nat.choose k d`: for `k ≥ 2 * d`,
`(k / 2 : ℝ)^d / d! ≤ Nat.choose k d`. -/
theorem choose_ge_div_factorial {k d : ℕ} (hk : 2 * d ≤ k) :
    ((k : ℝ) / 2) ^ d / (Nat.factorial d : ℝ) ≤ (Nat.choose k d : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos d))]
  have hmul : Nat.choose k d * Nat.factorial d = Nat.descFactorial k d := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  have hdesc : (k - d) ^ d ≤ Nat.descFactorial k d := by
    clear hmul hk
    induction d with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, pow_succ]
      have h1 : (k - (m + 1)) ^ m ≤ (k - m) ^ m := Nat.pow_le_pow_left (by omega) m
      have h2 : k - (m + 1) ≤ k - m := by omega
      calc (k - (m + 1)) ^ m * (k - (m + 1))
          ≤ (k - m) ^ m * (k - m) := Nat.mul_le_mul h1 h2
        _ ≤ Nat.descFactorial k m * (k - m) := Nat.mul_le_mul_right _ ih
        _ = (k - m) * Nat.descFactorial k m := Nat.mul_comm _ _
  have hcast : ((k - d : ℕ) : ℝ) ^ d ≤ (Nat.choose k d : ℝ) * (Nat.factorial d : ℝ) := by
    exact_mod_cast (hdesc.trans_eq hmul.symm)
  have hkd : (k : ℝ) / 2 ≤ ((k - d : ℕ) : ℝ) := by
    have hd_le : d ≤ k := by omega
    rw [Nat.cast_sub hd_le]
    have : (2 * (d : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact (pow_le_pow_left₀ (by positivity) hkd d).trans hcast

/-- Elementary upper bound on `Nat.choose n d`: `Nat.choose n d ≤ n^d / d!`. -/
theorem choose_le_pow_div_factorial (n d : ℕ) :
    (Nat.choose n d : ℝ) ≤ (n : ℝ) ^ d / (Nat.factorial d : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos d))]
  have hmul : Nat.choose n d * Nat.factorial d = Nat.descFactorial n d := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  have hle : Nat.descFactorial n d ≤ n ^ d := Nat.descFactorial_le_pow n d
  exact_mod_cast (hmul.trans_le hle)

/-- **Lemma 4.6** (`paper.md:651`): for `d ≥ 1`, there exists `γ > 0` depending only on `d`
such that for all `n ≥ 4 * d`, for independent uniform `σ, τ : degSets n d → Bool` and
`c = homPoly σ * homPoly τ`, the fraction of pairs `(σ, τ)` failing either
(1) `|ĉ(∅)| ≤ (1 / 4) * C^{-d} * C(⌊n/2⌋, d)` or
(2) `Var[c] ≥ (1 / 12) * C(⌊n/2⌋, d)^2`
is at most `3 * exp(-γ * n^d)`. -/
theorem lemma_4_6 {d : ℕ} (hd : 1 ≤ d) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 4 * d ≤ n →
      let M : ℝ := (Nat.choose (n / 2) d : ℝ)
      (dens ({p : (degSets n d → Bool) × (degSets n d → Bool) |
        ¬ (|fourierCoeff (fun x ↦ homPoly p.1 x * homPoly p.2 x) ∅| ≤
            (1 / 4 : ℝ) * constC⁻¹ ^ d * M ∧
          (1 / 12 : ℝ) * M ^ 2 ≤
            variance (fun x ↦ homPoly p.1 x * homPoly p.2 x))} :
          Finset ((degSets n d → Bool) × (degSets n d → Bool))) : ℝ) ≤
        3 * Real.exp (-(γ * (n : ℝ) ^ d)) := by
  classical
  -- Choose `γ = min (constC⁻¹ ^ (2 * d) / (32 * 8^(2*d) * d!)) (1 / (8 * 8^d * d!))`.
  let γ1 : ℝ := constC⁻¹ ^ (2 * d) / (32 * (8 : ℝ) ^ (2 * d) * (Nat.factorial d : ℝ))
  let γ2 : ℝ := 1 / (8 * (8 : ℝ) ^ d * (Nat.factorial d : ℝ))
  let γ : ℝ := min γ1 γ2
  have hγ_pos : 0 < γ := by
    have h1 : 0 < γ1 := by positivity [one_lt_constC, Nat.factorial_pos d]
    have h2 : 0 < γ2 := by positivity [Nat.factorial_pos d]
    exact lt_min h1 h2
  refine ⟨γ, hγ_pos, fun n hn ↦ ?_⟩
  intro M
  have hM_lb : ((n : ℝ) / 8) ^ d / (Nat.factorial d : ℝ) ≤ M := by
    have h2d : 2 * d ≤ n / 2 := by omega
    have h1 := choose_ge_div_factorial h2d
    have hn_half : (n : ℝ) / 8 ≤ ((n / 2 : ℕ) : ℝ) / 2 := by
      have hdiv : n ≤ 2 * (n / 2) + 1 := by omega
      have h4 : 4 ≤ n := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
      have h4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
      linarith
    calc ((n : ℝ) / 8) ^ d / (Nat.factorial d : ℝ)
        ≤ (((n / 2 : ℕ) : ℝ) / 2) ^ d / (Nat.factorial d : ℝ) := by gcongr
      _ ≤ M := h1
  have hM_pos : 0 < M := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact lt_of_lt_of_le (by positivity [Nat.factorial_pos d]) hM_lb
  -- Split failure into Event 1 (large bias) and Event 2 (small variance).
  let Bad1 : Finset ((degSets n d → Bool) × (degSets n d → Bool)) :=
    Finset.univ.filter fun p ↦
      (1 / 4 : ℝ) * constC⁻¹ ^ d * M < |fourierCoeff (fun x ↦ homPoly p.1 x * homPoly p.2 x) ∅|
  let Bad2 : Finset ((degSets n d → Bool) × (degSets n d → Bool)) :=
    Finset.univ.filter fun p ↦
      variance (fun x ↦ homPoly p.1 x * homPoly p.2 x) < (1 / 12 : ℝ) * M ^ 2
  have hsub_union : (Finset.univ.filter fun p : (degSets n d → Bool) × (degSets n d → Bool) ↦
        ¬ (|fourierCoeff (fun x ↦ homPoly p.1 x * homPoly p.2 x) ∅| ≤
            (1 / 4 : ℝ) * constC⁻¹ ^ d * M ∧
          (1 / 12 : ℝ) * M ^ 2 ≤
            variance (fun x ↦ homPoly p.1 x * homPoly p.2 x))) ⊆ Bad1 ∪ Bad2 := by
    intro p hp
    have hnot := (Finset.mem_filter.1 hp).2
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ p, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ p, h2⟩)
  -- Step 1: Bound `dens Bad1 ≤ 2 * exp(-γ1 * n^d)`.
  have hBad1 : (dens Bad1 : ℝ) ≤ 2 * Real.exp (-(γ1 * (n : ℝ) ^ d)) := by
    let t : ℝ := (1 / 4 : ℝ) * constC⁻¹ ^ d * M
    have ht_nn : 0 ≤ t := by positivity [one_lt_constC]
    rw [← Fintype.expect_boole_mem, Fintype.expect_prod_type]
    have hrow : ∀ σ : degSets n d → Bool,
        (𝔼 τ : degSets n d → Bool, if (σ, τ) ∈ Bad1 then (1 : ℝ) else 0) ≤
          2 * Real.exp (-(t ^ 2 / (2 * (Nat.choose n d : ℝ)))) := by
      intro σ
      have hcard_deg : Fintype.card (degSets n d) = Nat.choose n d := by
        rw [Fintype.card_coe, degSets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      -- Reindex `τ` via `u S = σ S ^^ τ S`.
      let e : (degSets n d → Bool) ≃ (degSets n d → Bool) :=
        { toFun := fun τ S ↦ σ S ^^ τ S
          invFun := fun u S ↦ σ S ^^ u S
          left_inv := fun τ ↦ funext fun S ↦ by dsimp only; cases σ S <;> cases τ S <;> rfl
          right_inv := fun u ↦ funext fun S ↦ by dsimp only; cases σ S <;> cases u S <;> rfl }
      have hrew : (𝔼 τ : degSets n d → Bool, if (σ, τ) ∈ Bad1 then (1 : ℝ) else 0) =
          𝔼 u : degSets n d →
            Bool, if t < |∑ S : degSets n d, signVal (u S)| then (1 : ℝ) else 0 := by
        refine Fintype.expect_equiv e _ _ fun τ ↦ ?_
        simp only [Bad1, Finset.mem_filter, Finset.mem_univ, true_and,
          fourierCoeff_homPoly_mul_empty, e, Equiv.coe_fn_mk]
        have hsum : ∑ S : degSets n d, signVal (σ S) * signVal (τ S) =
            ∑ S : degSets n d, signVal (σ S ^^ τ S) :=
          Finset.sum_congr rfl fun S _ ↦ (signVal_xor (σ S) (τ S)).symm
        rw [hsum]
      rw [hrew, Fintype.expect_boole]
      have hhoeff := card_filter_le_abs_sum_mul_signVal_le (ι := degSets n d)
        (fun _ ↦ (1 : ℝ)) ht_nn
      have hsum1 : ∑ _S : degSets n d, (1 : ℝ) ^ 2 = (Nat.choose n d : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_deg, nsmul_eq_mul, one_pow, mul_one]
      have h1mul : ∀ u : degSets n d → Bool,
          ∑ S : degSets n d, (1 : ℝ) * signVal (u S) = ∑ S : degSets n d, signVal (u S) :=
        fun u ↦ Finset.sum_congr rfl fun _ _ ↦ one_mul _
      simp_rw [hsum1, h1mul] at hhoeff
      have hsub : (Finset.univ.filter fun u : degSets n d → Bool ↦
            t < |∑ S : degSets n d, signVal (u S)|) ⊆
          Finset.univ.filter fun u : degSets n d → Bool ↦
            t ≤ |∑ S : degSets n d, signVal (u S)| := by
        intro u hu
        exact Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.le⟩
      have hcard_le : (#(Finset.univ.filter fun u : degSets n d → Bool ↦
            t < |∑ S : degSets n d, signVal (u S)|) : ℝ) ≤
          2 * 2 ^ Fintype.card (degSets n d) * Real.exp (-(t ^ 2 / (2 * (Nat.choose n d : ℝ)))) :=
        (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hhoeff
      simp only [dens, NNRat.cast_div, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [div_le_iff₀ (by positivity)]
      refine hcard_le.trans_eq ?_
      push_cast
      rw [mul_right_comm]
    have havg : (𝔼 σ : degSets n d → Bool, 𝔼 τ : degSets n d → Bool,
          if (σ, τ) ∈ Bad1 then (1 : ℝ) else 0) ≤
        2 * Real.exp (-(t ^ 2 / (2 * (Nat.choose n d : ℝ)))) := by
      calc (𝔼 σ : degSets n d → Bool, 𝔼 τ : degSets n d → Bool,
              if (σ, τ) ∈ Bad1 then (1 : ℝ) else 0)
          ≤ 𝔼 _σ : degSets n d → Bool, (2 * Real.exp (-(t ^ 2 / (2 * (Nat.choose n d : ℝ))))) :=
            expect_le_expect fun σ _ ↦ hrow σ
        _ = 2 * Real.exp (-(t ^ 2 / (2 * (Nat.choose n d : ℝ)))) := Fintype.expect_const _
    refine havg.trans ?_
    gcongr
    -- Show `γ1 * n^d ≤ t^2 / (2 * choose n d)`.
    have hN_pos : (0 : ℝ) < (Nat.choose n d : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hN_ub := choose_le_pow_div_factorial n d
    have hM2 : (((n : ℝ) / 8) ^ d / (Nat.factorial d : ℝ)) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (by positivity [Nat.factorial_pos d]) hM_lb 2
    have ht2 : t ^ 2 = (1 / 16 : ℝ) * constC⁻¹ ^ (2 * d) * M ^ 2 := by
      dsimp [t]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm d 2]; norm_num
    rw [ht2, le_div_iff₀ (by positivity)]
    have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos d)
    have h8pow : (((n : ℝ) / 8) ^ d) ^ 2 = (n : ℝ) ^ d * (n : ℝ) ^ d / (8 : ℝ) ^ (2 * d) := by
      rw [div_pow, div_pow, ← pow_mul, mul_comm d 2, sq, pow_mul]; ring
    have hstep1 : γ1 * (n : ℝ) ^ d * (2 * (Nat.choose n d : ℝ)) ≤
        γ1 * (n : ℝ) ^ d * (2 * ((n : ℝ) ^ d / (Nat.factorial d : ℝ))) := by
      have hγ1_pos : 0 < γ1 := by positivity [one_lt_constC, Nat.factorial_pos d]
      gcongr
    have hstep2 : γ1 * (n : ℝ) ^ d * (2 * ((n : ℝ) ^ d / (Nat.factorial d : ℝ))) =
        (1 / 16 : ℝ) * constC⁻¹ ^ (2 * d) * (((n : ℝ) / 8) ^ d / (Nat.factorial d : ℝ)) ^ 2 := by
      dsimp [γ1]
      rw [div_pow, h8pow]
      field_simp
      ring
    have hstep3 : (1 / 16 : ℝ) * constC⁻¹ ^ (2 * d) *
          (((n : ℝ) / 8) ^ d / (Nat.factorial d : ℝ)) ^ 2 ≤
        (1 / 16 : ℝ) * constC⁻¹ ^ (2 * d) * M ^ 2 := by
      have : 0 ≤ (1 / 16 : ℝ) * constC⁻¹ ^ (2 * d) := by positivity [one_lt_constC]
      gcongr
    linarith
  -- Step 2: Bound `dens Bad2 ≤ exp(-γ2 * n^d)`.
  have hBad2 : (dens Bad2 : ℝ) ≤ Real.exp (-(γ2 * (n : ℝ) ^ d)) := by
    -- Split `degSets n d` into pure sets (`pureSets n d`) and non-pure sets.
    have hpure_sub : pureSets n d ⊆ degSets n d := by
      intro U hU
      rw [pureSets, Finset.mem_powersetCard] at hU
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hU.2⟩
    have hfirst_sub : firstSets n d ⊆ degSets n d := by
      intro A hA
      rw [firstSets, Finset.mem_powersetCard] at hA
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hA.2⟩
    let isPure (S : degSets n d) : Prop := S.1 ∈ pureSets n d
    let PureIdx := {S : degSets n d // isPure S}
    let NonPureIdx := {S : degSets n d // ¬ isPure S}
    let splitEquiv : (degSets n d → Bool) ≃ ((PureIdx → Bool) × (NonPureIdx → Bool)) :=
      { toFun := fun τ ↦ (fun u ↦ τ u.1, fun v ↦ τ v.1)
        invFun := fun p S ↦ if h : isPure S then p.1 ⟨S, h⟩ else p.2 ⟨S, h⟩
        left_inv := fun τ ↦ funext fun S ↦ by by_cases h : isPure S <;> simp [h]
        right_inv := fun ⟨p1, p2⟩ ↦ Prod.ext
          (funext fun ⟨S, h⟩ ↦ by simp [h]) (funext fun ⟨S, h⟩ ↦ by simp [h]) }
    have hcard_pure : Fintype.card PureIdx = Nat.choose (n / 2) d := by
      rw [← card_pureSets, ← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun u : PureIdx ↦ (⟨u.1.1, u.2⟩ : pureSets n d))
        ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : pureSets n d ↦ x.1) h)),
         fun ⟨U, hU⟩ ↦ ⟨⟨⟨U, hpure_sub hU⟩, hU⟩, rfl⟩⟩
    -- For fixed `σ` and fixed non-pure coordinates `τ_np`, analyze the uniform draw `τ_p`.
    rw [← Fintype.expect_boole_mem, Fintype.expect_prod_type]
    have hrow : ∀ σ : degSets n d → Bool,
        (𝔼 τ : degSets n d → Bool, if (σ, τ) ∈ Bad2 then (1 : ℝ) else 0) ≤
          Real.exp (-(M / 8)) := by
      intro σ
      rw [← Fintype.expect_equiv splitEquiv.symm
          (fun p ↦ if (σ, splitEquiv.symm p) ∈ Bad2 then (1 : ℝ) else 0)
          (fun τ ↦ if (σ, τ) ∈ Bad2 then (1 : ℝ) else 0) (fun _ ↦ rfl),
        Fintype.expect_prod_type, expect_comm]
      have hinner : ∀ τnp : NonPureIdx → Bool,
          (𝔼 τp : PureIdx → Bool,
            if (σ, splitEquiv.symm (τp, τnp)) ∈ Bad2 then (1 : ℝ) else 0) ≤
          Real.exp (-(M / 8)) := by
        intro τnp
        -- For each `A ∈ firstSets n d` and `u : PureIdx`, isolate the `u`-term in `ĉ(A ∪ u.1.1)`.
        let coeffVal (A : firstSets n d) (u : PureIdx) (b : Bool) : ℝ :=
          let τ' : degSets n d → Bool := splitEquiv.symm (fun _ ↦ b, τnp)
          fourierCoeff (fun x ↦ homPoly σ x * homPoly τ' x) (A.1 ∪ u.1.1)
        -- Key property 1: `fourierCoeff c (A ∪ U)` depends ONLY on `τp u` (not other `τp u'`).
        have hcoeff_eq : ∀ (τp : PureIdx → Bool) (A : firstSets n d) (u : PureIdx),
            fourierCoeff (fun x ↦ homPoly σ x * homPoly (splitEquiv.symm (τp, τnp)) x)
              (A.1 ∪ u.1.1) = coeffVal A u (τp u) := by
          intro τp A u
          dsimp [coeffVal]
          rw [fourierCoeff_homPoly_mul, fourierCoeff_homPoly_mul]
          refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun R _ ↦ ?_
          by_cases hT : symmDiff S.1 R.1 = A.1 ∪ u.1.1
          · rw [ite_eq_left hT, ite_eq_left hT]
            congr 1
            -- Show that if `R` is pure, then `R = u.1`!
            by_cases hR : isPure R
            · have hRU : R = u.1 := by
                have hAsub : A.1 ⊆ firstHalf n := (Finset.mem_powersetCard.1 A.2).1
                have hUsub : u.1.1 ⊆ secondHalf n := (Finset.mem_powersetCard.1 u.2).1
                have hRsub : R.1 ⊆ secondHalf n := (Finset.mem_powersetCard.1 hR).1
                have hdisjAU : Disjoint A.1 u.1.1 :=
                  (disjoint_firstHalf_secondHalf n).mono hAsub hUsub
                have hcardT : #(A.1 ∪ u.1.1) = 2 * d := by
                  rw [Finset.card_union_of_disjoint hdisjAU,
                    (Finset.mem_powersetCard.1 A.2).2, (Finset.mem_powersetCard.1 u.2).2]
                  ring
                have hSR_disj : Disjoint S.1 R.1 := by
                  have hcardS : #S.1 = d := (Finset.mem_powersetCard.1 S.2).2
                  have hcardR : #R.1 = d := (Finset.mem_powersetCard.1 R.2).2
                  have hle : #(symmDiff S.1 R.1) + 2 * #(S.1 ∩ R.1) = #S.1 + #R.1 := by
                    have h1 := Finset.card_sdiff_add_card_inter S.1 R.1
                    have h2 := Finset.card_sdiff_add_card_inter R.1 S.1
                    have h3 : symmDiff S.1 R.1 = (S.1 \ R.1) ∪ (R.1 \ S.1) := rfl
                    have hdisj : Disjoint (S.1 \ R.1) (R.1 \ S.1) :=
                      Finset.disjoint_left.2 fun x hx1 hx2 ↦
                        (Finset.mem_sdiff.1 hx1).2 (Finset.mem_sdiff.1 hx2).1
                    rw [h3, Finset.card_union_of_disjoint hdisj]
                    rw [Finset.inter_comm] at h2
                    omega
                  rw [hT, hcardT, hcardS, hcardR] at hle
                  have h0 : #(S.1 ∩ R.1) = 0 := by omega
                  exact Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 h0)
                have hRsub_union : R.1 ⊆ A.1 ∪ u.1.1 := by
                  rw [← hT]
                  intro x hx
                  exact Finset.mem_symmDiff.2 (Or.inr ⟨hx, Finset.disjoint_right.1 hSR_disj hx⟩)
                have hRsubU : R.1 ⊆ u.1.1 := by
                  intro x hx
                  rcases Finset.mem_union.1 (hRsub_union hx) with hxA | hxU
                  · exact absurd (hRsub hx)
                      (Finset.disjoint_left.1 (disjoint_firstHalf_secondHalf n) (hAsub hxA))
                  · exact hxU
                have hEq : R.1 = u.1.1 := Finset.eq_of_subset_of_card_le hRsubU
                  (by rw [(Finset.mem_powersetCard.1 R.2).2, (Finset.mem_powersetCard.1 u.2).2])
                exact Subtype.ext hEq
              subst hRU
              simp [splitEquiv, hR]
            · simp [splitEquiv, hR]
          · rw [ite_eq_right hT, ite_eq_right hT]
        -- Key property 2: `coeffVal A u false ≠ coeffVal A u true` (they differ by `±2`).
        have hdiff_ne : ∀ (A : firstSets n d) (u : PureIdx),
            coeffVal A u false ≠ coeffVal A u true := by
          intro A u
          have hsub : coeffVal A u false - coeffVal A u true =
              2 * signVal (σ ⟨A.1, hfirst_sub A.2⟩) := by
            dsimp [coeffVal]
            rw [fourierCoeff_homPoly_mul, fourierCoeff_homPoly_mul, ← Finset.sum_sub_distrib]
            have hterm : ∀ S : degSets n d,
                (∑ R : degSets n d,
                    if symmDiff S.1 R.1 = A.1 ∪ u.1.1 then
                      signVal (σ S) * signVal (splitEquiv.symm (fun _ ↦ false, τnp) R) else 0) -
                (∑ R : degSets n d,
                    if symmDiff S.1 R.1 = A.1 ∪ u.1.1 then
                      signVal (σ S) * signVal (splitEquiv.symm (fun _ ↦ true, τnp) R) else 0) =
                if S.1 = A.1 then 2 * signVal (σ S) else 0 := by
              intro S
              rw [← Finset.sum_sub_distrib]
              have hinner_diff : ∀ R : degSets n d,
                  (if symmDiff S.1 R.1 = A.1 ∪ u.1.1 then
                      signVal (σ S) * signVal (splitEquiv.symm (fun _ ↦ false, τnp) R) else 0) -
                  (if symmDiff S.1 R.1 = A.1 ∪ u.1.1 then
                      signVal (σ S) * signVal (splitEquiv.symm (fun _ ↦ true, τnp) R) else 0) =
                  if symmDiff S.1 R.1 = A.1 ∪ u.1.1 ∧ isPure R then
                    2 * signVal (σ S) else 0 := by
                intro R
                by_cases hT : symmDiff S.1 R.1 = A.1 ∪ u.1.1
                · by_cases hR : isPure R
                  · simp [hT, hR, splitEquiv, signVal_false, signVal_true]; ring
                  · simp [hT, hR, splitEquiv]
                · simp [hT]
              simp_rw [hinner_diff]
              -- The only `R` with `isPure R` and `symmDiff S.1 R.1 = A.1 ∪ u.1.1` is `R = u.1`
              -- and ONLY when `S.1 = A.1`!
              have hAsub : A.1 ⊆ firstHalf n := (Finset.mem_powersetCard.1 A.2).1
              have hUsub : u.1.1 ⊆ secondHalf n := (Finset.mem_powersetCard.1 u.2).1
              have hdisjAU : Disjoint A.1 u.1.1 :=
                (disjoint_firstHalf_secondHalf n).mono hAsub hUsub
              by_cases hSA : S.1 = A.1
              · rw [ite_eq_left hSA]
                rw [Finset.sum_eq_single u.1]
                · have hsym : symmDiff S.1 u.1.1 = A.1 ∪ u.1.1 := by
                    rw [hSA, symmDiff_eq_sup_sdiff_inf,
                      Finset.disjoint_iff_inter_eq_empty.1 hdisjAU]
                    simp
                  simp [hsym, isPure, u.2]
                · intro R _ hne
                  have hnot : ¬ (symmDiff S.1 R.1 = A.1 ∪ u.1.1 ∧ isPure R) := by
                    rintro ⟨hT, hR⟩
                    have hRsub : R.1 ⊆ secondHalf n := (Finset.mem_powersetCard.1 hR).1
                    have hdisjAR : Disjoint A.1 R.1 :=
                      (disjoint_firstHalf_secondHalf n).mono hAsub hRsub
                    have hsym : symmDiff S.1 R.1 = A.1 ∪ R.1 := by
                      rw [hSA, symmDiff_eq_sup_sdiff_inf,
                        Finset.disjoint_iff_inter_eq_empty.1 hdisjAR]
                      simp
                    rw [hsym] at hT
                    have hEq : R.1 = u.1.1 := by
                      ext x
                      constructor
                      · intro hx
                        have hmem : x ∈ A.1 ∪ u.1.1 := hT ▸ Finset.mem_union_right _ hx
                        rcases Finset.mem_union.1 hmem with hxA | hxU
                        · exact absurd hxA (Finset.disjoint_right.1 hdisjAR hx)
                        · exact hxU
                      · intro hx
                        have hmem : x ∈ A.1 ∪ R.1 := hT.symm ▸ Finset.mem_union_right _ hx
                        rcases Finset.mem_union.1 hmem with hxA | hxR
                        · exact absurd hxA (Finset.disjoint_right.1 hdisjAU hx)
                        · exact hxR
                    exact hne (Subtype.ext hEq)
                  simp [hnot]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [ite_eq_right hSA]
                refine Finset.sum_eq_zero fun R _ ↦ ?_
                have hnot : ¬ (symmDiff S.1 R.1 = A.1 ∪ u.1.1 ∧ isPure R) := by
                  rintro ⟨hT, hR⟩
                  have hRsub : R.1 ⊆ secondHalf n := (Finset.mem_powersetCard.1 hR).1
                  have hAsubS : A.1 ⊆ S.1 := by
                    intro x hx
                    have hmem : x ∈ symmDiff S.1 R.1 := hT.symm ▸ Finset.mem_union_left _ hx
                    have hxnotR : x ∉ R.1 :=
                      fun hxR ↦ Finset.disjoint_left.1 (disjoint_firstHalf_secondHalf n)
                        (hAsub hx) (hRsub hxR)
                    rcases Finset.mem_symmDiff.1 hmem with ⟨hxS, _⟩ | ⟨hxR, _⟩
                    · exact hxS
                    · exact absurd hxR hxnotR
                  have hEq : S.1 = A.1 := (Finset.eq_of_subset_of_card_le hAsubS
                    (by rw [(Finset.mem_powersetCard.1 S.2).2,
                      (Finset.mem_powersetCard.1 A.2).2])).symm
                  exact hSA hEq
                simp [hnot]
            simp_rw [hterm]
            rw [Finset.sum_eq_single ⟨A.1, hfirst_sub A.2⟩]
            · simp
            · intro S _ hne
              have : S.1 ≠ A.1 := fun h ↦ hne (Subtype.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          intro heq
          rw [heq, sub_self] at hsub
          have hnz : signVal (σ ⟨A.1, hfirst_sub A.2⟩) ≠ 0 := by
            cases σ ⟨A.1, hfirst_sub A.2⟩ <;> simp [signVal_false, signVal_true]
          exact hnz (by linarith)
        -- Define pernicious outcome and observe at most one `b ∈ Bool` is pernicious for each `u`.
        let isPernicious (u : PureIdx) (b : Bool) : Prop :=
          (#(Finset.univ.filter fun A : firstSets n d ↦ coeffVal A u b ≠ 0) : ℝ) ≤ M / 3
        have hnot_both : ∀ u : PureIdx, ¬ (isPernicious u false ∧ isPernicious u true) := by
          intro u ⟨hf, ht⟩
          have hcover : (Finset.univ.filter fun A : firstSets n d ↦ coeffVal A u false ≠ 0) ∪
              (Finset.univ.filter fun A : firstSets n d ↦ coeffVal A u true ≠ 0) = Finset.univ := by
            ext A
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_contra hboth
            push Not at hboth
            exact hdiff_ne A u (hboth.1.trans hboth.2.symm)
          have hcard_sum : Fintype.card (firstSets n d) ≤
              #(Finset.univ.filter fun A : firstSets n d ↦ coeffVal A u false ≠ 0) +
              #(Finset.univ.filter fun A : firstSets n d ↦ coeffVal A u true ≠ 0) := by
            calc Fintype.card (firstSets n d)
                = #(Finset.univ : Finset (firstSets n d)) := Finset.card_univ.symm
              _ = #((Finset.univ.filter fun A : firstSets n d ↦ coeffVal A u false ≠ 0) ∪
                    (Finset.univ.filter fun A : firstSets n d ↦ coeffVal A u true ≠ 0)) :=
                  congrArg Finset.card hcover.symm
              _ ≤ _ := Finset.card_union_le _ _
          have hcard_f : (Fintype.card (firstSets n d) : ℝ) = M := by
            rw [Fintype.card_coe, card_firstSets]
          have hcast : M ≤ (#(Finset.univ.filter fun A : firstSets n d ↦
                coeffVal A u false ≠ 0) : ℝ) +
              (#(Finset.univ.filter fun A : firstSets n d ↦ coeffVal A u true ≠ 0) : ℝ) := by
            rw [← hcard_f]; exact_mod_cast hcard_sum
          linarith
        -- Choose `badBit u` such that `isPernicious u b → b = badBit u`.
        let badBit (u : PureIdx) : Bool := if isPernicious u true then true else false
        have hbadBit : ∀ u b, isPernicious u b → b = badBit u := by
          intro u b hb
          dsimp [badBit]
          cases b
          · rw [ite_eq_right fun ht ↦ hnot_both u ⟨hb, ht⟩]
          · rw [ite_eq_left hb]
        -- If fewer than `(3 / 4) * M` pure `u` have `τp u = badBit u`, then `Var[c] ≥ (1/12) M^2`.
        have hgood_var : ∀ τp : PureIdx → Bool,
            (#(Finset.univ.filter fun u : PureIdx ↦ τp u = badBit u) : ℝ) < (3 / 4 : ℝ) * M →
            (1 / 12 : ℝ) * M ^ 2 ≤
              variance (fun x ↦ homPoly σ x * homPoly (splitEquiv.symm (τp, τnp)) x) := by
          intro τp hfew
          let τ := splitEquiv.symm (τp, τnp)
          let GoodU : Finset PureIdx := Finset.univ.filter fun u : PureIdx ↦ τp u ≠ badBit u
          have hcard_goodU : M / 4 < (#GoodU : ℝ) := by
            have hadd : #(Finset.univ.filter fun u : PureIdx ↦ τp u = badBit u) + #GoodU =
                Fintype.card PureIdx := by
              rw [Finset.card_filter_add_card_filter_not (fun u : PureIdx ↦ τp u = badBit u),
                Finset.card_univ]
            have hcast : (#(Finset.univ.filter fun u : PureIdx ↦ τp u = badBit u) : ℝ) +
                (#GoodU : ℝ) = M := by
              dsimp [M]; rw [← hcard_pure]; exact_mod_cast hadd
            linarith
          -- Balanced sets `(A, u) ↦ A.1 ∪ u.1.1` map injectively into nonempty subsets of `Fin n`.
          let balMap : firstSets n d × PureIdx → Finset (Fin n) := fun q ↦ q.1.1 ∪ q.2.1.1
          have hbal_inj : Function.Injective balMap := by
            rintro ⟨A₁, u₁⟩ ⟨A₂, u₂⟩ hEq
            dsimp only [balMap] at hEq
            have hA1 : A₁.1 ⊆ firstHalf n := (Finset.mem_powersetCard.1 A₁.2).1
            have hA2 : A₂.1 ⊆ firstHalf n := (Finset.mem_powersetCard.1 A₂.2).1
            have hU1 : u₁.1.1 ⊆ secondHalf n := (Finset.mem_powersetCard.1 u₁.2).1
            have hU2 : u₂.1.1 ⊆ secondHalf n := (Finset.mem_powersetCard.1 u₂.2).1
            have hAeq : A₁.1 = A₂.1 := by
              ext x
              constructor
              · intro hx
                have hmem : x ∈ A₂.1 ∪ u₂.1.1 := hEq ▸ Finset.mem_union_left _ hx
                rcases Finset.mem_union.1 hmem with h | h
                · exact h
                · exact absurd (hU2 h)
                    (Finset.disjoint_left.1 (disjoint_firstHalf_secondHalf n) (hA1 hx))
              · intro hx
                have hmem : x ∈ A₁.1 ∪ u₁.1.1 := hEq.symm ▸ Finset.mem_union_left _ hx
                rcases Finset.mem_union.1 hmem with h | h
                · exact h
                · exact absurd (hU1 h)
                    (Finset.disjoint_left.1 (disjoint_firstHalf_secondHalf n) (hA2 hx))
            have hUeq : u₁.1.1 = u₂.1.1 := by
              ext x
              constructor
              · intro hx
                have hmem : x ∈ A₂.1 ∪ u₂.1.1 := hEq ▸ Finset.mem_union_right _ hx
                rcases Finset.mem_union.1 hmem with h | h
                · exact absurd (hU1 hx)
                    (Finset.disjoint_left.1 (disjoint_firstHalf_secondHalf n) (hA2 h))
                · exact h
              · intro hx
                have hmem : x ∈ A₁.1 ∪ u₁.1.1 := hEq.symm ▸ Finset.mem_union_right _ hx
                rcases Finset.mem_union.1 hmem with h | h
                · exact absurd (hU2 hx)
                    (Finset.disjoint_left.1 (disjoint_firstHalf_secondHalf n) (hA1 h))
                · exact h
            exact Prod.ext (Subtype.ext hAeq) (Subtype.ext (Subtype.ext hUeq))
          have hbal_ne : ∀ q : firstSets n d × PureIdx, balMap q ≠ ∅ := by
            intro ⟨A, u⟩ h0
            have hA0 : A.1 = ∅ := Finset.union_eq_empty.1 h0 |>.1
            have hcard : #A.1 = d := (Finset.mem_powersetCard.1 A.2).2
            rw [hA0, Finset.card_empty] at hcard
            omega
          -- Sum squared coefficients over balanced sets.
          rw [variance_eq_sum_fourierCoeff_sq]
          have hle_bal : ∑ q : firstSets n d × PureIdx,
                fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) (balMap q) ^ 2 ≤
              ∑ T with T ≠ ∅, fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) T ^ 2 := by
            rw [← Finset.sum_image (f := fun T ↦
              fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) T ^ 2)
              (g := balMap) fun a _ b _ h ↦ hbal_inj h]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT ↦ ?_) fun _ _ _ ↦ sq_nonneg _
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hT
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hbal_ne q⟩
          refine le_trans ?_ hle_bal
          rw [Fintype.sum_prod_type_right]
          have hper_u : ∀ u ∈ GoodU,
              M / 3 ≤ ∑ A : firstSets n d,
                fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) (A.1 ∪ u.1.1) ^ 2 := by
            intro u hu
            have hnotp : ¬ isPernicious u (τp u) := fun hp ↦
              (Finset.mem_filter.1 hu).2 (hbadBit u (τp u) hp)
            have hgt : M / 3 < (#(Finset.univ.filter fun A : firstSets n d ↦
                coeffVal A u (τp u) ≠ 0) : ℝ) := lt_of_not_ge hnotp
            refine hgt.le.trans ?_
            rw [← Finset.sum_boole]
            refine Finset.sum_le_sum fun A _ ↦ ?_
            rw [hcoeff_eq τp A u]
            by_cases h0 : coeffVal A u (τp u) ≠ 0
            · rw [ite_eq_left h0]
              obtain ⟨z, hz⟩ :=
                exists_int_fourierCoeff_homPoly_mul σ (splitEquiv.symm (fun _ ↦ τp u, τnp))
                (A.1 ∪ u.1.1)
              have hval : coeffVal A u (τp u) = z := hz
              rw [hval] at h0 ⊢
              have hz0 : z ≠ 0 := by exact_mod_cast h0
              have hz1 : (1 : ℤ) ≤ z ^ 2 := by nlinarith [abs_pos.2 hz0, sq_abs z]
              exact_mod_cast hz1
            · rw [ite_eq_right h0]; exact sq_nonneg _
          calc (1 / 12 : ℝ) * M ^ 2
              = (M / 4) * (M / 3) := by ring
            _ ≤ (#GoodU : ℝ) * (M / 3) := by gcongr
            _ = ∑ _u ∈ GoodU, (M / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ u ∈ GoodU, ∑ A : firstSets n d,
                  fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) (A.1 ∪ u.1.1) ^ 2 :=
                Finset.sum_le_sum hper_u
            _ ≤ ∑ u : PureIdx, ∑ A : firstSets n d,
                  fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) (A.1 ∪ u.1.1) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        -- Apply Hoeffding (`card_filter_le_card_filter_sub_half_le`) to `u ↦ τp u == badBit u`.
        let e2 : (PureIdx → Bool) ≃ (PureIdx → Bool) :=
          { toFun := fun τp u ↦ !(τp u ^^ badBit u)
            invFun := fun v u ↦ !(v u ^^ badBit u)
            left_inv := fun τp ↦ funext fun u ↦ by
              dsimp only; cases τp u <;> cases badBit u <;> rfl
            right_inv := fun v ↦ funext fun u ↦ by
              dsimp only; cases v u <;> cases badBit u <;> rfl }
        have hbad_le : (𝔼 τp : PureIdx → Bool,
              if (σ, splitEquiv.symm (τp, τnp)) ∈ Bad2 then (1 : ℝ) else 0) ≤
            𝔼 v : PureIdx → Bool,
              if M / 4 ≤ (#(Finset.univ.filter fun u : PureIdx ↦ v u = true) : ℝ) - M / 2
              then (1 : ℝ) else 0 := by
          rw [← Fintype.expect_equiv e2
            (fun τp ↦ if M / 4 ≤ (#(Finset.univ.filter fun u : PureIdx ↦ e2 τp u = true) : ℝ) -
                M / 2 then (1 : ℝ) else 0)
            (fun v ↦ if M / 4 ≤ (#(Finset.univ.filter fun u : PureIdx ↦ v u = true) : ℝ) -
                M / 2 then (1 : ℝ) else 0)
            (fun _ ↦ rfl)]
          refine expect_le_expect fun τp _ ↦ ?_
          by_cases hmem : (σ, splitEquiv.symm (τp, τnp)) ∈ Bad2
          · rw [ite_eq_left hmem]
            have hlt : variance (fun x ↦ homPoly σ x * homPoly (splitEquiv.symm (τp, τnp)) x) <
                (1 / 12 : ℝ) * M ^ 2 := (Finset.mem_filter.1 hmem).2
            have hge : (3 / 4 : ℝ) * M ≤
                (#(Finset.univ.filter fun u : PureIdx ↦ τp u = badBit u) : ℝ) := by
              by_contra hlt'
              exact not_le_of_gt hlt (hgood_var τp (lt_of_not_ge hlt'))
            have hfilt : (Finset.univ.filter fun u : PureIdx ↦ e2 τp u = true) =
                Finset.univ.filter fun u : PureIdx ↦ τp u = badBit u := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, e2, Equiv.coe_fn_mk]
              cases τp u <;> cases badBit u <;> decide
            rw [hfilt, ite_eq_left (by linarith)]
          · rw [ite_eq_right hmem]; split_ifs <;> norm_num
        refine hbad_le.trans ?_
        rw [Fintype.expect_boole]
        have hhoeff := card_filter_le_card_filter_sub_half_le (ι := PureIdx) Finset.univ true
          (t := M / 4) (by positivity)
        have hcard_u : (#(Finset.univ : Finset PureIdx) : ℝ) = M := by
          rw [Finset.card_univ, hcard_pure]
        simp only [hcard_u] at hhoeff
        have hexp_eq : 2 * (M / 4) ^ 2 / M = M / 8 := by field_simp; ring
        rw [hexp_eq] at hhoeff
        simp only [dens, NNRat.cast_div, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [div_le_iff₀ (by positivity)]
        refine hhoeff.trans_eq ?_
        push_cast
        rw [mul_comm]
      calc (𝔼 τnp : NonPureIdx → Bool, 𝔼 τp : PureIdx → Bool,
              if (σ, splitEquiv.symm (τp, τnp)) ∈ Bad2 then (1 : ℝ) else 0)
          ≤ 𝔼 _τnp : NonPureIdx → Bool, Real.exp (-(M / 8)) :=
            expect_le_expect fun τnp _ ↦ hinner τnp
        _ = Real.exp (-(M / 8)) := Fintype.expect_const _
    have havg : (𝔼 σ : degSets n d → Bool, 𝔼 τ : degSets n d → Bool,
          if (σ, τ) ∈ Bad2 then (1 : ℝ) else 0) ≤ Real.exp (-(M / 8)) := by
      calc _ ≤ 𝔼 _σ : degSets n d → Bool, Real.exp (-(M / 8)) :=
            expect_le_expect fun σ _ ↦ hrow σ
        _ = Real.exp (-(M / 8)) := Fintype.expect_const _
    refine havg.trans ?_
    gcongr
    have hstep : γ2 * (n : ℝ) ^ d = ((n : ℝ) / 8) ^ d / (Nat.factorial d : ℝ) / 8 := by
      dsimp [γ2]
      rw [div_pow]
      field_simp
    rw [hstep]
    exact div_le_div_of_nonneg_right hM_lb (by norm_num)
  -- Union bound of `Bad1` and `Bad2`.
  have hunion : (dens ({p : (degSets n d → Bool) × (degSets n d → Bool) |
        ¬ (|fourierCoeff (fun x ↦ homPoly p.1 x * homPoly p.2 x) ∅| ≤
            (1 / 4 : ℝ) * constC⁻¹ ^ d * M ∧
          (1 / 12 : ℝ) * M ^ 2 ≤
            variance (fun x ↦ homPoly p.1 x * homPoly p.2 x))} :
          Finset ((degSets n d → Bool) × (degSets n d → Bool))) : ℝ) ≤
      (dens Bad1 : ℝ) + (dens Bad2 : ℝ) := by
    have hcard := (Finset.card_le_card hsub_union).trans (Finset.card_union_le Bad1 Bad2)
    simp only [dens, NNRat.cast_div, NNRat.cast_natCast]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hcard
  have he1 : Real.exp (-(γ1 * (n : ℝ) ^ d)) ≤ Real.exp (-(γ * (n : ℝ) ^ d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
  have he2 : Real.exp (-(γ2 * (n : ℝ) ^ d)) ≤ Real.exp (-(γ * (n : ℝ) ^ d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
  linarith

/-- Pairwise distance from Lemma 4.6: if `c = homPoly σ * homPoly τ` satisfies conditions (1) and
(2) of Lemma 4.6 with `M > 0`, then
`ptfDist (signRound (homPoly σ)) (signRound (homPoly τ)) > C^{-d}`. -/
theorem ptfDist_homPoly_gt_of_good {n d : ℕ} {σ τ : degSets n d → Bool} {M : ℝ} (hM : 0 < M)
    (h1 : |fourierCoeff (fun x ↦ homPoly σ x * homPoly τ x) ∅| ≤ (1 / 4 : ℝ) * constC⁻¹ ^ d * M)
    (h2 : (1 / 12 : ℝ) * M ^ 2 ≤ variance (fun x ↦ homPoly σ x * homPoly τ x)) :
    constC⁻¹ ^ d < ptfDist (signRound (homPoly σ)) (signRound (homPoly τ)) := by
  classical
  let c : (Fin n → Bool) → ℝ := fun x ↦ homPoly σ x * homPoly τ x
  have hcdeg : c ∈ lowDegree ℝ (Fin n) (2 * d) := by
    have heq : c = homPoly σ * homPoly τ := rfl
    rw [heq, two_mul]
    exact mul_mem_lowDegree (homPoly_mem_lowDegree σ) (homPoly_mem_lowDegree τ)
  have hvar_pos : 0 < variance c := lt_of_lt_of_le (by positivity) h2
  let s : ℝ := √(variance c)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hvar_pos
  let e : (Fin n → Bool) → ℝ := fun x ↦ s⁻¹ * c x
  have hedeg : e ∈ lowDegree ℝ (Fin n) (2 * d) := Submodule.smul_mem _ s⁻¹ hcdeg
  have hvare : variance e = 1 := by
    dsimp [e]; rw [variance_const_mul, inv_pow, Real.sq_sqrt hvar_pos.le,
      inv_mul_cancel₀ hvar_pos.ne']
  have hbias_e : |fourierCoeff e ∅| < constC⁻¹ ^ d := by
    have he0 : fourierCoeff e ∅ = s⁻¹ * fourierCoeff c ∅ := fourierCoeff_const_mul s⁻¹ c ∅
    rw [he0, abs_mul, abs_of_pos (inv_pos.2 hs_pos)]
    have hs_lb : √(1 / 12 : ℝ) * M ≤ s := by
      have hsq : (1 / 12 : ℝ) * M ^ 2 = (√(1 / 12 : ℝ) * M) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq] at h2
      have hnn : 0 ≤ √(1 / 12 : ℝ) * M := by positivity
      calc √(1 / 12 : ℝ) * M = √((√(1 / 12 : ℝ) * M) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ √(variance c) := Real.sqrt_le_sqrt h2
    have hinv_le : s⁻¹ ≤ (√(1 / 12 : ℝ) * M)⁻¹ := inv_anti₀ (by positivity) hs_lb
    have hlt1 : (1 / 4 : ℝ) / √(1 / 12 : ℝ) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.2 (by norm_num))]
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    calc s⁻¹ * |fourierCoeff c ∅|
        ≤ (√(1 / 12 : ℝ) * M)⁻¹ * ((1 / 4 : ℝ) * constC⁻¹ ^ d * M) :=
          mul_le_mul hinv_le h1 (abs_nonneg _) (inv_nonneg.2 (by positivity))
      _ = ((1 / 4 : ℝ) / √(1 / 12 : ℝ)) * constC⁻¹ ^ d := by
          have hMne : M ≠ 0 := hM.ne'
          field_simp
      _ < 1 * constC⁻¹ ^ d := mul_lt_mul_of_pos_right hlt1 (by positivity [one_lt_constC])
      _ = constC⁻¹ ^ d := one_mul _
  -- Apply Theorem 2.3 to `q x = -e x + ê(∅)` (mean 0, `‖q‖_2 = 1`, degree `≤ 2 d`).
  let q : (Fin n → Bool) → ℝ := fun x ↦ -e x + fourierCoeff e ∅
  have hqdeg : q ∈ lowDegree ℝ (Fin n) (2 * d) :=
    Submodule.add_mem _ (Submodule.neg_mem _ hedeg) (const_mem_lowDegree _ _)
  have hqmean : 𝔼 x, q x = 0 := by
    have hEe : 𝔼 x, e x = fourierCoeff e ∅ := by
      simp [fourierCoeff, chi_empty]
    simp only [q, expect_add_distrib, expect_neg_distrib, Fintype.expect_const, hEe, neg_add_cancel]
  have hqnorm : lpNorm 2 q = 1 := by
    rw [lpNorm_two]
    have hsq : 𝔼 x, q x ^ 2 = variance e := by
      have hEe : 𝔼 x, e x = fourierCoeff e ∅ := by simp [fourierCoeff, chi_empty]
      rw [variance_eq_expect_sq_sub]
      refine expect_congr rfl fun x _ ↦ ?_
      dsimp [q]; rw [hEe]; ring
    rw [hsq, hvare, Real.sqrt_one]
  have hq0 : q ≠ 0 := by
    intro h0
    have : lpNorm 2 q = 0 := by rw [h0, lpNorm_two]; simp
    linarith
  have h23 := theorem_2_3 hqdeg hq0 hqmean
  rw [hqnorm, mul_one] at h23
  have hpow : constC0⁻¹ ^ (2 * d) = constC⁻¹ ^ d := by
    rw [constC_eq_sq, inv_pow, inv_pow, pow_mul]
  rw [hpow] at h23
  -- Whenever `C^{-d} < q x`, we have `e x < 0`, so `homPoly σ x` and `homPoly τ x` have opposite
  -- signs.
  have hsub : (Finset.univ.filter fun x : Fin n → Bool ↦ constC⁻¹ ^ d < q x) ⊆
      Finset.univ.filter fun x : Fin n → Bool ↦
        signRound (homPoly σ) x ≠ signRound (homPoly τ) x := by
    intro x hx
    have hqx : constC⁻¹ ^ d < -e x + fourierCoeff e ∅ := (Finset.mem_filter.1 hx).2
    have hex_neg : e x < 0 := by linarith [le_abs_self (fourierCoeff e ∅)]
    have hcx_neg : homPoly σ x * homPoly τ x < 0 := by
      dsimp [e, c] at hex_neg
      have := mul_neg_iff.1 hex_neg
      rcases this with ⟨_, hneg⟩ | ⟨hneg, _⟩
      · exact hneg
      · linarith [inv_pos.2 hs_pos]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
    simp only [signRound_apply]
    rcases mul_neg_iff.1 hcx_neg with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · simp [not_lt.2 hpos.le, hneg]
    · simp [hneg, not_lt.2 hpos.le]
  rw [ptfDist_eq_dens]
  have hmono : (dens ({x : Fin n → Bool | constC⁻¹ ^ d < q x} : Finset (Fin n → Bool)) : ℝ) ≤
      (dens ({x : Fin n → Bool | signRound (homPoly σ) x ≠ signRound (homPoly τ) x} :
        Finset (Fin n → Bool)) : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  exact lt_of_lt_of_le h23 hmono

/-- **Theorem 4.5** (`paper.md:623`): for every `d ≥ 1`, there exist `α > 0` and `N₀` (depending
only on `d`) such that for all `n ≥ N₀`, there is a family `f : Fin M → (Fin n → Bool) → Bool`
of `M ≥ 2 ^ ⌊α * n^d⌋` degree-`d` PTFs such that every distinct pair `i ≠ j` satisfies
`ptfDist (f i) (f j) > C^{-d}` (and in particular `≥ C^{-d}`). -/
theorem theorem_4_5 {d : ℕ} (hd : 1 ≤ d) :
    ∃ α : ℝ, 0 < α ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (M : ℕ) (f : Fin M → (Fin n → Bool) → Bool),
        (2 : ℝ) ^ (α * (n : ℝ) ^ d) ≤ (M : ℝ) ∧
        (∀ i : Fin M, IsPTF d (f i)) ∧
        (∀ i j : Fin M, i ≠ j → constC⁻¹ ^ d < ptfDist (f i) (f j)) := by
  classical
  obtain ⟨γ, hγ_pos, h46⟩ := lemma_4_6 hd
  let α : ℝ := γ / (4 * Real.log 2)
  have hα_pos : 0 < α := div_pos hγ_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  -- Choose `N₀ ≥ 4 * d` large enough so that `3 * exp(-γ * n^d) * (2^(α * n^d) + 1)^2 < 1`
  -- and `1 ≤ 2^(α * n^d)`.
  obtain ⟨K, hK⟩ := exists_nat_gt (12 / γ)
  let N₀ : ℕ := max (4 * d) (max K 2)
  refine ⟨α, hα_pos, N₀, fun n hn ↦ ?_⟩
  have hn4d : 4 * d ≤ n := le_trans (le_max_left _ _) hn
  have hnK : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ (α * (n : ℝ) ^ d))
  have hM_ge : (2 : ℝ) ^ (α * (n : ℝ) ^ d) ≤ (M : ℝ) := Nat.le_ceil _
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (α * (n : ℝ) ^ d) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hM_le : (M : ℝ) ≤ 2 * (2 : ℝ) ^ (α * (n : ℝ) ^ d) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (α * (n : ℝ) ^ d))
    linarith
  -- Pairwise bad probability `p_fail ≤ 3 * exp(-γ * n^d)`.
  let BadPair : Finset ((degSets n d → Bool) × (degSets n d → Bool)) :=
    Finset.univ.filter fun p ↦ ptfDist (signRound (homPoly p.1)) (signRound (homPoly p.2)) ≤
      constC⁻¹ ^ d
  have hp_fail : (dens BadPair : ℝ) ≤ 3 * Real.exp (-(γ * (n : ℝ) ^ d)) := by
    have h46n := h46 n hn4d
    have hM_pos : (0 : ℝ) < (Nat.choose (n / 2) d : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hsub : BadPair ⊆ Finset.univ.filter fun p : (degSets n d → Bool) × (degSets n d → Bool) ↦
        ¬ (|fourierCoeff (fun x ↦ homPoly p.1 x * homPoly p.2 x) ∅| ≤
            (1 / 4 : ℝ) * constC⁻¹ ^ d * (Nat.choose (n / 2) d : ℝ) ∧
          (1 / 12 : ℝ) * (Nat.choose (n / 2) d : ℝ) ^ 2 ≤
            variance (fun x ↦ homPoly p.1 x * homPoly p.2 x)) := by
      intro p hp
      refine Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩
      rintro ⟨h1, h2⟩
      exact not_lt_of_ge (Finset.mem_filter.1 hp).2 (ptfDist_homPoly_gt_of_good hM_pos h1 h2)
    have hmono : (dens BadPair : ℝ) ≤
        (dens ({p : (degSets n d → Bool) × (degSets n d → Bool) |
          ¬ (|fourierCoeff (fun x ↦ homPoly p.1 x * homPoly p.2 x) ∅| ≤
              (1 / 4 : ℝ) * constC⁻¹ ^ d * (Nat.choose (n / 2) d : ℝ) ∧
            (1 / 12 : ℝ) * (Nat.choose (n / 2) d : ℝ) ^ 2 ≤
              variance (fun x ↦ homPoly p.1 x * homPoly p.2 x))} :
          Finset ((degSets n d → Bool) × (degSets n d → Bool))) : ℝ) := by
      exact_mod_cast dens_le_dens hsub
    exact hmono.trans h46n
  -- Union bound over all unordered pairs `i < j` in `Fin M → (degSets n d → Bool)`.
  let Pairs : Finset (Fin M × Fin M) := Finset.univ.filter fun q : Fin M × Fin M ↦ q.1 < q.2
  have hcard_pairs : (#Pairs : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
    -- Pair each `(i, j)` with `i < j` against `(j, i)` with `j < i`; disjoint inside `Fin M × Fin
    -- M`.
    let SwapPairs : Finset (Fin M × Fin M) := Finset.univ.filter fun q : Fin M × Fin M ↦ q.2 < q.1
    have hdisj : Disjoint Pairs SwapPairs := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have hlt1 := (Finset.mem_filter.1 h1).2
      have hlt2 := (Finset.mem_filter.1 h2).2
      exact lt_asymm hlt1 hlt2
    have hcard_eq : #Pairs = #SwapPairs := by
      refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) (fun q hq ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (fun q hq ↦ ?_)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩
      · exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩, rfl⟩
    have hle : #Pairs + #SwapPairs ≤ M * M := by
      calc #Pairs + #SwapPairs = #(Pairs ∪ SwapPairs) := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ #(Finset.univ : Finset (Fin M × Fin M)) := Finset.card_le_card (Finset.subset_univ _)
        _ = M * M := by simp
    have hcast : 2 * (#Pairs : ℝ) ≤ (M : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast (by omega : 2 * #Pairs ≤ M * M)
    linarith
  -- For each pair `q ∈ Pairs`, the marginal distribution of `(a q.1, a q.2)` is uniform.
  have hmarg : ∀ q ∈ Pairs,
      (dens ({a : Fin M → (degSets n d → Bool) | (a q.1, a q.2) ∈ BadPair} :
        Finset (Fin M → (degSets n d → Bool))) : ℝ) = (dens BadPair : ℝ) := by
    intro q hq
    have hne : q.1 ≠ q.2 := ne_of_lt (Finset.mem_filter.1 hq).2
    rw [← Fintype.expect_boole, ← Fintype.expect_boole_mem]
    have hpair := Fintype.expect_apply_pair (ι := Fin M) (α := degSets n d → Bool)
      (fun x y ↦ if (x, y) ∈ BadPair then (1 : ℝ) else 0) hne
    rw [hpair, Fintype.expect_prod_type]
  -- Show `(#Pairs : ℝ) * (dens BadPair : ℝ) < 1`.
  have hlt_one : (#Pairs : ℝ) * (dens BadPair : ℝ) < 1 := by
    have hprod_le : (#Pairs : ℝ) * (dens BadPair : ℝ) ≤
        6 * ((2 : ℝ) ^ (α * (n : ℝ) ^ d)) ^ 2 * Real.exp (-(γ * (n : ℝ) ^ d)) := by
      have hM2 : (M : ℝ) ^ 2 / 2 ≤ 2 * ((2 : ℝ) ^ (α * (n : ℝ) ^ d)) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
        rw [mul_pow] at hsq; linarith
      calc (#Pairs : ℝ) * (dens BadPair : ℝ)
          ≤ ((M : ℝ) ^ 2 / 2) * (3 * Real.exp (-(γ * (n : ℝ) ^ d))) :=
            mul_le_mul hcard_pairs hp_fail (NNRat.cast_nonneg _) (by positivity)
        _ ≤ (2 * ((2 : ℝ) ^ (α * (n : ℝ) ^ d)) ^ 2) * (3 * Real.exp (-(γ * (n : ℝ) ^ d))) :=
            mul_le_mul_of_nonneg_right hM2 (by positivity)
        _ = 6 * ((2 : ℝ) ^ (α * (n : ℝ) ^ d)) ^ 2 * Real.exp (-(γ * (n : ℝ) ^ d)) := by ring
    refine lt_of_le_of_lt hprod_le ?_
    -- Simplify `(2^(α n^d))^2 = exp(γ / 2 * n^d)`.
    have h2sq : ((2 : ℝ) ^ (α * (n : ℝ) ^ d)) ^ 2 = Real.exp (γ / 2 * (n : ℝ) ^ d) := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul]
      congr 1
      dsimp [α]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
      ring
    rw [h2sq, mul_assoc, ← Real.exp_add]
    have hexp_simpl : γ / 2 * (n : ℝ) ^ d + -(γ * (n : ℝ) ^ d) = -(γ / 2 * (n : ℝ) ^ d) := by ring
    rw [hexp_simpl]
    have hnd_ge : (n : ℝ) ≤ (n : ℝ) ^ d := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) hd
    have hbig : (6 : ℝ) < γ / 2 * (n : ℝ) ^ d := by
      have hK_le : (12 / γ) < (K : ℝ) := hK
      have hKn_r : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnK
      have h12 : 12 < γ * (n : ℝ) := by
        have := (div_lt_iff₀ hγ_pos).1 (hK_le.trans_le hKn_r); linarith
      nlinarith
    have h6_lt_exp : (6 : ℝ) < Real.exp (γ / 2 * (n : ℝ) ^ d) := by
      have := Real.add_one_le_exp (γ / 2 * (n : ℝ) ^ d)
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact h6_lt_exp
  -- Therefore some `a : Fin M → (degSets n d → Bool)` has NO bad pairs!
  let AnyBad : Finset (Fin M → (degSets n d → Bool)) :=
    Finset.univ.filter fun a ↦ ∃ q ∈ Pairs, (a q.1, a q.2) ∈ BadPair
  have hdens_lt : (dens AnyBad : ℝ) < 1 := by
    have hsub : AnyBad ⊆ Pairs.biUnion fun q ↦
        Finset.univ.filter fun a : Fin M → (degSets n d → Bool) ↦ (a q.1, a q.2) ∈ BadPair := by
      intro a ha
      obtain ⟨q, hq, hbad⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨Finset.mem_univ a, hbad⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hdens_le : (dens AnyBad : ℝ) ≤ ∑ q ∈ Pairs,
        (dens ({a : Fin M → (degSets n d → Bool) | (a q.1, a q.2) ∈ BadPair} :
          Finset (Fin M → (degSets n d → Bool))) : ℝ) := by
      simp only [dens, NNRat.cast_div, NNRat.cast_natCast]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hcard
    have hsum_eq : ∑ q ∈ Pairs, (dens ({a : Fin M → (degSets n d → Bool) |
          (a q.1, a q.2) ∈ BadPair} : Finset (Fin M → (degSets n d → Bool))) : ℝ) =
        (#Pairs : ℝ) * (dens BadPair : ℝ) := by
      rw [Finset.sum_congr rfl fun q hq ↦ hmarg q hq, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hex_good : ∃ a : Fin M → (degSets n d → Bool), a ∉ AnyBad := by
    by_contra hall
    push Not at hall
    have huniv : AnyBad = Finset.univ := by
      ext a; simp [hall a]
    rw [huniv, dens_univ, NNRat.cast_one] at hdens_lt
    exact lt_irrefl 1 hdens_lt
  obtain ⟨a, ha⟩ := hex_good
  refine ⟨M, fun i ↦ signRound (homPoly (a i)), hM_ge,
    fun i ↦ isPTF_signRound (homPoly_mem_lowDegree (a i)), fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · by_contra hle
    push Not at hle
    exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, (i, j),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩⟩)
  · rw [ptfDist_comm]
    by_contra hle
    push Not at hle
    exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, (j, i),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩⟩)

/-! ### Counting integer-weight PTFs and deriving Theorems 4.3 and 4.4 -/

/-- A function `w : T → ℤ` with `∑ S, (w S)^2 ≤ A` can be produced by `A` steps in
`Fin A → Option (T × Bool)` adding `±1` or `0` to one coordinate per step. -/
private theorem card_intWeight_le {ι : Type*} (T : Finset ι) (hT : 1 ≤ #T)
    (A : ℕ) :
    ∀ s : Finset (T → ℤ),
      (∀ w ∈ s, ∑ x : T, (w x) ^ 2 ≤ (A : ℤ)) →
      #s ≤ (3 * #T) ^ A := by
  classical
  intro s hs
  -- Map `Fin A → Option (T × Bool)` to `T → ℤ`.
  let evalStep : (Fin A → Option (T × Bool)) → (T → ℤ) := fun steps x ↦
    ∑ k : Fin A, match steps k with
      | none => 0
      | some (y, b) => if y = x then (if b then 1 else -1) else 0
  -- Every `w ∈ s` lies in the image of `evalStep`.
  have hsub : s ⊆ Finset.univ.image evalStep := by
    intro w hw
    have hsq : ∑ x : T, (w x) ^ 2 ≤ (A : ℤ) := hs w hw
    have habs_le_sq : ∀ z : ℤ, (z.natAbs : ℤ) ≤ z ^ 2 := fun z ↦ by
      rcases le_or_gt 0 z with hz | hz
      · have h1 : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
        rw [h1]; nlinarith
      · have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
        rw [h1]; nlinarith
    have hsum_abs : ∑ x : T, (w x).natAbs ≤ A := by
      have h1 : ((∑ x : T, (w x).natAbs : ℕ) : ℤ) ≤ (A : ℤ) := by
        rw [Nat.cast_sum]
        exact (Finset.sum_le_sum fun x _ ↦ habs_le_sq (w x)).trans hsq
      exact_mod_cast h1
    have hsum_toList : ∀ {β : Type} [AddCommMonoid β] (u : Finset T) (g : T → β),
        (u.toList.map g).sum = ∑ a ∈ u, g a := fun u g ↦ by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hsum_flatMap : ∀ (l : List T) (g : T → List ℤ),
        (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := fun l g ↦ by
      induction l with
      | nil => simp
      | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]
    -- Build a list of `T × Bool` of length `∑ x, (w x).natAbs ≤ A`.
    let pieces : List (T × Bool) :=
      (Finset.univ : Finset T).toList.flatMap fun x ↦
        List.replicate (w x).natAbs (x, decide (0 ≤ w x))
    have hlen : pieces.length = ∑ x : T, (w x).natAbs := by
      dsimp [pieces]
      rw [List.length_flatMap]
      simp only [List.length_replicate]
      exact hsum_toList Finset.univ fun x : T ↦ (w x).natAbs
    let steps : Fin A → Option (T × Bool) := fun k ↦ pieces[k.val]?
    refine Finset.mem_image.2 ⟨steps, Finset.mem_univ steps, ?_⟩
    funext x
    dsimp [evalStep, steps]
    -- Re-express `∑ k : Fin A` as a sum over `pieces` using `hlen ≤ A`.
    have hsum_pieces : ∀ (L : List (T × Bool)), L.length ≤ A →
        (∑ k : Fin A, match L[k.val]? with
          | none => (0 : ℤ)
          | some (y, b) => if y = x then (if b then 1 else -1) else 0) =
        (L.map fun p ↦ if p.1 = x then (if p.2 then (1 : ℤ) else -1) else 0).sum := by
      intro L hLA
      let f : Option (T × Bool) → ℤ := fun o ↦ match o with
        | none => 0
        | some (y, b) => if y = x then (if b then 1 else -1) else 0
      change ∑ k : Fin A, f L[k.val]? = (L.map (fun p ↦ f (some p))).sum
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ f L[i]?) A]
      -- Split `range A` into `i < L.length` and `L.length ≤ i`.
      have hsplit : ∑ i ∈ Finset.range A, f L[i]? = ∑ i ∈ Finset.range L.length, f L[i]? := by
        symm
        refine Finset.sum_subset (Finset.range_mono hLA) fun i _ hi2 ↦ ?_
        have hge : L.length ≤ i := Nat.le_of_not_lt fun h ↦ hi2 (Finset.mem_range.2 h)
        rw [List.getElem?_eq_none hge]
      rw [hsplit]
      rw [← Fin.sum_univ_eq_sum_range]
      have hget : ∀ i : Fin L.length, f L[i.val]? = f (some L[i.val]) := fun i ↦ by
        rw [List.getElem?_eq_getElem i.isLt]
      simp_rw [hget]
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    rw [hsum_pieces pieces (hlen.le.trans hsum_abs)]
    dsimp [pieces]
    rw [List.map_flatMap, hsum_flatMap]
    have hmap : ∀ y : T, ((List.replicate (w y).natAbs (y, decide (0 ≤ w y))).map
        fun p ↦ if p.1 = x then (if p.2 then (1 : ℤ) else -1) else 0).sum =
        if y = x then w y else 0 := by
      intro y
      rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      by_cases hyx : y = x
      · rw [ite_eq_left hyx, ite_eq_left hyx]
        by_cases hwy : 0 ≤ w y
        · simp [hwy, Int.natAbs_of_nonneg hwy]
        · simp [hwy, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hwy)]
      · simp [hyx]
    have hcomp : ((fun y : T ↦ ((List.replicate (w y).natAbs (y, decide (0 ≤ w y))).map
        fun p ↦ if p.1 = x then (if p.2 then (1 : ℤ) else -1) else 0).sum) =
        fun y : T ↦ if y = x then w y else 0) := funext hmap
    change ((Finset.univ : Finset T).toList.map (fun y : T ↦
      ((List.replicate (w y).natAbs (y, decide (0 ≤ w y))).map
        fun p ↦ if p.1 = x then (if p.2 then (1 : ℤ) else -1) else 0).sum)).sum = w x
    rw [hcomp, hsum_toList]
    simp
  calc #s ≤ #(Finset.univ.image evalStep) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (Fin A → Option (T × Bool))) := Finset.card_image_le
    _ = (2 * #T + 1) ^ A := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
          Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
        ring
    _ ≤ (3 * #T) ^ A := Nat.pow_le_pow_left (by omega) A

/-- Pigeonhole step shared by Theorems 4.3 and 4.4: if a family `f : Fin M → (Fin n → Bool) → Bool`
is pairwise at distance `> C^{-d}` and `(3 * #T) ^ A < M`, then some `f i` cannot be
`(C^{-d} / 2)`-approximated by any integer-coefficient polynomial supported on `T` of weight `≤ A`.
-/
private theorem exists_hard_ptf_of_packing {n d M A : ℕ}
    (T : Finset (Finset (Fin n))) (hT : 1 ≤ #T)
    (f : Fin M → (Fin n → Bool) → Bool)
    (hpack : ∀ i j : Fin M, i ≠ j → constC⁻¹ ^ d < ptfDist (f i) (f j))
    (hcount : (3 * #T) ^ A < M) :
    ∃ i : Fin M, ∀ q : (Fin n → Bool) → ℝ,
      HasIntCoeffs q →
      (∀ S ∉ T, fourierCoeff q S = 0) →
      ptfDist (f i) (signRound q) ≤ constC⁻¹ ^ d / 2 →
      (A : ℝ) < polyWeight q := by
  classical
  -- Let `Covered` be the set of `i : Fin M` that are `(C^{-d} / 2)`-approximated by some
  -- integer-weight polynomial on `T` of weight `≤ A`.
  let Box : Finset (T → ℤ) := Fintype.piFinset fun _ : T ↦ Finset.Icc (-(A : ℤ)) (A : ℤ)
  let W : Finset (T → ℤ) := Box.filter fun w : T → ℤ ↦ ∑ x : T, (w x) ^ 2 ≤ (A : ℤ)
  have hW_card : #W ≤ (3 * #T) ^ A :=
    card_intWeight_le T hT A W fun w hw ↦ (Finset.mem_filter.1 hw).2
  let polyOf (w : T → ℤ) : (Fin n → Bool) → ℝ := fun x ↦ ∑ S : T, (w S : ℝ) * chi ℝ S.1 x
  -- Each `w ∈ W` can `(C^{-d} / 2)`-approximate at most one `i : Fin M`.
  let Covered : Finset (Fin M) :=
    Finset.univ.filter fun i : Fin M ↦
      ∃ w ∈ W, ptfDist (f i) (signRound (polyOf w)) ≤ constC⁻¹ ^ d / 2
  have hcov_le : #Covered ≤ #W := by
    have hmap : ∀ i ∈ Covered, ∃ w ∈ W, ptfDist (f i) (signRound (polyOf w)) ≤ constC⁻¹ ^ d / 2 :=
      fun i hi ↦ (Finset.mem_filter.1 hi).2
    choose pick hpickW hpickDist using hmap
    refine Finset.card_le_card_of_injOn (fun i ↦ if h : i ∈ Covered then pick i h else fun _ ↦ 0)
      (fun i hi ↦ by
        dsimp only
        have hi' : i ∈ Covered := hi
        rw [dite_eq_left hi']
        exact hpickW i hi') ?_
    intro i hi j hj hEq
    dsimp only at hEq
    have hi' : i ∈ Covered := hi
    have hj' : j ∈ Covered := hj
    rw [dite_eq_left hi', dite_eq_left hj'] at hEq
    by_contra hij
    have htri := ptfDist_triangle (f i) (signRound (polyOf (pick i hi'))) (f j)
    have h1 := hpickDist i hi'
    have h2 : ptfDist (signRound (polyOf (pick i hi'))) (f j) ≤ constC⁻¹ ^ d / 2 := by
      rw [ptfDist_comm, hEq]
      exact hpickDist j hj'
    have hlt := hpack i j hij
    linarith
  have hltM : #Covered < M := lt_of_le_of_lt (hcov_le.trans hW_card) hcount
  have hex : ∃ i : Fin M, i ∉ Covered := by
    by_contra hall
    push Not at hall
    have huniv : Covered = Finset.univ := by ext i; simp [hall i]
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hltM
    exact lt_irrefl M hltM
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, fun q hint hsupp hdist ↦ ?_⟩
  by_contra hle
  push Not at hle
  -- Extract the integer coefficient vector `w : T → ℤ` of `q`.
  choose z hz using hint
  let w : T → ℤ := fun S ↦ z S.1
  have hq_eq' : q = polyOf w := by
    funext x
    rw [← sum_fourierCoeff_mul_chi q x]
    unfold polyOf
    have h1 : ∑ S : Finset (Fin n), fourierCoeff q S * chi ℝ S x =
        ∑ S ∈ T, fourierCoeff q S * chi ℝ S x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun S _ hST ↦ ?_
      rw [hsupp S hST, zero_mul]
    rw [h1, ← Finset.sum_coe_sort T (fun S ↦ fourierCoeff q S * chi ℝ S x)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hz S.1]
  have hwW : w ∈ W := by
    have hsum_real : (∑ S : T, ((w S : ℤ) : ℝ) ^ 2) ≤ (A : ℝ) := by
      have heq : ∑ S : T, ((w S : ℤ) : ℝ) ^ 2 = polyWeight q := by
        rw [polyWeight_eq_sum_fourierCoeff_sq]
        have h1 : ∑ S : Finset (Fin n), fourierCoeff q S ^ 2 = ∑ S ∈ T, fourierCoeff q S ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ T) fun S _ hST ↦ ?_
          rw [hsupp S hST, zero_pow two_ne_zero]
        rw [h1, ← Finset.sum_coe_sort T (fun S ↦ fourierCoeff q S ^ 2)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [hz S.1]
      rw [heq]; exact hle
    have hsum_int : ∑ S : T, (w S) ^ 2 ≤ (A : ℤ) := by exact_mod_cast hsum_real
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun S ↦ Finset.mem_Icc.2 ?_, hsum_int⟩
    have hsq_le : (w S) ^ 2 ≤ (A : ℤ) :=
      (Finset.single_le_sum (f := fun x : T ↦ (w x) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ S)).trans hsum_int
    have hA_nn : (0 : ℤ) ≤ (A : ℤ) := Int.natCast_nonneg A
    rcases lt_trichotomy (w S) 0 with hlt | heq | hgt
    · have : w S ≤ -1 := by omega
      constructor <;> nlinarith
    · rw [heq]; exact ⟨by linarith, hA_nn⟩
    · have : 1 ≤ w S := by omega
      constructor <;> nlinarith
  exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, w, hwW, hq_eq' ▸ hdist⟩)

/-- **Theorem 4.3** (`paper.md:616`): for every `d ≥ 1` and every degree bound function
`K : ℕ → ℕ` (with `K d ≥ 1`), there exist `c > 0` and `N₀` depending only on `d` and `K d` such
that for all `n ≥ N₀`, there is a degree-`d` PTF `f : (Fin n → Bool) → Bool` such that every
degree-`K d` integer-coefficient polynomial `q` with `ptfDist f (signRound q) ≤ C^{-d} / 2` has
weight `polyWeight q ≥ c * n^d / log n`. -/
theorem theorem_4_3 {d : ℕ} (hd : 1 ≤ d) (K : ℕ → ℕ) (hK : 1 ≤ K d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ f : (Fin n → Bool) → Bool,
        IsPTF d f ∧
        ∀ q : (Fin n → Bool) → ℝ,
          q ∈ lowDegree ℝ (Fin n) (K d) →
          HasIntCoeffs q →
          ptfDist f (signRound q) ≤ constC⁻¹ ^ d / 2 →
          c * (n : ℝ) ^ d / Real.log (n : ℝ) ≤ polyWeight q := by
  classical
  obtain ⟨α, hα_pos, N₁, h45⟩ := theorem_4_5 hd
  let c : ℝ := α * Real.log 2 / (8 * (K d : ℝ))
  have hc_pos : 0 < c := by
    have hKpos : (0 : ℝ) < (K d : ℝ) := Nat.cast_pos.2 (by omega)
    exact div_pos (mul_pos hα_pos (Real.log_pos (by norm_num))) (by positivity)
  let N₀ : ℕ := max N₁ 16
  refine ⟨c, hc_pos, N₀, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨M, f, hM_ge, hfPTF, hpack⟩ := h45 n hn1
  let T : Finset (Finset (Fin n)) := Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ K d
  have hT_pos : 1 ≤ #T := by
    refine Finset.one_le_card.2 ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩
  have hT_ub : #T ≤ (n + 1) ^ K d := by
    simpa [T] using card_filter_card_le_le_pow (ι := Fin n) (K d)
  let A : ℕ := Nat.floor (c * (n : ℝ) ^ d / Real.log (n : ℝ))
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  -- Show `(3 * #T) ^ A < M`.
  have hcount : (3 * #T) ^ A < M := by
    suffices hreal : ((3 * #T : ℕ) : ℝ) ^ A < (2 : ℝ) ^ (α * (n : ℝ) ^ d) by
      have hlt : (((3 * #T) ^ A : ℕ) : ℝ) < (M : ℝ) := by
        rw [Nat.cast_pow]; exact lt_of_lt_of_le hreal hM_ge
      exact_mod_cast hlt
    have h3T : ((3 * #T : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 * K d) := by
      have h1 : (3 * #T : ℕ) ≤ 3 * (n + 1) ^ K d := Nat.mul_le_mul_left 3 hT_ub
      have h3le : 3 ≤ n := by omega
      have hn1le : n + 1 ≤ n * n := by nlinarith
      have hpow : 3 * (n + 1) ^ K d ≤ n ^ (3 * K d) := by
        calc 3 * (n + 1) ^ K d
            ≤ n ^ K d * (n * n) ^ K d := by
              have h3p : 3 ≤ n ^ K d :=
                h3le.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < n) hK)
              exact Nat.mul_le_mul h3p (Nat.pow_le_pow_left hn1le _)
          _ = n ^ (3 * K d) := by rw [Nat.mul_pow, ← pow_add, ← pow_add]; congr 1; ring
      exact_mod_cast (h1.trans hpow)
    have hA_le : (A : ℝ) ≤ c * (n : ℝ) ^ d / Real.log (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hlog_lhs : Real.log (((3 * #T : ℕ) : ℝ) ^ A) < Real.log ((2 : ℝ) ^ (α * (n : ℝ) ^ d)) := by
      rw [Real.log_pow, Real.log_rpow (by norm_num)]
      have hlog3T : Real.log ((3 * #T : ℕ) : ℝ) ≤ (3 * (K d : ℝ)) * Real.log (n : ℝ) := by
        calc Real.log ((3 * #T : ℕ) : ℝ)
            ≤ Real.log ((n : ℝ) ^ (3 * K d)) :=
              Real.log_le_log (by exact_mod_cast (show 0 < 3 * #T by omega)) h3T
          _ = ((3 * K d : ℕ) : ℝ) * Real.log (n : ℝ) := Real.log_pow _ _
          _ = (3 * (K d : ℝ)) * Real.log (n : ℝ) := by push_cast; ring
      have hmul : (A : ℝ) * Real.log ((3 * #T : ℕ) : ℝ) ≤
          (c * (n : ℝ) ^ d / Real.log (n : ℝ)) * ((3 * (K d : ℝ)) * Real.log (n : ℝ)) :=
        mul_le_mul hA_le hlog3T (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * #T by omega)))
          (by positivity)
      have hsimp : (c * (n : ℝ) ^ d / Real.log (n : ℝ)) * ((3 * (K d : ℝ)) * Real.log (n : ℝ)) =
          (3 / 8 : ℝ) * (α * (n : ℝ) ^ d * Real.log 2) := by
        dsimp [c]
        have hKpos : (K d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp
      rw [hsimp] at hmul
      have hpos_rhs : 0 < α * (n : ℝ) ^ d * Real.log 2 :=
        mul_pos (mul_pos hα_pos (pow_pos (by exact_mod_cast (show 0 < n by omega)) d))
          (Real.log_pos (by norm_num))
      linarith
    exact (Real.log_lt_log_iff (pow_pos (by exact_mod_cast (show 0 < 3 * #T by omega)) A)
      (Real.rpow_pos_of_pos (by norm_num) _)).1 hlog_lhs
  obtain ⟨i, hi⟩ := exists_hard_ptf_of_packing T hT_pos f hpack hcount
  refine ⟨f i, hfPTF i, fun q hqdeg hint hdist ↦ ?_⟩
  have hsupp : ∀ S ∉ T, fourierCoeff q S = 0 := fun S hS ↦ by
    have hgt : K d < #S := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
      exact hS
    exact fourierCoeff_eq_zero_of_mem_lowDegree hqdeg hgt
  have hgtA : (A : ℝ) < polyWeight q := hi q hint hsupp hdist
  -- Since `polyWeight q` is an integer (sum of squares of integers), `A < polyWeight q → A + 1 ≤
  -- polyWeight q`!
  obtain ⟨z, hz⟩ := hint.exists_int_polyWeight
  have hAz : (A : ℤ) < z := by exact_mod_cast (hz ▸ hgtA)
  have hA1 : ((A + 1 : ℕ) : ℝ) ≤ polyWeight q := by
    rw [hz]; exact_mod_cast (show (A : ℤ) + 1 ≤ z by omega)
  have hlt_floor : c * (n : ℝ) ^ d / Real.log (n : ℝ) < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hA1' : (A : ℝ) + 1 ≤ polyWeight q := by push_cast at hA1; exact hA1
  linarith

/-- **Theorem 4.4** (`paper.md:618`): for every `d ≥ 1`, there exist `c > 0` and `N₀` depending
only on `d` such that for all `n ≥ N₀`, there is a degree-`d` PTF `f : (Fin n → Bool) → Bool`
such that every integer-coefficient polynomial `q` (of ANY degree) with
`ptfDist f (signRound q) ≤ C^{-d} / 2` has weight `polyWeight q ≥ c * n^{d - 1}`. -/
theorem theorem_4_4 {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ f : (Fin n → Bool) → Bool,
        IsPTF d f ∧
        ∀ q : (Fin n → Bool) → ℝ,
          HasIntCoeffs q →
          ptfDist f (signRound q) ≤ constC⁻¹ ^ d / 2 →
          c * (n : ℝ) ^ (d - 1) ≤ polyWeight q := by
  classical
  obtain ⟨α, hα_pos, N₁, h45⟩ := theorem_4_5 hd
  let c : ℝ := α / 4
  have hc_pos : 0 < c := by positivity
  let N₀ : ℕ := max N₁ 4
  refine ⟨c, hc_pos, N₀, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨M, f, hM_ge, hfPTF, hpack⟩ := h45 n hn1
  let T : Finset (Finset (Fin n)) := Finset.univ
  have hT_card : #T = 2 ^ n := by
    simp [T, Fintype.card_fin]
  have hT_pos : 1 ≤ #T := by rw [hT_card]; exact Nat.one_le_two_pow
  let A : ℕ := Nat.floor (c * (n : ℝ) ^ (d - 1))
  have hcount : (3 * #T) ^ A < M := by
    suffices hreal : ((3 * #T : ℕ) : ℝ) ^ A < (2 : ℝ) ^ (α * (n : ℝ) ^ d) by
      have hlt : (((3 * #T) ^ A : ℕ) : ℝ) < (M : ℝ) := by
        rw [Nat.cast_pow]; exact lt_of_lt_of_le hreal hM_ge
      exact_mod_cast hlt
    have h3T : (3 * #T : ℕ) ≤ 2 ^ (n + 2) := by
      rw [hT_card, pow_add]; norm_num; omega
    have h3T_r : ((3 * #T : ℕ) : ℝ) ^ A ≤ (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) * (A : ℝ)) := by
      have h1 : (((3 * #T) ^ A : ℕ) : ℝ) ≤ ((2 ^ ((n + 2) * A) : ℕ) : ℝ) := by
        exact_mod_cast (by rw [pow_mul]; exact Nat.pow_le_pow_left h3T A)
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h1
      have hexp : (((n + 2) * A : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) * (A : ℝ) := by push_cast; rfl
      rw [← hexp, Real.rpow_natCast]
      exact h1
    refine lt_of_le_of_lt h3T_r ?_
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hA_le : (A : ℝ) ≤ c * (n : ℝ) ^ (d - 1) := Nat.floor_le (by positivity)
    have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show n + 2 ≤ 2 * n by omega)
    have hnd : (n : ℝ) * (n : ℝ) ^ (d - 1) = (n : ℝ) ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have hpos_nd : 0 < α * (n : ℝ) ^ d :=
      mul_pos hα_pos (pow_pos (by exact_mod_cast (show 0 < n by omega)) d)
    calc ((n + 2 : ℕ) : ℝ) * (A : ℝ)
        ≤ (2 * (n : ℝ)) * (c * (n : ℝ) ^ (d - 1)) := by gcongr
      _ = 2 * c * ((n : ℝ) * (n : ℝ) ^ (d - 1)) := by ring
      _ = (α / 2) * (n : ℝ) ^ d := by dsimp [c]; rw [hnd]; ring
      _ < α * (n : ℝ) ^ d := by linarith
  obtain ⟨i, hi⟩ := exists_hard_ptf_of_packing T hT_pos f hpack hcount
  refine ⟨f i, hfPTF i, fun q hint hdist ↦ ?_⟩
  have hgtA : (A : ℝ) < polyWeight q := hi q hint (fun S hS ↦ absurd (Finset.mem_univ S) hS) hdist
  obtain ⟨z, hz⟩ := hint.exists_int_polyWeight
  have hAz : (A : ℤ) < z := by exact_mod_cast (hz ▸ hgtA)
  have hA1 : (A : ℝ) + 1 ≤ polyWeight q := by
    rw [hz]; exact_mod_cast (show (A : ℤ) + 1 ≤ z by omega)
  have hlt_floor : c * (n : ℝ) ^ (d - 1) < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

end RandomHomogeneousPoly

end Papers.toc_v010a002
