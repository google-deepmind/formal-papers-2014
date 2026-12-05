module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaskar Tungatarov, S. A. Abdymanapov, D.
   K. Akhmed-Zaki, "The boundary value problem for second order ordinary linear differential
   equations with variable coefficients", arXiv:1407.0537 (v1), https://arxiv.org/abs/1407.0537.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0537.SeriesBounds

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Integral Representations `(5)`–`(9)` and Differential Identities `(14)`–`(17)`

This module establishes the linearity of the double-integral operator `B`, derives the iterated
integral representations `(5)`–`(9)` for solutions of `u'' + a(x) u = f(x)` in
`W_∞²[0, x₁] ∩ C¹[0, x₁]`, proves the series representation `u(x) = c₁ I₁(x) + c₂ I₂(x) + F(x)`
for any solution, and proves the first-derivative formulas `(14)`, second-order differential
equations `(15)`–`(16)`, and boundary conditions `(17)` for `I₁`, `I₂`, and `F`.

## Main declarations

* `Papers.arxiv_1407_0537.eq1Sol_integral_eq`: integral equation `(5)` for solutions of `(1)`.
* `Papers.arxiv_1407_0537.eq1Sol_iter_integral_eq`: `(n + 1)`-fold iterated integral
  representation `(9)`.
* `Papers.arxiv_1407_0537.eq1Sol_eq_generalSol`: representation `(12)` of every solution in
  `W_∞²[0, x₁] ∩ C¹[0, x₁]`.
* `Papers.arxiv_1407_0537.fundSol1Deriv`, `Papers.arxiv_1407_0537.fundSol2Deriv`,
  `Papers.arxiv_1407_0537.partSolFDeriv`: first derivatives `I₁'`, `I₂'`, `F'` given in `(14)`.
* `Papers.arxiv_1407_0537.hasDerivWithinAt_fundSol1`,
  `Papers.arxiv_1407_0537.hasDerivWithinAt_fundSol2`,
  `Papers.arxiv_1407_0537.hasDerivWithinAt_partSolF`: differentiability of `I₁`, `I₂`, `F`
  with derivatives `(14)`.
* `Papers.arxiv_1407_0537.fundSol1_isEq1Sol`, `Papers.arxiv_1407_0537.fundSol2_isEq1Sol`,
  `Papers.arxiv_1407_0537.partSolF_isEq1Sol`, `Papers.arxiv_1407_0537.generalSol_isEq1Sol`:
  differential equations `(15)`–`(16)` and boundary values `(17)`.

## Source correspondence

Formalizes equations `(5)`–`(9)` and `(14)`–`(17)` of Section 2 (`main.tex:106–204`) of
`arXiv:1407.0537v1`.

## Formalization notes

* Integrating `u'' + a(x) u = f(x)` twice produces `u(x) = (Bu)(x) - g(x) + c₁ x + c₂` with
  `g(x) = ∫_0^x ∫_y^{x₁} f(t) dt dy`, rather than `+g(x)` in `(5)`–`(9)`, matching the signs in
  `(14)` and `(16)`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal Interval

namespace Papers.arxiv_1407_0537

/-! ### Linearity of `intOpB` and `iterIntOpB` -/

/-- `intOpB` preserves addition of continuous functions on `[0, x₁]`. -/
theorem intOpB_add {a u v : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hu : ContinuousOn u (Icc 0 x₁)) (hv : ContinuousOn v (Icc 0 x₁))
    {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    intOpB a x₁ (fun t ↦ u t + v t) x = intOpB a x₁ u x + intOpB a x₁ v x := by
  have hint_u : IntervalIntegrable (fun t ↦ a t * u t) volume 0 x₁ :=
    (ha.mul_continuousOn hu).intervalIntegrable hx₁
  have hint_v : IntervalIntegrable (fun t ↦ a t * v t) volume 0 x₁ :=
    (ha.mul_continuousOn hv).intervalIntegrable hx₁
  have hinner : ∀ y ∈ Icc 0 x,
      (∫ t in y..x₁, a t * (u t + v t)) =
        (∫ t in y..x₁, a t * u t) + ∫ t in y..x₁, a t * v t := by
    intro y hy
    have hyx₁ : y ≤ x₁ := le_trans hy.2 hx.2
    have hsub : uIcc y x₁ ⊆ uIcc 0 x₁ := by
      rw [uIcc_of_le hyx₁, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hy.1
    have hmul : (fun t ↦ a t * (u t + v t)) = (fun t ↦ a t * u t + a t * v t) := by
      ext t; ring
    rw [hmul]
    exact intervalIntegral.integral_add (hint_u.mono_set hsub) (hint_v.mono_set hsub)
  have houter_u : IntervalIntegrable (fun y ↦ ∫ t in y..x₁, a t * u t) volume 0 x :=
    ((continuousOn_right_intervalIntegral hx₁ hint_u).mono
      (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have houter_v : IntervalIntegrable (fun y ↦ ∫ t in y..x₁, a t * v t) volume 0 x :=
    ((continuousOn_right_intervalIntegral hx₁ hint_v).mono
      (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  rw [intOpB_def, intOpB_def, intOpB_def,
    ← intervalIntegral.integral_add houter_u houter_v]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx.1] at hy
  exact hinner y hy

/-- `intOpB` commutes with scalar multiplication. -/
theorem intOpB_const_mul (a : ℝ → ℝ) (x₁ c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    intOpB a x₁ (fun t ↦ c * u t) x = c * intOpB a x₁ u x := by
  rw [intOpB_def, intOpB_def, ← intervalIntegral.integral_const_mul c _]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul c _]
  refine intervalIntegral.integral_congr fun t _ ↦ by ring

/-- `intOpB` commutes with negation. -/
theorem intOpB_neg (a : ℝ → ℝ) (x₁ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    intOpB a x₁ (fun t ↦ -u t) x = -intOpB a x₁ u x := by
  have h := intOpB_const_mul a x₁ (-1) u x
  simpa using h

/-- `intOpB` preserves subtraction of continuous functions on `[0, x₁]`. -/
theorem intOpB_sub {a u v : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hu : ContinuousOn u (Icc 0 x₁)) (hv : ContinuousOn v (Icc 0 x₁))
    {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    intOpB a x₁ (fun t ↦ u t - v t) x = intOpB a x₁ u x - intOpB a x₁ v x := by
  have hsub : (fun t ↦ u t - v t) = (fun t ↦ u t + (-v) t) := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub, intOpB_add hx₁ ha hu hv.neg hx]
  have hneg : intOpB a x₁ (-v) x = -intOpB a x₁ v x := intOpB_neg a x₁ v x
  rw [hneg]
  ring

/-- `iterIntOpB` preserves addition of continuous functions on `[0, x₁]`. -/
theorem iterIntOpB_add {a u v : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hu : ContinuousOn u (Icc 0 x₁)) (hv : ContinuousOn v (Icc 0 x₁)) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    iterIntOpB a x₁ n (fun t ↦ u t + v t) x =
      iterIntOpB a x₁ n u x + iterIntOpB a x₁ n v x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hcongr : EqOn (iterIntOpB a x₁ n (fun t ↦ u t + v t))
        (fun t ↦ iterIntOpB a x₁ n u t + iterIntOpB a x₁ n v t) (Icc 0 x₁) :=
      fun t ht ↦ ih ht
    have hsub_u : uIcc 0 x ⊆ Icc 0 x₁ := by
      rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
    have heq : intOpB a x₁ (iterIntOpB a x₁ n (fun t ↦ u t + v t)) x =
        intOpB a x₁ (fun t ↦ iterIntOpB a x₁ n u t + iterIntOpB a x₁ n v t) x := by
      rw [intOpB_def, intOpB_def]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hy' : y ∈ Icc 0 x₁ := hsub_u hy
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht' : t ∈ Icc 0 x₁ := by
        rw [uIcc_of_le hy'.2] at ht; exact Icc_subset_Icc_left hy'.1 ht
      rw [hcongr ht']
    rw [iterIntOpB_succ, heq,
      intOpB_add hx₁ ha (continuousOn_iterIntOpB hx₁ ha hu n)
        (continuousOn_iterIntOpB hx₁ ha hv n) hx]
    rfl

/-- `iterIntOpB` commutes with scalar multiplication. -/
theorem iterIntOpB_const_mul (a : ℝ → ℝ) (x₁ c : ℝ) (u : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    iterIntOpB a x₁ n (fun t ↦ c * u t) x = c * iterIntOpB a x₁ n u x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : (iterIntOpB a x₁ n (fun t ↦ c * u t)) = (fun t ↦ c * iterIntOpB a x₁ n u t) :=
      funext ih
    rw [iterIntOpB_succ, heq, intOpB_const_mul, iterIntOpB_succ]

/-- `iterIntOpB` preserves subtraction of continuous functions on `[0, x₁]`. -/
theorem iterIntOpB_sub {a u v : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hu : ContinuousOn u (Icc 0 x₁)) (hv : ContinuousOn v (Icc 0 x₁)) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    iterIntOpB a x₁ n (fun t ↦ u t - v t) x =
      iterIntOpB a x₁ n u x - iterIntOpB a x₁ n v x := by
  have hsub : (fun t ↦ u t - v t) = (fun t ↦ u t + (-v) t) := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub, iterIntOpB_add hx₁ ha hu hv.neg n hx]
  have hneg : iterIntOpB a x₁ n (-v) x = -iterIntOpB a x₁ n v x := by
    have h1 : (-v) = fun t ↦ (-1 : ℝ) * v t := funext fun t ↦ by simp
    rw [h1, iterIntOpB_const_mul]
    ring
  rw [hneg]
  ring

/-- `iterIntOpB` connects `seqA a x₁ 1` to `seqA a x₁ (k + 1)`. -/
theorem iterIntOpB_seqA_one (a : ℝ → ℝ) (x₁ : ℝ) (k : ℕ) :
    iterIntOpB a x₁ k (seqA a x₁ 1) = seqA a x₁ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterIntOpB_succ, ih, seqA_succ_succ]

/-- `iterIntOpB` connects `seqB a x₁ 1` to `seqB a x₁ (k + 1)`. -/
theorem iterIntOpB_seqB_one (a : ℝ → ℝ) (x₁ : ℝ) (k : ℕ) :
    iterIntOpB a x₁ k (seqB a x₁ 1) = seqB a x₁ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterIntOpB_succ, ih, seqB_succ_succ]

/-- `intOpB a x₁ id = seqA a x₁ 1`. -/
theorem intOpB_id (a : ℝ → ℝ) (x₁ : ℝ) :
    intOpB a x₁ id = seqA a x₁ 1 := by
  ext x
  rw [intOpB_def, seqA_one]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  refine intervalIntegral.integral_congr fun t _ ↦ by simp [mul_comm]

/-- `intOpB a x₁ (fun _ ↦ 1) = seqB a x₁ 1`. -/
theorem intOpB_one (a : ℝ → ℝ) (x₁ : ℝ) :
    intOpB a x₁ (fun _ ↦ 1) = seqB a x₁ 1 := by
  ext x
  rw [intOpB_def, seqB_one]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  refine intervalIntegral.integral_congr fun t _ ↦ by simp

/-! ### Integral Representations `(5)`–`(9)` and General Solution Formula `(12)` -/

private lemma integral_derivWithin_Icc_eq_sub {x₁ : ℝ} {u u' : ℝ → ℝ}
    (hu' : ContinuousOn u' (Icc 0 x₁))
    (hderiv : ∀ y ∈ Icc 0 x₁, HasDerivWithinAt u (u' y) (Icc 0 x₁) y)
    {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    ∫ y in (0 : ℝ)..x, u' y = u x - u 0 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 ?_ ?_ ?_
  · exact fun y hy ↦ ((hderiv y ⟨hy.1, hy.2.trans hx.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc_right hx.2)
  · intro y hy
    refine (hderiv y ⟨hy.1.le, hy.2.le.trans hx.2⟩).hasDerivAt ?_
    exact Icc_mem_nhds hy.1 (hy.2.trans_le hx.2)
  · exact (hu'.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1

/-- Equation `(5)` (with corrected sign on `g`): every solution `u` of `(1)` in
`W_∞²[0, x₁] ∩ C¹[0, x₁]` satisfies `u(x) = (Bu)(x) - g(x) + u'(x₁) x + u(0)` on `[0, x₁]`. -/
theorem eq1Sol_integral_eq {a f u u' : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) (hf : InLInfOn x₁ f)
    (hu' : ContinuousOn u' (Icc 0 x₁))
    (hderiv : ∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x)
    (hFTC : ∀ y ∈ Icc 0 x₁, u' x₁ - u' y = ∫ t in y..x₁, (f t - a t * u t))
    {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    u x = intOpB a x₁ u x - inhomTermG f x₁ x + u' x₁ * x + u 0 := by
  have hu_cont : ContinuousOn u (Icc 0 x₁) :=
    fun y hy ↦ (hderiv y hy).continuousWithinAt
  have hint_f : IntervalIntegrable f volume 0 x₁ := hf.intervalIntegrable hx₁
  have hint_au : IntervalIntegrable (fun t ↦ a t * u t) volume 0 x₁ :=
    (ha.mul_continuousOn hu_cont).intervalIntegrable hx₁
  have hu'_formula : ∀ y ∈ Icc 0 x₁,
      u' y = u' x₁ - (∫ t in y..x₁, f t) + ∫ t in y..x₁, a t * u t := by
    intro y hy
    have hyx₁ : y ≤ x₁ := hy.2
    have hsub : uIcc y x₁ ⊆ uIcc 0 x₁ := by
      rw [uIcc_of_le hyx₁, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hy.1
    have hsplit : (∫ t in y..x₁, (f t - a t * u t)) =
        (∫ t in y..x₁, f t) - ∫ t in y..x₁, a t * u t :=
      intervalIntegral.integral_sub (hint_f.mono_set hsub) (hint_au.mono_set hsub)
    linarith [hFTC y hy]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ u' x₁) volume 0 x := intervalIntegrable_const
  have hint_gf : IntervalIntegrable (fun y ↦ ∫ t in y..x₁, f t) volume 0 x :=
    ((continuousOn_right_intervalIntegral hx₁ hint_f).mono
      (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hint_gau : IntervalIntegrable (fun y ↦ ∫ t in y..x₁, a t * u t) volume 0 x :=
    ((continuousOn_right_intervalIntegral hx₁ hint_au).mono
      (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have h1 := integral_derivWithin_Icc_eq_sub hu' hderiv hx
  have h2 : ∫ y in (0 : ℝ)..x, u' y =
      u' x₁ * x - inhomTermG f x₁ x + intOpB a x₁ u x := by
    have hcongr : ∫ y in (0 : ℝ)..x, u' y =
        ∫ y in (0 : ℝ)..x, (u' x₁ - (∫ t in y..x₁, f t) + ∫ t in y..x₁, a t * u t) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.1] at hy
      exact hu'_formula y ⟨hy.1, hy.2.trans hx.2⟩
    rw [hcongr, intervalIntegral.integral_add (hint_c.sub hint_gf) hint_gau,
      intervalIntegral.integral_sub hint_c hint_gf]
    simp [inhomTermG_def, intOpB_def, mul_comm]
  linarith

private lemma iterIntOpB_succ_arg (a : ℝ → ℝ) (x₁ : ℝ) (k : ℕ) (u : ℝ → ℝ) :
    iterIntOpB a x₁ k (intOpB a x₁ u) = iterIntOpB a x₁ (k + 1) u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterIntOpB_succ, ih]; rfl

private lemma iterIntOpB_id_succ (a : ℝ → ℝ) (x₁ : ℝ) (k : ℕ) :
    iterIntOpB a x₁ (k + 1) id = seqA a x₁ (k + 1) := by
  induction k with
  | zero => rw [iterIntOpB_succ, iterIntOpB_zero, intOpB_id]
  | succ k ih => rw [iterIntOpB_succ, ih, seqA_succ_succ]

private lemma iterIntOpB_one_succ (a : ℝ → ℝ) (x₁ : ℝ) (k : ℕ) :
    iterIntOpB a x₁ (k + 1) (fun _ ↦ 1) = seqB a x₁ (k + 1) := by
  induction k with
  | zero => rw [iterIntOpB_succ, iterIntOpB_zero, intOpB_one]
  | succ k ih => rw [iterIntOpB_succ, ih, seqB_succ_succ]

/-- Equation `(9)` (with corrected sign on `g`): `(n + 1)`-fold iterated integral representation
of any solution `u` of `(1)` in `W_∞²[0, x₁] ∩ C¹[0, x₁]`. -/
theorem eq1Sol_iter_integral_eq {a f u u' : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) (hf : InLInfOn x₁ f)
    (hu' : ContinuousOn u' (Icc 0 x₁))
    (hderiv : ∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x)
    (hFTC : ∀ y ∈ Icc 0 x₁, u' x₁ - u' y = ∫ t in y..x₁, (f t - a t * u t))
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    u x = iterIntOpB a x₁ (n + 1) u x +
      u' x₁ * (x + ∑ k ∈ Finset.range n, seqA a x₁ (k + 1) x) +
      u 0 * (1 + ∑ k ∈ Finset.range n, seqB a x₁ (k + 1) x) -
      ∑ k ∈ Finset.range (n + 1), iterIntOpB a x₁ k (inhomTermG f x₁) x := by
  have hu_cont : ContinuousOn u (Icc 0 x₁) :=
    fun y hy ↦ (hderiv y hy).continuousWithinAt
  have hg_cont : ContinuousOn (inhomTermG f x₁) (Icc 0 x₁) :=
    continuousOn_inhomTermG hx₁ hf
  induction n generalizing x with
  | zero =>
    simp only [zero_add, iterIntOpB_succ, iterIntOpB_zero, Finset.range_zero,
      Finset.sum_empty, add_zero, mul_one, Finset.range_one, Finset.sum_singleton]
    rw [eq1Sol_integral_eq hx₁ ha hf hu' hderiv hFTC hx]
    ring
  | succ n ih =>
    have hstep : EqOn u (fun t ↦ intOpB a x₁ u t - inhomTermG f x₁ t + u' x₁ * t + u 0)
        (Icc 0 x₁) :=
      fun t ht ↦ eq1Sol_integral_eq hx₁ ha hf hu' hderiv hFTC ht
    have hBn_congr : iterIntOpB a x₁ (n + 1) u x =
        iterIntOpB a x₁ (n + 1)
          (fun t ↦ intOpB a x₁ u t - inhomTermG f x₁ t + u' x₁ * t + u 0) x := by
      clear ih
      generalize m_eq : n + 1 = m
      clear m_eq
      induction m generalizing x with
      | zero => exact hstep hx
      | succ m ihB =>
        have hsub_u : uIcc 0 x ⊆ Icc 0 x₁ := by
          rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
        rw [iterIntOpB_succ, iterIntOpB_succ, intOpB_def, intOpB_def]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        have hy' : y ∈ Icc 0 x₁ := hsub_u hy
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have ht' : t ∈ Icc 0 x₁ := by
          rw [uIcc_of_le hy'.2] at ht; exact Icc_subset_Icc_left hy'.1 ht
        rw [ihB ht']
    have h1 := continuousOn_intOpB hx₁ ha hu_cont
    have h2 : ContinuousOn (fun t ↦ intOpB a x₁ u t - inhomTermG f x₁ t) (Icc 0 x₁) :=
      h1.sub hg_cont
    have h3 : ContinuousOn (fun t ↦ u' x₁ * t) (Icc 0 x₁) :=
      continuousOn_const.mul continuousOn_id
    have h4 : ContinuousOn (fun _ : ℝ ↦ u 0) (Icc 0 x₁) := continuousOn_const
    have h_add1 := iterIntOpB_add hx₁ ha
      (u := fun t ↦ intOpB a x₁ u t - inhomTermG f x₁ t + u' x₁ * t) (h2.add h3) h4 (n + 1) hx
    have h_add2 := iterIntOpB_add hx₁ ha h2 h3 (n + 1) hx
    have h_sub := iterIntOpB_sub hx₁ ha h1 hg_cont (n + 1) hx
    have h_u0 : iterIntOpB a x₁ (n + 1) (fun _ : ℝ ↦ u 0) x =
        u 0 * iterIntOpB a x₁ (n + 1) (fun _ : ℝ ↦ (1 : ℝ)) x := by
      simpa only [mul_one] using iterIntOpB_const_mul a x₁ (u 0) (fun _ : ℝ ↦ (1 : ℝ)) (n + 1) x
    have hid : (fun t : ℝ ↦ t) = id := rfl
    rw [ih hx, hBn_congr, h_add1, h_add2, h_sub,
      iterIntOpB_const_mul, h_u0, hid,
      iterIntOpB_succ_arg, iterIntOpB_id_succ, iterIntOpB_one_succ]
    conv_rhs =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Passing to `n → ∞` in `(9)` under `SmallnessCond a x₁`: every solution `u` of `(1)` in
`W_∞²[0, x₁] ∩ C¹[0, x₁]` satisfies `u(x) = u'(x₁) I₁(x) + u(0) I₂(x) + F(x)` on `[0, x₁]`. -/
theorem eq1Sol_eq_generalSol {a f u u' : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁)
    (hu' : ContinuousOn u' (Icc 0 x₁))
    (hderiv : ∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x)
    (hFTC : ∀ y ∈ Icc 0 x₁, u' x₁ - u' y = ∫ t in y..x₁, (f t - a t * u t))
    {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    u x = generalSol a f x₁ (u' x₁) (u 0) x := by
  have hu_cont : ContinuousOn u (Icc 0 x₁) :=
    fun y hy ↦ (hderiv y hy).continuousWithinAt
  have hBn_tendsto : Tendsto (fun n ↦ iterIntOpB a x₁ (n + 1) u x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n ↦ supNormOn x₁ u * contractionRatio a x₁ ^ (n + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (contractionRatio_nonneg a x₁)
          (contractionRatio_lt_one hsmall))).const_mul (supNormOn x₁ u)
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [Real.norm_eq_abs]; exact abs_iterIntOpB_le_sharp hx₁ ha hu_cont (n + 1) hx)
      hlim
  have hA_tendsto : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, seqA a x₁ (k + 1) x) atTop
      (𝓝 (∑' k : ℕ, seqA a x₁ (k + 1) x)) :=
    (summable_seqA hx₁ ha hsmall hx).hasSum.tendsto_sum_nat
  have hB_tendsto : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, seqB a x₁ (k + 1) x) atTop
      (𝓝 (∑' k : ℕ, seqB a x₁ (k + 1) x)) :=
    (summable_seqB hx₁ ha hsmall hx).hasSum.tendsto_sum_nat
  have hG_tendsto : Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (n + 1), iterIntOpB a x₁ k (inhomTermG f x₁) x)
      atTop (𝓝 (∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) x)) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (summable_iterIntOpB_g hx₁ ha hf hsmall hx).hasSum.tendsto_sum_nat
  have h_rhs : Tendsto (fun n ↦ iterIntOpB a x₁ (n + 1) u x +
      u' x₁ * (x + ∑ k ∈ Finset.range n, seqA a x₁ (k + 1) x) +
      u 0 * (1 + ∑ k ∈ Finset.range n, seqB a x₁ (k + 1) x) -
      ∑ k ∈ Finset.range (n + 1), iterIntOpB a x₁ k (inhomTermG f x₁) x) atTop
      (𝓝 (0 + u' x₁ * (x + ∑' k : ℕ, seqA a x₁ (k + 1) x) +
        u 0 * (1 + ∑' k : ℕ, seqB a x₁ (k + 1) x) -
        ∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) x)) := by
    exact ((hBn_tendsto.add ((tendsto_const_nhds.add hA_tendsto).const_mul (u' x₁))).add
      ((tendsto_const_nhds.add hB_tendsto).const_mul (u 0))).sub hG_tendsto
  have h_const : Tendsto (fun _ : ℕ ↦ u x) atTop (𝓝 (u x)) := tendsto_const_nhds
  have h_eq_seq : (fun _ : ℕ ↦ u x) = (fun n ↦ iterIntOpB a x₁ (n + 1) u x +
      u' x₁ * (x + ∑ k ∈ Finset.range n, seqA a x₁ (k + 1) x) +
      u 0 * (1 + ∑ k ∈ Finset.range n, seqB a x₁ (k + 1) x) -
      ∑ k ∈ Finset.range (n + 1), iterIntOpB a x₁ k (inhomTermG f x₁) x) :=
    funext fun n ↦ eq1Sol_iter_integral_eq hx₁ ha hf hu' hderiv hFTC n hx
  rw [h_eq_seq] at h_const
  have hlim := tendsto_nhds_unique h_const h_rhs
  rw [hlim, generalSol_def, fundSol1_def, fundSol2_def, partSolF_def]
  ring

/-! ### Fixed-Point Integral Identities and Derivatives `(14)`–`(17)` -/

private lemma continuousOn_sum_range {s : Set ℝ} {f : ℕ → ℝ → ℝ} (n : ℕ)
    (hf : ∀ k ∈ Finset.range n, ContinuousOn (f k) s) :
    ContinuousOn (fun x ↦ ∑ k ∈ Finset.range n, f k x) s := by
  induction n with
  | zero => simp [continuousOn_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    refine (ih fun k hk ↦ hf k ?_).add (hf n (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))

private lemma intOpB_tsum_of_tendstoUniformlyOn {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) {s : ℕ → ℝ → ℝ} {S : ℝ → ℝ}
    (hs_cont : ∀ n, ContinuousOn (s n) (Icc 0 x₁))
    (hs_unif : TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, s k x) S atTop (Icc 0 x₁))
    {x : ℝ} (hx : x ∈ Icc 0 x₁)
    (hs_norm : Summable (fun k ↦ ‖intOpB a x₁ (s k) x‖)) :
    HasSum (fun k ↦ intOpB a x₁ (s k) x) (intOpB a x₁ S x) := by
  have hS_cont : ContinuousOn S (Icc 0 x₁) :=
    hs_unif.continuousOn (Eventually.of_forall fun n ↦
      continuousOn_sum_range n fun k _ ↦ hs_cont k).frequently
  have h_partial : ∀ n, ∑ k ∈ Finset.range n, intOpB a x₁ (s k) x =
      intOpB a x₁ (fun t ↦ ∑ k ∈ Finset.range n, s k t) x := by
    intro n
    induction n with
    | zero => simp [intOpB_def]
    | succ n ih =>
      have hsum_eq : (fun t ↦ ∑ k ∈ Finset.range (n + 1), s k t) =
          (fun t ↦ (∑ k ∈ Finset.range n, s k t) + s n t) := by
        ext t; rw [Finset.sum_range_succ]
      rw [Finset.sum_range_succ, ih, hsum_eq,
        intOpB_add hx₁ ha (continuousOn_sum_range n fun k _ ↦ hs_cont k) (hs_cont n) hx]
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs_norm]
  simp_rw [h_partial]
  have h_diff : ∀ n,
      |intOpB a x₁ (fun t ↦ ∑ k ∈ Finset.range n, s k t) x - intOpB a x₁ S x| ≤
        supNormOn x₁ (fun t ↦ (∑ k ∈ Finset.range n, s k t) - S t) * contractionRatio a x₁ := by
    intro n
    rw [← intOpB_sub hx₁ ha (continuousOn_sum_range n fun k _ ↦ hs_cont k) hS_cont hx]
    exact abs_intOpB_le hx₁ ha
      ((continuousOn_sum_range n fun k _ ↦ hs_cont k).sub hS_cont) hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsup_zero : Tendsto (fun n ↦ supNormOn x₁ (fun t ↦ (∑ k ∈ Finset.range n, s k t) - S t))
      atTop (𝓝 0) := by
    rw [Metric.tendstoUniformlyOn_iff] at hs_unif
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_unif (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNormOn_nonneg x₁ _)]
    have hle : supNormOn x₁ (fun t ↦ (∑ k ∈ Finset.range n, s k t) - S t) ≤ ε / 2 := by
      refine supNormOn_le hx₁ fun t ht ↦ ?_
      have hd := hN n hn t ht
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact le_of_lt hd
    linarith
  have hmul : Tendsto
      (fun n ↦ supNormOn x₁ (fun t ↦ (∑ k ∈ Finset.range n, s k t) - S t) * contractionRatio a x₁)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using hsup_zero.mul_const (contractionRatio a x₁)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmul
  rw [Real.norm_eq_abs]
  exact h_diff n

/-- Integral fixed-point equation for `I₁`: `I₁(x) = x + (B I₁)(x)` for `x ∈ [0, x₁]`. -/
theorem fundSol1_integral_eq {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    fundSol1 a x₁ x = x + intOpB a x₁ (fundSol1 a x₁) x := by
  have hsum := summable_seqA hx₁ ha hsmall hx
  have hnorm : Summable (fun k ↦ ‖intOpB a x₁ (seqA a x₁ (k + 1)) x‖) := by
    simpa [seqA_succ_succ] using (summable_nat_add_iff 1).mpr hsum.norm
  have hHasSum := intOpB_tsum_of_tendstoUniformlyOn hx₁ ha
    (fun k ↦ continuousOn_seqA hx₁ ha (k + 1))
    (tendstoUniformlyOn_seqA hx₁ ha hsmall) hx hnorm
  have htsum_tail : ∑' k : ℕ, seqA a x₁ (k + 2) x =
      intOpB a x₁ (fun t ↦ ∑' k : ℕ, seqA a x₁ (k + 1) t) x := by
    simpa [seqA_succ_succ] using hHasSum.tsum_eq
  have hS_cont : ContinuousOn (fun t ↦ ∑' k : ℕ, seqA a x₁ (k + 1) t) (Icc 0 x₁) :=
    (tendstoUniformlyOn_seqA hx₁ ha hsmall).continuousOn
      (Eventually.of_forall fun n ↦
        continuousOn_sum_range n fun k _ ↦ continuousOn_seqA hx₁ ha (k + 1)).frequently
  rw [fundSol1_def, hsum.tsum_eq_zero_add, zero_add, htsum_tail,
    ← intOpB_id a x₁, ← intOpB_add hx₁ ha continuousOn_id hS_cont hx]
  rfl

/-- Integral fixed-point equation for `I₂`: `I₂(x) = 1 + (B I₂)(x)` for `x ∈ [0, x₁]`. -/
theorem fundSol2_integral_eq {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    fundSol2 a x₁ x = 1 + intOpB a x₁ (fundSol2 a x₁) x := by
  have hsum := summable_seqB hx₁ ha hsmall hx
  have hnorm : Summable (fun k ↦ ‖intOpB a x₁ (seqB a x₁ (k + 1)) x‖) := by
    simpa [seqB_succ_succ] using (summable_nat_add_iff 1).mpr hsum.norm
  have hHasSum := intOpB_tsum_of_tendstoUniformlyOn hx₁ ha
    (fun k ↦ continuousOn_seqB hx₁ ha (k + 1))
    (tendstoUniformlyOn_seqB hx₁ ha hsmall) hx hnorm
  have htsum_tail : ∑' k : ℕ, seqB a x₁ (k + 2) x =
      intOpB a x₁ (fun t ↦ ∑' k : ℕ, seqB a x₁ (k + 1) t) x := by
    simpa [seqB_succ_succ] using hHasSum.tsum_eq
  have hS_cont : ContinuousOn (fun t ↦ ∑' k : ℕ, seqB a x₁ (k + 1) t) (Icc 0 x₁) :=
    (tendstoUniformlyOn_seqB hx₁ ha hsmall).continuousOn
      (Eventually.of_forall fun n ↦
        continuousOn_sum_range n fun k _ ↦ continuousOn_seqB hx₁ ha (k + 1)).frequently
  rw [fundSol2_def, hsum.tsum_eq_zero_add, zero_add, htsum_tail,
    ← intOpB_one a x₁, ← intOpB_add hx₁ ha continuousOn_const hS_cont hx]
  rfl

/-- Integral fixed-point equation for `F`: `F(x) = -g(x) + (B F)(x)` for `x ∈ [0, x₁]`. -/
theorem partSolF_integral_eq {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    partSolF a f x₁ x = -inhomTermG f x₁ x + intOpB a x₁ (partSolF a f x₁) x := by
  have hg := continuousOn_inhomTermG hx₁ hf
  have hsum := summable_iterIntOpB_g hx₁ ha hf hsmall hx
  have hnorm : Summable (fun k ↦ ‖intOpB a x₁ (iterIntOpB a x₁ k (inhomTermG f x₁)) x‖) := by
    simpa [iterIntOpB_succ] using (summable_nat_add_iff 1).mpr hsum.norm
  have hHasSum := intOpB_tsum_of_tendstoUniformlyOn hx₁ ha
    (fun k ↦ continuousOn_iterIntOpB hx₁ ha hg k)
    (tendstoUniformlyOn_iterIntOpB_g hx₁ ha hf hsmall) hx hnorm
  have htsum_tail : ∑' k : ℕ, iterIntOpB a x₁ (k + 1) (inhomTermG f x₁) x =
      intOpB a x₁ (fun t ↦ ∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) t) x := by
    simpa [iterIntOpB_succ] using hHasSum.tsum_eq
  rw [partSolF_def, hsum.tsum_eq_zero_add, iterIntOpB_zero, htsum_tail,
    show partSolF a f x₁ = fun t ↦ -(∑' k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) t) from rfl,
    intOpB_neg]
  ring

/-- The explicit first derivative `I₁'(x) = 1 + ∫_x^{x₁} a(t) I₁(t) dt` in `(14)`. -/
@[expose] noncomputable def fundSol1Deriv (a : ℝ → ℝ) (x₁ x : ℝ) : ℝ :=
  1 + ∫ t in x..x₁, a t * fundSol1 a x₁ t

/-- Unfolding lemma for `fundSol1Deriv`. -/
theorem fundSol1Deriv_def (a : ℝ → ℝ) (x₁ x : ℝ) :
    fundSol1Deriv a x₁ x = 1 + ∫ t in x..x₁, a t * fundSol1 a x₁ t :=
  rfl

/-- The explicit first derivative `I₂'(x) = ∫_x^{x₁} a(t) I₂(t) dt` in `(14)`. -/
@[expose] noncomputable def fundSol2Deriv (a : ℝ → ℝ) (x₁ x : ℝ) : ℝ :=
  ∫ t in x..x₁, a t * fundSol2 a x₁ t

/-- Unfolding lemma for `fundSol2Deriv`. -/
theorem fundSol2Deriv_def (a : ℝ → ℝ) (x₁ x : ℝ) :
    fundSol2Deriv a x₁ x = ∫ t in x..x₁, a t * fundSol2 a x₁ t :=
  rfl

/-- The explicit first derivative `F'(x) = -∫_x^{x₁} f(t) dt + ∫_x^{x₁} a(t) F(t) dt` in `(14)`. -/
@[expose] noncomputable def partSolFDeriv (a f : ℝ → ℝ) (x₁ x : ℝ) : ℝ :=
  -(∫ t in x..x₁, f t) + ∫ t in x..x₁, a t * partSolF a f x₁ t

/-- Unfolding lemma for `partSolFDeriv`. -/
theorem partSolFDeriv_def (a f : ℝ → ℝ) (x₁ x : ℝ) :
    partSolFDeriv a f x₁ x = -(∫ t in x..x₁, f t) + ∫ t in x..x₁, a t * partSolF a f x₁ t :=
  rfl

private lemma hasDerivWithinAt_double_intervalIntegral {x₁ : ℝ} {h : ℝ → ℝ} (hx₁ : 0 ≤ x₁)
    (hh : IntervalIntegrable h volume 0 x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    HasDerivWithinAt (fun z ↦ ∫ y in (0 : ℝ)..z, ∫ t in y..x₁, h t)
      (∫ t in x..x₁, h t) (Icc 0 x₁) x := by
  let φ : ℝ → ℝ := fun y ↦ ∫ t in y..x₁, h t
  let ψ : ℝ → ℝ := fun y ↦ φ (max 0 (min x₁ y))
  have hφ_cont : ContinuousOn φ (Icc 0 x₁) := continuousOn_right_intervalIntegral hx₁ hh
  have hclamp_maps : ∀ y : ℝ, max 0 (min x₁ y) ∈ Icc 0 x₁ := fun y ↦
    ⟨le_max_left 0 _, max_le hx₁ (min_le_left x₁ y)⟩
  have hclamp_cont : Continuous (fun y : ℝ ↦ max 0 (min x₁ y)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hψ_cont : Continuous ψ := hφ_cont.comp_continuous hclamp_cont hclamp_maps
  have hderiv_ψ : HasDerivWithinAt (fun z ↦ ∫ y in (0 : ℝ)..z, ψ y) (ψ x) (Icc 0 x₁) x :=
    (hψ_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.hasDerivWithinAt
  have hψx : ψ x = φ x := by
    dsimp only [ψ]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  rw [hψx] at hderiv_ψ
  refine hderiv_ψ.congr (fun z hz ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hz.1] at hy
    have hy' : y ∈ Icc 0 x₁ := ⟨hy.1, hy.2.trans hz.2⟩
    dsimp only [ψ, φ]
    rw [min_eq_right hy'.2, max_eq_right hy'.1]
  · refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    have hy' : y ∈ Icc 0 x₁ := ⟨hy.1, hy.2.trans hx.2⟩
    dsimp only [ψ, φ]
    rw [min_eq_right hy'.2, max_eq_right hy'.1]

/-- First formula in `(14)`: `I₁` has derivative `I₁'(x) = 1 + ∫_x^{x₁} a(t) I₁(t) dt` on
`[0, x₁]`. -/
theorem hasDerivWithinAt_fundSol1 {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    HasDerivWithinAt (fundSol1 a x₁) (fundSol1Deriv a x₁ x) (Icc 0 x₁) x := by
  have hint : IntervalIntegrable (fun t ↦ a t * fundSol1 a x₁ t) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol1 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hd := (hasDerivWithinAt_id x (Icc 0 x₁)).add
    (hasDerivWithinAt_double_intervalIntegral hx₁ hint hx)
  rw [fundSol1Deriv_def]
  refine hd.congr (fun z hz ↦ fundSol1_integral_eq hx₁ ha hsmall hz) ?_
  exact fundSol1_integral_eq hx₁ ha hsmall hx

/-- Second formula in `(14)`: `I₂` has derivative `I₂'(x) = ∫_x^{x₁} a(t) I₂(t) dt` on `[0, x₁]`. -/
theorem hasDerivWithinAt_fundSol2 {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    HasDerivWithinAt (fundSol2 a x₁) (fundSol2Deriv a x₁ x) (Icc 0 x₁) x := by
  have hint : IntervalIntegrable (fun t ↦ a t * fundSol2 a x₁ t) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol2 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hd := (hasDerivWithinAt_const x (Icc 0 x₁) (1 : ℝ)).add
    (hasDerivWithinAt_double_intervalIntegral hx₁ hint hx)
  rw [zero_add] at hd
  rw [fundSol2Deriv_def]
  refine hd.congr (fun z hz ↦ fundSol2_integral_eq hx₁ ha hsmall hz) ?_
  exact fundSol2_integral_eq hx₁ ha hsmall hx

/-- Third formula in `(14)`: `F` has derivative `F'(x) = -∫_x^{x₁} f(t) dt + ∫_x^{x₁} a(t) F(t) dt`
on `[0, x₁]`. -/
theorem hasDerivWithinAt_partSolF {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    HasDerivWithinAt (partSolF a f x₁) (partSolFDeriv a f x₁ x) (Icc 0 x₁) x := by
  have hint_f : IntervalIntegrable f volume 0 x₁ := hf.intervalIntegrable hx₁
  have hint_aF : IntervalIntegrable (fun t ↦ a t * partSolF a f x₁ t) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_partSolF hx₁ ha hf hsmall)).intervalIntegrable hx₁
  have hd := (hasDerivWithinAt_double_intervalIntegral hx₁ hint_f hx).neg.add
    (hasDerivWithinAt_double_intervalIntegral hx₁ hint_aF hx)
  rw [partSolFDeriv_def]
  refine hd.congr (fun z hz ↦ partSolF_integral_eq hx₁ ha hf hsmall hz) ?_
  exact partSolF_integral_eq hx₁ ha hf hsmall hx

/-! ### Boundary Values `(17)` and Differential Equations `(15)`–`(16)` -/

/-- Boundary values `(17)` for `I₁`, `I₂`, `F`, and their derivatives at `0` and `x₁`. -/
theorem boundary_values_17 (a f : ℝ → ℝ) (x₁ : ℝ) :
    fundSol1 a x₁ 0 = 0 ∧
    partSolF a f x₁ 0 = 0 ∧
    partSolFDeriv a f x₁ x₁ = 0 ∧
    fundSol2Deriv a x₁ x₁ = 0 ∧
    fundSol2 a x₁ 0 = 1 ∧
    fundSol1Deriv a x₁ x₁ = 1 := by
  have h1 : fundSol1 a x₁ 0 = 0 := by
    have h0 : ∀ k : ℕ, seqA a x₁ (k + 1) 0 = 0 := by
      intro k
      cases k with
      | zero => simp [seqA_one]
      | succ k => simp [seqA_succ_succ, intOpB_def]
    simp [fundSol1_def, h0]
  have h2 : partSolF a f x₁ 0 = 0 := by
    have h0 : ∀ k : ℕ, iterIntOpB a x₁ k (inhomTermG f x₁) 0 = 0 := by
      intro k
      cases k with
      | zero => simp [iterIntOpB_zero, inhomTermG_def]
      | succ k => simp [iterIntOpB_succ, intOpB_def]
    simp [partSolF_def, h0]
  have h3 : partSolFDeriv a f x₁ x₁ = 0 := by simp [partSolFDeriv_def]
  have h4 : fundSol2Deriv a x₁ x₁ = 0 := by simp [fundSol2Deriv_def]
  have h5 : fundSol2 a x₁ 0 = 1 := by
    have h0 : ∀ k : ℕ, seqB a x₁ (k + 1) 0 = 0 := by
      intro k
      cases k with
      | zero => simp [seqB_one]
      | succ k => simp [seqB_succ_succ, intOpB_def]
    simp [fundSol2_def, h0]
  have h6 : fundSol1Deriv a x₁ x₁ = 1 := by simp [fundSol1Deriv_def]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma ae_hasDerivAt_right_integral_sub {x₁ : ℝ} {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 x₁) :
    ∀ᵐ x ∂volume.restrict (Icc 0 x₁),
      HasDerivAt (fun z ↦ ∫ t in z..x₁, h t) (-h x) x := by
  have hae := hh.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae] with x hx hxIcc
  have hx' : x ∈ uIcc 0 x₁ := by rwa [uIcc_of_le (hxIcc.1.trans hxIcc.2)]
  have hx₁' : x₁ ∈ uIcc 0 x₁ := right_mem_uIcc
  have h0 : HasDerivAt (fun z ↦ ∫ t in x₁..z, h t) (h x) x := hx hx' x₁ hx₁'
  have hd := h0.neg
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  rw [Pi.neg_apply]
  exact intervalIntegral.integral_symm (f := h) x₁ z

/-- Equation `(15)` for `I₁`: `I₁` solves the homogeneous equation `u'' + a(x) u = 0` in
`W_∞²[0, x₁] ∩ C¹[0, x₁]`. -/
theorem fundSol1_isEq1Sol {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) : IsEq1Sol a 0 x₁ (fundSol1 a x₁) := by
  have hcont := continuousOn_fundSol1 hx₁ ha hsmall
  have hLinf : InLInfOn x₁ (fun t ↦ (0 : ℝ) - a t * fundSol1 a x₁ t) := by
    have hneg := ((inLInfOn_def _ _).mp (ha.mul_continuousOn hcont)).neg
    have heq : (fun t ↦ (0 : ℝ) - a t * fundSol1 a x₁ t) = -(fun t ↦ a t * fundSol1 a x₁ t) :=
      funext fun _ ↦ zero_sub _
    rw [inLInfOn_def, heq]
    exact hneg
  have hint : IntervalIntegrable (fun t ↦ a t * fundSol1 a x₁ t) volume 0 x₁ :=
    (ha.mul_continuousOn hcont).intervalIntegrable hx₁
  rw [isEq1Sol_iff]
  refine ⟨fundSol1Deriv a x₁, ?_, ?_, hLinf, ?_, ?_⟩
  · exact continuousOn_const.add (continuousOn_right_intervalIntegral hx₁ hint)
  · exact fun x hx ↦ hasDerivWithinAt_fundSol1 hx₁ ha hsmall hx
  · intro y _
    simp [fundSol1Deriv_def]
  · have hfn : fundSol1Deriv a x₁ = fun z ↦ 1 + ∫ t in z..x₁, a t * fundSol1 a x₁ t :=
      funext fun _ ↦ fundSol1Deriv_def _ _ _
    rw [hfn]
    filter_upwards [ae_hasDerivAt_right_integral_sub hint] with x hx
    simpa only [Pi.zero_apply, zero_sub] using hx.const_add (1 : ℝ)

/-- Equation `(15)` for `I₂`: `I₂` solves the homogeneous equation `u'' + a(x) u = 0` in
`W_∞²[0, x₁] ∩ C¹[0, x₁]`. -/
theorem fundSol2_isEq1Sol {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) : IsEq1Sol a 0 x₁ (fundSol2 a x₁) := by
  have hcont := continuousOn_fundSol2 hx₁ ha hsmall
  have hLinf : InLInfOn x₁ (fun t ↦ (0 : ℝ) - a t * fundSol2 a x₁ t) := by
    have hneg := ((inLInfOn_def _ _).mp (ha.mul_continuousOn hcont)).neg
    have heq : (fun t ↦ (0 : ℝ) - a t * fundSol2 a x₁ t) = -(fun t ↦ a t * fundSol2 a x₁ t) :=
      funext fun _ ↦ zero_sub _
    rw [inLInfOn_def, heq]
    exact hneg
  have hint : IntervalIntegrable (fun t ↦ a t * fundSol2 a x₁ t) volume 0 x₁ :=
    (ha.mul_continuousOn hcont).intervalIntegrable hx₁
  rw [isEq1Sol_iff]
  refine ⟨fundSol2Deriv a x₁, ?_, ?_, hLinf, ?_, ?_⟩
  · exact continuousOn_right_intervalIntegral hx₁ hint
  · exact fun x hx ↦ hasDerivWithinAt_fundSol2 hx₁ ha hsmall hx
  · intro y _
    simp [fundSol2Deriv_def]
  · have hfn : fundSol2Deriv a x₁ = fun z ↦ ∫ t in z..x₁, a t * fundSol2 a x₁ t :=
      funext fun _ ↦ fundSol2Deriv_def _ _ _
    rw [hfn]
    filter_upwards [ae_hasDerivAt_right_integral_sub hint] with x hx
    simpa only [Pi.zero_apply, zero_sub] using hx

/-- Equation `(16)` for `F`: `F` solves the non-homogeneous equation `u'' + a(x) u = f(x)` in
`W_∞²[0, x₁] ∩ C¹[0, x₁]`. -/
theorem partSolF_isEq1Sol {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁) :
    IsEq1Sol a f x₁ (partSolF a f x₁) := by
  have hcont := continuousOn_partSolF hx₁ ha hf hsmall
  have hLinf : InLInfOn x₁ (fun t ↦ f t - a t * partSolF a f x₁ t) := by
    rw [inLInfOn_def]
    exact ((inLInfOn_def _ _).mp hf).sub ((inLInfOn_def _ _).mp (ha.mul_continuousOn hcont))
  have hint_f : IntervalIntegrable f volume 0 x₁ := hf.intervalIntegrable hx₁
  have hint_aF : IntervalIntegrable (fun t ↦ a t * partSolF a f x₁ t) volume 0 x₁ :=
    (ha.mul_continuousOn hcont).intervalIntegrable hx₁
  rw [isEq1Sol_iff]
  refine ⟨partSolFDeriv a f x₁, ?_, ?_, hLinf, ?_, ?_⟩
  · exact (continuousOn_right_intervalIntegral hx₁ hint_f).neg.add
      (continuousOn_right_intervalIntegral hx₁ hint_aF)
  · exact fun x hx ↦ hasDerivWithinAt_partSolF hx₁ ha hf hsmall hx
  · intro y hy
    have hsub : uIcc y x₁ ⊆ uIcc 0 x₁ := by
      rw [uIcc_of_le hy.2, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hy.1
    rw [partSolFDeriv_def, partSolFDeriv_def,
      intervalIntegral.integral_sub (hint_f.mono_set hsub) (hint_aF.mono_set hsub)]
    simp
    ring
  · have hfn : partSolFDeriv a f x₁ =
        fun z ↦ -(∫ t in z..x₁, f t) + ∫ t in z..x₁, a t * partSolF a f x₁ t :=
      funext fun _ ↦ partSolFDeriv_def _ _ _ _
    rw [hfn]
    filter_upwards [ae_hasDerivAt_right_integral_sub hint_f,
      ae_hasDerivAt_right_integral_sub hint_aF] with x hxf hxaF
    have hd := hxf.neg.add hxaF
    have heq : -(-f x) + -(a x * partSolF a f x₁ x) = f x - a x * partSolF a f x₁ x := by ring
    rwa [heq] at hd

/-- Every linear combination `u(x) = c₁ I₁(x) + c₂ I₂(x) + F(x)` in `(12)` solves `(1)` in
`W_∞²[0, x₁] ∩ C¹[0, x₁]`. -/
theorem generalSol_isEq1Sol {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁) (c₁ c₂ : ℝ) :
    IsEq1Sol a f x₁ (generalSol a f x₁ c₁ c₂) := by
  have hu1 := (isEq1Sol_iff _ _ _ _).mp (fundSol1_isEq1Sol hx₁ ha hsmall)
  have hu2 := (isEq1Sol_iff _ _ _ _).mp (fundSol2_isEq1Sol hx₁ ha hsmall)
  have huF := (isEq1Sol_iff _ _ _ _).mp (partSolF_isEq1Sol hx₁ ha hf hsmall)
  rcases hu1 with ⟨u1', hu1'_cont, hu1'_d, hu1'_linf, hu1'_ftc, hu1'_ae⟩
  rcases hu2 with ⟨u2', hu2'_cont, hu2'_d, hu2'_linf, hu2'_ftc, hu2'_ae⟩
  rcases huF with ⟨uF', huF'_cont, huF'_d, huF'_linf, huF'_ftc, huF'_ae⟩
  simp only [Pi.zero_apply] at hu1'_ftc hu2'_ftc hu1'_ae hu2'_ae
  let u' : ℝ → ℝ := fun t ↦ c₁ * u1' t + c₂ * u2' t + uF' t
  have hcont_gen : ContinuousOn (generalSol a f x₁ c₁ c₂) (Icc 0 x₁) :=
    ((continuousOn_const.mul (continuousOn_fundSol1 hx₁ ha hsmall)).add
      (continuousOn_const.mul (continuousOn_fundSol2 hx₁ ha hsmall))).add
      (continuousOn_partSolF hx₁ ha hf hsmall)
  have hLinf : InLInfOn x₁ (fun t ↦ f t - a t * generalSol a f x₁ c₁ c₂ t) := by
    rw [inLInfOn_def]
    exact ((inLInfOn_def _ _).mp hf).sub ((inLInfOn_def _ _).mp (ha.mul_continuousOn hcont_gen))
  rw [isEq1Sol_iff]
  refine ⟨u', ?_, ?_, hLinf, ?_, ?_⟩
  · exact ((continuousOn_const.mul hu1'_cont).add (continuousOn_const.mul hu2'_cont)).add huF'_cont
  · intro x hx
    have hc1 : HasDerivWithinAt (fun _ : ℝ ↦ c₁) 0 (Icc 0 x₁) x :=
      hasDerivWithinAt_const x (Icc 0 x₁) c₁
    have hc2 : HasDerivWithinAt (fun _ : ℝ ↦ c₂) 0 (Icc 0 x₁) x :=
      hasDerivWithinAt_const x (Icc 0 x₁) c₂
    have hd1 : HasDerivWithinAt (fun t ↦ c₁ * fundSol1 a x₁ t) (c₁ * u1' x) (Icc 0 x₁) x := by
      convert hc1.mul (hu1'_d x hx) using 1; ring
    have hd2 : HasDerivWithinAt (fun t ↦ c₂ * fundSol2 a x₁ t) (c₂ * u2' x) (Icc 0 x₁) x := by
      convert hc2.mul (hu2'_d x hx) using 1; ring
    exact (hd1.add hd2).add (huF'_d x hx)
  · intro y hy
    have hyx₁ : y ≤ x₁ := hy.2
    have hsub : uIcc y x₁ ⊆ uIcc 0 x₁ := by
      rw [uIcc_of_le hyx₁, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hy.1
    have hint1 : IntervalIntegrable (fun t ↦ (0 : ℝ) - a t * fundSol1 a x₁ t) volume y x₁ :=
      (hu1'_linf.intervalIntegrable hx₁).mono_set hsub
    have hint2 : IntervalIntegrable (fun t ↦ (0 : ℝ) - a t * fundSol2 a x₁ t) volume y x₁ :=
      (hu2'_linf.intervalIntegrable hx₁).mono_set hsub
    have hintF : IntervalIntegrable (fun t ↦ f t - a t * partSolF a f x₁ t) volume y x₁ :=
      (huF'_linf.intervalIntegrable hx₁).mono_set hsub
    have hlin : (∫ t in y..x₁, (f t - a t * generalSol a f x₁ c₁ c₂ t)) =
        c₁ * (∫ t in y..x₁, ((0 : ℝ) - a t * fundSol1 a x₁ t)) +
        c₂ * (∫ t in y..x₁, ((0 : ℝ) - a t * fundSol2 a x₁ t)) +
        (∫ t in y..x₁, (f t - a t * partSolF a f x₁ t)) := by
      rw [← intervalIntegral.integral_const_mul c₁ _, ← intervalIntegral.integral_const_mul c₂ _,
        ← intervalIntegral.integral_add (hint1.const_mul c₁) (hint2.const_mul c₂),
        ← intervalIntegral.integral_add ((hint1.const_mul c₁).add (hint2.const_mul c₂)) hintF]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [generalSol_def]
      ring
    rw [hlin, ← hu1'_ftc y hy, ← hu2'_ftc y hy, ← huF'_ftc y hy]
    dsimp only [u']
    ring
  · filter_upwards [hu1'_ae, hu2'_ae, huF'_ae] with x h1 h2 hF
    have hc1 : HasDerivAt (fun _ : ℝ ↦ c₁) 0 x := hasDerivAt_const x c₁
    have hc2 : HasDerivAt (fun _ : ℝ ↦ c₂) 0 x := hasDerivAt_const x c₂
    have hm1 : HasDerivAt (fun t ↦ c₁ * u1' t) (c₁ * (0 - a x * fundSol1 a x₁ x)) x := by
      convert hc1.mul h1 using 1; ring
    have hm2 : HasDerivAt (fun t ↦ c₂ * u2' t) (c₂ * (0 - a x * fundSol2 a x₁ x)) x := by
      convert hc2.mul h2 using 1; ring
    have hd := (hm1.add hm2).add hF
    have heq : c₁ * (0 - a x * fundSol1 a x₁ x) + c₂ * (0 - a x * fundSol2 a x₁ x) +
        (f x - a x * partSolF a f x₁ x) = f x - a x * generalSol a f x₁ c₁ c₂ x := by
      rw [generalSol_def]
      ring
    rwa [heq] at hd

end Papers.arxiv_1407_0537
