module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Baeder, Howard S. Cohl, Hans
   Volkmer, "Generalizations of generating functions for higher continuous hypergeometric
   orthogonal polynomials in the Askey scheme", arXiv:1405.1918,
   https://arxiv.org/abs/1405.1918. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1405_1918.ContinuousDualHahn

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import PaperLib.MeasureTheory.Integral.OrthogonalSeries
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Generalized Continuous Dual Hahn Generating Functions (`arXiv:1405.1918`)

Formalizes Theorems 3.4, 3.5, and 3.6 (Eqs. (3.7), (3.13), (3.20)) of Baeder–Cohl–Volkmer
(`arXiv:1405.1918v1`, Section 3), together with the compiling counterexample to the literal `-d`
upper-parameter typo in Eq. (3.20), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1405.1918».hasSum_cdh_genFun_one`, `Papers.«arxiv-1405.1918».cdh_genFun_one`:
  first generalized generating function (Theorem 3.4, Eq. (3.7)).
* `Papers.«arxiv-1405.1918».hasSum_cdh_genFun_two`, `Papers.«arxiv-1405.1918».cdh_genFun_two`:
  second generalized generating function (Theorem 3.5, Eq. (3.13)).
* `Papers.«arxiv-1405.1918».hasSum_cdh_genFun_three`, `Papers.«arxiv-1405.1918».cdh_genFun_three`:
  third generalized generating function with the repaired upper parameter `c - d` and summation
  index `k` (Theorem 3.6, Eq. (3.20)).
* `Papers.«arxiv-1405.1918».not_cdh_genFun_three_literal_neg_d`: counterexample at
  `a = b = c = d = γ = 1`, `x = 1`, `ρ = 1 / 16` refuting the literal `-d` printing in
  Eq. (3.20).

## Source correspondence

* `higher.tex` (`arXiv:1405.1918v1`):
  * Theorem 3.4 (Eq. (3.7), L585–592): `hasSum_cdh_genFun_one`,
    `cdh_genFun_one`.
  * Theorem 3.5 (Eq. (3.13), L645–653): `hasSum_cdh_genFun_two`,
    `cdh_genFun_two`.
  * Theorem 3.6 (Eq. (3.20), L702–712): `hasSum_cdh_genFun_three`,
    `cdh_genFun_three`, `not_cdh_genFun_three_literal_neg_d`.

## Formalization notes

* In Theorem 3.6 / Eq. (3.20) (L708–710), the summation index is printed as $n = 0$ instead of
  $k = 0$ and the first upper parameter of ${}_2F_1$ is printed as $-d$ instead of $c - d$
  (`not_cdh_genFun_three_literal_neg_d`); repaired in `hasSum_cdh_genFun_three` and
  `cdh_genFun_three`.
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

private lemma add_natCast_ne_zero_of_re_pos' {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    u + (n : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma one_sub_mem_slitPlane' {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw : ‖-w‖ < 1)

private lemma analyticAt_ordinaryHypergeometric_ball' (a b c : ℂ)
    (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ (ordinaryHypergeometric a b c) w := by
  have hnr : Hypergeometric.NonResonantLower ![c] := fun j n ↦ by fin_cases j; exact hc n
  rw [show ordinaryHypergeometric a b c = Hypergeometric.generalized ![a, b] ![c] from
    funext fun u ↦ (Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric _ _ _ _).symm]
  exact Hypergeometric.analyticOnNhd_generalized_ball ![a, b] hnr w hw

private lemma choose_eq_factorial_div' {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : K) = (n ! : K) / ((k ! : K) * ((n - k)! : K)) := by
  have hc : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hc
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero))]
  linear_combination hc

private lemma norm_terminating_3F2_one_le {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    (d f : ℂ) (k m : ℕ) :
    ‖Hypergeometric.generalized ![-(m : ℂ), (k : ℂ) + d, (k : ℂ) + f]
        ![(k : ℂ) + b, (k : ℂ) + c] 1‖ ≤
      max (b.re⁻¹) 1 * max (c.re⁻¹) 1 * (2 : ℝ) ^ m * (1 + (m : ℝ)) ^ (2 + ‖d‖ + ‖f‖) := by
  let Kb := max (b.re⁻¹) 1; let Kc := max (c.re⁻¹) 1
  have hKb : 0 ≤ Kb := zero_le_one.trans (le_max_right _ _)
  have hKc : 0 ≤ Kc := zero_le_one.trans (le_max_right _ _)
  have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := m) (i₀ := 0) (ha := rfl),
    Hypergeometric.terminatingGeneralized_def]
  refine (norm_sum_le _ _).trans ?_
  have hs_le : ∀ s ∈ range (m + 1),
      ‖Hypergeometric.generalizedCoeff ![-(m : ℂ), (k : ℂ) + d, (k : ℂ) + f]
          ![(k : ℂ) + b, (k : ℂ) + c] 1 s‖ ≤
        (m.choose s : ℝ) * (Kb * Kc * (1 + (m : ℝ)) ^ (2 + ‖d‖ + ‖f‖)) := fun s hs ↦ by
    have hsm : (1 : ℝ) + (s : ℝ) ≤ 1 + (m : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (Nat.lt_succ_iff.mp (mem_range.mp hs)) 1
    have hgc : Hypergeometric.generalizedCoeff ![-(m : ℂ), (k : ℂ) + d, (k : ℂ) + f]
          ![(k : ℂ) + b, (k : ℂ) + c] 1 s =
        (-1 : ℂ) ^ s * (m.choose s : ℂ) *
          ((ascPochhammer ℂ s).eval ((k : ℂ) + d) / (ascPochhammer ℂ s).eval ((k : ℂ) + b)) *
          ((ascPochhammer ℂ s).eval ((k : ℂ) + f) / (ascPochhammer ℂ s).eval ((k : ℂ) + c)) := by
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_neg_eq_descPochhammer,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      field_simp [Hypergeometric.ascPochhammer_eval_natCast_add_ne_zero_of_re_pos hb k s,
        Hypergeometric.ascPochhammer_eval_natCast_add_ne_zero_of_re_pos hc k s,
        Nat.cast_ne_zero.mpr s.factorial_ne_zero]
    have h1 := (Hypergeometric.norm_ascPochhammer_add_div_le hb d k s).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsm (by positivity)) hKb)
    have h2 := (Hypergeometric.norm_ascPochhammer_add_div_le hc f k s).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsm (by positivity)) hKc)
    rw [hgc]; simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    calc _ ≤ (m.choose s : ℝ) * (Kb * (1 + (m : ℝ)) ^ (1 + ‖d‖)) *
            (Kc * (1 + (m : ℝ)) ^ (1 + ‖f‖)) := by gcongr
      _ = (m.choose s : ℝ) * (Kb * Kc *
            ((1 + (m : ℝ)) ^ (1 + ‖d‖) * (1 + (m : ℝ)) ^ (1 + ‖f‖))) := by ring
      _ = _ := by rw [← Real.rpow_add h1m, show (1 + ‖d‖) + (1 + ‖f‖) = 2 + ‖d‖ + ‖f‖ by ring]
  refine (sum_le_sum hs_le).trans_eq ?_
  rw [← sum_mul, show (∑ s ∈ range (m + 1), (m.choose s : ℝ)) = (2 : ℝ) ^ m by
    exact_mod_cast Nat.sum_range_choose m]; ring

private lemma exists_sum_norm_connect_one_le (a b c d x : ℂ) :
    ∃ K τ : ℝ, 0 < K ∧ 0 ≤ τ ∧ ∀ n : ℕ,
      (∑ k ∈ range (n + 1),
          ‖(n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
            (ascPochhammer ℂ (n - k)).eval (c - d) *
            (continuousDualHahnPoly a b d k).eval (x ^ 2)‖) ≤
        K * (n ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ τ := by
  obtain ⟨K, σ₀, hK, hS⟩ := exists_norm_cdhPoly_le a b d x
  let σ := max σ₀ 0; let τ := 1 + ‖a + b‖ + ‖c - d‖ + σ
  refine ⟨K, τ, hK, by positivity, fun n ↦ ?_⟩
  have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hterm : ∀ k ∈ range (n + 1),
      ‖(n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ (n - k)).eval (c - d) *
          (continuousDualHahnPoly a b d k).eval (x ^ 2)‖ ≤
        K * (n ! : ℝ) ^ 2 *
          ((1 + (n : ℝ)) ^ ‖a + b‖ * (1 + (n : ℝ)) ^ ‖c - d‖ * (1 + (n : ℝ)) ^ σ) := by
    intro k hk; have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hb1 : ‖(ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b)‖ ≤
        (1 + (n : ℝ)) ^ ‖a + b‖ * ((n ! : ℝ) / (k ! : ℝ)) := by
      rw [show (k : ℂ) + a + b = (k : ℂ) + (a + b) by ring]
      exact Hypergeometric.norm_ascPochhammer_add_sub_le (a + b) hkn
    have h1_sub : (1 : ℝ) + ((n - k : ℕ) : ℝ) ≤ 1 + (n : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (Nat.sub_le n k) 1
    have hb2 := (Hypergeometric.norm_ascPochhammer_le (c - d) (n - k)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1_sub (norm_nonneg _))
        (by positivity))
    have hb3 : ‖(continuousDualHahnPoly a b d k).eval (x ^ 2)‖ ≤
        K * (k ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ σ :=
      (hS k).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (le_max_left _ _)).trans (Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Nat.add_le_add_left hkn 1) (le_max_right _ _))) (by positivity))
    simp only [norm_mul, Complex.norm_natCast]
    calc _ ≤ (n.choose k : ℝ) * ((1 + (n : ℝ)) ^ ‖a + b‖ * ((n ! : ℝ) / (k ! : ℝ))) *
            (((n - k)! : ℝ) * (1 + (n : ℝ)) ^ ‖c - d‖) *
            (K * (k ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ σ) := by gcongr
      _ = _ := by
          rw [choose_eq_factorial_div' hkn]
          field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
            Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]
  refine (sum_le_sum hterm).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul,
    show ((n + 1 : ℕ) : ℝ) = (1 + (n : ℝ)) ^ (1 : ℝ) by rw [Real.rpow_one]; push_cast; ring]
  calc _ = K * (n ! : ℝ) ^ 2 * ((1 + (n : ℝ)) ^ (1 : ℝ) * (1 + (n : ℝ)) ^ ‖a + b‖ *
          (1 + (n : ℝ)) ^ ‖c - d‖ * (1 + (n : ℝ)) ^ σ) := by ring
    _ = _ := by rw [← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n]

private lemma inv_norm_ascPochhammer_mul_le {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (n : ℕ) :
    (‖(ascPochhammer ℂ n).eval u * (ascPochhammer ℂ n).eval v * (n ! : ℂ)‖)⁻¹ ≤
      max 1 (u.re⁻¹) * max 1 (v.re⁻¹) * (1 + (n : ℝ)) ^ (2 : ℝ) / (n ! : ℝ) ^ 3 := by
  have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hb := Hypergeometric.inv_norm_ascPochhammer_le hu n
  have hc := Hypergeometric.inv_norm_ascPochhammer_le hv n
  rw [norm_mul, norm_mul, Complex.norm_natCast, mul_inv, mul_inv]
  calc _ ≤ (max 1 (u.re⁻¹) * (1 + (n : ℝ)) / (n ! : ℝ)) *
          (max 1 (v.re⁻¹) * (1 + (n : ℝ)) / (n ! : ℝ)) * (n ! : ℝ)⁻¹ := by gcongr
    _ = _ := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp [hnf.ne']

/-- First generalized generating function for continuous dual Hahn polynomials (`HasSum` form):
for `‖ρ‖ < 1`, `0 < (a + b).re`, and any `x d f : ℂ`,
`∑' k, (S_k(x^2; a, d, f) * ρ^k / ((a + b)_k * k!)) * ₂F₁(b - f, k + a + d; k + a + b; ρ) =
(1 - ρ)^(-d + i x) * ₂F₁(a + i x, b + i x; a + b; ρ)`. -/
theorem hasSum_cdh_genFun_one {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℂ) {a b : ℂ}
    (hab : 0 < (a + b).re) (d f : ℂ) :
    HasSum
      (fun k : ℕ ↦
        (continuousDualHahnPoly a d f k).eval (x ^ 2) * ρ ^ k /
          ((ascPochhammer ℂ k).eval (a + b) * (k ! : ℂ)) *
          ordinaryHypergeometric (b - f) ((k : ℂ) + a + d) ((k : ℂ) + a + b) ρ)
      ((1 - ρ) ^ (-d + Complex.I * x) *
        ordinaryHypergeometric (a + Complex.I * x) (b + Complex.I * x) (a + b) ρ) := by
  let c : ℂ := ((max 0 (-a.re) + 1 : ℝ) : ℂ)
  have hac : 0 < (a + c).re := by
    simp only [c, Complex.add_re, Complex.ofReal_re]; linarith [le_max_right (0 : ℝ) (-a.re)]
  let term : ℕ → ℂ → ℂ := fun k w ↦
    (continuousDualHahnPoly a d f k).eval (x ^ 2) * w ^ k /
      ((ascPochhammer ℂ k).eval (a + b) * (k ! : ℂ)) *
      ordinaryHypergeometric (b - f) ((k : ℂ) + a + d) ((k : ℂ) + a + b) w
  let LHS : ℂ → ℂ := fun w ↦
    (1 - w) ^ (-d + Complex.I * x) *
      ordinaryHypergeometric (a + Complex.I * x) (b + Complex.I * x) (a + b) w
  obtain ⟨K, σ₀, hK, hS⟩ := exists_norm_cdhPoly_le a d f x
  let σ := max σ₀ 0; let K₁ := max 1 ((a + b).re⁻¹); let Kb := max ((a + b).re⁻¹) 1
  have hsmall : ∀ w : ℂ, ‖w‖ < 1 / 4 → (∑' k : ℕ, term k w) = LHS w := by
    intro w hw; have hw1 : ‖w‖ < 1 := by linarith
    have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane' hw1)
    let A : ℕ → ℕ → ℂ := fun n k ↦
      if k ≤ n then
        w ^ n / ((ascPochhammer ℂ n).eval (a + b) * (n ! : ℂ)) *
          ((n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
            (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + c) *
            Hypergeometric.generalized
              ![(k : ℂ) - (n : ℂ), (k : ℂ) + a + d, (k : ℂ) + a + f]
              ![(k : ℂ) + a + b, (k : ℂ) + a + c] 1 *
            (continuousDualHahnPoly a d f k).eval (x ^ 2))
      else 0
    have hA_row (n : ℕ) : ∑ k ∈ range (n + 1), A n k =
        (continuousDualHahnPoly a b c n).eval (x ^ 2) /
          ((ascPochhammer ℂ n).eval (a + b) * (n ! : ℂ)) * w ^ n := by
      have habn := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab n
      have hacn := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac n
      rw [cdh_connect_two a b c d f x n habn hacn, sum_div, sum_mul]
      exact sum_congr rfl fun k hk ↦ by
        simp only [A, Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte]; ring
    have hA_abs : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖A n k‖) := by
      let Kc := max ((a + c).re⁻¹) 1
      let τ := 1 + (‖a + b‖ + ‖a + c‖ + σ) + (2 + ‖a + d‖ + ‖a + f‖)
      refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((Hypergeometric.summable_one_add_nat_rpow_mul_pow τ (ρ := (4 : ℂ) * w)
          (by simp; linarith)).mul_left (K₁ * K * Kb * Kc))
      have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
      have hnf_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
      have hcn_le : ‖w ^ n / ((ascPochhammer ℂ n).eval (a + b) * (n ! : ℂ))‖ ≤
          K₁ * (1 + (n : ℝ)) * ‖w‖ ^ n / (n ! : ℝ) ^ 2 := by
        have hinv := Hypergeometric.inv_norm_ascPochhammer_le hab n
        rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_eq_mul_inv, mul_inv]
        calc _ ≤ ‖w‖ ^ n * ((K₁ * (1 + (n : ℝ)) / (n ! : ℝ)) * (n ! : ℝ)⁻¹) := by gcongr
          _ = _ := by field_simp [hnf_pos.ne']
      have hterm : ∀ k ∈ range (n + 1), ‖A n k‖ ≤
          (n.choose k : ℝ) * (K₁ * K * Kb * Kc * (1 + (n : ℝ)) ^ τ * (2 : ℝ) ^ n * ‖w‖ ^ n) := by
        intro k hk; have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hb1 : ‖(ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b)‖ ≤
            (1 + (n : ℝ)) ^ ‖a + b‖ * ((n ! : ℝ) / (k ! : ℝ)) := by
          rw [show (k : ℂ) + a + b = (k : ℂ) + (a + b) by ring]
          exact Hypergeometric.norm_ascPochhammer_add_sub_le (a + b) hkn
        have hb2 : ‖(ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + c)‖ ≤
            (1 + (n : ℝ)) ^ ‖a + c‖ * ((n ! : ℝ) / (k ! : ℝ)) := by
          rw [show (k : ℂ) + a + c = (k : ℂ) + (a + c) by ring]
          exact Hypergeometric.norm_ascPochhammer_add_sub_le (a + c) hkn
        have hb3 : ‖(continuousDualHahnPoly a d f k).eval (x ^ 2)‖ ≤
            K * (k ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ σ :=
          (hS k).trans (mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
              (le_max_left _ _)).trans (Real.rpow_le_rpow (by positivity)
                (by exact_mod_cast Nat.add_le_add_left hkn 1) (le_max_right _ _)))
            (by positivity))
        have hbnk : ‖Hypergeometric.generalized
              ![(k : ℂ) - (n : ℂ), (k : ℂ) + a + d, (k : ℂ) + a + f]
              ![(k : ℂ) + a + b, (k : ℂ) + a + c] 1‖ ≤
            Kb * Kc * (2 : ℝ) ^ n * (1 + (n : ℝ)) ^ (2 + ‖a + d‖ + ‖a + f‖) := by
          have h0 := norm_terminating_3F2_one_le hab hac (a + d) (a + f) k (n - k)
          rw [show -((n - k : ℕ) : ℂ) = (k : ℂ) - (n : ℂ) by rw [Nat.cast_sub hkn]; ring,
            show (k : ℂ) + (a + d) = (k : ℂ) + a + d by ring,
            show (k : ℂ) + (a + f) = (k : ℂ) + a + f by ring,
            show (k : ℂ) + (a + b) = (k : ℂ) + a + b by ring,
            show (k : ℂ) + (a + c) = (k : ℂ) + a + c by ring] at h0
          have h2nk : (2 : ℝ) ^ (n - k) ≤ (2 : ℝ) ^ n :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le n k)
          have h1nk : (1 + ((n - k : ℕ) : ℝ)) ^ (2 + ‖a + d‖ + ‖a + f‖) ≤
              (1 + (n : ℝ)) ^ (2 + ‖a + d‖ + ‖a + f‖) :=
            Real.rpow_le_rpow (by positivity)
              (by exact_mod_cast Nat.add_le_add_left (Nat.sub_le n k) 1) (by positivity)
          have hKb : 0 ≤ Kb := zero_le_one.trans (le_max_right _ _)
          have hKc : 0 ≤ Kc := zero_le_one.trans (le_max_right _ _)
          exact h0.trans (by dsimp only [Kb, Kc] at hKb hKc ⊢; gcongr)
        simp only [A, hkn, ↓reduceIte, norm_mul, Complex.norm_natCast]
        calc _ ≤ (K₁ * (1 + (n : ℝ)) * ‖w‖ ^ n / (n ! : ℝ) ^ 2) *
                ((n.choose k : ℝ) * ((1 + (n : ℝ)) ^ ‖a + b‖ * ((n ! : ℝ) / (k ! : ℝ))) *
                  ((1 + (n : ℝ)) ^ ‖a + c‖ * ((n ! : ℝ) / (k ! : ℝ))) *
                  (Kb * Kc * (2 : ℝ) ^ n * (1 + (n : ℝ)) ^ (2 + ‖a + d‖ + ‖a + f‖)) *
                  (K * (k ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ σ)) := by gcongr
          _ = (n.choose k : ℝ) * (K₁ * K * Kb * Kc *
                ((1 + (n : ℝ)) ^ (1 : ℝ) * ((1 + (n : ℝ)) ^ ‖a + b‖ * (1 + (n : ℝ)) ^ ‖a + c‖ *
                  (1 + (n : ℝ)) ^ σ) * (1 + (n : ℝ)) ^ (2 + ‖a + d‖ + ‖a + f‖)) *
                (2 : ℝ) ^ n * ‖w‖ ^ n) := by
              rw [Real.rpow_one]
              field_simp [hnf_pos.ne', Nat.cast_ne_zero.mpr k.factorial_ne_zero]
          _ = _ := by
              rw [← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n,
                ← Real.rpow_add h1n]
      refine (sum_le_sum hterm).trans_eq ?_
      rw [← sum_mul, show (∑ k ∈ range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n by
        exact_mod_cast Nat.sum_range_choose n, norm_mul, Complex.norm_ofNat, mul_pow,
        show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]]; ring
    obtain ⟨_, _, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
    have hinner (k : ℕ) : (∑' m : ℕ, A (k + m) k) = (1 - w) ^ (d - c) * term k w := by
      have hk_ab : 0 < ((k : ℂ) + a + b).re := by
        rw [show (k : ℂ) + a + b = (k : ℂ) + (a + b) by ring, Complex.add_re, Complex.natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk_ac : 0 < ((k : ℂ) + a + c).re := by
        rw [show (k : ℂ) + a + c = (k : ℂ) + (a + c) by ring, Complex.add_re, Complex.natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hterm_km (m : ℕ) : A (k + m) k =
          ((continuousDualHahnPoly a d f k).eval (x ^ 2) * w ^ k /
            ((ascPochhammer ℂ k).eval (a + b) * (k ! : ℂ))) *
          (w ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval ((k : ℂ) + a + c) *
            Hypergeometric.generalized ![-(m : ℂ), (k : ℂ) + a + d, (k : ℂ) + a + f]
              ![(k : ℂ) + a + b, (k : ℂ) + a + c] 1) := by
        have hle : k ≤ k + m := Nat.le_add_right k m
        have hch := choose_eq_factorial_div' (K := ℂ) hle; rw [Nat.add_sub_cancel_left] at hch
        simp only [A, hle, ↓reduceIte, Nat.add_sub_cancel_left,
          show (k : ℂ) - ((k + m : ℕ) : ℂ) = -(m : ℂ) by push_cast; ring]
        rw [hch, Hypergeometric.ascPochhammer_eval_add k m (a + b),
          show a + b + (k : ℂ) = (k : ℂ) + a + b by ring, pow_add]
        field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
          Nat.cast_ne_zero.mpr m.factorial_ne_zero,
          Nat.cast_ne_zero.mpr (k + m).factorial_ne_zero,
          Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab k,
          Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hk_ab m]
      simp_rw [hterm_km]; rw [tsum_mul_left]
      have haux := cdh_aux_series_eq hk_ab hk_ac hw1 (d := (k : ℂ) + a + d) (f := (k : ℂ) + a + f)
      rw [show ((k : ℂ) + a + b) - ((k : ℂ) + a + f) = b - f by ring,
        show ((k : ℂ) + a + d) - ((k : ℂ) + a + c) = d - c by ring] at haux
      rw [← haux]; dsimp only [term]; ring
    have hgf1 := (hasSum_continuousDualHahnPoly_genFun a b c x w hw1
      (add_natCast_ne_zero_of_re_pos' hab)).tsum_eq
    simp_rw [← hA_row] at hgf1; rw [hswap] at hgf1; simp_rw [hinner] at hgf1
    rw [tsum_mul_left] at hgf1
    apply mul_left_cancel₀ (fun h0 ↦ h1w ((Complex.cpow_eq_zero_iff _ _).mp h0).1)
    rw [hgf1]; dsimp only [LHS]
    rw [← mul_assoc, ← Complex.cpow_add _ _ h1w,
      show (d - c) + (-d + Complex.I * x) = -c + Complex.I * x by ring]
  let r : ℝ := max (1 / 3) ((‖ρ‖ + 1) / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt1 : r < 1 := max_lt (by norm_num) (by linarith)
  have hhg_maj : Summable (fun m : ℕ ↦
      Kb * ((1 + (m : ℝ)) ^ (1 + ‖a + d‖ + ‖b - f‖) * r ^ m)) :=
    ((Hypergeometric.summable_one_add_nat_rpow_mul_pow (1 + ‖a + d‖ + ‖b - f‖) (ρ := (r : ℂ))
      (by simp [abs_of_pos hr_pos, hr_lt1])).mul_left Kb).congr fun _ ↦ by
        simp [abs_of_pos hr_pos]
  let M_hg := ∑' m : ℕ, Kb * ((1 + (m : ℝ)) ^ (1 + ‖a + d‖ + ‖b - f‖) * r ^ m)
  have hM_hg : 0 ≤ M_hg := tsum_nonneg fun _ ↦ by positivity
  have hhg_bound (k : ℕ) (w : ℂ) (hw : ‖w‖ ≤ r) :
      ‖ordinaryHypergeometric (b - f) ((k : ℂ) + a + d) ((k : ℂ) + a + b) w‖ ≤ M_hg := by
    refine (hasSum_ordinaryHypergeometric (b - f) ((k : ℂ) + a + d) ((k : ℂ) + a + b)
      (hw.trans_lt hr_lt1)).norm_le_of_bounded hhg_maj.hasSum fun m ↦ ?_
    have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    have hbf := Hypergeometric.norm_ascPochhammer_div_factorial_le (b - f) m
    have hdiv := Hypergeometric.norm_ascPochhammer_add_div_le hab (a + d) k m
    have hw_pow : ‖w‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg w) hw m
    rw [show ordinaryHypergeometricCoefficient (b - f) ((k : ℂ) + a + d) ((k : ℂ) + a + b) m *
        w ^ m = ((ascPochhammer ℂ m).eval (b - f) / (m ! : ℂ)) *
          ((ascPochhammer ℂ m).eval ((k : ℂ) + (a + d)) /
            (ascPochhammer ℂ m).eval ((k : ℂ) + (a + b))) * w ^ m by
        simp only [ordinaryHypergeometricCoefficient,
          show (k : ℂ) + (a + d) = (k : ℂ) + a + d by ring,
          show (k : ℂ) + (a + b) = (k : ℂ) + a + b by ring]; ring,
      norm_mul, norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    calc _ ≤ (1 + (m : ℝ)) ^ ‖b - f‖ * (Kb * (1 + (m : ℝ)) ^ (1 + ‖a + d‖)) * r ^ m := by gcongr
      _ = Kb * (((1 + (m : ℝ)) ^ (1 + ‖a + d‖) * (1 + (m : ℝ)) ^ ‖b - f‖) * r ^ m) := by ring
      _ = _ := by rw [← Real.rpow_add h1m]
  let u : ℕ → ℝ := fun k ↦ (K * K₁ * M_hg) * ((1 + (k : ℝ)) ^ (σ + 1) * r ^ k)
  have hu_sum : Summable u :=
    ((Hypergeometric.summable_one_add_nat_rpow_mul_pow (σ + 1) (ρ := (r : ℂ))
      (by simp [abs_of_pos hr_pos, hr_lt1])).mul_left (K * K₁ * M_hg)).congr fun _ ↦ by
        simp [u, abs_of_pos hr_pos]
  have hterm_le (k : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r) : ‖term k w‖ ≤ u k := by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    have hSk : ‖(continuousDualHahnPoly a d f k).eval (x ^ 2)‖ ≤
        K * (k ! : ℝ) ^ 2 * (1 + (k : ℝ)) ^ σ :=
      (hS k).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (le_max_left _ _)) (by positivity))
    have hinv := Hypergeometric.inv_norm_ascPochhammer_le hab k
    have hhg := hhg_bound k w hw.le
    have hw_pow : ‖w‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg w) hw.le k
    dsimp only [term, u]
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      div_eq_mul_inv, mul_inv]
    calc _ ≤ (K * (k ! : ℝ) ^ 2 * (1 + (k : ℝ)) ^ σ) * r ^ k *
            ((K₁ * (1 + (k : ℝ)) / (k ! : ℝ)) * (k ! : ℝ)⁻¹) * M_hg := by gcongr
      _ = (K * K₁ * M_hg) * (((1 + (k : ℝ)) ^ σ * (1 + (k : ℝ)) ^ (1 : ℝ)) * r ^ k) := by
          rw [Real.rpow_one]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
      _ = _ := by rw [← Real.rpow_add h1k]
  have hterm_diff (k : ℕ) : DifferentiableOn ℂ (term k) (Metric.ball 0 r) := fun w hw ↦ by
    have hk_ab : 0 < ((k : ℂ) + a + b).re := by
      rw [show (k : ℂ) + a + b = (k : ℂ) + (a + b) by ring, Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : AnalyticAt ℂ (fun z ↦ ((continuousDualHahnPoly a d f k).eval (x ^ 2) /
        ((ascPochhammer ℂ k).eval (a + b) * (k ! : ℂ))) * z ^ k) w :=
      analyticAt_const.mul (analyticAt_id.pow k)
    refine ((h1.mul (analyticAt_ordinaryHypergeometric_ball' (b - f) ((k : ℂ) + a + d)
      ((k : ℂ) + a + b) (add_natCast_ne_zero_of_re_pos' hk_ab)
      (Metric.ball_subset_ball hr_lt1.le hw))).congr ?_).differentiableAt.differentiableWithinAt
    filter_upwards with z; simp only [Pi.mul_apply, term]; ring
  have hRHS_ana : AnalyticOnNhd ℂ (fun w ↦ ∑' k : ℕ, term k w) (Metric.ball 0 r) :=
    (Complex.differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball
      hterm_le).analyticOnNhd Metric.isOpen_ball
  have hLHS_ana : AnalyticOnNhd ℂ LHS (Metric.ball 0 r) := fun w hw ↦ by
    have hwb := Metric.ball_subset_ball hr_lt1.le hw
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
      (one_sub_mem_slitPlane' (by simpa using hwb))).mul
      (analyticAt_ordinaryHypergeometric_ball' _ _ _ (add_natCast_ne_zero_of_re_pos' hab) hwb)
  have heq_on := hRHS_ana.eqOn_of_preconnected_of_eventuallyEq hLHS_ana
    (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr_pos)
    (by filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
        exact hsmall w (by simpa using hw))
  have hρ_mem : ρ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (by linarith) (le_max_right (1 / 3) ((‖ρ‖ + 1) / 2))
  change HasSum (fun k ↦ term k ρ) (LHS ρ)
  rw [show LHS ρ = ∑' k : ℕ, term k ρ from (heq_on hρ_mem).symm]
  exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ hterm_le k ρ hρ_mem) hu_sum).of_norm.hasSum

/-- First generalized generating function for continuous dual Hahn polynomials (`tsum` form). -/
theorem cdh_genFun_one {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℂ) {a b : ℂ}
    (hab : 0 < (a + b).re) (d f : ℂ) :
    (1 - ρ) ^ (-d + Complex.I * x) *
        ordinaryHypergeometric (a + Complex.I * x) (b + Complex.I * x) (a + b) ρ =
      ∑' k : ℕ,
        (continuousDualHahnPoly a d f k).eval (x ^ 2) * ρ ^ k /
          ((ascPochhammer ℂ k).eval (a + b) * (k ! : ℂ)) *
          ordinaryHypergeometric (b - f) ((k : ℂ) + a + d) ((k : ℂ) + a + b) ρ :=
  (hasSum_cdh_genFun_one hρ x hab d f).tsum_eq.symm

private lemma hasSum_cdh_connect_one_col (x a b c d : ℂ)
    (hab : 0 < (a + b).re) (hac : 0 < (a + c).re)
    (w : ℕ → ℂ) {W : ℂ}
    (hw_maj : ∀ τ : ℝ, 0 ≤ τ → Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (2 + τ) *
      (‖w n‖ / (n ! : ℝ) ^ 3 * (n ! : ℝ) ^ 2)))
    (hrow_sum : HasSum (fun n : ℕ ↦ w n * (continuousDualHahnPoly a b c n).eval (x ^ 2) /
        ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) * (n ! : ℂ))) W)
    {col : ℕ → ℂ}
    (hcol : ∀ k : ℕ, (∑' m : ℕ,
        w (k + m) / ((ascPochhammer ℂ (k + m)).eval (a + b) *
          (ascPochhammer ℂ (k + m)).eval (a + c) * ((k + m)! : ℂ)) *
        (((k + m).choose k : ℂ) * (ascPochhammer ℂ m).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ m).eval (c - d) * (continuousDualHahnPoly a b d k).eval (x ^ 2))) =
      col k) :
    HasSum col W := by
  let A : ℕ → ℕ → ℂ := fun n k ↦
    if k ≤ n then
      w n / ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) * (n ! : ℂ)) *
        ((n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ (n - k)).eval (c - d) * (continuousDualHahnPoly a b d k).eval (x ^ 2))
    else 0
  have hA_row (n : ℕ) : ∑ k ∈ range (n + 1), A n k =
      w n * (continuousDualHahnPoly a b c n).eval (x ^ 2) /
        ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) * (n ! : ℂ)) := by
    rw [cdh_connect_one a b c d x n (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab n)
      (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac n), mul_sum, sum_div]
    exact sum_congr rfl fun k hk ↦ by
      simp only [A, Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte]; ring
  obtain ⟨K, τ, _, hτ, hconn⟩ := exists_sum_norm_connect_one_le a b c d x
  let Kb := max 1 ((a + b).re⁻¹); let Kc := max 1 ((a + c).re⁻¹)
  have hA_abs : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖A n k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hw_maj τ hτ).mul_left (Kb * Kc * K))
    have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have hinv := inv_norm_ascPochhammer_mul_le hab hac n
    rw [show (∑ k ∈ range (n + 1), ‖A n k‖) =
        ‖w n / ((ascPochhammer ℂ n).eval (a + b) *
          (ascPochhammer ℂ n).eval (a + c) * (n ! : ℂ))‖ *
        ∑ k ∈ range (n + 1),
          ‖(n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
            (ascPochhammer ℂ (n - k)).eval (c - d) *
            (continuousDualHahnPoly a b d k).eval (x ^ 2)‖ by
        rw [mul_sum]; exact sum_congr rfl fun k hk ↦ by
          simp only [A, Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte, norm_mul],
      norm_div, div_eq_mul_inv]
    calc _ ≤ (‖w n‖ * (Kb * Kc * (1 + (n : ℝ)) ^ (2 : ℝ) / (n ! : ℝ) ^ 3)) *
            (K * (n ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ τ) := by gcongr; exact hconn n
      _ = (Kb * Kc * K) * (((1 + (n : ℝ)) ^ (2 : ℝ) * (1 + (n : ℝ)) ^ τ) *
            (‖w n‖ / (n ! : ℝ) ^ 3 * (n ! : ℝ) ^ 2)) := by ring
      _ = _ := by rw [← Real.rpow_add h1n]
  obtain ⟨_, hcol_sum, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
  have hinner (k : ℕ) : (∑' m : ℕ, A (k + m) k) = col k := by
    rw [← hcol k]; congr 1; ext m; simp [A, Nat.le_add_right k m]
  have heq := hrow_sum.tsum_eq
  simp_rw [← hA_row] at heq; rw [hswap, tsum_congr hinner] at heq
  rw [← heq]; exact (hcol_sum.congr hinner).hasSum

private lemma cdh_connect_one_col_term {a b c d x : ℂ} (hab : 0 < (a + b).re)
    (hac : 0 < (a + c).re) (w_k w_m : ℂ) (k m : ℕ) :
    (w_k * w_m) / ((ascPochhammer ℂ (k + m)).eval (a + b) *
      (ascPochhammer ℂ (k + m)).eval (a + c) * ((k + m)! : ℂ)) *
      (((k + m).choose k : ℂ) * (ascPochhammer ℂ m).eval ((k : ℂ) + a + b) *
        (ascPochhammer ℂ m).eval (c - d) * (continuousDualHahnPoly a b d k).eval (x ^ 2)) =
    (w_k * (continuousDualHahnPoly a b d k).eval (x ^ 2) /
      ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) * (k ! : ℂ))) *
      ((ascPochhammer ℂ m).eval (c - d) /
        ((ascPochhammer ℂ m).eval ((k : ℂ) + a + c) * (m ! : ℂ)) * w_m) := by
  have hle : k ≤ k + m := Nat.le_add_right k m
  have hch := choose_eq_factorial_div' (K := ℂ) hle; rw [Nat.add_sub_cancel_left] at hch
  have habm := Hypergeometric.ascPochhammer_eval_natCast_add_ne_zero_of_re_pos hab k m
  have hacm := Hypergeometric.ascPochhammer_eval_natCast_add_ne_zero_of_re_pos hac k m
  rw [show (k : ℂ) + (a + b) = (k : ℂ) + a + b by ring] at habm
  rw [show (k : ℂ) + (a + c) = (k : ℂ) + a + c by ring] at hacm
  rw [hch, Hypergeometric.ascPochhammer_eval_add k m (a + b),
    Hypergeometric.ascPochhammer_eval_add k m (a + c),
    show a + b + (k : ℂ) = (k : ℂ) + a + b by ring,
    show a + c + (k : ℂ) = (k : ℂ) + a + c by ring]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (k + m).factorial_ne_zero,
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab k,
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac k, habm, hacm]

/-- Second generalized generating function for continuous dual Hahn polynomials (`HasSum` form):
for any `ρ x d : ℂ` and `0 < (a + b).re`, `0 < (a + c).re`,
`∑' k, (ρ^k S_k(x^2; a, b, d) / ((a + b)_k (a + c)_k k!)) * ₁F₁(c - d; k + a + c; ρ) =
exp(ρ) * ₂F₂(a + i x, a - i x; a + b, a + c; -ρ)`. -/
theorem hasSum_cdh_genFun_two (ρ x : ℂ) {a b c : ℂ}
    (hab : 0 < (a + b).re) (hac : 0 < (a + c).re) (d : ℂ) :
    HasSum
      (fun k : ℕ ↦
        ρ ^ k * (continuousDualHahnPoly a b d k).eval (x ^ 2) /
          ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) * (k ! : ℂ)) *
          Complex.kummerM (c - d) ((k : ℂ) + a + c) ρ)
      (Complex.exp ρ *
        Hypergeometric.generalized
          ![a + Complex.I * x, a - Complex.I * x] ![a + b, a + c] (-ρ)) := by
  refine hasSum_cdh_connect_one_col x a b c d hab hac (fun n ↦ ρ ^ n) ?_ ?_ ?_
  · intro τ _
    refine (Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial (2 + τ)
      (norm_nonneg ρ)).congr fun n ↦ ?_
    have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    rw [norm_pow]; field_simp [hnf.ne']
  · simpa only [mul_comm (ρ ^ _), div_mul_eq_mul_div] using
      hasSum_cdhPoly_genFun_four a b c x ρ
        (add_natCast_ne_zero_of_re_pos' hab) (add_natCast_ne_zero_of_re_pos' hac)
  · intro k
    have hcol : (fun m : ℕ ↦
        ρ ^ (k + m) / ((ascPochhammer ℂ (k + m)).eval (a + b) *
          (ascPochhammer ℂ (k + m)).eval (a + c) * ((k + m)! : ℂ)) *
        (((k + m).choose k : ℂ) * (ascPochhammer ℂ m).eval ((k : ℂ) + a + b) *
           (ascPochhammer ℂ m).eval (c - d) * (continuousDualHahnPoly a b d k).eval (x ^ 2))) =
        fun m ↦ (ρ ^ k * (continuousDualHahnPoly a b d k).eval (x ^ 2) /
          ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) * (k ! : ℂ))) *
          ((ascPochhammer ℂ m).eval (c - d) /
            ((ascPochhammer ℂ m).eval ((k : ℂ) + a + c) * (m ! : ℂ)) * ρ ^ m) := by
      ext m; rw [pow_add, cdh_connect_one_col_term hab hac (ρ ^ k) (ρ ^ m) k m]
    rw [hcol, tsum_mul_left, ← Complex.kummerM_def]

/-- Second generalized generating function for continuous dual Hahn polynomials (`tsum` form). -/
theorem cdh_genFun_two (ρ x : ℂ) {a b c : ℂ}
    (hab : 0 < (a + b).re) (hac : 0 < (a + c).re) (d : ℂ) :
    Complex.exp ρ *
        Hypergeometric.generalized ![a + Complex.I * x, a - Complex.I * x] ![a + b, a + c] (-ρ) =
      ∑' k : ℕ,
        ρ ^ k * (continuousDualHahnPoly a b d k).eval (x ^ 2) /
          ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) * (k ! : ℂ)) *
          Complex.kummerM (c - d) ((k : ℂ) + a + c) ρ :=
  (hasSum_cdh_genFun_two ρ x hab hac d).tsum_eq.symm

/-- Third generalized generating function for continuous dual Hahn polynomials (`HasSum` form,
with the repaired upper parameter `c - d` and summation index `k`): for `‖ρ‖ < 1`, any `x γ d`,
and `0 < (a + b).re`, `0 < (a + c).re`,
`∑' k, ((γ)_k ρ^k / ((a + b)_k (a + c)_k k!)) * ₂F₁(c - d, γ + k; k + a + c; ρ) *
S_k(x^2; a, b, d) = (1 - ρ)^(-γ) * ₃F₂(γ, a + i x, a - i x; a + b, a + c; ρ / (ρ - 1))`. -/
theorem hasSum_cdh_genFun_three {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x γ : ℂ) {a b c : ℂ}
    (hab : 0 < (a + b).re) (hac : 0 < (a + c).re) (d : ℂ) :
    HasSum
      (fun k : ℕ ↦
        (ascPochhammer ℂ k).eval γ * ρ ^ k /
          ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) * (k ! : ℂ)) *
          ordinaryHypergeometric (c - d) (γ + (k : ℂ)) ((k : ℂ) + a + c) ρ *
          (continuousDualHahnPoly a b d k).eval (x ^ 2))
      ((1 - ρ) ^ (-γ) *
        Hypergeometric.generalizedSlit ![γ, a + Complex.I * x, a - Complex.I * x]
          ![a + b, a + c] (ρ / (ρ - 1))) := by
  refine hasSum_cdh_connect_one_col x a b c d hab hac
    (fun n ↦ (ascPochhammer ℂ n).eval γ * ρ ^ n) ?_ ?_ ?_
  · intro τ _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (Hypergeometric.summable_one_add_nat_rpow_mul_pow (2 + τ + ‖γ‖) hρ)
    have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hg := Hypergeometric.norm_ascPochhammer_le γ n
    rw [norm_mul, norm_pow]
    calc _ ≤ (1 + (n : ℝ)) ^ (2 + τ) *
            (((n ! : ℝ) * (1 + (n : ℝ)) ^ ‖γ‖ * ‖ρ‖ ^ n) / (n ! : ℝ) ^ 3 * (n ! : ℝ) ^ 2) := by
          gcongr
      _ = ((1 + (n : ℝ)) ^ (2 + τ) * (1 + (n : ℝ)) ^ ‖γ‖) * ‖ρ‖ ^ n := by
          field_simp [hnf.ne']
      _ = _ := by rw [← Real.rpow_add h1n]
  · simpa only [mul_comm (ρ ^ _), div_mul_eq_mul_div, mul_assoc] using
      hasSum_cdhPoly_genFun_five a b c γ x ρ hρ
        (add_natCast_ne_zero_of_re_pos' hab) (add_natCast_ne_zero_of_re_pos' hac)
  · intro k
    have hcol : (fun m : ℕ ↦
        (ascPochhammer ℂ (k + m)).eval γ * ρ ^ (k + m) /
          ((ascPochhammer ℂ (k + m)).eval (a + b) *
            (ascPochhammer ℂ (k + m)).eval (a + c) * ((k + m)! : ℂ)) *
        (((k + m).choose k : ℂ) * (ascPochhammer ℂ m).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ m).eval (c - d) * (continuousDualHahnPoly a b d k).eval (x ^ 2))) =
        fun m ↦ ((ascPochhammer ℂ k).eval γ * ρ ^ k /
          ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) * (k ! : ℂ)) *
          (continuousDualHahnPoly a b d k).eval (x ^ 2)) *
          (ordinaryHypergeometricCoefficient (c - d) (γ + (k : ℂ))
            ((k : ℂ) + a + c) m * ρ ^ m) := by
      ext m
      rw [Hypergeometric.ascPochhammer_eval_add k m γ, pow_add,
        show (ascPochhammer ℂ k).eval γ * (ascPochhammer ℂ m).eval (γ + (k : ℂ)) *
          (ρ ^ k * ρ ^ m) = ((ascPochhammer ℂ k).eval γ * ρ ^ k) *
          ((ascPochhammer ℂ m).eval (γ + (k : ℂ)) * ρ ^ m) by ring,
        cdh_connect_one_col_term hab hac]
      simp only [ordinaryHypergeometricCoefficient]; ring
    rw [hcol, tsum_mul_left,
      (hasSum_ordinaryHypergeometric (c - d) (γ + (k : ℂ)) ((k : ℂ) + a + c) hρ).tsum_eq]; ring

/-- Third generalized generating function for continuous dual Hahn polynomials (`tsum` form, with
the repaired upper parameter `c - d` and summation index `k`). -/
theorem cdh_genFun_three {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x γ : ℂ) {a b c : ℂ}
    (hab : 0 < (a + b).re) (hac : 0 < (a + c).re) (d : ℂ) :
    (1 - ρ) ^ (-γ) *
        Hypergeometric.generalizedSlit ![γ, a + Complex.I * x, a - Complex.I * x]
          ![a + b, a + c] (ρ / (ρ - 1)) =
      ∑' k : ℕ,
        (ascPochhammer ℂ k).eval γ * ρ ^ k /
          ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) * (k ! : ℂ)) *
          ordinaryHypergeometric (c - d) (γ + (k : ℂ)) ((k : ℂ) + a + c) ρ *
          (continuousDualHahnPoly a b d k).eval (x ^ 2) :=
  (hasSum_cdh_genFun_three hρ x γ hab hac d).tsum_eq.symm

/-- Counterexample to the literal `-d` upper parameter in the third generalized generating
function: at `a = b = c = d = γ = 1`, `x = 1`, and `ρ = 1 / 16` (satisfying `‖ρ‖ < 1`, `x > 0`,
and `IsConjPairMultiset {1, 1, 1}`), the left-hand side does not equal the series with `-d`. -/
theorem not_cdh_genFun_three_literal_neg_d :
    ‖(1 / 16 : ℂ)‖ < 1 ∧ (0 : ℝ) < 1 ∧
      IsConjPairMultiset ({(1 : ℂ), (1 : ℂ), (1 : ℂ)} : Multiset ℂ) ∧
      (1 - (1 / 16 : ℂ)) ^ (-(1 : ℂ)) *
          Hypergeometric.generalizedSlit
            ![(1 : ℂ), (1 : ℂ) + Complex.I * ((1 : ℝ) : ℂ), (1 : ℂ) - Complex.I * ((1 : ℝ) : ℂ)]
            ![(1 : ℂ) + 1, (1 : ℂ) + 1] ((1 / 16 : ℂ) / ((1 / 16 : ℂ) - 1)) ≠
        ∑' k : ℕ,
          (ascPochhammer ℂ k).eval (1 : ℂ) * (1 / 16 : ℂ) ^ k /
            ((ascPochhammer ℂ k).eval ((1 : ℂ) + 1) *
              (ascPochhammer ℂ k).eval ((1 : ℂ) + 1) * (k ! : ℂ)) *
            ordinaryHypergeometric (-(1 : ℂ)) ((1 : ℂ) + (k : ℂ)) ((k : ℂ) + (1 : ℂ) + 1)
              (1 / 16 : ℂ) *
            (continuousDualHahnPoly 1 1 1 k).eval (((1 : ℝ) : ℂ) ^ 2) := by
  have hρ : ‖(1 / 16 : ℂ)‖ < 1 := by norm_num
  refine ⟨hρ, zero_lt_one, not_exists_uniform_x_cdhPoly_bound.1, fun heq ↦ ?_⟩
  let rep : ℕ → ℂ := fun k ↦
    (ascPochhammer ℂ k).eval 1 * (1 / 16 : ℂ) ^ k /
      ((ascPochhammer ℂ k).eval (1 + 1) * (ascPochhammer ℂ k).eval (1 + 1) * (k ! : ℂ)) *
      ordinaryHypergeometric ((1 : ℂ) - 1) (1 + (k : ℂ)) ((k : ℂ) + 1 + 1) (1 / 16 : ℂ) *
      (continuousDualHahnPoly 1 1 1 k).eval (((1 : ℝ) : ℂ) ^ 2)
  let lit : ℕ → ℂ := fun k ↦
    (ascPochhammer ℂ k).eval 1 * (1 / 16 : ℂ) ^ k /
      ((ascPochhammer ℂ k).eval (1 + 1) * (ascPochhammer ℂ k).eval (1 + 1) * (k ! : ℂ)) *
      ordinaryHypergeometric (-1) (1 + (k : ℂ)) ((k : ℂ) + 1 + 1) (1 / 16 : ℂ) *
      (continuousDualHahnPoly 1 1 1 k).eval (((1 : ℝ) : ℂ) ^ 2)
  have hrep_sum := hasSum_cdh_genFun_three hρ ((1 : ℝ) : ℂ) 1 (a := 1) (b := 1) (c := 1)
    (by norm_num) (by norm_num) 1
  have hhg_zero (k : ℕ) :
      ordinaryHypergeometric ((1 : ℂ) - 1) (1 + (k : ℂ)) ((k : ℂ) + 1 + 1) (1 / 16 : ℂ) = 1 := by
    rw [sub_self, ← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
      Hypergeometric.generalized_eq_one_of_upper_zero (i₀ := 0) (ha := rfl)]
  have hhg_neg_one (k : ℕ) :
      ordinaryHypergeometric (-1) (1 + (k : ℂ)) ((k : ℂ) + 1 + 1) (1 / 16 : ℂ) =
        1 - (1 + (k : ℂ)) / ((k : ℂ) + 2) * (1 / 16 : ℂ) := by
    have hk2 : (k : ℂ) + 2 ≠ 0 := by
      rw [add_comm]; exact add_natCast_ne_zero_of_re_pos' (by norm_num : 0 < (2 : ℂ).re) k
    rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
      ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 0) (ha := by simp),
      Hypergeometric.terminatingGeneralized_def, sum_range_succ, sum_range_one,
      Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_one, eval_X,
      Nat.factorial_one, Nat.cast_one, one_mul, pow_one,
      show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring]
    field_simp [hk2]; ring
  have hprod_le (j : ℕ) : ‖∏ m ∈ range j, (((1 : ℝ) : ℂ) ^ 2 + (1 + (m : ℂ)) ^ 2)‖ ≤
      ((j + 1)! : ℝ) ^ 2 := by
    rw [norm_prod]
    calc ∏ m ∈ range j, ‖((1 : ℝ) : ℂ) ^ 2 + (1 + (m : ℂ)) ^ 2‖
        ≤ ∏ m ∈ range j, ((m + 2 : ℕ) : ℝ) ^ 2 := by
          gcongr with m _
          rw [show ((1 : ℝ) : ℂ) ^ 2 + (1 + (m : ℂ)) ^ 2 =
              (((1 + (1 + (m : ℝ)) ^ 2 : ℝ)) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      _ = ((j + 1)! : ℝ) ^ 2 := by
          rw [Finset.prod_pow]; congr 1
          induction j with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_range_succ, ih, Nat.factorial_succ (m + 1), Nat.cast_mul]
            push_cast; ring
  have hSk_div (k : ℕ) : ‖(continuousDualHahnPoly 1 1 1 k).eval (((1 : ℝ) : ℂ) ^ 2) /
        (((k + 1)! : ℂ) ^ 2)‖ ≤ (2 : ℝ) ^ k := by
    rw [norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (k + 1).factorial_pos) 2),
      eval_continuousDualHahnPoly]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ range (k + 1),
        ‖(k.choose j : ℂ) * (-1 : ℂ) ^ j * (ascPochhammer ℂ (k - j)).eval (1 + 1 + (j : ℂ)) *
            (ascPochhammer ℂ (k - j)).eval (1 + 1 + (j : ℂ)) *
            ∏ m ∈ range j, (((1 : ℝ) : ℂ) ^ 2 + (1 + (m : ℂ)) ^ 2)‖ ≤
          (k.choose j : ℝ) * (((k + 1)! : ℝ) ^ 2) := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hp_eq : (ascPochhammer ℂ (k - j)).eval (1 + 1 + (j : ℂ)) =
          (((k + 1)! : ℂ) / ((j + 1)! : ℂ)) := by
        have h1 := Hypergeometric.ascPochhammer_eval_add (j + 1) (k - j) (1 : ℂ)
        rw [show (j + 1) + (k - j) = k + 1 by omega, ascPochhammer_eval_one,
          ascPochhammer_eval_one,
          show (1 : ℂ) + ((j + 1 : ℕ) : ℂ) = 1 + 1 + (j : ℂ) by push_cast; ring] at h1
        exact (eq_div_iff (Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero)).mpr
          (by linear_combination h1.symm)
      rw [hp_eq]; simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_div,
        Complex.norm_natCast]
      calc _ ≤ (k.choose j : ℝ) * (((k + 1)! : ℝ) / ((j + 1)! : ℝ)) *
              (((k + 1)! : ℝ) / ((j + 1)! : ℝ)) * ((j + 1)! : ℝ) ^ 2 := by
            gcongr; exact hprod_le j
        _ = _ := by field_simp [Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero]
    refine (sum_le_sum hterm).trans_eq ?_
    rw [← sum_mul, show (∑ j ∈ range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k by
      exact_mod_cast Nat.sum_range_choose k]
  let diff : ℕ → ℂ := fun k ↦ rep k - lit k
  have hdiff_eq (k : ℕ) : diff k = (1 / 16 : ℂ) ^ (k + 1) * ((1 + (k : ℂ)) / ((k : ℂ) + 2)) *
      ((continuousDualHahnPoly 1 1 1 k).eval (((1 : ℝ) : ℂ) ^ 2) / (((k + 1)! : ℂ) ^ 2)) := by
    have hp2 : (ascPochhammer ℂ k).eval (1 + 1) = ((k + 1)! : ℂ) := by
      have h1 := Hypergeometric.ascPochhammer_eval_add 1 k (1 : ℂ)
      rw [Nat.add_comm 1 k, ascPochhammer_eval_one, ascPochhammer_one, eval_X, one_mul,
        Nat.cast_one] at h1; exact h1.symm
    dsimp only [diff, rep, lit]
    rw [hhg_zero k, hhg_neg_one k, ascPochhammer_eval_one, hp2, pow_succ]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero]; ring
  have hdiff_norm (k : ℕ) : ‖diff k‖ ≤ (1 / 16 : ℝ) * (1 / 8 : ℝ) ^ k := by
    have hrat_le : ‖(1 + (k : ℂ)) / ((k : ℂ) + 2)‖ ≤ 1 := by
      rw [show (1 + (k : ℂ)) / ((k : ℂ) + 2) = (((1 + (k : ℝ)) / ((k : ℝ) + 2) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    rw [hdiff_eq k, pow_succ, norm_mul, norm_mul, norm_mul, norm_pow,
      show ‖(1 / 16 : ℂ)‖ = (1 / 16 : ℝ) by norm_num]
    calc _ ≤ (1 / 16 : ℝ) ^ k * (1 / 16 : ℝ) * 1 * (2 : ℝ) ^ k := by gcongr; exact hSk_div k
      _ = (1 / 16 : ℝ) * ((1 / 16 : ℝ) * 2) ^ k := by rw [mul_pow]; ring
      _ = _ := by norm_num
  have hdiff_sum : Summable diff :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_norm
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 16 : ℝ))).of_norm
  have hrep_sum' : Summable rep := hrep_sum.summable
  have hlit_sum : Summable lit :=
    (hrep_sum'.sub hdiff_sum).congr fun k ↦ by dsimp only [diff]; ring
  have hsplit := hdiff_sum.tsum_eq_zero_add
  rw [show (∑' k : ℕ, diff k) = 0 by
      rw [show diff = fun k ↦ rep k - lit k from rfl, hrep_sum'.tsum_sub hlit_sum,
        hrep_sum.tsum_eq, heq, sub_self],
    show diff 0 = (1 / 32 : ℂ) by rw [hdiff_eq 0]; simp; norm_num] at hsplit
  have htail_norm : ‖∑' k : ℕ, diff (k + 1)‖ ≤ (1 / 56 : ℝ) := by
    have hmaj : HasSum (fun k : ℕ ↦ (1 / 128 : ℝ) * (1 / 8 : ℝ) ^ k) (1 / 112 : ℝ) := by
      convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num)).mul_left (1 / 128 : ℝ) using 1; norm_num
    exact ((hdiff_sum.comp_injective (add_left_injective 1)).hasSum.norm_le_of_bounded hmaj
      fun k ↦ (hdiff_norm (k + 1)).trans_eq (by rw [pow_succ]; ring)).trans (by norm_num)
  rw [show (∑' k : ℕ, diff (k + 1)) = -(1 / 32 : ℂ) by linear_combination -hsplit, norm_neg,
    show ‖(1 / 32 : ℂ)‖ = (1 / 32 : ℝ) by norm_num] at htail_norm
  linarith

end Papers.arxiv_1405_1918

end
