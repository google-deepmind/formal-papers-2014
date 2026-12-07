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

public import PaperLib.MeasureTheory.Integral.OrthogonalSeries
public import Papers.arxiv_1405_1918.Defs

import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.Defs
import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.Moments
import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.TotalMass
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Continuous Dual Hahn Connection Relations, Bounds, and Generating Functions (`arXiv:1405.1918`)

Formalizes the first half of Section 3 of Baeder–Cohl–Volkmer (`arXiv:1405.1918`): two-parameter
and one-parameter connection relations, polynomial growth bounds, the auxiliary ${}_3F_2(1)$
Maclaurin identity, and the standard ${}_2F_2$ and ${}_3F_2$ generating functions for
`Polynomial.continuousDualHahnPoly` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1405.1918».cdh_connect_two`, `Papers.«arxiv-1405.1918».cdh_connect_one`:
  two-parameter and one-parameter connection relations for continuous dual Hahn polynomials.
* `Papers.«arxiv-1405.1918».eval_cdhPoly_sq_eq_genFun_sum`,
  `Papers.«arxiv-1405.1918».exists_norm_cdhPoly_le`,
  `Papers.«arxiv-1405.1918».not_exists_uniform_x_cdhPoly_bound`: pointwise factorial-power growth
  bound in degree $n$ and counterexample to uniformity across $x \in (0, \infty)$.
* `Papers.«arxiv-1405.1918».hasSum_cdh_aux_series`, `Papers.«arxiv-1405.1918».cdh_aux_series_eq`:
  auxiliary ${}_3F_2(1)$ Maclaurin identity via Pfaff's linear transformation.
* `Papers.«arxiv-1405.1918».hasSum_cdhPoly_genFun_four`,
  `Papers.«arxiv-1405.1918».hasSum_cdhPoly_genFun_five`: ${}_2F_2$ and ${}_3F_2$ generating
  functions for continuous dual Hahn polynomials.

## Source correspondence

* `higher.tex` (`arXiv:1405.1918v2`):
  * Lemma 3.1 (Eq. (3.1), L487–500): `cdh_connect_two`.
  * Connection relation (Eq. (3.3), L527–530): `cdh_connect_one`.
  * Lemma 3.2 (Eq. (3.4), L537–546): `eval_cdhPoly_sq_eq_genFun_sum`,
    `exists_norm_cdhPoly_le`, `not_exists_uniform_x_cdhPoly_bound`.
  * Lemma 3.3 (Eq. (3.6), L562–569): `hasSum_cdh_aux_series`,
    `cdh_aux_series_eq`.
  * Generating functions (Eq. (3.14), L657–660; Eq. (3.21), L717–720):
    `hasSum_cdhPoly_genFun_four`, `hasSum_cdhPoly_genFun_five`.

## Formalization notes

* In Lemma 3.2 / Eq. (3.4) (L543–545), the parenthetical claim that $K$ and $\sigma$ can be chosen
  independent of $x \in (0, \infty)$ does not hold (`not_exists_uniform_x_cdhPoly_bound`); the
  bound holds with $K, \sigma$ depending on $(a, b, c, x)$ (`exists_norm_cdhPoly_le`), while the
  weighted $L^2$ norm is bounded uniformly in $n$ (proved in `ContinuousDualHahnOrth.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Shared Helpers & Connection Relations -/

private lemma add_natCast_ne_zero_of_re_pos {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    u + (n : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw : ‖-w‖ < 1)

private lemma norm_div_sub_one_lt_one {w : ℂ} (hw : ‖w‖ < 1 / 2) : ‖w / (w - 1)‖ < 1 := by
  have htri := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at htri
  rw [norm_div, norm_sub_rev, div_lt_one (by linarith)]; linarith

private lemma neg_one_pow_mul_cpow_eq_div_sub_one {w : ℂ} (hw : ‖w‖ < 1) (c : ℂ) (k : ℕ) :
    (-1 : ℂ) ^ k * w ^ k * (1 - w) ^ (-(c + (k : ℂ))) = (1 - w) ^ (-c) * (w / (w - 1)) ^ k := by
  have hslit := one_sub_mem_slitPlane hw
  have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hw1 : w - 1 ≠ 0 := fun h ↦ h1w (by linear_combination -h)
  rw [show w / (w - 1) = (-1 : ℂ) * w * (1 - w)⁻¹ by field_simp [hw1, h1w]; ring, mul_pow,
    mul_pow, ← Complex.cpow_natCast (1 - w)⁻¹ k,
    Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hslit), ← Complex.cpow_neg,
    show -(c + (k : ℂ)) = -c + -(k : ℂ) by ring, Complex.cpow_add _ _ h1w]; ring

private lemma analyticAt_ordinaryHypergeometric_ball (a b c : ℂ)
    (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ (ordinaryHypergeometric a b c) w := by
  have hnr : Hypergeometric.NonResonantLower ![c] := fun j n ↦ by fin_cases j; exact hc n
  rw [show ordinaryHypergeometric a b c = Hypergeometric.generalized ![a, b] ![c] from
    funext fun u ↦ (Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric _ _ _ _).symm]
  exact Hypergeometric.analyticOnNhd_generalized_ball ![a, b] hnr w hw

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n j : ℕ) :
    (ascPochhammer R j).eval (-(n : R)) = (-1 : R) ^ j * (j ! : R) * (n.choose j : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_split_le {R : Type*} [CommSemiring R] (w : R) {k n : ℕ}
    (hk : k ≤ n) :
    (ascPochhammer R k).eval w * (ascPochhammer R (n - k)).eval (w + (k : R)) =
      (ascPochhammer R n).eval w := by
  rw [← Hypergeometric.ascPochhammer_eval_add, Nat.add_sub_of_le hk]

private lemma ascPochhammer_shift_ne_zero_of_le {u v : ℂ} {k m n : ℕ} (hkm : k + m ≤ n)
    (huv : (ascPochhammer ℂ n).eval (u + v) ≠ 0) :
    (ascPochhammer ℂ m).eval ((k : ℂ) + u + v) ≠ 0 := by
  have h1 := Hypergeometric.ascPochhammer_eval_shift_ne_zero_of_le (by omega : k ≤ n) huv
  have h2 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega : m ≤ n - k) h1
  rwa [show (k : ℂ) + u + v = u + v + (k : ℂ) by ring]

private lemma choose_eq_factorial_div {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : K) = (n ! : K) / ((k ! : K) * ((n - k)! : K)) := by
  have hc : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hc
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero))]
  linear_combination hc

private lemma sum_neg_one_pow_choose_eq_ite (m : ℕ) :
    (∑ s ∈ range (m + 1), (-1 : ℂ) ^ (m - s) * (m.choose s : ℂ)) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hbin := add_pow (1 : ℂ) (-1 : ℂ) m
    rw [add_neg_cancel, zero_pow hm] at hbin
    exact (sum_congr rfl fun s _ ↦ by rw [one_pow, one_mul]).trans hbin.symm

/-- Two-parameter connection relation for the continuous dual Hahn polynomials: whenever
`(a + b)_n ≠ 0` and `(a + c)_n ≠ 0`, `S_n(z^2; a, b, c)` expands in the basis
`S_k(z^2; a, f, g)` for `0 ≤ k ≤ n` with terminating `${}_3F_2(1)` connection coefficients. -/
theorem cdh_connect_two (a b c f g z : ℂ) (n : ℕ)
    (hab : (ascPochhammer ℂ n).eval (a + b) ≠ 0)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0) :
    (continuousDualHahnPoly a b c n).eval (z ^ 2) =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + c) *
          Hypergeometric.generalized
            ![(k : ℂ) - (n : ℂ), (k : ℂ) + a + f, (k : ℂ) + a + g]
            ![(k : ℂ) + a + b, (k : ℂ) + a + c] 1 *
          (continuousDualHahnPoly a f g k).eval (z ^ 2) := by
  let phi : ℕ → ℂ := fun r ↦
    (ascPochhammer ℂ r).eval (a + Complex.I * z) * (ascPochhammer ℂ r).eval (a - Complex.I * z)
  let G : ℕ → ℕ → ℂ := fun k j ↦
    (n.choose j : ℂ) * (j.choose k : ℂ) * (-1 : ℂ) ^ (j - k) *
      (ascPochhammer ℂ (n - j)).eval (a + b + (j : ℂ)) *
      (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
      (ascPochhammer ℂ (j - k)).eval ((k : ℂ) + a + f) *
      (ascPochhammer ℂ (j - k)).eval ((k : ℂ) + a + g) *
      (continuousDualHahnPoly a f g k).eval (z ^ 2)
  have hstep1 :
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + c) *
          Hypergeometric.generalized ![(k : ℂ) - (n : ℂ), (k : ℂ) + a + f, (k : ℂ) + a + g]
            ![(k : ℂ) + a + b, (k : ℂ) + a + c] 1 *
          (continuousDualHahnPoly a f g k).eval (z ^ 2) =
      ∑ k ∈ range (n + 1), ∑ j ∈ Ico k (n + 1), G k j := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkn_c : (k : ℂ) - (n : ℂ) = -((n - k : ℕ) : ℂ) := by rw [Nat.cast_sub hkn]; ring
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := n - k) (i₀ := 0)
        (ha := hkn_c), Hypergeometric.terminatingGeneralized_def, mul_sum, sum_mul,
      sum_Ico_eq_sum_range, show n + 1 - k = (n - k) + 1 by omega]
    refine sum_congr rfl fun m hm ↦ ?_
    have hkm : k + m ≤ n := by have := Nat.lt_succ_iff.mp (mem_range.mp hm); omega
    have hsp (v : ℂ) : (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + v) =
        (ascPochhammer ℂ m).eval ((k : ℂ) + a + v) *
          (ascPochhammer ℂ (n - (k + m))).eval (a + v + ((k + m : ℕ) : ℂ)) := by
      have h := Hypergeometric.ascPochhammer_eval_add m (n - (k + m)) ((k : ℂ) + a + v)
      rwa [show m + (n - (k + m)) = n - k by omega,
        show (k : ℂ) + a + v + (m : ℂ) = a + v + ((k + m : ℕ) : ℂ) by push_cast; ring] at h
    have hcomb : (n.choose k : ℂ) * ((n - k).choose m : ℂ) =
        (n.choose (k + m) : ℂ) * ((k + m).choose k : ℂ) := by
      have hnat := Nat.choose_mul (n := n) (k := k + m) (s := k) (Nat.le_add_right k m)
      rw [Nat.add_sub_cancel_left] at hnat; exact_mod_cast hnat.symm
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, G, Nat.add_sub_cancel_left, one_pow, mul_one, hkn_c]
    rw [ascPochhammer_eval_neg_natCast_eq, hsp b, hsp c]
    field_simp [ascPochhammer_shift_ne_zero_of_le hkm hab,
      ascPochhammer_shift_ne_zero_of_le hkm hac, Nat.cast_ne_zero.mpr m.factorial_ne_zero]
    calc _ = ((n.choose k : ℂ) * ((n - k).choose m : ℂ)) *
          ((ascPochhammer ℂ (n - (k + m))).eval (a + b + ((k + m : ℕ) : ℂ)) *
            (ascPochhammer ℂ (n - (k + m))).eval (a + c + ((k + m : ℕ) : ℂ)) *
            (ascPochhammer ℂ m).eval ((k : ℂ) + a + f) *
            (ascPochhammer ℂ m).eval ((k : ℂ) + a + g) *
            (continuousDualHahnPoly a f g k).eval (z ^ 2)) := by ring
      _ = ((n.choose (k + m) : ℂ) * ((k + m).choose k : ℂ)) * _ := by rw [hcomb]
      _ = _ := by ring
  have hswap1 : ∑ k ∈ range (n + 1), ∑ j ∈ Ico k (n + 1), G k j =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1), G k j := by
    simp_rw [range_eq_Ico]; rw [sum_Ico_Ico_comm]
  rw [hstep1, hswap1, eval_continuousDualHahnPoly_sq]
  refine sum_congr rfl fun j _ ↦ ?_
  let H : ℕ → ℕ → ℂ := fun k r ↦
    (n.choose j : ℂ) * (j.choose r : ℂ) * (-1 : ℂ) ^ r *
      (ascPochhammer ℂ (n - j)).eval (a + b + (j : ℂ)) *
      (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
      (ascPochhammer ℂ (j - r)).eval (a + f + (r : ℂ)) *
      (ascPochhammer ℂ (j - r)).eval (a + g + (r : ℂ)) * phi r *
      ((-1 : ℂ) ^ (j - k) * ((j - r).choose (k - r) : ℂ))
  have hexp : ∑ k ∈ range (j + 1), G k j = ∑ k ∈ range (j + 1), ∑ r ∈ range (k + 1), H k r := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
    dsimp only [G]; rw [eval_continuousDualHahnPoly_sq, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hcomb2 : (j.choose k : ℂ) * (k.choose r : ℂ) =
        (j.choose r : ℂ) * ((j - r).choose (k - r) : ℂ) := by
      exact_mod_cast Nat.choose_mul (n := j) (k := k) (s := r) hrk
    have hjoin (v : ℂ) : (ascPochhammer ℂ (k - r)).eval (a + v + (r : ℂ)) *
        (ascPochhammer ℂ (j - k)).eval ((k : ℂ) + a + v) =
        (ascPochhammer ℂ (j - r)).eval (a + v + (r : ℂ)) := by
      have h := (Hypergeometric.ascPochhammer_eval_add (k - r) (j - k) (a + v + (r : ℂ))).symm
      rwa [show (k - r) + (j - k) = j - r by omega,
        show a + v + (r : ℂ) + ((k - r : ℕ) : ℂ) = (k : ℂ) + a + v by
          rw [Nat.cast_sub hrk]; ring] at h
    dsimp only [H, phi]
    rw [← hjoin f, ← hjoin g]
    linear_combination (n.choose j : ℂ) * (ascPochhammer ℂ (n - j)).eval (a + b + (j : ℂ)) *
      (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
      (ascPochhammer ℂ (k - r)).eval (a + f + (r : ℂ)) *
      (ascPochhammer ℂ (j - k)).eval ((k : ℂ) + a + f) *
      (ascPochhammer ℂ (k - r)).eval (a + g + (r : ℂ)) *
      (ascPochhammer ℂ (j - k)).eval ((k : ℂ) + a + g) *
      (ascPochhammer ℂ r).eval (a + Complex.I * z) *
      (ascPochhammer ℂ r).eval (a - Complex.I * z) * (-1 : ℂ) ^ (j - k) * (-1 : ℂ) ^ r * hcomb2
  have hswap2 : ∑ k ∈ range (j + 1), ∑ r ∈ range (k + 1), H k r =
      ∑ r ∈ range (j + 1), ∑ k ∈ Ico r (j + 1), H k r := by
    simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
  rw [hexp, hswap2, sum_eq_single j]
  · rw [Nat.Ico_succ_singleton, sum_singleton]; dsimp only [H, phi]; simp; ring
  · intro r hr hrj
    have hrj_le : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [sum_Ico_eq_sum_range, show j + 1 - r = (j - r) + 1 by omega]
    have hpull : ∑ s ∈ range (j - r + 1), H (r + s) r =
        ((n.choose j : ℂ) * (j.choose r : ℂ) * (-1 : ℂ) ^ r *
          (ascPochhammer ℂ (n - j)).eval (a + b + (j : ℂ)) *
          (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
          (ascPochhammer ℂ (j - r)).eval (a + f + (r : ℂ)) *
          (ascPochhammer ℂ (j - r)).eval (a + g + (r : ℂ)) * phi r) *
        ∑ s ∈ range (j - r + 1), (-1 : ℂ) ^ (j - r - s) * ((j - r).choose s : ℂ) := by
      rw [mul_sum]; refine sum_congr rfl fun s _ ↦ ?_
      dsimp only [H]; rw [Nat.add_sub_cancel_left, show j - (r + s) = j - r - s by omega]
    rw [hpull, sum_neg_one_pow_choose_eq_ite (j - r),
      ite_eq_right_iff.mpr fun h0 ↦ (by omega : False).elim, mul_zero]
  · simp

/-- One-parameter connection relation for the continuous dual Hahn polynomials, obtained from
`cdh_connect_two` at `(f, g) = (b, d)` via the Chu–Vandermonde summation formula. -/
theorem cdh_connect_one (a b c d z : ℂ) (n : ℕ)
    (hab : (ascPochhammer ℂ n).eval (a + b) ≠ 0)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0) :
    (continuousDualHahnPoly a b c n).eval (z ^ 2) =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ (n - k)).eval (c - d) *
          (continuousDualHahnPoly a b d k).eval (z ^ 2) := by
  rw [cdh_connect_two a b c b d z n hab hac]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkn_c : (k : ℂ) - (n : ℂ) = -((n - k : ℕ) : ℂ) := by rw [Nat.cast_sub hkn]; ring
  have hck := ascPochhammer_shift_ne_zero_of_le (k := k) (m := n - k) (by omega) hac
  have hc_elem : ∀ m < n - k, ((k : ℂ) + a + c) + (m : ℂ) ≠ 0 := fun m hm h0 ↦ by
    have h1 := ascPochhammer_shift_ne_zero_of_le (k := k) (m := m + 1) (by omega) hac
    rw [ascPochhammer_succ_eval, h0, mul_zero] at h1; exact h1 rfl
  have hred : Hypergeometric.generalized
        ![(k : ℂ) - (n : ℂ), (k : ℂ) + a + b, (k : ℂ) + a + d]
        ![(k : ℂ) + a + b, (k : ℂ) + a + c] 1 =
      ordinaryHypergeometric (-((n - k : ℕ) : ℂ)) ((k : ℂ) + a + d) ((k : ℂ) + a + c) 1 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := n - k) (i₀ := 0)
        (ha := hkn_c), ← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
      ← Hypergeometric.terminatingGeneralized_eq_generalized (m := n - k) (i₀ := 0) (ha := rfl),
      Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmnk : m ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one, hkn_c]
    field_simp [ascPochhammer_shift_ne_zero_of_le (k := k) (m := m) (by omega) hab,
      ascPochhammer_shift_ne_zero_of_le (k := k) (m := m) (by omega) hac,
      Nat.cast_ne_zero.mpr m.factorial_ne_zero]
  have hchu := ordinaryHypergeometric_neg_natCast_one (n - k) ((k : ℂ) + a + d) hc_elem
  rw [show ((k : ℂ) + a + c) - ((k : ℂ) + a + d) = c - d by ring] at hchu
  rw [hred, hchu]; field_simp [hck]

/-! ### 2. Polynomial Growth Bound & Counterexample (Lemma 3.2, Eq. (3.4)) -/

/-- Generating-function coefficient representation of `continuousDualHahnPoly`: when
`(a + b)_n ≠ 0`,
`S_n(z^2; a, b, c) = (a + b)_n n! ∑_{k=0}^n ((a + i z)_k (b + i z)_k / ((a + b)_k k!)) *
((c - i z)_{n - k} / (n - k)!)`. -/
theorem eval_cdhPoly_sq_eq_genFun_sum (a b c z : ℂ) (n : ℕ)
    (hab : (ascPochhammer ℂ n).eval (a + b) ≠ 0) :
    (continuousDualHahnPoly a b c n).eval (z ^ 2) =
      (ascPochhammer ℂ n).eval (a + b) * (n ! : ℂ) *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer ℂ k).eval (a + Complex.I * z) *
              (ascPochhammer ℂ k).eval (b + Complex.I * z)) /
            ((ascPochhammer ℂ k).eval (a + b) * (k ! : ℂ)) *
            ((ascPochhammer ℂ (n - k)).eval (c - Complex.I * z) / ((n - k)! : ℂ)) := by
  rw [← continuousDualHahnPoly_swap_bc a b c n, eval_continuousDualHahnPoly_sq_eq_sum_pochhammer,
    mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit := ascPochhammer_eval_split_le (a + b) hkn
  rw [choose_eq_factorial_div hkn, ← hsplit]
  field_simp [left_ne_zero_of_mul (hsplit.symm ▸ hab), Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]

/-- Pointwise factorial-power growth bound in degree `n` for the continuous dual Hahn polynomials:
for any `a b c z : ℂ`, there exist `K > 0` and `σ : ℝ` (independent of `n`) such that
`‖S_n(z^2; a, b, c)‖ ≤ K * (n!)^2 * (1 + n)^σ` for all `n : ℕ`. -/
theorem exists_norm_cdhPoly_le (a b c z : ℂ) :
    ∃ K σ : ℝ, 0 < K ∧ ∀ n : ℕ,
      ‖(continuousDualHahnPoly a b c n).eval (z ^ 2)‖ ≤
        K * (n ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ σ := by
  let σ : ℝ := 1 + ‖a + c‖ + ‖a + Complex.I * z‖ + ‖c + Complex.I * z‖ + ‖b - Complex.I * z‖
  refine ⟨1, σ, zero_lt_one, fun n ↦ ?_⟩
  rw [eval_continuousDualHahnPoly_sq_eq_sum_pochhammer]
  refine (norm_sum_le _ _).trans ?_
  have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hterm : ∀ k ∈ range (n + 1),
      ‖(n.choose k : ℂ) * (ascPochhammer ℂ (n - k)).eval (a + c + (k : ℂ)) *
          (ascPochhammer ℂ k).eval (a + Complex.I * z) *
          (ascPochhammer ℂ k).eval (c + Complex.I * z) *
          (ascPochhammer ℂ (n - k)).eval (b - Complex.I * z)‖ ≤
        (n ! : ℝ) ^ 2 * ((1 + (n : ℝ)) ^ ‖a + c‖ * (1 + (n : ℝ)) ^ ‖a + Complex.I * z‖ *
          (1 + (n : ℝ)) ^ ‖c + Complex.I * z‖ * (1 + (n : ℝ)) ^ ‖b - Complex.I * z‖) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hle_m {m : ℕ} (hm : m ≤ n) (v : ℂ) :
        ‖(ascPochhammer ℂ m).eval v‖ ≤ (m ! : ℝ) * (1 + (n : ℝ)) ^ ‖v‖ :=
      (Hypergeometric.norm_ascPochhammer_le v m).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_left hm 1)
          (norm_nonneg _)) (by positivity))
    have hb1 := Hypergeometric.norm_ascPochhammer_add_natCast_sub_le (a + c) hkn
    have hb2 := hle_m hkn (a + Complex.I * z)
    have hb3 := hle_m hkn (c + Complex.I * z)
    have hb4 := hle_m (Nat.sub_le n k) (b - Complex.I * z)
    simp only [norm_mul, Complex.norm_natCast]
    calc _ ≤ (n.choose k : ℝ) * ((1 + (n : ℝ)) ^ ‖a + c‖ * ((n ! : ℝ) / (k ! : ℝ))) *
            ((k ! : ℝ) * (1 + (n : ℝ)) ^ ‖a + Complex.I * z‖) *
            ((k ! : ℝ) * (1 + (n : ℝ)) ^ ‖c + Complex.I * z‖) *
            (((n - k)! : ℝ) * (1 + (n : ℝ)) ^ ‖b - Complex.I * z‖) := by gcongr
      _ = _ := by
          rw [choose_eq_factorial_div hkn]
          field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
            Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul,
    show ((n + 1 : ℕ) : ℝ) = (1 + (n : ℝ)) ^ (1 : ℝ) by rw [Real.rpow_one]; push_cast; ring]
  dsimp only [σ]
  rw [Real.rpow_add h1n, Real.rpow_add h1n, Real.rpow_add h1n, Real.rpow_add h1n]
  ring_nf; exact le_rfl

/-- Counterexample showing that at `a = b = c = 1` (which satisfies `IsConjPairMultiset`), no
constants `K, σ : ℝ` give a uniform bound `‖S_n(x^2; 1, 1, 1)‖ ≤ K * (n!)^2 * (1 + n)^σ` across
all `x > 0` and `n : ℕ`. -/
theorem not_exists_uniform_x_cdhPoly_bound :
    IsConjPairMultiset ({(1 : ℂ), (1 : ℂ), (1 : ℂ)} : Multiset ℂ) ∧
      ¬ ∃ K σ : ℝ, ∀ x : ℝ, 0 < x → ∀ n : ℕ,
        ‖(continuousDualHahnPoly 1 1 1 n).eval ((x : ℂ) ^ 2)‖ ≤
          K * (n ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ σ := by
  refine ⟨by simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Complex.ofReal_one] using isConjPairMultiset_of_real_pos (s := {(1 : ℝ), 1, 1}) (by simp),
    fun ⟨K, σ, hbound⟩ ↦ ?_⟩
  let B : ℝ := max 0 (K * (1 ! : ℝ) ^ 2 * (1 + ((1 : ℕ) : ℝ)) ^ σ)
  have hB0 : 0 ≤ B := le_max_left _ _
  have hBK : K * (1 ! : ℝ) ^ 2 * (1 + ((1 : ℕ) : ℝ)) ^ σ ≤ B := le_max_right _ _
  have h1 := hbound (B + 4) (by positivity) 1
  rw [continuousDualHahnPoly_witness_one.1, eval_sub, eval_C, eval_X,
    show (3 : ℂ) - ((B + 4 : ℝ) : ℂ) ^ 2 = ((3 - (B + 4) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith)] at h1
  nlinarith

/-! ### 3. Hypergeometric Summation Lemma (Lemma 3.3, Eq. (3.6)) -/

private lemma neg_one_pow_mul_ringChoose_neg_c (w : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-w) n = (ascPochhammer ℂ n).eval w / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℂ) ^ n * Ring.choose (-w) n * (n ! : ℂ) = (ascPochhammer ℂ n).eval w :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-w) (n + 1) =
        Ring.choose (-w) n * (-w - (n : ℂ)) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-w) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) + (w + (n : ℂ)) * hprev

private lemma hasSum_one_sub_cpow_neg_c (w : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval w / (n ! : ℂ) * t ^ n) ((1 - t) ^ (-w)) := by
  have ht_ball : -t ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr ht
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -w)).hasSum ht_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul t, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-w) n),
    neg_one_pow_mul_ringChoose_neg_c]

private lemma hasFPowerSeriesAt_ofScalars_of_small {F : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hr : 0 < r) (hsum : ∀ w : ℂ, ‖w‖ < r → HasSum (fun n : ℕ ↦ c n * w ^ n) (F w)) :
    HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  let r₁ : ℝ := 3 * r / 4; let r₀ : NNReal := ⟨r / 2, by positivity⟩
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hconv : Summable (fun n : ℕ ↦ c n * (r₁ : ℂ) ^ n) :=
    (hsum (r₁ : ℂ) (by simp [abs_of_pos hr₁_pos, show r₁ < r by dsimp [r₁]; linarith])).summable
  have hev : ∀ᶠ n : ℕ in atTop, ‖c n * (r₁ : ℂ) ^ n‖ ≤ 1 :=
    ((tendsto_norm_zero.comp hconv.tendsto_atTop_zero).eventually (gt_mem_nhds zero_lt_one)).mono
      fun _ h ↦ h.le
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ c n‖ *
      (r₀ : ℝ) ^ n) := by
    refine Summable.of_norm_bounded_eventually (g := fun n ↦ (2 / 3 : ℝ) ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hev] with n hn
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (by positivity),
      show (r₀ : ℝ) ^ n = r₁ ^ n * (2 / 3 : ℝ) ^ n by
        rw [← mul_pow]; congr 1; change r / 2 = r₁ * (2 / 3); dsimp [r₁]; ring, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      (by simpa only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr₁_pos.le] using hn)
  have hrad := (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable hnorm_sum
  have hr₀_real : (0 : ℝ) < (r₀ : ℝ) := by change 0 < r / 2; positivity
  have hr₀_pos : (0 : ENNReal) < (r₀ : ENNReal) := by exact_mod_cast hr₀_real
  have hball := (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le hr₀_pos hrad)
  refine hball.hasFPowerSeriesAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀_real] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw_eb : w ∈ Metric.eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact lt_of_lt_of_le
      (((ENNReal.ofReal_lt_ofReal_iff hr₀_real).mpr hw).trans_eq ENNReal.ofReal_coe_nnreal) hrad
  have h1 := hball.hasSum (y := w) (by simpa using hw_eb); rw [zero_add] at h1
  exact (h1.congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]).unique
      (hsum w (hw.trans (by change r / 2 < r; linarith)))

private lemma hasSum_powerSeries_ball_of_small_ball {F : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : ∀ w : ℂ, ‖w‖ < r → HasSum (fun n : ℕ ↦ c n * w ^ n) (F w))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ c n * z ^ n) (F z) := by
  let d : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n F 0
  have hd_all : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n : ℕ ↦ d n * w ^ n) (F w) := fun w hw ↦
    (Complex.hasSum_taylorSeries_on_ball hF (by simpa using hw)).congr_fun fun n ↦ by
      simp only [d, sub_zero, smul_eq_mul]; ring
  have hpeq := (hasFPowerSeriesAt_ofScalars_of_small hr hsmall).eq_formalMultilinearSeries
    (hasFPowerSeriesAt_ofScalars_of_small hr fun w hw ↦ hd_all w (hw.trans_le hr1))
  have hcd : c = d := funext fun n ↦ by simpa using congrArg (fun p ↦ p.coeff n) hpeq
  rw [hcd]; exact hd_all z hz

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
        Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_neg_natCast_eq]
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

/-- Terminating `${}_3F_2(1)` Maclaurin expansion of `(1 - ρ)^(d - c) * ₂F₁(b - f, d; b; ρ)` on
the open unit disk `‖ρ‖ < 1` when `0 < b.re` and `0 < c.re`. -/
theorem hasSum_cdh_aux_series {b c d f ρ : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) (hρ : ‖ρ‖ < 1) :
    HasSum
      (fun m : ℕ ↦
        ρ ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval c *
          Hypergeometric.generalized ![-(m : ℂ), d, f] ![b, c] 1)
      ((1 - ρ) ^ (d - c) * ordinaryHypergeometric (b - f) d b ρ) := by
  let F : ℂ → ℂ := fun w ↦ (1 - w) ^ (d - c) * ordinaryHypergeometric (b - f) d b w
  let coeff : ℕ → ℂ := fun m ↦
    (m ! : ℂ)⁻¹ * (ascPochhammer ℂ m).eval c *
      Hypergeometric.generalized ![-(m : ℂ), d, f] ![b, c] 1
  have hb_ne := add_natCast_ne_zero_of_re_pos hb
  have hF_ana : AnalyticOnNhd ℂ F (Metric.ball 0 1) := fun w hw ↦
    ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
      (one_sub_mem_slitPlane (by simpa using hw))).mul
      (analyticAt_ordinaryHypergeometric_ball (b - f) d b hb_ne hw)
  have hsmall : ∀ w : ℂ, ‖w‖ < 1 / 2 → HasSum (fun m : ℕ ↦ coeff m * w ^ m) (F w) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by linarith
    have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw1)
    have hw'_norm := norm_div_sub_one_lt_one hw
    let A : ℕ → ℕ → ℂ := fun m l ↦
      if l ≤ m then w ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval c *
        Hypergeometric.generalizedCoeff ![-(m : ℂ), d, f] ![b, c] 1 l
      else 0
    have hA_row (m : ℕ) : ∑ l ∈ range (m + 1), A m l = coeff m * w ^ m := by
      dsimp only [coeff]
      rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := m) (i₀ := 0) (ha := rfl),
        Hypergeometric.terminatingGeneralized_def, mul_sum, sum_mul]
      exact sum_congr rfl fun l hl ↦ by
        simp only [A, Nat.lt_succ_iff.mp (mem_range.mp hl), ↓reduceIte]; ring
    have hA_simp (l s : ℕ) : A (l + s) l =
        ((-1 : ℂ) ^ l * ordinaryHypergeometricCoefficient d f b l * w ^ l) *
          ((ascPochhammer ℂ s).eval (c + (l : ℂ)) / (s ! : ℂ) * w ^ s) := by
      have hle : l ≤ l + s := Nat.le_add_right l s
      have hch := choose_eq_factorial_div (K := ℂ) hle; rw [Nat.add_sub_cancel_left] at hch
      simp only [A, hle, ↓reduceIte, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_eval_neg_natCast_eq, hch, Hypergeometric.ascPochhammer_eval_add l s c,
        pow_add]
      field_simp [Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hc l,
        Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hb l,
        Nat.cast_ne_zero.mpr l.factorial_ne_zero, Nat.cast_ne_zero.mpr s.factorial_ne_zero,
        Nat.cast_ne_zero.mpr (l + s).factorial_ne_zero]
    have hA_abs : Summable (fun m : ℕ ↦ ∑ l ∈ range (m + 1), ‖A m l‖) := by
      let Kb := max (b.re⁻¹) 1; let Kc := max (c.re⁻¹) 1; let σ := ‖c‖ + (1 + ‖d‖) + (1 + ‖f‖)
      have hKb : 0 ≤ Kb := zero_le_one.trans (le_max_right _ _)
      have hKc : 0 ≤ Kc := zero_le_one.trans (le_max_right _ _)
      refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((Hypergeometric.summable_one_add_nat_rpow_mul_pow σ (ρ := (2 : ℂ) * w)
          (by simp; linarith)).mul_left (Kb * Kc))
      have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
      have hterm : ∀ l ∈ range (m + 1),
          ‖A m l‖ ≤ (m.choose l : ℝ) * (Kb * Kc * (1 + (m : ℝ)) ^ σ * ‖w‖ ^ m) := fun l hl ↦ by
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
        have hlm_r : (1 : ℝ) + (l : ℝ) ≤ 1 + (m : ℝ) := by
          exact_mod_cast Nat.add_le_add_left hlm 1
        have hm_eq : A m l = (-1 : ℂ) ^ l * (m.choose l : ℂ) *
            ((ascPochhammer ℂ m).eval c / (m ! : ℂ)) *
            ((ascPochhammer ℂ l).eval d / (ascPochhammer ℂ l).eval b) *
            ((ascPochhammer ℂ l).eval f / (ascPochhammer ℂ l).eval c) * w ^ m := by
          simp only [A, hlm, ↓reduceIte, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
            Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
            ascPochhammer_eval_neg_natCast_eq]
          field_simp [Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hc l,
            Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hb l,
            Nat.cast_ne_zero.mpr l.factorial_ne_zero, Nat.cast_ne_zero.mpr m.factorial_ne_zero]
        have hb_cm : ‖(ascPochhammer ℂ m).eval c / (m ! : ℂ)‖ ≤ (1 + (m : ℝ)) ^ ‖c‖ := by
          rw [norm_div, Complex.norm_natCast]
          exact Hypergeometric.norm_ascPochhammer_div_factorial_le c m
        have hb_db : ‖(ascPochhammer ℂ l).eval d / (ascPochhammer ℂ l).eval b‖ ≤
            Kb * (1 + (m : ℝ)) ^ (1 + ‖d‖) := by
          simpa using (Hypergeometric.norm_ascPochhammer_add_div_le hb d 0 l).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlm_r (by positivity))
              hKb)
        have hb_fc : ‖(ascPochhammer ℂ l).eval f / (ascPochhammer ℂ l).eval c‖ ≤
            Kc * (1 + (m : ℝ)) ^ (1 + ‖f‖) := by
          simpa using (Hypergeometric.norm_ascPochhammer_add_div_le hc f 0 l).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlm_r (by positivity))
              hKc)
        rw [hm_eq]; simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]
        calc _ ≤ (m.choose l : ℝ) * (1 + (m : ℝ)) ^ ‖c‖ * (Kb * (1 + (m : ℝ)) ^ (1 + ‖d‖)) *
                (Kc * (1 + (m : ℝ)) ^ (1 + ‖f‖)) * ‖w‖ ^ m := by gcongr
          _ = (m.choose l : ℝ) * (Kb * Kc * ((1 + (m : ℝ)) ^ ‖c‖ *
                (1 + (m : ℝ)) ^ (1 + ‖d‖) * (1 + (m : ℝ)) ^ (1 + ‖f‖)) * ‖w‖ ^ m) := by ring
          _ = _ := by rw [← Real.rpow_add h1m, ← Real.rpow_add h1m]
      refine (sum_le_sum hterm).trans_eq ?_
      rw [← sum_mul, show (∑ l ∈ range (m + 1), (m.choose l : ℝ)) = (2 : ℝ) ^ m by
        exact_mod_cast Nat.sum_range_choose m, norm_mul, Complex.norm_ofNat, mul_pow]; ring
    have hrow_sum : Summable (fun m : ℕ ↦ ‖coeff m * w ^ m‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ by rw [← hA_row m]; exact norm_sum_le _ _) hA_abs
    obtain ⟨_, _, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
    have hinner (l : ℕ) : (∑' s : ℕ, A (l + s) l) =
        (1 - w) ^ (-c) * (ordinaryHypergeometricCoefficient d f b l * (w / (w - 1)) ^ l) := by
      simp_rw [hA_simp l]
      rw [tsum_mul_left, (hasSum_one_sub_cpow_neg_c (c + (l : ℂ)) hw1).tsum_eq]
      linear_combination ordinaryHypergeometricCoefficient d f b l *
        neg_one_pow_mul_cpow_eq_div_sub_one hw1 c l
    have hval : (∑' m : ℕ, coeff m * w ^ m) = F w := by
      simp_rw [← hA_row]; rw [hswap]; simp_rw [hinner]
      rw [tsum_mul_left, (hasSum_ordinaryHypergeometric d f b hw'_norm).tsum_eq,
        ← Hypergeometric.generalizedSlit_two_one_eq_ordinaryHypergeometric d f hb_ne hw'_norm]
      have hpfaff := Hypergeometric.generalizedSlit_pfaff d (b - f) hb_ne
        (Hypergeometric.mem_cutPlane_of_norm_lt_one hw1)
      rw [show b - (b - f) = f by ring] at hpfaff
      have hmul : (1 - w) ^ (d - c) * Hypergeometric.generalizedSlit ![d, b - f] ![b] w =
          (1 - w) ^ (-c) * Hypergeometric.generalizedSlit ![d, f] ![b] (w / (w - 1)) := by
        rw [hpfaff, ← mul_assoc, ← Complex.cpow_add _ _ h1w, show d - c + -d = -c by ring]
      rw [← hmul, Hypergeometric.generalizedSlit_two_one_eq_ordinaryHypergeometric d (b - f) hb_ne
        hw1, ordinaryHypergeometric_symm]
    rw [← hval]; exact hrow_sum.of_norm.hasSum
  exact (hasSum_powerSeries_ball_of_small_ball hF_ana.differentiableOn
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hsmall hρ).congr_fun fun m ↦ by
      dsimp only [coeff]; ring

/-- Series identity `(1 - ρ)^(d - c) * ₂F₁(b - f, d; b; ρ) = ∑' m, ρ^m / m! * (c)_m *
₃F₂(-m, d, f; b, c; 1)` for `0 < b.re`, `0 < c.re`, and `‖ρ‖ < 1`. -/
theorem cdh_aux_series_eq {b c d f ρ : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) (hρ : ‖ρ‖ < 1) :
    (1 - ρ) ^ (d - c) * ordinaryHypergeometric (b - f) d b ρ =
      ∑' m : ℕ,
        ρ ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval c *
          Hypergeometric.generalized ![-(m : ℂ), d, f] ![b, c] 1 :=
  (hasSum_cdh_aux_series hb hc hρ).tsum_eq.symm

/-! ### 4. Standard CDH Generating Functions (Eqs. (3.14), (3.21)) -/

/-- Confluent `${}_2F_2` generating function for the continuous dual Hahn polynomials: whenever
`a + b + k ≠ 0` and `a + c + k ≠ 0` for all `k : ℕ`, the exponential generating series of
`S_n(x^2; a, b, c) / ((a + b)_n (a + c)_n)` converges on all of `ℂ` to
`exp(ρ) * ₂F₂(a + i x, a - i x; a + b, a + c; -ρ)`. -/
theorem hasSum_cdhPoly_genFun_four (a b c x ρ : ℂ)
    (hab : ∀ k : ℕ, a + b + (k : ℂ) ≠ 0) (hac : ∀ k : ℕ, a + c + (k : ℂ) ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (continuousDualHahnPoly a b c n).eval (x ^ 2) /
          ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) * (n ! : ℂ)) *
          ρ ^ n)
      (Complex.exp ρ * Hypergeometric.generalized
        ![a + Complex.I * x, a - Complex.I * x] ![a + b, a + c] (-ρ)) := by
  let a_vec : Fin 2 → ℂ := ![a + Complex.I * x, a - Complex.I * x]
  let b_vec : Fin 2 → ℂ := ![a + b, a + c]
  have hb_nr : ∀ j : Fin 2, ∀ m : ℕ, b_vec j + (m : ℂ) ≠ 0 := fun j m ↦ by
    fin_cases j
    · exact hab m
    · exact hac m
  let am : Multiset ℂ := Multiset.ofList (List.ofFn a_vec)
  let bm : Multiset ℂ := Multiset.ofList (List.ofFn b_vec)
  have hreg_norm : Summable (fun k : ℕ ↦ ‖Complex.regularizedHGFunCoeff am bm k * (-ρ) ^ k‖) := by
    have hmem : -ρ ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries am bm).radius := by
      rw [Complex.radius_regularizedHGFunSeries_eq_top (by simp [am, bm])]; simp
    exact ((Complex.regularizedHGFunSeries am bm).summable_norm_apply hmem).congr fun k ↦ by
      rw [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  let g : ℕ → ℂ := fun k ↦ Hypergeometric.generalizedCoeff a_vec b_vec (-ρ) k
  have hg_norm : Summable (fun k : ℕ ↦ ‖g k‖) := by
    refine (hreg_norm.mul_left ‖∏ j : Fin 2, Complex.Gamma (b_vec j)‖).congr fun k ↦ ?_
    have h := Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff
      a_vec b_vec (-ρ) k hb_nr
    rw [show g k = (∏ j : Fin 2, Complex.Gamma (b_vec j)) *
      (Complex.regularizedHGFunCoeff am bm k * (-ρ) ^ k) by dsimp [g, am, bm]; rw [← h]; ring,
      norm_mul, norm_mul, norm_mul]
  have hg_sum : HasSum g (Hypergeometric.generalized a_vec b_vec (-ρ)) := by
    rw [Hypergeometric.generalized_def]; exact hg_norm.of_norm.hasSum
  let f : ℕ → ℂ := fun m ↦ ρ ^ m / (m ! : ℂ)
  have hf_sum : HasSum f (Complex.exp ρ) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp ρ
  have hf_norm : Summable (fun m : ℕ ↦ ‖f m‖) :=
    ((by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ‖ρ‖ :
      HasSum (fun m : ℕ ↦ ‖ρ‖ ^ m / (m ! : ℝ)) (Real.exp ‖ρ‖)).summable).congr fun m ↦ by simp [f]
  have hprod : HasSum (fun n : ℕ ↦ ∑ k ∈ range (n + 1), g k * f (n - k))
      (Complex.exp ρ * Hypergeometric.generalized a_vec b_vec (-ρ)) := by
    rw [mul_comm, ← hg_sum.tsum_eq, ← hf_sum.tsum_eq]
    exact hasSum_sum_range_mul_of_summable_norm hg_norm hf_norm
  refine hprod.congr_fun fun n ↦ ?_
  have hab_ne (m : ℕ) := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + b) (n := m)
    fun k _ ↦ hab k
  have hac_ne (m : ℕ) := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + c) (n := m)
    fun k _ ↦ hac k
  rw [eval_continuousDualHahnPoly_sq, sum_div, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsb := ascPochhammer_eval_split_le (a + b) hkn
  have hsc := ascPochhammer_eval_split_le (a + c) hkn
  have hpow : (-ρ) ^ k * ρ ^ (n - k) = (-1 : ℂ) ^ k * ρ ^ n := by
    rw [neg_eq_neg_one_mul ρ, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
  dsimp only [f, g, a_vec, b_vec]
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [choose_eq_factorial_div hkn, ← hsb, ← hsc]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero, hab_ne k, hac_ne k,
    right_ne_zero_of_mul (hsb.symm ▸ hab_ne n), right_ne_zero_of_mul (hsc.symm ▸ hac_ne n)]
  linear_combination -(ascPochhammer ℂ k).eval (a + Complex.I * x) *
    (ascPochhammer ℂ k).eval (a - Complex.I * x) * hpow

/-- Generalized `${}_3F_2` generating function for the continuous dual Hahn polynomials on
`‖ρ‖ < 1`: whenever `a + b + k ≠ 0` and `a + c + k ≠ 0` for all `k : ℕ`,
`∑' n, (γ)_n S_n(x^2; a, b, c) / ((a + b)_n (a + c)_n n!) * ρ^n =
(1 - ρ)^(-γ) * ₃F₂(γ, a + i x, a - i x; a + b, a + c; ρ / (ρ - 1))`. -/
theorem hasSum_cdhPoly_genFun_five (a b c γ x ρ : ℂ) (hρ : ‖ρ‖ < 1)
    (hab : ∀ k : ℕ, a + b + (k : ℂ) ≠ 0) (hac : ∀ k : ℕ, a + c + (k : ℂ) ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (ascPochhammer ℂ n).eval γ * (continuousDualHahnPoly a b c n).eval (x ^ 2) /
          ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) * (n ! : ℂ)) *
          ρ ^ n)
      ((1 - ρ) ^ (-γ) *
        Hypergeometric.generalizedSlit ![γ, a + Complex.I * x, a - Complex.I * x]
          ![a + b, a + c] (ρ / (ρ - 1))) := by
  let a_vec : Fin 3 → ℂ := ![γ, a + Complex.I * x, a - Complex.I * x]
  let b_vec : Fin 2 → ℂ := ![a + b, a + c]
  have hb_nr : Hypergeometric.NonResonantLower b_vec := fun j m ↦ by
    fin_cases j
    · exact hab m
    · exact hac m
  let F : ℂ → ℂ := fun w ↦
    (1 - w) ^ (-γ) * Hypergeometric.generalizedSlit a_vec b_vec (w / (w - 1))
  let coeff : ℕ → ℂ := fun n ↦
    (ascPochhammer ℂ n).eval γ * (continuousDualHahnPoly a b c n).eval (x ^ 2) /
      ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) * (n ! : ℂ))
  have hF_ana : AnalyticOnNhd ℂ F (Metric.ball 0 1) := fun w hw ↦ by
    have hw_n : ‖w‖ < 1 := by simpa using hw
    have hslit := one_sub_mem_slitPlane hw_n
    have hw1 : w - 1 ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hslit (by linear_combination -h)
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hslit).mul
      (AnalyticAt.comp (Hypergeometric.analyticOnNhd_generalizedSlit a_vec hb_nr (w / (w - 1))
        (Hypergeometric.div_sub_one_mem_cutPlane_of_norm_lt_one hw_n))
        (analyticAt_id.div (analyticAt_id.sub analyticAt_const) hw1))
  have hsmall : ∀ w : ℂ, ‖w‖ < 1 / 9 → HasSum (fun n : ℕ ↦ coeff n * w ^ n) (F w) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by linarith
    have hw'_norm := norm_div_sub_one_lt_one (w := w) (by linarith)
    let A : ℕ → ℕ → ℂ := fun n k ↦
      if k ≤ n then (n.choose k : ℂ) * (-1 : ℂ) ^ k * ((ascPochhammer ℂ n).eval γ / (n ! : ℂ)) *
        (((ascPochhammer ℂ k).eval (a + Complex.I * x) *
            (ascPochhammer ℂ k).eval (a - Complex.I * x)) /
          ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c))) * w ^ n
      else 0
    have hab_ne (m : ℕ) := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + b)
      (n := m) fun k _ ↦ hab k
    have hac_ne (m : ℕ) := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + c)
      (n := m) fun k _ ↦ hac k
    have hA_row (n : ℕ) : ∑ k ∈ range (n + 1), A n k = coeff n * w ^ n := by
      dsimp only [coeff]; rw [eval_continuousDualHahnPoly_sq, mul_sum, sum_div, sum_mul]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hsb := ascPochhammer_eval_split_le (a + b) hkn
      have hsc := ascPochhammer_eval_split_le (a + c) hkn
      simp only [A, hkn, ↓reduceIte]; rw [← hsb, ← hsc]
      field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, hab_ne k, hac_ne k,
        right_ne_zero_of_mul (hsb.symm ▸ hab_ne n), right_ne_zero_of_mul (hsc.symm ▸ hac_ne n)]
    have hA_simp (k m : ℕ) : A (k + m) k =
        ((-1 : ℂ) ^ k * Hypergeometric.generalizedCoeff a_vec b_vec 1 k * w ^ k) *
          ((ascPochhammer ℂ m).eval (γ + (k : ℂ)) / (m ! : ℂ) * w ^ m) := by
      have hle : k ≤ k + m := Nat.le_add_right k m
      have hch := choose_eq_factorial_div (K := ℂ) hle; rw [Nat.add_sub_cancel_left] at hch
      simp only [A, hle, ↓reduceIte, a_vec, b_vec, Hypergeometric.generalizedCoeff_def,
        Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
      rw [hch, Hypergeometric.ascPochhammer_eval_add k m γ, pow_add]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
        Nat.cast_ne_zero.mpr m.factorial_ne_zero,
        Nat.cast_ne_zero.mpr (k + m).factorial_ne_zero, hab_ne k, hac_ne k]
    let a3 : Fin 3 → ℂ := ![(1 : ℂ), a + Complex.I * x, a - Complex.I * x]
    let g3 : ℕ → ℝ := fun j ↦ ‖Hypergeometric.generalizedCoeff a3 b_vec 1 j * (1 / 2 : ℂ) ^ j‖
    have ht : Tendsto g3 atTop (𝓝 0) :=
      tendsto_norm_zero.comp (Hypergeometric.summable_generalized_of_norm_lt_one a3
        hb_nr (z := (1 / 2 : ℂ)) (by norm_num)).tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    let C₁ : ℝ := 1 + ∑ j ∈ range N, g3 j
    have hC₁ (k : ℕ) :
        ‖((ascPochhammer ℂ k).eval (a + Complex.I * x) *
            (ascPochhammer ℂ k).eval (a - Complex.I * x)) /
          ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c))‖ ≤
        C₁ * (2 : ℝ) ^ k := by
      have hle_M : g3 k ≤ C₁ := by
        by_cases hkN : k < N
        · have := single_le_sum (fun j _ ↦ (norm_nonneg _ : 0 ≤ g3 j)) (mem_range.mpr hkN)
          dsimp only [C₁]; linarith
        · have hd := hN k (not_lt.mp hkN)
          rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hd
          have := sum_nonneg fun j (_ : j ∈ range N) ↦ (norm_nonneg _ : 0 ≤ g3 j)
          dsimp only [C₁]; linarith
      have hgc_eq : Hypergeometric.generalizedCoeff a3 b_vec 1 k =
          ((ascPochhammer ℂ k).eval (a + Complex.I * x) *
            (ascPochhammer ℂ k).eval (a - Complex.I * x)) /
          ((ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c)) := by
        dsimp only [a3, b_vec]
        rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, ascPochhammer_eval_one, one_pow, mul_one]
        field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
      rw [← hgc_eq]
      calc _ = g3 k * (2 : ℝ) ^ k := by
            dsimp only [g3]
            rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, mul_assoc, ← mul_pow]
            norm_num
        _ ≤ C₁ * (2 : ℝ) ^ k := by gcongr
    have hC₁_nn : 0 ≤ C₁ :=
      add_nonneg zero_le_one (sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hA_abs : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖A n k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((Hypergeometric.summable_one_add_nat_rpow_mul_pow ‖γ‖ (ρ := (4 : ℂ) * w)
          (by simp; linarith)).mul_left C₁)
      have hterm : ∀ k ∈ range (n + 1),
          ‖A n k‖ ≤ (n.choose k : ℝ) * (C₁ * (1 + (n : ℝ)) ^ ‖γ‖ * (2 : ℝ) ^ n * ‖w‖ ^ n) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hkn
        have hg_le : ‖(ascPochhammer ℂ n).eval γ / (n ! : ℂ)‖ ≤ (1 + (n : ℝ)) ^ ‖γ‖ := by
          rw [norm_div, Complex.norm_natCast]
          exact Hypergeometric.norm_ascPochhammer_div_factorial_le γ n
        simp only [A, hkn, ↓reduceIte, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
          Complex.norm_natCast]
        calc _ ≤ (n.choose k : ℝ) * (1 + (n : ℝ)) ^ ‖γ‖ * (C₁ * (2 : ℝ) ^ k) * ‖w‖ ^ n := by
              gcongr; exact hC₁ k
          _ ≤ (n.choose k : ℝ) * (1 + (n : ℝ)) ^ ‖γ‖ * (C₁ * (2 : ℝ) ^ n) * ‖w‖ ^ n := by gcongr
          _ = _ := by ring
      refine (sum_le_sum hterm).trans_eq ?_
      rw [← sum_mul, show (∑ k ∈ range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n by
        exact_mod_cast Nat.sum_range_choose n, norm_mul, Complex.norm_ofNat, mul_pow,
        show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]]; ring
    have hrow_sum : Summable (fun n : ℕ ↦ ‖coeff n * w ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [← hA_row n]; exact norm_sum_le _ _) hA_abs
    obtain ⟨_, _, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
    have hinner (k : ℕ) : (∑' m : ℕ, A (k + m) k) =
        (1 - w) ^ (-γ) * Hypergeometric.generalizedCoeff a_vec b_vec (w / (w - 1)) k := by
      simp_rw [hA_simp k]
      rw [tsum_mul_left, (hasSum_one_sub_cpow_neg_c (γ + (k : ℂ)) hw1).tsum_eq,
        Hypergeometric.generalizedCoeff_eq_mul_pow a_vec b_vec (w / (w - 1)) k]
      linear_combination Hypergeometric.generalizedCoeff a_vec b_vec 1 k *
        neg_one_pow_mul_cpow_eq_div_sub_one hw1 γ k
    have hval : (∑' n : ℕ, coeff n * w ^ n) = F w := by
      simp_rw [← hA_row]; rw [hswap]; simp_rw [hinner]
      rw [tsum_mul_left, ← Hypergeometric.generalized_def,
        ← Hypergeometric.generalizedSlit_eq_generalized a_vec hb_nr hw'_norm]
    rw [← hval]; exact hrow_sum.of_norm.hasSum
  exact hasSum_powerSeries_ball_of_small_ball hF_ana.differentiableOn
    (by norm_num : (0 : ℝ) < 1 / 9) (by norm_num) hsmall hρ

end Papers.arxiv_1405_1918

end
