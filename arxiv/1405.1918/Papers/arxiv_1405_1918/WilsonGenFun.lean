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

public import Papers.arxiv_1405_1918.Wilson

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import PaperLib.MeasureTheory.Integral.OrthogonalSeries
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Generalized Wilson Polynomial Generating Functions (`arXiv:1405.1918`)

Formalizes the standard generating functions and generalized generating functions for the complex
Wilson polynomials `wilsonPolyC` from Section 2 of Baeder–Cohl–Volkmer (`arXiv:1405.1918`),
together with the compiling counterexample showing the necessity of `a + b + c + d ≠ 1` in the
first generalized generating function, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1405.1918».hasSum_wilsonPolyC_genFun_two`: product-of-`${}_2F_1$` generating
  function for `wilsonPolyC` (Eq. (2.8), Koekoek `(9.1.13)`).
* `Papers.«arxiv-1405.1918».hasSum_wilsonPolyC_genFun_four`: `${}_4F_3$` Koebe-slit generating
  function for `wilsonPolyC` (Eq. (2.14), Koekoek `(9.1.15)`).
* `Papers.«arxiv-1405.1918».hasSum_wilson_genFun_one`,
  `Papers.«arxiv-1405.1918».wilson_genFun_one`: first generalized Wilson generating function
  (Theorem 2.1, Eq. (2.7)), guarded by `a + b + c + d ≠ 1`.
* `Papers.«arxiv-1405.1918».not_wilson_genFun_one_sum_eq_one`: counterexample at
  `a = b = c = d = 1 / 4`, `h = 5 / 4`, `x = 1`, `ρ = 1 / 2` showing Eq. (2.7) fails when
  `a + b + c + d = 1`.
* `Papers.«arxiv-1405.1918».hasSum_wilson_genFun_two`,
  `Papers.«arxiv-1405.1918».wilson_genFun_two`: second generalized Wilson generating function
  (Theorem 2.2, Eq. (2.13)), holding for `0 < a.re, b.re, c.re, d.re, h.re`.

## Source correspondence

* `higher.tex` (`arXiv:1405.1918v1`):
  * Generating function (Eq. (2.8), L365–368): `hasSum_wilsonPolyC_genFun_two`.
  * Generating function (Eq. (2.14), L426–430): `hasSum_wilsonPolyC_genFun_four`.
  * Theorem 2.1 (Eq. (2.7), L350–360): `hasSum_wilson_genFun_one`,
    `wilson_genFun_one`, `not_wilson_genFun_one_sum_eq_one`.
  * Theorem 2.2 (Eq. (2.13), L408–420): `hasSum_wilson_genFun_two`,
    `wilson_genFun_two`.

## Formalization notes

* In Theorem 2.1 / Eq. (2.7) (`higher.tex:350–360`), the `k = 0` summand contains
  ${}_4F_3(\dots, a+b+c+d-1, \dots; a+b+c+d-1, \dots; \rho)$, whose lower parameter
  `a + b + c + d - 1` vanishes when `a + b + c + d = 1` (violating `b_j ∈ ℂ \ -ℕ₀` from L286).
  The identity holds with `a + b + c + d ≠ 1` (`hasSum_wilson_genFun_one`, `wilson_genFun_one`)
  and fails when `a + b + c + d = 1` (`not_wilson_genFun_one_sum_eq_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Shared Analytic and Pochhammer Helpers -/

private lemma add_natCast_ne_zero_of_re_pos {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    u + (n : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw : ‖-w‖ < 1)

private lemma choose_eq_factorial_div {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : K) = (n ! : K) / ((k ! : K) * ((n - k)! : K)) := by
  have hc : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hc
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero))]
  linear_combination hc

private lemma neg_one_pow_mul_ringChoose_neg (w : ℂ) (n : ℕ) :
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

private lemma hasSum_one_sub_cpow_neg (w : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval w / (n ! : ℂ) * t ^ n) ((1 - t) ^ (-w)) := by
  have ht_ball : -t ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr ht
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -w)).hasSum ht_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul t, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-w) n),
    neg_one_pow_mul_ringChoose_neg]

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
    exact mul_le_of_le_one_left (by positivity) (by
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le] using hn)
  have hrad := (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable hnorm_sum
  have hr₀_real : (0 : ℝ) < (r₀ : ℝ) := by change 0 < r / 2; positivity
  have hball := (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by exact_mod_cast hr₀_real) hrad)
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
    {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun n : ℕ ↦ c n * z ^ n) (F z) := by
  let d : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n F 0
  have hd_all : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n : ℕ ↦ d n * w ^ n) (F w) := fun w hw ↦
    (Complex.hasSum_taylorSeries_on_ball hF (by simpa using hw)).congr_fun fun n ↦ by
      simp only [d, sub_zero, smul_eq_mul]; ring
  have hpeq := (hasFPowerSeriesAt_ofScalars_of_small hr hsmall).eq_formalMultilinearSeries
    (hasFPowerSeriesAt_ofScalars_of_small hr fun w hw ↦ hd_all w (hw.trans_le hr1))
  have hcd : c = d := funext fun n ↦ by simpa using congrArg (fun p ↦ p.coeff n) hpeq
  rw [hcd]; exact hd_all z hz

private lemma summable_norm_ordinaryHypergeometric_complex (a b c : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n * t ^ n‖) := by
  have hmem : t ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius :=
    Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b c)
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr ht)
  exact ((ordinaryHypergeometricSeries ℂ a b c).summable_norm_apply hmem).congr fun n ↦ by
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private lemma norm_ascPochhammer_div_factorial_le_choose {v : ℂ} {K : ℕ}
    (hv : ‖v‖ ≤ (K : ℝ)) (m : ℕ) :
    ‖(ascPochhammer ℂ m).eval v‖ / (m ! : ℝ) ≤ ((K + m).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmf_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    have htri : ‖v + (m : ℂ)‖ ≤ ((K + m + 1 : ℕ) : ℝ) := by
      calc ‖v + (m : ℂ)‖ ≤ ‖v‖ + ‖(m : ℂ)‖ := norm_add_le v (m : ℂ)
        _ ≤ (K : ℝ) + (m : ℝ) := by rw [Complex.norm_natCast]; gcongr
        _ ≤ ((K + m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hch : ((K + m).choose m : ℝ) * (((K + m + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) =
        ((K + (m + 1)).choose (m + 1) : ℝ) := by
      have hnat : ((K + m + 1 : ℕ) : ℝ) * ((K + m).choose m : ℝ) =
          ((K + (m + 1)).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
        exact_mod_cast (by simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (K + m) m)
      rw [← mul_div_assoc, div_eq_iff hm1_pos.ne']; linarith
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one,
      show ‖(ascPochhammer ℂ m).eval v‖ * ‖v + (m : ℂ)‖ / (((m : ℝ) + 1) * (m ! : ℝ)) =
        (‖(ascPochhammer ℂ m).eval v‖ / (m ! : ℝ)) * (‖v + (m : ℂ)‖ / ((m : ℝ) + 1)) by
        field_simp [hm1_pos.ne', hmf_pos.ne']]
    exact (mul_le_mul ih (div_le_div_of_nonneg_right htri hm1_pos.le) (by positivity)
      (by positivity)).trans_eq hch

private lemma ascPochhammer_shift_sub_one_ne_zero {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    (ascPochhammer ℂ k).eval ((k : ℂ) + w - 1) ≠ 0 := by
  rcases k.eq_zero_or_pos with rfl | hkpos
  · simp
  · refine Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos ?_ k
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    linarith

/-! ### 2. Standard Wilson Generating Functions (Eqs. (2.8), (2.14)) -/

/-- Product-of-`${}_2F_1$` generating function for complex Wilson polynomials (`HasSum` form):
for `‖ρ‖ < 1`, `x : ℂ`, and `a, b, c, d : ℂ` with `(a + c) + n ≠ 0` and `(b + d) + n ≠ 0`
for all `n : ℕ`,
`∑' n, W_n(x^2; a, b, c, d) * ρ^n / ((a + c)_n * (b + d)_n * n!) =`
`₂F₁(a + i x, c + i x; a + c; ρ) * ₂F₁(b - i x, d - i x; b + d; ρ)`. -/
theorem hasSum_wilsonPolyC_genFun_two (a b c d x : ℂ) {ρ : ℂ} (hρ : ‖ρ‖ < 1)
    (hac : ∀ n : ℕ, a + c + (n : ℂ) ≠ 0) (hbd : ∀ n : ℕ, b + d + (n : ℂ) ≠ 0) :
    HasSum
      (fun n : ℕ ↦ (wilsonPolyC a b c d n).eval (x ^ 2) * ρ ^ n /
        ((ascPochhammer ℂ n).eval (a + c) * (ascPochhammer ℂ n).eval (b + d) * (n ! : ℂ)))
      (ordinaryHypergeometric (a + Complex.I * x) (c + Complex.I * x) (a + c) ρ *
        ordinaryHypergeometric (b - Complex.I * x) (d - Complex.I * x) (b + d) ρ) := by
  let f : ℕ → ℂ := fun j ↦
    ordinaryHypergeometricCoefficient (a + I * x) (c + I * x) (a + c) j * ρ ^ j
  let g : ℕ → ℂ := fun m ↦
    ordinaryHypergeometricCoefficient (b - I * x) (d - I * x) (b + d) m * ρ ^ m
  have hprod : HasSum (fun n : ℕ ↦ ∑ j ∈ range (n + 1), f j * g (n - j))
      (ordinaryHypergeometric (a + I * x) (c + I * x) (a + c) ρ *
        ordinaryHypergeometric (b - I * x) (d - I * x) (b + d) ρ) := by
    rw [← (hasSum_ordinaryHypergeometric (a + I * x) (c + I * x) (a + c) hρ).tsum_eq,
      ← (hasSum_ordinaryHypergeometric (b - I * x) (d - I * x) (b + d) hρ).tsum_eq]
    exact hasSum_sum_range_mul_of_summable_norm
      (summable_norm_ordinaryHypergeometric_complex _ _ _ hρ)
      (summable_norm_ordinaryHypergeometric_complex _ _ _ hρ)
  refine hprod.congr_fun fun n ↦ ?_
  have hac_n := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + c) (n := n)
    fun k _ ↦ hac k
  have hbd_n := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := b + d) (n := n)
    fun k _ ↦ hbd k
  have hP : (ascPochhammer ℂ n).eval (a + c) * (ascPochhammer ℂ n).eval (b + d) * (n ! : ℂ) ≠
      0 := mul_ne_zero (mul_ne_zero hac_n hbd_n) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [eval_wilsonPolyC_sq_eq_cauchy a b c d x n hac_n hbd_n, mul_assoc, mul_div_cancel_left₀ _ hP,
    sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hpow : ρ ^ j * ρ ^ (n - j) = ρ ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  simp only [f, g, ordinaryHypergeometricCoefficient, ← hpow]; ring

private lemma wilsonPolyC_genFun_four_small_ball (a b c d x : ℂ)
    (hab : ∀ n : ℕ, a + b + (n : ℂ) ≠ 0) (hac : ∀ n : ℕ, a + c + (n : ℂ) ≠ 0)
    (had : ∀ n : ℕ, a + d + (n : ℂ) ≠ 0) {w : ℂ} (hw : ‖w‖ < 1 / 64) :
    HasSum
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a + b + c + d - 1) /
        ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) *
          (ascPochhammer ℂ n).eval (a + d) * (n ! : ℂ)) *
        (wilsonPolyC a b c d n).eval (x ^ 2) * w ^ n)
      ((1 - w) ^ (1 - a - b - c - d) *
        Hypergeometric.generalizedSlit
          ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2,
            a + Complex.I * x, a - Complex.I * x]
          ![a + b, a + c, a + d] (-4 * w / (1 - w) ^ 2)) := by
  let s : ℂ := a + b + c + d - 1
  let a_vec : Fin 4 → ℂ := ![s / 2, (s + 1) / 2, a + I * x, a - I * x]
  let b_vec : Fin 3 → ℂ := ![a + b, a + c, a + d]
  have hb_nr : Hypergeometric.NonResonantLower b_vec := fun j m ↦ by
    fin_cases j
    · exact hab m
    · exact hac m
    · exact had m
  have hab_ne (m : ℕ) := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + b)
    (n := m) fun k _ ↦ hab k
  have hac_ne (m : ℕ) := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + c)
    (n := m) fun k _ ↦ hac k
  have had_ne (m : ℕ) := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + d)
    (n := m) fun k _ ↦ had k
  let g4 : ℕ → ℝ := fun j ↦ ‖Hypergeometric.generalizedCoeff a_vec b_vec 1 j * (1 / 2 : ℂ) ^ j‖
  have ht : Tendsto g4 atTop (𝓝 0) := tendsto_norm_zero.comp
    (Hypergeometric.summable_generalized_of_norm_lt_one a_vec hb_nr (z := (1 / 2 : ℂ))
      (by norm_num)).tendsto_atTop_zero
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  let C₁ : ℝ := 1 + ∑ j ∈ range N₀, g4 j
  have hC₁ (j : ℕ) : ‖Hypergeometric.generalizedCoeff a_vec b_vec 1 j‖ ≤ C₁ * (2 : ℝ) ^ j := by
    have hle_M : g4 j ≤ C₁ := by
      by_cases hjN : j < N₀
      · have := single_le_sum (fun i _ ↦ (norm_nonneg _ : 0 ≤ g4 i)) (Finset.mem_range.mpr hjN)
        dsimp only [C₁]; linarith
      · have hd := hN₀ j (not_lt.mp hjN)
        rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hd
        have := sum_nonneg fun i (_ : i ∈ range N₀) ↦ (norm_nonneg _ : 0 ≤ g4 i)
        dsimp only [C₁]; linarith
    calc _ = g4 j * (2 : ℝ) ^ j := by
          dsimp only [g4]
          rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, mul_assoc, ← mul_pow]
          norm_num
      _ ≤ C₁ * (2 : ℝ) ^ j := by gcongr
  have hC₁_nn : 0 ≤ C₁ := add_nonneg zero_le_one (sum_nonneg fun _ _ ↦ norm_nonneg _)
  let K₀ : ℕ := ⌈‖s‖⌉₊
  have hw1 : ‖w‖ < 1 := by linarith
  have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw1)
  have hw_koebe : ‖-4 * w / (1 - w) ^ 2‖ < 1 := by
    have htri := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at htri
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
      div_lt_one (pow_pos (by linarith) 2)]
    nlinarith
  let coeff : ℕ → ℂ := fun n ↦ (ascPochhammer ℂ n).eval s /
    ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) *
      (ascPochhammer ℂ n).eval (a + d) * (n ! : ℂ)) * (wilsonPolyC a b c d n).eval (x ^ 2)
  let A : ℕ → ℕ → ℂ := fun n j ↦ if j ≤ n then
    (-1 : ℂ) ^ j * (n.choose j : ℂ) * ((ascPochhammer ℂ (n + j)).eval s / (n ! : ℂ)) *
      ((ascPochhammer ℂ j).eval (a + I * x) * (ascPochhammer ℂ j).eval (a - I * x) /
        ((ascPochhammer ℂ j).eval (a + b) * (ascPochhammer ℂ j).eval (a + c) *
          (ascPochhammer ℂ j).eval (a + d))) * w ^ n
    else 0
  have hA_row (n : ℕ) : ∑ j ∈ range (n + 1), A n j = coeff n * w ^ n := by
    dsimp only [coeff]; rw [eval_wilsonPolyC_sq, mul_sum, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hs_sp : (ascPochhammer ℂ (n + j)).eval s =
        (ascPochhammer ℂ n).eval s * (ascPochhammer ℂ j).eval ((n : ℂ) + s) := by
      rw [Hypergeometric.ascPochhammer_eval_add n j s, add_comm s (n : ℂ)]
    have hsp (u : ℂ) : (ascPochhammer ℂ n).eval u =
        (ascPochhammer ℂ j).eval u * (ascPochhammer ℂ (n - j)).eval (u + (j : ℂ)) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjn, Hypergeometric.ascPochhammer_eval_add]
    have hsb := hsp (a + b); have hsc := hsp (a + c); have hsd := hsp (a + d)
    simp only [A, hjn, ↓reduceIte, hs_sp, hsb, hsc, hsd]
    rw [show (n : ℂ) + s = (n : ℂ) + a + b + c + d - 1 by dsimp [s]; ring]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, hab_ne j, hac_ne j, had_ne j,
      right_ne_zero_of_mul (hsb ▸ hab_ne n), right_ne_zero_of_mul (hsc ▸ hac_ne n),
      right_ne_zero_of_mul (hsd ▸ had_ne n)]
  have hA_simp (j m : ℕ) : A (j + m) j =
      ((-4 : ℂ) ^ j * Hypergeometric.generalizedCoeff a_vec b_vec 1 j) *
        ((ascPochhammer ℂ m).eval (s + 2 * (j : ℂ)) / (m ! : ℂ)) * w ^ (j + m) := by
    have hle : j ≤ j + m := Nat.le_add_right j m
    have hch := choose_eq_factorial_div (K := ℂ) hle; rw [Nat.add_sub_cancel_left] at hch
    have hs_sp : (ascPochhammer ℂ (j + m + j)).eval s =
        (4 : ℂ) ^ j * (ascPochhammer ℂ j).eval (s / 2) *
          (ascPochhammer ℂ j).eval ((s + 1) / 2) *
          (ascPochhammer ℂ m).eval (s + 2 * (j : ℂ)) := by
      rw [show j + m + j = 2 * j + m by omega,
        Hypergeometric.ascPochhammer_eval_add (2 * j) m s,
        Hypergeometric.ascPochhammer_two_mul_eq j s]
      push_cast; ring_nf
    simp only [A, hle, ↓reduceIte, a_vec, b_vec, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow,
      mul_one]
    rw [hch, hs_sp, show (-4 : ℂ) ^ j = (-1 : ℂ) ^ j * (4 : ℂ) ^ j by
      rw [show (-4 : ℂ) = (-1 : ℂ) * 4 by norm_num, mul_pow]]
    field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
      Nat.cast_ne_zero.mpr m.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (j + m).factorial_ne_zero, hab_ne j, hac_ne j, had_ne j]
  have hA_abs : Summable (fun n : ℕ ↦ ∑ j ∈ range (n + 1), ‖A n j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Hypergeometric.summable_one_add_nat_rpow_mul_pow 1 (ρ := (32 : ℂ) * w)
        (by simp; linarith)).mul_left (C₁ * (2 : ℝ) ^ K₀))
    have hterm : ∀ j ∈ range (n + 1), ‖A n j‖ ≤ C₁ * (2 : ℝ) ^ K₀ * (32 * ‖w‖) ^ n := by
      intro j hj; have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hv : ‖s + 2 * (j : ℂ)‖ ≤ ((K₀ + 2 * j : ℕ) : ℝ) := by
        have hsK : ‖s‖ ≤ (K₀ : ℝ) := Nat.le_ceil ‖s‖
        calc ‖s + 2 * (j : ℂ)‖ ≤ ‖s‖ + ‖2 * (j : ℂ)‖ := norm_add_le _ _
          _ = ‖s‖ + 2 * (j : ℝ) := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
          _ ≤ ((K₀ + 2 * j : ℕ) : ℝ) := by push_cast; linarith
      have hsm_bd : ‖(ascPochhammer ℂ (n - j)).eval (s + 2 * (j : ℂ))‖ / ((n - j)! : ℝ) ≤
          (2 : ℝ) ^ K₀ * (4 : ℝ) ^ n := by
        refine (norm_ascPochhammer_div_factorial_le_choose hv (n - j)).trans ?_
        have h1 := single_le_sum (f := fun i ↦ (K₀ + 2 * j + (n - j)).choose i)
          (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left (n - j) (K₀ + 2 * j))))
        rw [Nat.sum_range_choose] at h1
        have hle2 : ((K₀ + 2 * j + (n - j)).choose (n - j) : ℝ) ≤
            (2 : ℝ) ^ (K₀ + 2 * j + (n - j)) := by exact_mod_cast h1
        refine hle2.trans ?_
        have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [Nat.add_assoc K₀, pow_add, h4eq]; gcongr
        · norm_num
        · omega
      have hAnj : A n j = ((-4 : ℂ) ^ j * Hypergeometric.generalizedCoeff a_vec b_vec 1 j) *
          ((ascPochhammer ℂ (n - j)).eval (s + 2 * (j : ℂ)) / ((n - j)! : ℂ)) * w ^ n := by
        conv_lhs => rw [← Nat.add_sub_of_le hjn]
        rw [hA_simp j (n - j), Nat.add_sub_of_le hjn]
      have h4j : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hjn
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hjn
      rw [hAnj, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_ofNat,
        norm_div, Complex.norm_natCast]
      calc _ ≤ (4 : ℝ) ^ n * (C₁ * (2 : ℝ) ^ n) * ((2 : ℝ) ^ K₀ * (4 : ℝ) ^ n) * ‖w‖ ^ n := by
            have hc := (hC₁ j).trans (mul_le_mul_of_nonneg_left h2j hC₁_nn); gcongr
        _ = C₁ * (2 : ℝ) ^ K₀ * ((4 : ℝ) * 2 * 4 * ‖w‖) ^ n := by
            rw [mul_pow, mul_pow, mul_pow]; ring
        _ = _ := by norm_num
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, Real.rpow_one, norm_mul, Complex.norm_ofNat]
    rw [mul_pow]; push_cast; ring
  have hrow_sum : Summable (fun n : ℕ ↦ ‖coeff n * w ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [← hA_row n]; exact norm_sum_le _ _) hA_abs
  obtain ⟨_, _, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
  have hinner (j : ℕ) : (∑' m : ℕ, A (j + m) j) =
      (1 - w) ^ (-s) * Hypergeometric.generalizedCoeff a_vec b_vec (-4 * w / (1 - w) ^ 2) j := by
    have hcol : (fun m : ℕ ↦ A (j + m) j) = fun m ↦
        ((-4 * w) ^ j * Hypergeometric.generalizedCoeff a_vec b_vec 1 j) *
          ((ascPochhammer ℂ m).eval (s + 2 * (j : ℂ)) / (m ! : ℂ) * w ^ m) := by
      ext m; rw [hA_simp j m, pow_add]; ring
    have hpow_rel : (-4 * w) ^ j * (1 - w) ^ (-(s + 2 * (j : ℂ))) =
        (1 - w) ^ (-s) * (-4 * w / (1 - w) ^ 2) ^ j := by
      have hcp : (1 - w) ^ (-(s + 2 * (j : ℂ))) =
          (1 - w) ^ (-s) * (((1 - w) ^ 2) ^ j)⁻¹ := by
        rw [show -(s + 2 * (j : ℂ)) = -s + -((2 * j : ℕ) : ℂ) by push_cast; ring,
          Complex.cpow_add _ _ h1w,
          show (1 - w) ^ (-((2 * j : ℕ) : ℂ)) = (((1 - w) ^ 2) ^ j)⁻¹ by
            rw [Complex.cpow_neg, Complex.cpow_natCast, pow_mul]]
      rw [hcp, div_pow]; ring
    rw [hcol, tsum_mul_left, (hasSum_one_sub_cpow_neg (s + 2 * (j : ℂ)) hw1).tsum_eq,
      Hypergeometric.generalizedCoeff_eq_mul_pow a_vec b_vec (-4 * w / (1 - w) ^ 2) j]
    linear_combination Hypergeometric.generalizedCoeff a_vec b_vec 1 j * hpow_rel
  have hval : (∑' n : ℕ, coeff n * w ^ n) =
      (1 - w) ^ (1 - a - b - c - d) * Hypergeometric.generalizedSlit
        ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2, a + I * x, a - I * x]
        ![a + b, a + c, a + d] (-4 * w / (1 - w) ^ 2) := by
    simp_rw [← hA_row]; rw [hswap]; simp_rw [hinner]
    rw [tsum_mul_left, ← Hypergeometric.generalized_def,
      ← Hypergeometric.generalizedSlit_eq_generalized a_vec hb_nr hw_koebe]
    dsimp only [a_vec, b_vec]
    rw [show -s = 1 - a - b - c - d by dsimp [s]; ring,
      show s + 1 = a + b + c + d by dsimp [s]; ring]
  rw [← hval]
  exact hrow_sum.of_norm.hasSum.congr_fun fun n ↦ by dsimp only [coeff, s]

/-- Koebe-slit `${}_4F_3$` generating function for complex Wilson polynomials (`HasSum` form):
for `‖ρ‖ < 1`, `x : ℂ`, and `a, b, c, d : ℂ` with `(a + b) + n ≠ 0`, `(a + c) + n ≠ 0`, and
`(a + d) + n ≠ 0` for all `n : ℕ`,
`∑' n, (s)_n / ((a + b)_n (a + c)_n (a + d)_n n!) * W_n(x^2) * ρ^n =`
`(1 - ρ)^(-s) * ₄F₃(s / 2, (s + 1) / 2, a + i x, a - i x; a + b, a + c, a + d; -4ρ/(1-ρ)^2)`
where `s = a + b + c + d - 1`. -/
theorem hasSum_wilsonPolyC_genFun_four (a b c d x : ℂ) {ρ : ℂ} (hρ : ‖ρ‖ < 1)
    (hab : ∀ n : ℕ, a + b + (n : ℂ) ≠ 0) (hac : ∀ n : ℕ, a + c + (n : ℂ) ≠ 0)
    (had : ∀ n : ℕ, a + d + (n : ℂ) ≠ 0) :
    HasSum
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a + b + c + d - 1) /
        ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) *
          (ascPochhammer ℂ n).eval (a + d) * (n ! : ℂ)) *
        (wilsonPolyC a b c d n).eval (x ^ 2) * ρ ^ n)
      ((1 - ρ) ^ (1 - a - b - c - d) *
        Hypergeometric.generalizedSlit
          ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2,
            a + Complex.I * x, a - Complex.I * x]
          ![a + b, a + c, a + d] (-4 * ρ / (1 - ρ) ^ 2)) := by
  let b_vec : Fin 3 → ℂ := ![a + b, a + c, a + d]
  have hb_nr : Hypergeometric.NonResonantLower b_vec := fun j m ↦ by
    fin_cases j
    · exact hab m
    · exact hac m
    · exact had m
  let F : ℂ → ℂ := fun w ↦ (1 - w) ^ (1 - a - b - c - d) *
    Hypergeometric.generalizedSlit
      ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2, a + I * x, a - I * x] b_vec
      (-4 * w / (1 - w) ^ 2)
  have hF_ana : AnalyticOnNhd ℂ F (Metric.ball 0 1) := fun w hw ↦ by
    have hw_n : ‖w‖ < 1 := by simpa using hw
    have hslit := one_sub_mem_slitPlane hw_n
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hslit).mul
      (AnalyticAt.comp (Hypergeometric.analyticOnNhd_generalizedSlit _ hb_nr
        (-4 * w / (1 - w) ^ 2) (Hypergeometric.neg_four_mul_div_one_sub_sq_mem_cutPlane hw_n))
        ((analyticAt_const.mul analyticAt_id).div ((analyticAt_const.sub analyticAt_id).pow 2)
          (pow_ne_zero 2 (Complex.slitPlane_ne_zero hslit))))
  exact hasSum_powerSeries_ball_of_small_ball hF_ana.differentiableOn
    (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)
    (fun w hw ↦ wilsonPolyC_genFun_four_small_ball a b c d x hab hac had hw) hρ

/-! ### 3. First Generalized Wilson Generating Function (Theorem 2.1) & Counterexample -/

private lemma hasSum_wilson_connect_one_col {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℂ)
    {a b c d h : ℂ} (hac : 0 < (a + c).re) (hbh : 0 < (b + h).re)
    (hsh : 0 < (a + b + c + h).re) (w : ℕ → ℂ) {W : ℂ}
    (hw_maj : ∃ C₁ σ₁ : ℝ, 0 ≤ C₁ ∧ ∀ n : ℕ,
      (n ! : ℝ) ^ 3 * ‖w n‖ ≤ C₁ * (1 + (n : ℝ)) ^ σ₁ * ‖ρ‖ ^ n)
    (hrow : HasSum (fun n : ℕ ↦ w n * (wilsonPolyC a b c d n).eval (x ^ 2)) W)
    {col : ℕ → ℂ}
    (hcol : ∀ k : ℕ, (∑' m : ℕ, w (k + m) *
      (wilsonConnCoeff a b c d h (k + m) k * (wilsonPolyC a b c h k).eval (x ^ 2))) = col k) :
    HasSum col W := by
  let A : ℕ → ℕ → ℂ := fun n k ↦ if k ≤ n then
    w n * (wilsonConnCoeff a b c d h n k * (wilsonPolyC a b c h k).eval (x ^ 2)) else 0
  have hA_row (n : ℕ) :
      ∑ k ∈ range (n + 1), A n k = w n * (wilsonPolyC a b c d n).eval (x ^ 2) := by
    rw [wilsonPolyC_connect_one a b c d h x n
      (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hsh (2 * n)), mul_sum]
    exact sum_congr rfl fun k hk ↦ by
      simp only [A, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte]
  obtain ⟨K₂, σ₂, hK₂, hσ₂, hconn⟩ :=
    exists_sum_wilsonConnCoeff_mul_wilsonPolyC_bound (d := d) x hac hbh hsh
  obtain ⟨C₁, σ₁, hC₁, hw_bd⟩ := hw_maj
  have hA_abs : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖A n k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Hypergeometric.summable_one_add_nat_rpow_mul_pow (σ₁ + σ₂) hρ).mul_left (K₂ * C₁))
    have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have hsum_eq : ∑ k ∈ range (n + 1), ‖A n k‖ = ‖w n‖ * ∑ k ∈ range (n + 1),
        ‖wilsonConnCoeff a b c d h n k‖ * ‖(wilsonPolyC a b c h k).eval (x ^ 2)‖ := by
      rw [mul_sum]; refine sum_congr rfl fun k hk ↦ by
        simp only [A, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte, norm_mul]
    rw [hsum_eq]
    calc _ ≤ ‖w n‖ * (K₂ * (n ! : ℝ) ^ 3 * (1 + (n : ℝ)) ^ σ₂) := by gcongr; exact hconn n
      _ = K₂ * ((n ! : ℝ) ^ 3 * ‖w n‖) * (1 + (n : ℝ)) ^ σ₂ := by ring
      _ ≤ K₂ * (C₁ * (1 + (n : ℝ)) ^ σ₁ * ‖ρ‖ ^ n) * (1 + (n : ℝ)) ^ σ₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw_bd n) hK₂.le) (by positivity)
      _ = (K₂ * C₁) * (((1 + (n : ℝ)) ^ σ₁ * (1 + (n : ℝ)) ^ σ₂) * ‖ρ‖ ^ n) := by ring
      _ = _ := by rw [← Real.rpow_add h1n]
  obtain ⟨_, hcol_sum, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
  have hinner (k : ℕ) : (∑' m : ℕ, A (k + m) k) = col k := by
    rw [← hcol k]; congr 1; ext m; simp [A, Nat.le_add_right k m]
  have heq := hrow.tsum_eq
  simp_rw [← hA_row] at heq; rw [hswap, tsum_congr hinner] at heq
  rw [← heq]; exact (hcol_sum.congr hinner).hasSum

private lemma wilson_col_alg_one {rk rm ac_k ac_m bd_k bd_m pk pm pkm ch
    skm dh ab bc sh_k sh_m sk_k sk_m s2k : ℂ}
    (hpk : pk ≠ 0) (hpm : pm ≠ 0) (hpkm : pkm ≠ 0)
    (hac_k : ac_k ≠ 0) (hac_m : ac_m ≠ 0) (hbd_k : bd_k ≠ 0) (hbd_m : bd_m ≠ 0)
    (hsh_k : sh_k ≠ 0) (hsh_m : sh_m ≠ 0) (hsk_m : sk_m ≠ 0)
    (hch : ch = pkm / (pk * pm)) (hs : sk_m * skm = sk_k * s2k) :
    rk * rm / (ac_k * ac_m * (bd_k * bd_m) * pkm) *
      (ch * (skm * dh * ab * ac_m * bc) / (sh_k * sh_m)) =
    sk_k / (sh_k * ac_k * bd_k * pk) *
      (dh * s2k * ab * bc / (pm * (sk_m * sh_m * bd_m)) * rm) * rk := by
  rw [hch]
  have h1 : rk * rm / (ac_k * ac_m * (bd_k * bd_m) * pkm) *
      (pkm / (pk * pm) * (skm * dh * ab * ac_m * bc) / (sh_k * sh_m)) =
      (sk_m * skm) * (rk * rm * dh * ab * bc /
        (ac_k * bd_k * bd_m * pk * pm * sh_k * sh_m * sk_m)) := by
    field_simp
  rw [h1, hs]; field_simp

private lemma wilson_genFun_one_col_eq {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℂ) {a b c d h : ℂ}
    (hac : 0 < (a + c).re) (hbd : 0 < (b + d).re) (hsh : 0 < (a + b + c + h).re)
    (k : ℕ) (hks : ∀ m : ℕ, ((k : ℂ) + a + b + c + d - 1) + (m : ℂ) ≠ 0) :
    (∑' m : ℕ,
      (ρ ^ (k + m) / ((ascPochhammer ℂ (k + m)).eval (a + c) *
        (ascPochhammer ℂ (k + m)).eval (b + d) * ((k + m)! : ℂ))) *
      (wilsonConnCoeff a b c d h (k + m) k * (wilsonPolyC a b c h k).eval (x ^ 2))) =
    (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) /
        ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
          (ascPochhammer ℂ k).eval (a + c) * (ascPochhammer ℂ k).eval (b + d) * (k ! : ℂ)) *
      Hypergeometric.generalized
        ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
        ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d] ρ *
      ρ ^ k * (wilsonPolyC a b c h k).eval (x ^ 2) := by
  let a_vec : Fin 4 → ℂ :=
    ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
  let b_vec : Fin 3 → ℂ :=
    ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d]
  have hb_nr : Hypergeometric.NonResonantLower b_vec := fun j m ↦ by
    fin_cases j
    · exact hks m
    · dsimp [b_vec]
      rw [show 2 * (k : ℂ) + a + b + c + h = (a + b + c + h) + (2 * (k : ℂ)) by ring, add_assoc]
      exact_mod_cast add_natCast_ne_zero_of_re_pos hsh (2 * k + m)
    · dsimp [b_vec]
      rw [show (k : ℂ) + b + d = (b + d) + (k : ℂ) by ring, add_assoc]
      exact_mod_cast add_natCast_ne_zero_of_re_pos hbd (k + m)
  have hsum :=
    (Hypergeometric.hasSum_generalized_of_norm_lt_one (le_refl 4) a_vec hb_nr hρ).tsum_eq
  simp_rw [← mul_assoc]; rw [tsum_mul_right]; congr 1
  rw [← hsum, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  have hch := choose_eq_factorial_div (K := ℂ) (Nat.le_add_right k m)
  rw [Nat.add_sub_cancel_left] at hch
  have hs_id : (ascPochhammer ℂ m).eval ((k : ℂ) + a + b + c + d - 1) *
      (ascPochhammer ℂ k).eval (((k + m : ℕ) : ℂ) + a + b + c + d - 1) =
      (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) *
        (ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + d - 1) := by
    have h1 := Hypergeometric.ascPochhammer_eval_add m k ((k : ℂ) + a + b + c + d - 1)
    have h2 := Hypergeometric.ascPochhammer_eval_add k m ((k : ℂ) + a + b + c + d - 1)
    rw [Nat.add_comm m k] at h1
    rw [show ((k + m : ℕ) : ℂ) + a + b + c + d - 1 =
        ((k : ℂ) + a + b + c + d - 1) + (m : ℂ) by push_cast; ring, ← h1, h2,
      show ((k : ℂ) + a + b + c + d - 1) + (k : ℂ) = 2 * (k : ℂ) + a + b + c + d - 1 by ring]
  have hac_sp : (ascPochhammer ℂ (k + m)).eval (a + c) =
      (ascPochhammer ℂ k).eval (a + c) * (ascPochhammer ℂ m).eval ((k : ℂ) + a + c) := by
    rw [Hypergeometric.ascPochhammer_eval_add, show a + c + (k : ℂ) = (k : ℂ) + a + c by ring]
  have hbd_sp : (ascPochhammer ℂ (k + m)).eval (b + d) =
      (ascPochhammer ℂ k).eval (b + d) * (ascPochhammer ℂ m).eval ((k : ℂ) + b + d) := by
    rw [Hypergeometric.ascPochhammer_eval_add, show b + d + (k : ℂ) = (k : ℂ) + b + d by ring]
  have hks_m := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ)
    (u := (k : ℂ) + a + b + c + d - 1) (n := m) fun j _ ↦ hks j
  have hsh_k : (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) ≠ 0 := by
    rw [show (k : ℂ) + a + b + c + h - 1 = (k : ℂ) + (a + b + c + h) - 1 by ring]
    exact ascPochhammer_shift_sub_one_ne_zero hsh k
  have hsh_m := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ)
    (u := 2 * (k : ℂ) + a + b + c + h) (n := m) fun j _ ↦ by simpa [b_vec] using hb_nr 1 j
  have hac_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac k
  have hac_m : (ascPochhammer ℂ m).eval ((k : ℂ) + a + c) ≠ 0 := by
    rw [show (k : ℂ) + a + c = a + c + (k : ℂ) by ring]
    exact Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hac k m
  have hbd_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hbd k
  have hbd_m : (ascPochhammer ℂ m).eval ((k : ℂ) + b + d) ≠ 0 := by
    rw [show (k : ℂ) + b + d = b + d + (k : ℂ) by ring]
    exact Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hbd k m
  rw [wilsonConnCoeff_apply, Nat.add_sub_cancel_left, hac_sp, hbd_sp, pow_add,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [a_vec, b_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  exact wilson_col_alg_one (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (k + m).factorial_ne_zero)
    hac_k hac_m hbd_k hbd_m hsh_k hsh_m hks_m hch hs_id

private lemma hasSum_wilson_genFun_one_col {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℂ) {a b c d h : ℂ}
    (hac : 0 < (a + c).re) (hbd : 0 < (b + d).re) (hbh : 0 < (b + h).re)
    (hsh : 0 < (a + b + c + h).re) :
    HasSum
      (fun k : ℕ ↦ ∑' m : ℕ,
        (ρ ^ (k + m) / ((ascPochhammer ℂ (k + m)).eval (a + c) *
          (ascPochhammer ℂ (k + m)).eval (b + d) * ((k + m)! : ℂ))) *
        (wilsonConnCoeff a b c d h (k + m) k * (wilsonPolyC a b c h k).eval (x ^ 2)))
      (ordinaryHypergeometric (a + Complex.I * x) (c + Complex.I * x) (a + c) ρ *
        ordinaryHypergeometric (b - Complex.I * x) (d - Complex.I * x) (b + d) ρ) := by
  refine hasSum_wilson_connect_one_col (d := d) hρ x hac hbh hsh (fun n ↦ ρ ^ n /
    ((ascPochhammer ℂ n).eval (a + c) * (ascPochhammer ℂ n).eval (b + d) * (n ! : ℂ)))
    ⟨max 1 ((a + c).re⁻¹) * max 1 ((b + d).re⁻¹), 2, by positivity, fun n ↦ ?_⟩ ?_ (fun _ ↦ rfl)
  · have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hinv_ac := Hypergeometric.inv_norm_ascPochhammer_le hac n
    have hinv_bd := Hypergeometric.inv_norm_ascPochhammer_le hbd n
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, div_eq_mul_inv, mul_inv,
      mul_inv]
    calc _ ≤ (n ! : ℝ) ^ 3 * (‖ρ‖ ^ n * ((max 1 ((a + c).re⁻¹) * (1 + (n : ℝ)) / (n ! : ℝ)) *
            (max 1 ((b + d).re⁻¹) * (1 + (n : ℝ)) / (n ! : ℝ)) * (n ! : ℝ)⁻¹)) := by gcongr
      _ = max 1 ((a + c).re⁻¹) * max 1 ((b + d).re⁻¹) * (1 + (n : ℝ)) ^ (2 : ℝ) * ‖ρ‖ ^ n := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hnf.ne']
  · simpa only [mul_comm (ρ ^ _), div_mul_eq_mul_div] using hasSum_wilsonPolyC_genFun_two a b c d
      x hρ (add_natCast_ne_zero_of_re_pos hac) (add_natCast_ne_zero_of_re_pos hbd)

/-- First generalized generating function for Wilson polynomials (`HasSum` form, Theorem 2.1):
for `‖ρ‖ < 1`, `x : ℂ`, `0 < a.re, b.re, c.re, d.re, h.re`, and `a + b + c + d ≠ 1`,
`∑' k, ((k + s)_k / ((k + s')_k (a + c)_k (b + d)_k k!)) *`
`₄F₃(d - h, 2k + s, k + a + b, k + b + c; k + s, 2k + s' + 1, k + b + d; ρ) * ρ^k * W_k(x^2) =`
`₂F₁(a + i x, c + i x; a + c; ρ) * ₂F₁(b - i x, d - i x; b + d; ρ)`
where `s = a + b + c + d - 1` and `s' = a + b + c + h - 1`. -/
theorem hasSum_wilson_genFun_one {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℂ) {a b c d h : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (hh : 0 < h.re)
    (hne : a + b + c + d ≠ 1) :
    HasSum
      (fun k : ℕ ↦
        (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) /
          ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
            (ascPochhammer ℂ k).eval (a + c) * (ascPochhammer ℂ k).eval (b + d) * (k ! : ℂ)) *
          Hypergeometric.generalized
            ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
            ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d] ρ *
          ρ ^ k * (wilsonPolyC a b c h k).eval (x ^ 2))
      (ordinaryHypergeometric (a + Complex.I * x) (c + Complex.I * x) (a + c) ρ *
        ordinaryHypergeometric (b - Complex.I * x) (d - Complex.I * x) (b + d) ρ) := by
  have hac : 0 < (a + c).re := by simp only [Complex.add_re]; linarith
  have hbd : 0 < (b + d).re := by simp only [Complex.add_re]; linarith
  have hbh : 0 < (b + h).re := by simp only [Complex.add_re]; linarith
  have hsh : 0 < (a + b + c + h).re := by simp only [Complex.add_re]; linarith
  refine (hasSum_wilson_genFun_one_col hρ x hac hbd hbh hsh).congr_fun fun k ↦ ?_
  refine (wilson_genFun_one_col_eq hρ x hac hbd hsh k fun m h0 ↦ ?_).symm
  rcases Nat.eq_zero_or_pos (k + m) with hkm | hkm
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := ⟨by omega, by omega⟩
    exact sub_ne_zero.mpr hne (by simpa using h0)
  · have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at hre
    have hkm1 : (1 : ℝ) ≤ (k : ℝ) + (m : ℝ) := by exact_mod_cast hkm
    linarith

/-- First generalized generating function for Wilson polynomials (`tsum` form). -/
theorem wilson_genFun_one {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℂ) {a b c d h : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (hh : 0 < h.re)
    (hne : a + b + c + d ≠ 1) :
    ordinaryHypergeometric (a + Complex.I * x) (c + Complex.I * x) (a + c) ρ *
        ordinaryHypergeometric (b - Complex.I * x) (d - Complex.I * x) (b + d) ρ =
      ∑' k : ℕ,
        (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) /
          ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
            (ascPochhammer ℂ k).eval (a + c) * (ascPochhammer ℂ k).eval (b + d) * (k ! : ℂ)) *
          Hypergeometric.generalized
            ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
            ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d] ρ *
          ρ ^ k * (wilsonPolyC a b c h k).eval (x ^ 2) :=
  (hasSum_wilson_genFun_one hρ x ha hb hc hd hh hne).tsum_eq.symm

/-- Counterexample showing that `a + b + c + d ≠ 1` cannot be omitted in `wilson_genFun_one`:
at `a = b = c = d = 1 / 4`, `h = 5 / 4`, `x = 1`, `ρ = 1 / 2` (satisfying `‖ρ‖ < 1`, `0 < x`,
and `IsConjPairMultiset` for both `{a, b, c, d}` and `{a, b, c, h}`), the `k = 0` lower
parameter `a + b + c + d - 1` vanishes, collapsing `${}_4F_3(\dots; 0, \dots; 1/2)` to `1`
whereas the true `k = 0` contribution is `7 / 8`. -/
theorem not_wilson_genFun_one_sum_eq_one :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ (0 : ℝ) < 1 ∧
      IsConjPairMultiset ({(1 / 4 : ℂ), 1 / 4, 1 / 4, 1 / 4} : Multiset ℂ) ∧
      IsConjPairMultiset ({(1 / 4 : ℂ), 1 / 4, 1 / 4, 5 / 4} : Multiset ℂ) ∧
      (1 / 4 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 = 1 ∧
      ordinaryHypergeometric ((1 / 4 : ℂ) + Complex.I * ((1 : ℝ) : ℂ))
          ((1 / 4 : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) ((1 / 4 : ℂ) + 1 / 4) (1 / 2 : ℂ) *
        ordinaryHypergeometric ((1 / 4 : ℂ) - Complex.I * ((1 : ℝ) : ℂ))
          ((1 / 4 : ℂ) - Complex.I * ((1 : ℝ) : ℂ)) ((1 / 4 : ℂ) + 1 / 4) (1 / 2 : ℂ) ≠
        ∑' k : ℕ,
          (ascPochhammer ℂ k).eval ((k : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 - 1) /
            ((ascPochhammer ℂ k).eval ((k : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 5 / 4 - 1) *
              (ascPochhammer ℂ k).eval ((1 / 4 : ℂ) + 1 / 4) *
              (ascPochhammer ℂ k).eval ((1 / 4 : ℂ) + 1 / 4) * (k ! : ℂ)) *
            Hypergeometric.generalized
              ![(1 / 4 : ℂ) - 5 / 4,
                2 * (k : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 - 1,
                (k : ℂ) + 1 / 4 + 1 / 4, (k : ℂ) + 1 / 4 + 1 / 4]
              ![(k : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 - 1,
                2 * (k : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 5 / 4,
                (k : ℂ) + 1 / 4 + 1 / 4] (1 / 2 : ℂ) *
            (1 / 2 : ℂ) ^ k *
            (wilsonPolyC (1 / 4) (1 / 4) (1 / 4) (5 / 4) k).eval (((1 : ℝ) : ℂ) ^ 2) := by
  have hρ : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hms1 : IsConjPairMultiset ({(1 / 4 : ℂ), 1 / 4, 1 / 4, 1 / 4} : Multiset ℂ) := by
    rw [isConjPairMultiset_iff]
    refine ⟨fun z hz ↦ ?_, by simp [Multiset.insert_eq_cons, map_inv₀, map_ofNat]⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num
  have hms2 : IsConjPairMultiset ({(1 / 4 : ℂ), 1 / 4, 1 / 4, 5 / 4} : Multiset ℂ) := by
    rw [isConjPairMultiset_iff]
    refine ⟨fun z hz ↦ ?_, by simp [Multiset.insert_eq_cons, map_div₀, map_inv₀, map_ofNat]⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨hρ, zero_lt_one, hms1, hms2, by norm_num, fun heq ↦ ?_⟩
  let a : ℂ := 1 / 4; let b : ℂ := 1 / 4; let c : ℂ := 1 / 4; let d : ℂ := 1 / 4
  let h : ℂ := 5 / 4; let x : ℂ := ((1 : ℝ) : ℂ); let ρ : ℂ := 1 / 2
  have hac : 0 < (a + c).re := by simp [a, c]
  have hbd : 0 < (b + d).re := by simp [b, d]
  have hbh : 0 < (b + h).re := by simp [b, h]; norm_num
  have hsh : 0 < (a + b + c + h).re := by simp [a, b, c, h]; norm_num
  have hcol_hasSum := hasSum_wilson_genFun_one_col hρ x hac hbd hbh hsh
  let col : ℕ → ℂ := fun k ↦ ∑' m : ℕ,
    (ρ ^ (k + m) / ((ascPochhammer ℂ (k + m)).eval (a + c) *
      (ascPochhammer ℂ (k + m)).eval (b + d) * ((k + m)! : ℂ))) *
    (wilsonConnCoeff a b c d h (k + m) k * (wilsonPolyC a b c h k).eval (x ^ 2))
  let lit : ℕ → ℂ := fun k ↦
    (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) /
      ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
        (ascPochhammer ℂ k).eval (a + c) * (ascPochhammer ℂ k).eval (b + d) * (k ! : ℂ)) *
      Hypergeometric.generalized
        ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
        ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d] ρ *
      ρ ^ k * (wilsonPolyC a b c h k).eval (x ^ 2)
  have hcol_succ (k : ℕ) : col (k + 1) = lit (k + 1) := by
    refine wilson_genFun_one_col_eq hρ x hac hbd hsh (k + 1) fun m h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [a, b, c, d, Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at hre
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hcol_sum : Summable col := hcol_hasSum.summable
  have hlit_sum : Summable lit :=
    (summable_nat_add_iff 1).mp ((hcol_sum.comp_injective (add_left_injective 1)).congr hcol_succ)
  have hcol_tsum : (∑' k : ℕ, col k) = ∑' k : ℕ, lit k := hcol_hasSum.tsum_eq.trans heq
  rw [hcol_sum.tsum_eq_zero_add, hlit_sum.tsum_eq_zero_add] at hcol_tsum
  have h0_eq : col 0 = lit 0 := by
    linear_combination hcol_tsum - tsum_congr hcol_succ
  have hcol0 : col 0 = 7 / 8 := by
    have hsupp : ∀ m ∉ range 2,
        (ρ ^ (0 + m) / ((ascPochhammer ℂ (0 + m)).eval (a + c) *
          (ascPochhammer ℂ (0 + m)).eval (b + d) * ((0 + m)! : ℂ))) *
        (wilsonConnCoeff a b c d h (0 + m) 0 * (wilsonPolyC a b c h 0).eval (x ^ 2)) = 0 := by
      intro m hm
      have hm2 : 1 < m := by rw [Finset.mem_range, not_lt] at hm; omega
      have hdh : (ascPochhammer ℂ m).eval (d - h) = 0 := by
        rw [show d - h = -((1 : ℕ) : ℂ) by dsimp [d, h]; norm_num]
        exact ascPochhammer_eval_neg_natCast_of_lt hm2
      simp [wilsonConnCoeff_apply, hdh]
    dsimp only [col]
    rw [tsum_eq_sum hsupp, sum_range_succ, sum_range_one]
    simp only [Nat.zero_add, pow_zero, pow_one, ascPochhammer_zero, ascPochhammer_one, eval_one,
      eval_X, wilsonPolyC_zero, wilsonConnCoeff_apply, Nat.choose_zero_right, Nat.cast_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.sub_zero, mul_one, one_mul, div_one, add_zero]
    dsimp only [a, b, c, d, h, ρ]; norm_num
  have hlit0 : lit 0 = 1 := by
    have h43 := Hypergeometric.generalized_eq_one_of_upper_zero
      ![(0 : ℂ) + a + b + c + d - 1, 2 * (0 : ℂ) + a + b + c + h, (0 : ℂ) + b + d] ρ
      (i₀ := 1) (a := ![d - h, 2 * (0 : ℂ) + a + b + c + d - 1, (0 : ℂ) + a + b,
        (0 : ℂ) + b + c]) (by simp [a, b, c, d]; norm_num)
    simpa [lit] using h43
  rw [hcol0, hlit0] at h0_eq; norm_num at h0_eq

/-! ### 4. Second Generalized Wilson Generating Function (Theorem 2.2) -/

private lemma wilson_col_alg_two {rk rm ab_k ab_m ac_k ac_m ad_k ad_m pk pm pkm ch
    skm sk_km dh bc sh_k sh_m sk_k sk s2k : ℂ}
    (hpk : pk ≠ 0) (hpm : pm ≠ 0) (hpkm : pkm ≠ 0)
    (hab_k : ab_k ≠ 0) (hab_m : ab_m ≠ 0) (hac_k : ac_k ≠ 0) (hac_m : ac_m ≠ 0)
    (had_k : ad_k ≠ 0) (had_m : ad_m ≠ 0) (hsh_k : sh_k ≠ 0) (hsh_m : sh_m ≠ 0)
    (hch : ch = pkm / (pk * pm)) (hs : skm * sk_km = sk_k * sk * s2k) :
    skm / (ab_k * ab_m * (ac_k * ac_m) * (ad_k * ad_m) * pkm) * (rk * rm) *
      (ch * (sk_km * dh * ab_m * ac_m * bc) / (sh_k * sh_m)) =
    sk_k * sk / (sh_k * ab_k * ac_k * ad_k * pk) *
      (s2k * dh * bc / (pm * (sh_m * ad_m)) * rm) * rk := by
  rw [hch]
  have h1 : skm / (ab_k * ab_m * (ac_k * ac_m) * (ad_k * ad_m) * pkm) * (rk * rm) *
      (pkm / (pk * pm) * (sk_km * dh * ab_m * ac_m * bc) / (sh_k * sh_m)) =
      (skm * sk_km) * (rk * rm * dh * bc /
        (ab_k * ac_k * ad_k * ad_m * pk * pm * sh_k * sh_m)) := by
    field_simp
  rw [h1, hs]; field_simp

/-- Second generalized generating function for Wilson polynomials (`HasSum` form, Theorem 2.2):
for `‖ρ‖ < 1`, `x : ℂ`, and `0 < a.re, b.re, c.re, d.re, h.re` (holding without
`a + b + c + d ≠ 1`),
`∑' k, ((k + s)_k (s)_k / ((k + s')_k (a + b)_k (a + c)_k (a + d)_k k!)) *`
`₃F₂(2k + s, d - h, k + b + c; 2k + s' + 1, a + d + k; ρ) * ρ^k * W_k(x^2) =`
`(1 - ρ)^(-s) * ₄F₃(s / 2, (s + 1) / 2, a + i x, a - i x; a + b, a + c, a + d; -4ρ/(1-ρ)^2)`
where `s = a + b + c + d - 1` and `s' = a + b + c + h - 1`. -/
theorem hasSum_wilson_genFun_two {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℂ) {a b c d h : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (hh : 0 < h.re) :
    HasSum
      (fun k : ℕ ↦
        (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) *
            (ascPochhammer ℂ k).eval (a + b + c + d - 1) /
          ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
            (ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) *
            (ascPochhammer ℂ k).eval (a + d) * (k ! : ℂ)) *
          Hypergeometric.generalized
            ![2 * (k : ℂ) + a + b + c + d - 1, d - h, (k : ℂ) + b + c]
            ![2 * (k : ℂ) + a + b + c + h, a + d + (k : ℂ)] ρ *
          ρ ^ k * (wilsonPolyC a b c h k).eval (x ^ 2))
      ((1 - ρ) ^ (1 - a - b - c - d) *
        Hypergeometric.generalizedSlit
          ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2,
            a + Complex.I * x, a - Complex.I * x]
          ![a + b, a + c, a + d] (-4 * ρ / (1 - ρ) ^ 2)) := by
  have hab : 0 < (a + b).re := by simp only [Complex.add_re]; linarith
  have hac : 0 < (a + c).re := by simp only [Complex.add_re]; linarith
  have had : 0 < (a + d).re := by simp only [Complex.add_re]; linarith
  have hbh : 0 < (b + h).re := by simp only [Complex.add_re]; linarith
  have hsh : 0 < (a + b + c + h).re := by simp only [Complex.add_re]; linarith
  let s : ℂ := a + b + c + d - 1
  let Kab := max 1 ((a + b).re⁻¹); let Kac := max 1 ((a + c).re⁻¹)
  let Kad := max 1 ((a + d).re⁻¹)
  refine hasSum_wilson_connect_one_col (d := d) hρ x hac hbh hsh (fun n ↦
    (ascPochhammer ℂ n).eval s / ((ascPochhammer ℂ n).eval (a + b) *
      (ascPochhammer ℂ n).eval (a + c) * (ascPochhammer ℂ n).eval (a + d) * (n ! : ℂ)) * ρ ^ n)
    ⟨Kab * Kac * Kad, ‖s‖ + 3, by positivity, fun n ↦ ?_⟩ ?_ fun k ↦ ?_
  · have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hs_bd := Hypergeometric.norm_ascPochhammer_div_factorial_le s n
    have hinv_ab := Hypergeometric.inv_norm_ascPochhammer_le hab n
    have hinv_ac := Hypergeometric.inv_norm_ascPochhammer_le hac n
    have hinv_ad := Hypergeometric.inv_norm_ascPochhammer_le had n
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
    calc _ ≤ (n ! : ℝ) ^ 3 * (‖(ascPochhammer ℂ n).eval s‖ *
            ((Kab * (1 + (n : ℝ)) / (n ! : ℝ)) * (Kac * (1 + (n : ℝ)) / (n ! : ℝ)) *
              (Kad * (1 + (n : ℝ)) / (n ! : ℝ)) * (n ! : ℝ)⁻¹) * ‖ρ‖ ^ n) := by gcongr
      _ = Kab * Kac * Kad * ((‖(ascPochhammer ℂ n).eval s‖ / (n ! : ℝ)) *
            (1 + (n : ℝ)) ^ (3 : ℝ) * ‖ρ‖ ^ n) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp [hnf.ne']
      _ ≤ Kab * Kac * Kad * ((1 + (n : ℝ)) ^ ‖s‖ * (1 + (n : ℝ)) ^ (3 : ℝ) * ‖ρ‖ ^ n) := by
          gcongr
      _ = _ := by rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (n : ℝ))]; ring
  · refine (hasSum_wilsonPolyC_genFun_four a b c d x hρ
      (add_natCast_ne_zero_of_re_pos hab) (add_natCast_ne_zero_of_re_pos hac)
      (add_natCast_ne_zero_of_re_pos had)).congr_fun fun n ↦ ?_
    dsimp only [s]; ring
  · let a_vec : Fin 3 → ℂ := ![2 * (k : ℂ) + s, d - h, (k : ℂ) + b + c]
    let b_vec : Fin 2 → ℂ := ![2 * (k : ℂ) + a + b + c + h, a + d + (k : ℂ)]
    have hb_nr : Hypergeometric.NonResonantLower b_vec := fun j m ↦ by
      fin_cases j <;> dsimp [b_vec]
      · rw [show 2 * (k : ℂ) + a + b + c + h = (a + b + c + h) + (2 * (k : ℂ)) by ring, add_assoc]
        exact_mod_cast add_natCast_ne_zero_of_re_pos hsh (2 * k + m)
      · rw [add_assoc]; exact_mod_cast add_natCast_ne_zero_of_re_pos had (k + m)
    have hsum :=
      (Hypergeometric.hasSum_generalized_of_norm_lt_one (le_refl 3) a_vec hb_nr hρ).tsum_eq
    simp_rw [← mul_assoc]; rw [tsum_mul_right]; congr 1
    rw [show (k : ℂ) + a + b + c + d - 1 = (k : ℂ) + s by dsimp [s]; ring,
      show 2 * (k : ℂ) + a + b + c + d - 1 = 2 * (k : ℂ) + s by dsimp [s]; ring,
      ← hsum, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    have hch := choose_eq_factorial_div (K := ℂ) (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at hch
    have hs_prod : (ascPochhammer ℂ (k + m)).eval s *
        (ascPochhammer ℂ k).eval (((k + m : ℕ) : ℂ) + s) =
        (ascPochhammer ℂ k).eval ((k : ℂ) + s) * (ascPochhammer ℂ k).eval s *
          (ascPochhammer ℂ m).eval (2 * (k : ℂ) + s) := by
      have h1 := Hypergeometric.ascPochhammer_eval_add k m s
      have h2 := Hypergeometric.ascPochhammer_eval_add m k ((k : ℂ) + s)
      have h3 := Hypergeometric.ascPochhammer_eval_add k m ((k : ℂ) + s)
      rw [Nat.add_comm m k] at h2
      rw [h1, add_comm s (k : ℂ),
        show ((k + m : ℕ) : ℂ) + s = ((k : ℂ) + s) + (m : ℂ) by push_cast; ring,
        mul_assoc, ← h2, h3, show ((k : ℂ) + s) + (k : ℂ) = 2 * (k : ℂ) + s by ring]
      ring
    have hab_sp : (ascPochhammer ℂ (k + m)).eval (a + b) =
        (ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ m).eval ((k : ℂ) + a + b) := by
      rw [Hypergeometric.ascPochhammer_eval_add, show a + b + (k : ℂ) = (k : ℂ) + a + b by ring]
    have hac_sp : (ascPochhammer ℂ (k + m)).eval (a + c) =
        (ascPochhammer ℂ k).eval (a + c) * (ascPochhammer ℂ m).eval ((k : ℂ) + a + c) := by
      rw [Hypergeometric.ascPochhammer_eval_add, show a + c + (k : ℂ) = (k : ℂ) + a + c by ring]
    have had_sp : (ascPochhammer ℂ (k + m)).eval (a + d) =
        (ascPochhammer ℂ k).eval (a + d) * (ascPochhammer ℂ m).eval (a + d + (k : ℂ)) :=
      Hypergeometric.ascPochhammer_eval_add k m (a + d)
    have hsh_k : (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) ≠ 0 := by
      rw [show (k : ℂ) + a + b + c + h - 1 = (k : ℂ) + (a + b + c + h) - 1 by ring]
      exact ascPochhammer_shift_sub_one_ne_zero hsh k
    have hsh_m := Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ)
      (u := 2 * (k : ℂ) + a + b + c + h) (n := m) fun j _ ↦ by simpa [b_vec] using hb_nr 0 j
    have hab_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab k
    have hab_m : (ascPochhammer ℂ m).eval ((k : ℂ) + a + b) ≠ 0 := by
      rw [show (k : ℂ) + a + b = a + b + (k : ℂ) by ring]
      exact Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hab k m
    have hac_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac k
    have hac_m : (ascPochhammer ℂ m).eval ((k : ℂ) + a + c) ≠ 0 := by
      rw [show (k : ℂ) + a + c = a + c + (k : ℂ) by ring]
      exact Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hac k m
    have had_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos had k
    have had_m := Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos had k m
    rw [wilsonConnCoeff_apply, Nat.add_sub_cancel_left, hab_sp, hac_sp, had_sp, pow_add,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [a_vec, b_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
      show ((k + m : ℕ) : ℂ) + a + b + c + d - 1 = ((k + m : ℕ) : ℂ) + s by dsimp [s]; ring]
    exact wilson_col_alg_two (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (k + m).factorial_ne_zero)
      hab_k hab_m hac_k hac_m had_k had_m hsh_k hsh_m hch hs_prod

/-- Second generalized generating function for Wilson polynomials (`tsum` form). -/
theorem wilson_genFun_two {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℂ) {a b c d h : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (hh : 0 < h.re) :
    (1 - ρ) ^ (1 - a - b - c - d) *
        Hypergeometric.generalizedSlit
          ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2,
            a + Complex.I * x, a - Complex.I * x]
          ![a + b, a + c, a + d] (-4 * ρ / (1 - ρ) ^ 2) =
      ∑' k : ℕ,
        (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) *
            (ascPochhammer ℂ k).eval (a + b + c + d - 1) /
          ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
            (ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) *
            (ascPochhammer ℂ k).eval (a + d) * (k ! : ℂ)) *
          Hypergeometric.generalized
            ![2 * (k : ℂ) + a + b + c + d - 1, d - h, (k : ℂ) + b + c]
            ![2 * (k : ℂ) + a + b + c + h, a + d + (k : ℂ)] ρ *
          ρ ^ k * (wilsonPolyC a b c h k).eval (x ^ 2) :=
  (hasSum_wilson_genFun_two hρ x ha hb hc hd hh).tsum_eq.symm

end Papers.arxiv_1405_1918

end
