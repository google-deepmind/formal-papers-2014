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

public import Papers.arxiv_1405_1918.ContinuousHahn

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SlitContinuation
import PaperLib.MeasureTheory.Integral.OrthogonalSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Generalized Continuous Hahn Generating Functions (`arXiv:1405.1918`)

Formalizes Section 4 generating functions for `Polynomial.continuousHahnPoly` from
`arXiv:1405.1918v1` under standard Lean axioms, plus the counterexample for `a.re + b.re = 1 / 2`
in Theorem 4.3: `hasSum_chPoly_genFun_one` (Eq. (4.10)), `hasSum_chPoly_genFun_three`
(Eq. (4.12)), `hasSum_ch_genFun_one`, `ch_genFun_one` (Theorem 4.3,
guarded by `a.re + b.re ≠ 1 / 2`), `not_ch_genFun_one_re_sum_eq_half` (`a = b = 1/4, c = 5/4`),
and `hasSum_ch_genFun_two`, `ch_genFun_two` (Theorem 4.4).

## Formalization notes

* In Theorem 4.3 (`higher.tex:886–900`), the `k = 0` summand has first
  lower parameter `Re a + Re b - 1 / 2`, which vanishes when `a.re + b.re = 1 / 2`. The identity
  holds with `a.re + b.re ≠ 1 / 2` and fails when `a.re + b.re = 1 / 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Shared Analytic, Pochhammer, and Series Helpers -/

private abbrev pch (n : ℕ) (z : ℂ) : ℂ := (ascPochhammer ℂ n).eval z

private lemma add_natCast_ne_zero_of_re_pos {u : ℂ} (hu : 0 < u.re) (n : ℕ) : u + (n : ℂ) ≠ 0 :=
  fun h0 ↦ by have h := congrArg Complex.re h0; simp at h; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma pch_add_nat_ne_zero {w : ℂ} (hw : 0 < w.re) (k n : ℕ) : pch n ((k : ℂ) + w) ≠ 0 :=
  add_comm (k : ℂ) w ▸ Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hw k n

private lemma pch_add_two_mul (k p : ℕ) (u : ℂ) : (ascPochhammer ℂ (k + 2 * p)).eval u =
    (ascPochhammer ℂ k).eval u * (ascPochhammer ℂ (2 * p)).eval ((k : ℂ) + u) := by
  rw [Hypergeometric.ascPochhammer_eval_add, add_comm u (k : ℂ)]

private lemma pch_ch_denom_ne_zero {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) (k : ℕ) :
    pch k ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) ≠ 0 := by
  rcases k.eq_zero_or_pos with rfl | hk; · simp [pch]
  refine Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos ?_ k
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.conj_re, Complex.one_re]
  linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]

private lemma pch_two_mul_eq (p : ℕ) {w u v : ℂ} (h1 : w / 2 = u) (h2 : (w + 1) / 2 = v) :
    pch (2 * p) w = (4 : ℂ) ^ p * pch p u * pch p v :=
  h1 ▸ h2 ▸ Hypergeometric.ascPochhammer_two_mul_eq p w

private lemma one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw : ‖-w‖ < 1)

private lemma add_conj_eq (z : ℂ) : z + starRingEnd ℂ z = 2 * (z.re : ℂ) := by
  apply Complex.ext <;> simp; ring

private lemma add_conj_of_im_eq {z w : ℂ} (h : z.im = w.im) :
    z + starRingEnd ℂ w = (z.re : ℂ) + (w.re : ℂ) := by apply Complex.ext <;> simp [h]

private lemma sub_of_im_eq {z w : ℂ} (h : z.im = w.im) :
    z - w = (z.re : ℂ) - (w.re : ℂ) := by apply Complex.ext <;> simp [h]

private lemma choose_eq_factorial_div {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hkn : k ≤ n) : (n.choose k : K) = (n ! : K) / ((k ! : K) * ((n - k)! : K)) := by
  have hc : (n.choose k : K) * (k ! : K) * ((n - k)! : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero))]; linear_combination hc

private lemma hasSum_one_sub_cpow_neg (w : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ pch n w / (n ! : ℂ) * t ^ n) ((1 - t) ^ (-w)) := by
  have hb := (Hypergeometric.nonResonantLower_iff (![] : Fin 0 → ℂ)).mpr fun j ↦ j.elim0
  have h := Hypergeometric.hasSum_generalized_of_norm_lt_one (le_refl 1) ![w] hb ht
  rw [← Hypergeometric.generalizedSlit_eq_generalized ![w] hb ht,
    Hypergeometric.generalizedSlit_zero] at h
  exact h.congr_fun fun n ↦ by simp [Hypergeometric.generalizedCoeff_def, pch]

private lemma hasFPowerSeriesAt_ofScalars_of_small {F : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hr : 0 < r) (hsum : ∀ w : ℂ, ‖w‖ < r → HasSum (fun n : ℕ ↦ c n * w ^ n) (F w)) :
    HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  let r₁ : ℝ := 3 * r / 4; let r₀ : NNReal := ⟨r / 2, by positivity⟩
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₀ : (0 : ℝ) < (r₀ : ℝ) := by change 0 < r / 2; positivity
  have hev : ∀ᶠ n : ℕ in atTop, ‖c n * (r₁ : ℂ) ^ n‖ ≤ 1 :=
    ((tendsto_norm_zero.comp (hsum (r₁ : ℂ) (by simp [abs_of_pos hr₁,
      show r₁ < r by dsimp [r₁]; linarith])).summable.tendsto_atTop_zero).eventually
      (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hnorm_sum :
      Summable (fun n ↦ ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * (r₀ : ℝ) ^ n) := by
    refine Summable.of_norm_bounded_eventually (g := fun n ↦ (2 / 3 : ℝ) ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    rw [Nat.cofinite_eq_atTop]; filter_upwards [hev] with n hn
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (by positivity),
      show (r₀ : ℝ) ^ n = r₁ ^ n * (2 / 3 : ℝ) ^ n by
        rw [← mul_pow]; congr 1; change r / 2 = r₁ * (2 / 3); dsimp [r₁]; ring, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₁.le] using hn)
  have hrad := (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable hnorm_sum
  have hball := (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by exact_mod_cast hr₀) hrad)
  refine hball.hasFPowerSeriesAt.congr
    (eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr₀) fun w hw ↦ ?_)
  rw [Metric.mem_ball, dist_zero_right] at hw
  have h1 := hball.hasSum (y := w) (Metric.mem_eball.mpr <| by
    rw [edist_dist, dist_zero_right]
    exact lt_of_lt_of_le (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hw).trans_eq
      ENNReal.ofReal_coe_nnreal) hrad)
  rw [zero_add] at h1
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
  rw [show c = d from funext fun n ↦ by simpa using congrArg (fun p ↦ p.coeff n) hpeq]
  exact hd_all z hz

private lemma norm_ascPochhammer_div_factorial_le_choose {v : ℂ} {K : ℕ}
    (hv : ‖v‖ ≤ (K : ℝ)) (m : ℕ) : ‖pch m v‖ / (m ! : ℝ) ≤ ((K + m).choose m : ℝ) := by
  induction m with
  | zero => simp [pch]
  | succ m ih =>
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have htri : ‖v + (m : ℂ)‖ ≤ ((K + m + 1 : ℕ) : ℝ) :=
      (norm_add_le v (m : ℂ)).trans (by rw [Complex.norm_natCast]; push_cast; linarith)
    have hnat : ((K + m + 1 : ℕ) : ℝ) * ((K + m).choose m : ℝ) =
        ((K + (m + 1)).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast (by simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (K + m) m)
    rw [pch, ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_comm ((m : ℝ) + 1), mul_div_mul_comm]
    exact (mul_le_mul ih (div_le_div_of_nonneg_right htri hm1.le) (by positivity)
      (by positivity)).trans_eq (by rw [← mul_div_assoc, div_eq_iff hm1.ne']; linarith)

private lemma tendsto_pch_sub_two_mul_div (w c : ℂ) (m : ℕ) : Tendsto
    (fun t : ℝ ↦ pch m (w - 2 * c * (t : ℂ)) / (-2 * (t : ℂ)) ^ m) atTop (𝓝 (c ^ m)) := by
  induction m with
  | zero => simp [pch]
  | succ k ih =>
    have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ))⁻¹) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_inv_atTop_zero.congr' <| by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hstep : Tendsto (fun t : ℝ ↦ (w - 2 * c * (t : ℂ) + (k : ℂ)) / (-2 * (t : ℂ)))
        atTop (𝓝 c) := (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv) :
        Tendsto (fun t : ℝ ↦ c + ((w + (k : ℂ)) / (-2 : ℂ)) * ((t : ℂ))⁻¹)
          atTop (𝓝 c)).congr' <| by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [Complex.ofReal_ne_zero.mpr ht.ne']; ring
    rw [pow_succ]; exact (ih.mul hstep).congr' <| Eventually.of_forall fun _ ↦ by
      dsimp only [pch]; rw [ascPochhammer_succ_eval, pow_succ, div_mul_div_comm]

private lemma summable_norm_kummerM (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + (n : ℂ) ≠ 0) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖pch n a / (pch n b * (n ! : ℂ)) * z ^ n‖) := by
  have hΓ : Complex.Gamma b ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hb k (by linear_combination hk)
  refine ((Complex.summable_norm_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).mul_left
    ‖Complex.Gamma b‖).congr fun n ↦ ?_
  rw [← norm_mul]; congr 1
  have hGn := Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer (u := b) (n := n)
    fun m _ ↦ hb m
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
  rw [← mul_assoc, hGn]; dsimp only [pch]; field_simp [hΓ]

private lemma tsum_eq_tsum_two_mul {f : ℕ → ℂ} (hf : Summable f)
    (hodd : ∀ p : ℕ, f (2 * p + 1) = 0) : (∑' m : ℕ, f m) = ∑' p : ℕ, f (2 * p) := by
  have hpart (N : ℕ) : ∑ m ∈ range (2 * N), f m = ∑ p ∈ range N, f (2 * p) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, hodd, add_zero, ih,
        sum_range_succ]
  have h2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩
  exact tendsto_nhds_unique
    (by simpa only [Function.comp_def, hpart] using hf.hasSum.tendsto_sum_nat.comp h2)
    (hf.comp_injective fun _ _ h ↦ by omega).hasSum.tendsto_sum_nat

private lemma exists_sum_norm_chConnCoeff_mul_chPoly_le {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (x : ℝ) :
    ∃ K τ : ℝ, 0 < K ∧ 0 < τ ∧ ∀ n : ℕ, (∑ k ∈ range (n + 1), ‖chConnCoeff a b c n k‖ *
      ‖(Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
        (x : ℂ)‖) ≤ K * (1 + (n : ℝ)) ^ τ * (n ! : ℝ) := by
  obtain ⟨K₂, σ₂, hK₂, hσ₂, hconn⟩ := norm_chConnCoeff_le ha hb hc
  obtain ⟨σ, hσ, hpoly⟩ := exists_chPoly_bound a c x
  refine ⟨2 * K₂, σ₂ + σ + 2, by positivity, by positivity, fun n ↦ ?_⟩
  have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hterm : ∀ k ∈ range (n + 1), ‖chConnCoeff a b c n k‖ *
      ‖(Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
        (x : ℂ)‖ ≤ 2 * K₂ * (1 + (n : ℝ)) ^ (σ₂ + σ + 1) * (n ! : ℝ) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkr : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    have hcb := (Hypergeometric.centralBinom_div_four_pow_le k).trans
      (show 2 * (1 + (k : ℝ)) ≤ 2 * (1 + (n : ℝ)) by linarith)
    have hpk := (hpoly k).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (show 1 + (k : ℝ) ≤ 1 + (n : ℝ) by linarith) hσ.le)
      (by positivity))
    have hcn := hconn n k hkn
    calc _ ≤ (K₂ * (1 + (n : ℝ)) ^ σ₂ * ((n ! : ℝ) * (k ! : ℝ) * (4 : ℝ) ^ k / ((2 * k)! : ℝ))) *
            ((k ! : ℝ) * (1 + (n : ℝ)) ^ σ) := by gcongr
      _ = K₂ * (1 + (n : ℝ)) ^ σ₂ * (1 + (n : ℝ)) ^ σ *
            ((n ! : ℝ) * ((4 : ℝ) ^ k * (k ! : ℝ) ^ 2 / ((2 * k)! : ℝ))) := by rw [sq]; ring
      _ ≤ K₂ * (1 + (n : ℝ)) ^ σ₂ * (1 + (n : ℝ)) ^ σ * ((n ! : ℝ) * (2 * (1 + (n : ℝ)))) :=
          by gcongr
      _ = _ := by rw [Real.rpow_add h1n, Real.rpow_add h1n, Real.rpow_one]; ring
  have hrp : (1 + (n : ℝ)) ^ (σ₂ + σ + 2) = (1 + (n : ℝ)) ^ (σ₂ + σ + 1) * (1 + (n : ℝ)) := by
    rw [show σ₂ + σ + 2 = (σ₂ + σ + 1) + 1 by ring, Real.rpow_add h1n, Real.rpow_one]
  refine (sum_le_sum hterm).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, hrp]; push_cast; ring

private lemma hasSum_ch_connect_col {x : ℝ} {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hab : a.im = b.im) (hbc : b.im = c.im)
    (w : ℕ → ℂ) {W : ℂ}
    (hw_abs : ∀ τ : ℝ, Summable (fun n : ℕ ↦ (n ! : ℝ) * (1 + (n : ℝ)) ^ τ * ‖w n‖))
    (hrow : HasSum (fun n : ℕ ↦ w n * (Polynomial.continuousHahnPoly a b
      (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval (x : ℂ)) W)
    {col : ℕ → ℂ} (hcol : ∀ k : ℕ, (∑' p : ℕ, w (k + 2 * p) * (chConnCoeff a b c (k + 2 * p) k *
      (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval (x : ℂ))) =
      col k) : HasSum col W := by
  let A : ℕ → ℕ → ℂ := fun n k ↦ if k ≤ n then w n * (chConnCoeff a b c n k *
    (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval (x : ℂ))
    else 0
  have hA_row (n : ℕ) : ∑ k ∈ range (n + 1), A n k = w n *
      (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval (x : ℂ) := by
    rw [ch_connect a b c (x : ℂ) n ha hb hc hab hbc, mul_sum]; exact sum_congr rfl fun k hk ↦ by
      simp only [A, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte]
  obtain ⟨K, τ, _, _, hbound⟩ := exists_sum_norm_chConnCoeff_mul_chPoly_le ha hb hc x
  have hA_abs : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖A n k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((hw_abs τ).mul_left K)
    rw [show ∑ k ∈ range (n + 1), ‖A n k‖ = ‖w n‖ * ∑ k ∈ range (n + 1),
        ‖chConnCoeff a b c n k‖ *
          ‖(Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
            (x : ℂ)‖ by
      rw [mul_sum]; exact sum_congr rfl fun k hk ↦ by
        simp only [A, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte, norm_mul]]
    exact (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg _)).trans_eq (by ring)
  obtain ⟨hcol_summable, hcol_sum, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
  have hinner (k : ℕ) : (∑' m : ℕ, A (k + m) k) = col k := by
    have hodd (p : ℕ) : A (k + (2 * p + 1)) k = 0 := by
      simp [A, chConnCoeff_of_odd (a := a) (b := b) (c := c) (n := k + (2 * p + 1)) (k := k)
        (by rw [Nat.add_sub_cancel_left]; exact ⟨p, rfl⟩)]
    rw [tsum_eq_tsum_two_mul (hcol_summable k) hodd, ← hcol k]
    exact tsum_congr fun p ↦ by simp [A]
  have heq := hrow.tsum_eq; simp_rw [← hA_row] at heq; rw [hswap, tsum_congr hinner] at heq
  rw [← heq]; exact (hcol_sum.congr hinner).hasSum

/-! ### 2. Standard Generating Function (Eq. (4.10)) -/

private lemma eval_chPoly_eq_cauchy_limit (a b c d x : ℂ) (n : ℕ)
    (hac : pch n (a + c) ≠ 0) (hbd : pch n (b + d) ≠ 0) :
    (Polynomial.continuousHahnPoly a b c d n).eval x / (pch n (a + c) * pch n (b + d)) =
      ∑ j ∈ range (n + 1), (pch j (a + I * x) / (pch j (a + c) * (j ! : ℂ)) * (-I) ^ j) *
        (pch (n - j) (d - I * x) / (pch (n - j) (b + d) * ((n - j)! : ℂ)) * I ^ (n - j)) := by
  let R : ℝ → ℂ := fun t ↦ ∑ j ∈ range (n + 1),
    (pch j (a + I * x) / (pch j (a + c) * (j ! : ℂ)) *
      (pch j (c + I * x - 2 * (-I) * (t : ℂ)) / (-2 * (t : ℂ)) ^ j)) *
    (pch (n - j) (d - I * x) / (pch (n - j) (b + d) * ((n - j)! : ℂ)) *
      (pch (n - j) (b - I * x - 2 * I * (t : ℂ)) / (-2 * (t : ℂ)) ^ (n - j)))
  refine tendsto_nhds_unique
    (((tendsto_wilsonPolyC_div_eq_continuousHahnPoly a b c d x n).div_const
      (pch n (a + c) * pch n (b + d))).congr' ?_)
    (tendsto_finsetSum _ fun j _ ↦
      (tendsto_const_nhds.mul (tendsto_pch_sub_two_mul_div _ (-I) _)).mul
        (tendsto_const_nhds.mul (tendsto_pch_sub_two_mul_div _ I _)) : Tendsto R atTop _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h2t : (-2 * (t : ℂ)) ^ n ≠ 0 :=
    pow_ne_zero n (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht.ne'))
  rw [eval_wilsonPolyC_sq_eq_cauchy _ _ _ _ (x + (t : ℂ)) n
      (by rwa [sub_add_add_cancel]) (by rwa [sub_add_add_cancel]),
    sub_add_add_cancel, sub_add_add_cancel,
    show (a - I * (t : ℂ)) + I * (x + (t : ℂ)) = a + I * x by ring,
    show (c + I * (t : ℂ)) + I * (x + (t : ℂ)) = c + I * x - 2 * (-I) * (t : ℂ) by ring,
    show (b - I * (t : ℂ)) - I * (x + (t : ℂ)) = b - I * x - 2 * I * (t : ℂ) by ring,
    show (d + I * (t : ℂ)) - I * (x + (t : ℂ)) = d - I * x by ring]
  have hdiv (X : ℂ) : (pch n (a + c) * pch n (b + d) * (n ! : ℂ) * X) / ((-2 * (t : ℂ)) ^ n *
      (n ! : ℂ)) / (pch n (a + c) * pch n (b + d)) = X / (-2 * (t : ℂ)) ^ n := by
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, h2t, hac, hbd]
  dsimp only [pch] at hdiv ⊢; rw [hdiv, sum_div]; refine sum_congr rfl fun j hj ↦ ?_
  rw [show (-2 * (t : ℂ)) ^ n = (-2 * (t : ℂ)) ^ j * (-2 * (t : ℂ)) ^ (n - j) by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]; ring

/-- Product-of-`${}_1F_1$` generating function for continuous Hahn polynomials (`HasSum` form,
Eq. (4.10), Koekoek `(9.4.11)`): for `a, b, x, ρ : ℂ` with `(a + ā) + n ≠ 0` and
`(b + b̄) + n ≠ 0` for all `n : ℕ`,
`∑' n, p_n(x; a, b, ā, b̄) / ((a + ā)_n (b + b̄)_n) * ρ^n =`
`₁F₁(a + i x; a + ā; -i ρ) * ₁F₁(b̄ - i x; b + b̄; i ρ)`. -/
theorem hasSum_chPoly_genFun_one (a b x ρ : ℂ)
    (ha : ∀ n : ℕ, a + starRingEnd ℂ a + (n : ℂ) ≠ 0)
    (hb : ∀ n : ℕ, b + starRingEnd ℂ b + (n : ℂ) ≠ 0) : HasSum (fun n : ℕ ↦
        (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval x /
          ((ascPochhammer ℂ n).eval (a + starRingEnd ℂ a) *
            (ascPochhammer ℂ n).eval (b + starRingEnd ℂ b)) * ρ ^ n)
      (Complex.kummerM (a + Complex.I * x) (a + starRingEnd ℂ a) (-Complex.I * ρ) *
        Complex.kummerM (starRingEnd ℂ b - Complex.I * x) (b + starRingEnd ℂ b)
          (Complex.I * ρ)) := by
  have hprod : HasSum (fun n : ℕ ↦ ∑ j ∈ range (n + 1),
        (pch j (a + I * x) / (pch j (a + starRingEnd ℂ a) * (j ! : ℂ)) * (-I * ρ) ^ j) *
        (pch (n - j) (starRingEnd ℂ b - I * x) /
          (pch (n - j) (b + starRingEnd ℂ b) * ((n - j)! : ℂ)) * (I * ρ) ^ (n - j)))
      (Complex.kummerM (a + I * x) (a + starRingEnd ℂ a) (-I * ρ) *
        Complex.kummerM (starRingEnd ℂ b - I * x) (b + starRingEnd ℂ b) (I * ρ)) := by
    rw [← (Complex.hasSum_kummerM (a + I * x) ha (-I * ρ)).tsum_eq,
      ← (Complex.hasSum_kummerM (starRingEnd ℂ b - I * x) hb (I * ρ)).tsum_eq]
    exact hasSum_sum_range_mul_of_summable_norm
      (summable_norm_kummerM (a + I * x) ha (-I * ρ))
      (summable_norm_kummerM (starRingEnd ℂ b - I * x) hb (I * ρ))
  refine hprod.congr_fun fun n ↦ ?_
  rw [eval_chPoly_eq_cauchy_limit a b (starRingEnd ℂ a) (starRingEnd ℂ b) x n
    (Hypergeometric.ascPochhammer_eval_ne_zero fun k _ ↦ ha k)
    (Hypergeometric.ascPochhammer_eval_ne_zero fun k _ ↦ hb k), sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hpow : ρ ^ j * ρ ^ (n - j) = ρ ^ n := (pow_add ρ j (n - j)).symm.trans
    (congrArg (ρ ^ ·) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
  rw [mul_pow (-I) ρ j, mul_pow I ρ (n - j), ← hpow]; dsimp only [pch]; ring

/-! ### 3. Standard Generating Function (Eq. (4.12)) -/

private lemma chPoly_genFun_three_small_ball (a b c d x : ℂ)
    (hac : ∀ n : ℕ, a + c + (n : ℂ) ≠ 0) (had : ∀ n : ℕ, a + d + (n : ℂ) ≠ 0)
    {w : ℂ} (hw : ‖w‖ < 1 / 64) : HasSum
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a + b + c + d - 1) / ((ascPochhammer ℂ n).eval
          (a + c) * (ascPochhammer ℂ n).eval (a + d) * Complex.I ^ n) *
        (Polynomial.continuousHahnPoly a b c d n).eval x * w ^ n)
      ((1 - w) ^ (1 - a - b - c - d) * Hypergeometric.generalizedSlit
        ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2, a + Complex.I * x]
        ![a + c, a + d] (-4 * w / (1 - w) ^ 2)) := by
  let s : ℂ := a + b + c + d - 1
  let a_vec : Fin 3 → ℂ := ![s / 2, (s + 1) / 2, a + I * x]
  let b_vec : Fin 2 → ℂ := ![a + c, a + d]
  have hb_nr := (Hypergeometric.nonResonantLower_iff b_vec).mpr fun j m ↦ by
    fin_cases j <;> [exact hac m; exact had m]
  have hac_ne (m : ℕ) :=
    Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + c) (n := m) fun k _ ↦ hac k
  have had_ne (m : ℕ) :=
    Hypergeometric.ascPochhammer_eval_ne_zero (R := ℂ) (u := a + d) (n := m) fun k _ ↦ had k
  let g3 : ℕ → ℝ := fun j ↦ ‖Hypergeometric.generalizedCoeff a_vec b_vec 1 j * (1 / 2 : ℂ) ^ j‖
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_norm_zero.comp
    (Hypergeometric.summable_generalized_of_norm_lt_one a_vec hb_nr (z := (1 / 2 : ℂ))
      (by norm_num)).tendsto_atTop_zero) 1 zero_lt_one
  let C₁ : ℝ := 1 + ∑ j ∈ range N₀, g3 j
  have hC₁_nn : 0 ≤ C₁ := add_nonneg zero_le_one (sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hC₁ (j : ℕ) : ‖Hypergeometric.generalizedCoeff a_vec b_vec 1 j‖ ≤ C₁ * (2 : ℝ) ^ j := by
    have hle : g3 j ≤ C₁ := by
      by_cases hjN : j < N₀
      · exact (single_le_sum (f := g3) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hjN)).trans (le_add_of_nonneg_left zero_le_one)
      · have : g3 j < 1 := by simpa [g3, dist_zero_right] using hN₀ j (not_lt.mp hjN)
        exact this.le.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ norm_nonneg _))
    rw [show ‖Hypergeometric.generalizedCoeff a_vec b_vec 1 j‖ = g3 j * (2 : ℝ) ^ j by
      dsimp only [g3]; rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, mul_assoc,
        ← mul_pow]; norm_num]
    gcongr
  let K₀ : ℕ := ⌈‖s‖⌉₊; have hw1 : ‖w‖ < 1 := by linarith
  have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw1)
  have hw_koebe : ‖-4 * w / (1 - w) ^ 2‖ < 1 := by
    have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
      div_lt_one (pow_pos (by linarith) 2)]; nlinarith
  let coeff : ℕ → ℂ := fun n ↦ pch n s / (pch n (a + c) * pch n (a + d) * I ^ n) *
    (Polynomial.continuousHahnPoly a b c d n).eval x
  let A : ℕ → ℕ → ℂ := fun n j ↦ if j ≤ n then (-1 : ℂ) ^ j * (n.choose j : ℂ) *
    (pch (n + j) s / (n ! : ℂ)) * (pch j (a + I * x) / (pch j (a + c) * pch j (a + d))) * w ^ n
    else 0
  have hA_row (n : ℕ) : ∑ j ∈ range (n + 1), A n j = coeff n * w ^ n := by
    dsimp only [coeff]; rw [Polynomial.eval_continuousHahnPoly, ← mul_assoc, mul_sum, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsp (u : ℂ) : (ascPochhammer ℂ n).eval u = (ascPochhammer ℂ j).eval u *
        (ascPochhammer ℂ (n - j)).eval (u + (j : ℂ)) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjn, Hypergeometric.ascPochhammer_eval_add]
    have hsc := hsp (a + c); have hsd := hsp (a + d)
    simp only [A, hjn, ↓reduceIte, pch, Hypergeometric.ascPochhammer_eval_add n j s,
      add_comm s (n : ℂ)]
    rw [hsc, hsd, show (n : ℂ) + s = (n : ℂ) + a + b + c + d - 1 by dsimp [s]; ring]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, pow_ne_zero n Complex.I_ne_zero,
      hac_ne j, had_ne j, right_ne_zero_of_mul (hsc ▸ hac_ne n),
      right_ne_zero_of_mul (hsd ▸ had_ne n)]
  have hA_simp (j m : ℕ) : A (j + m) j =
      ((-4 : ℂ) ^ j * Hypergeometric.generalizedCoeff a_vec b_vec 1 j) *
        (pch m (s + 2 * (j : ℂ)) / (m ! : ℂ)) * w ^ (j + m) := by
    have hle : j ≤ j + m := Nat.le_add_right j m
    have hch := choose_eq_factorial_div (K := ℂ) hle; rw [Nat.add_sub_cancel_left] at hch
    have hs_sp : pch (j + m + j) s =
        (4 : ℂ) ^ j * pch j (s / 2) * pch j ((s + 1) / 2) * pch m (s + 2 * (j : ℂ)) := by
      rw [show j + m + j = 2 * j + m by omega, pch, pch, pch, pch,
        Hypergeometric.ascPochhammer_eval_add (2 * j) m s,
        Hypergeometric.ascPochhammer_two_mul_eq]
      push_cast; ring_nf
    simp only [A, hle, ↓reduceIte, a_vec, b_vec, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    rw [hch, hs_sp, show (-4 : ℂ) ^ j = (-1 : ℂ) ^ j * (4 : ℂ) ^ j by rw [← mul_pow]; norm_num]
    dsimp only [pch]; field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
      Nat.cast_ne_zero.mpr m.factorial_ne_zero, Nat.cast_ne_zero.mpr (j + m).factorial_ne_zero,
      hac_ne j, had_ne j]
  have hA_abs : Summable (fun n : ℕ ↦ ∑ j ∈ range (n + 1), ‖A n j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Hypergeometric.summable_one_add_nat_rpow_mul_pow 1 (ρ := (32 : ℂ) * w)
        (by simp; linarith)).mul_left (C₁ * (2 : ℝ) ^ K₀))
    have hterm : ∀ j ∈ range (n + 1), ‖A n j‖ ≤ C₁ * (2 : ℝ) ^ K₀ * (32 * ‖w‖) ^ n := by
      intro j hj; have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hv : ‖s + 2 * (j : ℂ)‖ ≤ ((K₀ + 2 * j : ℕ) : ℝ) := (norm_add_le _ _).trans (by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
        have := Nat.le_ceil ‖s‖; push_cast; linarith)
      have hsm_bd : ‖pch (n - j) (s + 2 * (j : ℂ))‖ / ((n - j)! : ℝ) ≤
          (2 : ℝ) ^ K₀ * (4 : ℝ) ^ n := by
        refine (norm_ascPochhammer_div_factorial_le_choose hv (n - j)).trans ?_
        have h1 : ((K₀ + 2 * j + (n - j)).choose (n - j) : ℝ) ≤
            (2 : ℝ) ^ (K₀ + 2 * j + (n - j)) := by
          exact_mod_cast (single_le_sum (f := fun i ↦ (K₀ + 2 * j + (n - j)).choose i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans_eq
            (Nat.sum_range_choose _)
        refine h1.trans ?_; rw [Nat.add_assoc K₀, pow_add, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n)
          by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
        gcongr <;> [norm_num; omega]
      rw [show A n j = ((-4 : ℂ) ^ j * Hypergeometric.generalizedCoeff a_vec b_vec 1 j) *
          (pch (n - j) (s + 2 * (j : ℂ)) / ((n - j)! : ℂ)) * w ^ n by
          simpa only [Nat.add_sub_of_le hjn] using hA_simp j (n - j),
        norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_ofNat, norm_div,
        Complex.norm_natCast]
      have _ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hjn
      have _ := (hC₁ j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjn) hC₁_nn)
      calc _ ≤ (4 : ℝ) ^ n * (C₁ * (2 : ℝ) ^ n) * ((2 : ℝ) ^ K₀ * (4 : ℝ) ^ n) * ‖w‖ ^ n :=
            by gcongr
        _ = _ := by rw [show (32 : ℝ) = 4 * 2 * 4 by norm_num, mul_pow, mul_pow, mul_pow]; ring
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, Real.rpow_one, norm_mul, Complex.norm_ofNat, mul_pow]
    push_cast; ring
  have hrow_sum : Summable (fun n : ℕ ↦ ‖coeff n * w ^ n‖) := Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ by rw [← hA_row n]; exact norm_sum_le _ _) hA_abs
  obtain ⟨_, _, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
  have hinner (j : ℕ) : (∑' m : ℕ, A (j + m) j) =
      (1 - w) ^ (-s) * Hypergeometric.generalizedCoeff a_vec b_vec (-4 * w / (1 - w) ^ 2) j := by
    have hpow_rel : (-4 * w) ^ j * (1 - w) ^ (-(s + 2 * (j : ℂ))) =
        (1 - w) ^ (-s) * (-4 * w / (1 - w) ^ 2) ^ j := by
      rw [show -(s + 2 * (j : ℂ)) = -s + -((2 * j : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ h1w, Complex.cpow_neg _ ((2 * j : ℕ) : ℂ), Complex.cpow_natCast,
        pow_mul, div_pow]; ring
    rw [show (fun m : ℕ ↦ A (j + m) j) = fun m ↦
        ((-4 * w) ^ j * Hypergeometric.generalizedCoeff a_vec b_vec 1 j) *
          (pch m (s + 2 * (j : ℂ)) / (m ! : ℂ) * w ^ m) by ext m; rw [hA_simp j m, pow_add]; ring,
      tsum_mul_left, (hasSum_one_sub_cpow_neg (s + 2 * (j : ℂ)) hw1).tsum_eq,
      Hypergeometric.generalizedCoeff_eq_mul_pow a_vec b_vec (-4 * w / (1 - w) ^ 2) j]
    linear_combination Hypergeometric.generalizedCoeff a_vec b_vec 1 j * hpow_rel
  suffices hval : (∑' n : ℕ, coeff n * w ^ n) = (1 - w) ^ (1 - a - b - c - d) *
      Hypergeometric.generalizedSlit ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2, a + I * x]
        ![a + c, a + d] (-4 * w / (1 - w) ^ 2) by
    rw [← hval]; exact hrow_sum.of_norm.hasSum.congr_fun fun n ↦ by dsimp only [coeff, pch, s]
  simp_rw [← hA_row]; rw [hswap]; simp_rw [hinner]
  rw [tsum_mul_left, ← Hypergeometric.generalized_def,
    ← Hypergeometric.generalizedSlit_eq_generalized a_vec hb_nr hw_koebe]
  dsimp only [a_vec, b_vec]; rw [show -s = 1 - a - b - c - d by dsimp [s]; ring,
    show s + 1 = a + b + c + d by dsimp [s]; ring]

/-- Koebe-slit `${}_3F_2$` generating function for continuous Hahn polynomials (`HasSum` form,
Eq. (4.12), Koekoek `(9.4.13)`): for `‖ρ‖ < 1`, `x : ℂ`, and `a, b, c, d : ℂ` with
`(a + c) + n ≠ 0` and `(a + d) + n ≠ 0` for all `n : ℕ`,
`∑' n, (s)_n / ((a + c)_n (a + d)_n i^n) * p_n(x; a, b, c, d) * ρ^n =`
`(1 - ρ)^(-s) * ₃F₂(s / 2, (s + 1) / 2, a + i x; a + c, a + d; -4ρ/(1-ρ)^2)`
where `s = a + b + c + d - 1`. -/
theorem hasSum_chPoly_genFun_three (a b c d x : ℂ) {ρ : ℂ} (hρ : ‖ρ‖ < 1)
    (hac : ∀ n : ℕ, a + c + (n : ℂ) ≠ 0) (had : ∀ n : ℕ, a + d + (n : ℂ) ≠ 0) : HasSum
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a + b + c + d - 1) / ((ascPochhammer ℂ n).eval
          (a + c) * (ascPochhammer ℂ n).eval (a + d) * Complex.I ^ n) *
        (Polynomial.continuousHahnPoly a b c d n).eval x * ρ ^ n)
      ((1 - ρ) ^ (1 - a - b - c - d) * Hypergeometric.generalizedSlit
          ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2, a + Complex.I * x]
          ![a + c, a + d] (-4 * ρ / (1 - ρ) ^ 2)) := by
  have hb_nr := (Hypergeometric.nonResonantLower_iff ![a + c, a + d]).mpr fun j m ↦ by
    fin_cases j <;> [exact hac m; exact had m]
  have hF_ana : AnalyticOnNhd ℂ (fun w ↦ (1 - w) ^ (1 - a - b - c - d) *
      Hypergeometric.generalizedSlit ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2, a + I * x]
        ![a + c, a + d] (-4 * w / (1 - w) ^ 2)) (Metric.ball 0 1) := fun w hw ↦ by
    have hw_n : ‖w‖ < 1 := by simpa using hw
    have hslit := one_sub_mem_slitPlane hw_n
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hslit).mul
      (AnalyticAt.comp (Hypergeometric.analyticOnNhd_generalizedSlit _ hb_nr
        (-4 * w / (1 - w) ^ 2) (Hypergeometric.neg_four_mul_div_one_sub_sq_mem_cutPlane hw_n))
        ((analyticAt_const.mul analyticAt_id).div ((analyticAt_const.sub analyticAt_id).pow 2)
          (pow_ne_zero 2 (Complex.slitPlane_ne_zero hslit))))
  exact hasSum_powerSeries_ball_of_small_ball hF_ana.differentiableOn
    (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)
    (fun w hw ↦ chPoly_genFun_three_small_ball a b c d x hac had hw) hρ

/-! ### 4. First Generalized Continuous Hahn Generating Function (Theorem 4.3) & Counterexample -/

private abbrev chColTerm (ρ : ℂ) (x : ℝ) (a b c : ℂ) (k : ℕ) : ℂ := ∑' p : ℕ, (ρ ^ (k + 2 * p) /
    (pch (k + 2 * p) (a + starRingEnd ℂ a) * pch (k + 2 * p) (b + starRingEnd ℂ b))) *
    (chConnCoeff a b c (k + 2 * p) k *
      (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval (x : ℂ))

private abbrev chGenOneTerm (ρ : ℂ) (x : ℝ) (a b c : ℂ) (k : ℕ) : ℂ :=
  pch k ((k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) /
    (pch k (a + starRingEnd ℂ a) * pch k (b + starRingEnd ℂ b) *
      pch k ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1)) * ρ ^ k *
    Hypergeometric.generalized
      ![((a.re : ℂ) + (b.re : ℂ) + (k : ℂ)) / 2, ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) + 1) / 2,
        (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2, (b.re : ℂ) - (c.re : ℂ)]
      ![(a.re : ℂ) + (b.re : ℂ) + ((k : ℂ) - 1) / 2, (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) / 2,
        (b.re : ℂ) + (k : ℂ) / 2, (b.re : ℂ) + ((k : ℂ) + 1) / 2,
        (a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2] (-(ρ ^ 2) / 4) *
    (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval (x : ℂ)

private lemma hasSum_ch_genFun_one_col (ρ : ℂ) (x : ℝ) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hab : a.im = b.im) (hbc : b.im = c.im) :
    HasSum (chColTerm ρ x a b c)
      (Complex.kummerM (a + Complex.I * (x : ℂ)) (a + starRingEnd ℂ a) (-Complex.I * ρ) *
        Complex.kummerM (starRingEnd ℂ b - Complex.I * (x : ℂ)) (b + starRingEnd ℂ b)
          (Complex.I * ρ)) := by
  have haa : 0 < (a + starRingEnd ℂ a).re := by simp; linarith
  have hbb : 0 < (b + starRingEnd ℂ b).re := by simp; linarith
  let K₁ : ℝ := max 1 ((a + starRingEnd ℂ a).re⁻¹) * max 1 ((b + starRingEnd ℂ b).re⁻¹)
  have hrow := hasSum_chPoly_genFun_one a b (x : ℂ) ρ
    (add_natCast_ne_zero_of_re_pos haa) (add_natCast_ne_zero_of_re_pos hbb)
  refine hasSum_ch_connect_col ha hb hc hab hbc
    (fun n ↦ ρ ^ n / (pch n (a + starRingEnd ℂ a) * pch n (b + starRingEnd ℂ b))) (fun τ ↦ ?_)
    (by simpa only [mul_comm (ρ ^ _), div_mul_eq_mul_div] using hrow) (fun _ ↦ rfl)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial (τ + 2)
      (norm_nonneg ρ)).mul_left K₁)
  have hnf : (n ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr n.factorial_pos).ne'
  have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv, mul_inv, Real.rpow_add h1n,
    show (1 + (n : ℝ)) ^ (2 : ℝ) = ((1 + (n : ℝ)) ^ (2 : ℕ)) by norm_cast]
  have := Hypergeometric.inv_norm_ascPochhammer_le haa n
  have := Hypergeometric.inv_norm_ascPochhammer_le hbb n
  calc _ ≤ (n ! : ℝ) * (1 + (n : ℝ)) ^ τ * (‖ρ‖ ^ n *
          ((max 1 ((a + starRingEnd ℂ a).re⁻¹) * (1 + (n : ℝ)) / (n ! : ℝ)) *
            (max 1 ((b + starRingEnd ℂ b).re⁻¹) * (1 + (n : ℝ)) / (n ! : ℝ)))) := by gcongr
    _ = _ := by dsimp [K₁]; field_simp [hnf]

private lemma ch_genFun_one_col_alg
    {ρk2p ρk ρ2p zp f4p fp aak aam bbk bbm sck abkp accp sk2p_k sk_k abm bc_p pk
      u0p u1p u2p v0p v1p v2p v3p : ℂ} {p : ℕ}
    (haak : aak ≠ 0) (haam : aam ≠ 0) (hbbk : bbk ≠ 0) (hsck : sck ≠ 0) (hf4p : f4p ≠ 0)
    (hfp : fp ≠ 0) (habkp : abkp ≠ 0) (hv0p : v0p ≠ 0) (hv1p : v1p ≠ 0) (hv2p : v2p ≠ 0)
    (hv3p : v3p ≠ 0) (haccp : accp ≠ 0) (hbbm : bbm = f4p * v2p * v3p)
    (habm : abm = f4p * u0p * u1p) (hsk : v0p * v1p * sk2p_k = sk_k * u2p * abkp)
    (hrho : ρk2p = ρk * ρ2p) (hz : (-1 : ℂ) ^ p * ρ2p = f4p * zp) :
    ρk2p / (aak * aam * (bbk * bbm)) *
        (((-1 : ℂ) ^ p * sk2p_k * aam * abm * bc_p / (f4p * fp * sck * accp * abkp)) * pk) =
      sk_k / (aak * bbk * sck) * ρk *
        (u0p * u1p * u2p * bc_p * zp / (fp * (v0p * v1p * v2p * v3p * accp))) * pk := by
  rw [hrho, hbbm, habm,
    show ρk * ρ2p / (aak * aam * (bbk * (f4p * v2p * v3p))) * (((-1 : ℂ) ^ p * sk2p_k * aam *
        (f4p * u0p * u1p) * bc_p / (f4p * fp * sck * accp * abkp)) * pk) =
      ((-1 : ℂ) ^ p * ρ2p) * (v0p * v1p * sk2p_k) * (ρk * u0p * u1p * bc_p * pk /
        (aak * bbk * f4p * v0p * v1p * v2p * v3p * fp * sck * accp * abkp)) by
      field_simp [haak, haam, hbbk, hsck, hf4p, hfp, habkp, hv0p, hv1p, hv2p, hv3p, haccp],
    hz, hsk]; field_simp [haak, hbbk, hsck, hf4p, hfp, habkp, hv0p, hv1p, hv2p, hv3p, haccp]

private lemma hasSum_generalized_of_le {p q : ℕ} (a : Fin p → ℂ) {b : Fin q → ℂ}
    (hb : Hypergeometric.NonResonantLower b) (hpq : p ≤ q) (z : ℂ) :
    HasSum (fun m : ℕ ↦ Hypergeometric.generalizedCoeff a b z m)
      (Hypergeometric.generalized a b z) := by
  have hreg := (Complex.hasSum_regularizedHGFun (a := Multiset.ofList (List.ofFn a))
    (b := Multiset.ofList (List.ofFn b)) (by simp [hpq]) z).mul_left
    (∏ j : Fin q, Complex.Gamma (b j))
  rw [Hypergeometric.generalized_def]; exact (hreg.summable.congr fun m ↦ by
    rw [← mul_assoc]
    exact Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff
      a b z m hb).hasSum

private lemma ch_genFun_one_col_eq (ρ : ℂ) (x : ℝ) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hab : a.im = b.im) (hbc : b.im = c.im)
    (k : ℕ) (hks : ∀ m : ℕ, ((k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) +
      (m : ℂ) ≠ 0) : chColTerm ρ x a b c k = chGenOneTerm ρ x a b c k := by
  let ac := starRingEnd ℂ a; let bc := starRingEnd ℂ b; let cc := starRingEnd ℂ c
  let sk : ℂ := (k : ℂ) + a + ac + b + bc - 1
  have ha_sum := add_conj_eq a; have hb_sum := add_conj_eq b
  have hab_c := add_conj_of_im_eq hab; have hac_c := add_conj_of_im_eq (hab.trans hbc)
  let u_vec : Fin 4 → ℂ :=
    ![((a.re : ℂ) + (b.re : ℂ) + (k : ℂ)) / 2, ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) + 1) / 2,
      (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2, (b.re : ℂ) - (c.re : ℂ)]
  let v_vec : Fin 5 → ℂ :=
    ![(a.re : ℂ) + (b.re : ℂ) + ((k : ℂ) - 1) / 2, (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) / 2,
      (b.re : ℂ) + (k : ℂ) / 2, (b.re : ℂ) + ((k : ℂ) + 1) / 2,
      (a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2]
  have hv_nr := (Hypergeometric.nonResonantLower_iff v_vec).mpr fun j m ↦ by
    fin_cases j <;> dsimp [v_vec]
    · exact fun h0 ↦ hks (2 * m) (by push_cast; linear_combination 2 * h0 + ha_sum + hb_sum)
    · exact fun h0 ↦ hks (2 * m + 1) (by push_cast; linear_combination 2 * h0 + ha_sum + hb_sum)
    · exact add_natCast_ne_zero_of_re_pos
        (by simp only [add_re, ofReal_re, div_ofNat_re, natCast_re]; positivity) m
    · exact add_natCast_ne_zero_of_re_pos
        (by simp only [add_re, ofReal_re, div_ofNat_re, natCast_re, one_re]; positivity) m
    · exact add_natCast_ne_zero_of_re_pos (by
        simp only [one_div, add_re, ofReal_re, natCast_re, inv_re, re_ofNat, normSq_ofNat,
          div_self_mul_self']; positivity) m
  dsimp only [chColTerm, chGenOneTerm]
  rw [← (hasSum_generalized_of_le u_vec hv_nr (by omega) (-(ρ ^ 2) / 4)).tsum_eq,
    ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun p ↦ ?_
  have haa : 0 < (a + ac).re := by simp [ac]; linarith
  have hbb : 0 < (b + bc).re := by simp [bc]; linarith
  have hab_pos : 0 < (a + bc).re := by simp [bc]; linarith
  have haam : pch (2 * p) ((k : ℂ) + a + ac) ≠ 0 :=
    (add_assoc (k : ℂ) a ac).symm ▸ pch_add_nat_ne_zero haa k (2 * p)
  have hv_ne (j : Fin 5) := Hypergeometric.ascPochhammer_eval_ne_zero (n := p) fun m _ ↦
    (Hypergeometric.nonResonantLower_iff v_vec).mp hv_nr j m
  have hsk_rw : sk = (k : ℂ) + 2 * (a.re : ℂ) + 2 * (b.re : ℂ) - 1 := by
    dsimp [sk]; linear_combination ha_sum + hb_sum
  have hbbm_dup := pch_two_mul_eq p
    (show ((k : ℂ) + b + bc) / 2 = v_vec 2 by dsimp [v_vec]; linear_combination hb_sum / 2)
    (show (((k : ℂ) + b + bc) + 1) / 2 = v_vec 3 by dsimp [v_vec]; linear_combination hb_sum / 2)
  have habm_dup := pch_two_mul_eq p
    (show ((k : ℂ) + a + bc) / 2 = u_vec 0 by dsimp [u_vec]; linear_combination hab_c / 2)
    (show (((k : ℂ) + a + bc) + 1) / 2 = u_vec 1 by dsimp [u_vec]; linear_combination hab_c / 2)
  have hsk_full : pch (2 * p) sk * pch k (((k + 2 * p : ℕ) : ℂ) + a + ac + b + bc - 1) =
      pch k sk * pch (2 * p) (sk + (k : ℂ)) := by
    have h1 := Hypergeometric.ascPochhammer_eval_add (2 * p) k sk; rw [Nat.add_comm] at h1
    rw [pch, pch, pch, pch, show ((k + 2 * p : ℕ) : ℂ) + a + ac + b + bc - 1 =
      sk + ((2 * p : ℕ) : ℂ) by dsimp [sk]; push_cast; ring, ← h1,
      Hypergeometric.ascPochhammer_eval_add k (2 * p) sk]
  rw [pch_two_mul_eq p (show sk / 2 = v_vec 0 by dsimp [v_vec]; rw [hsk_rw]; ring)
      (show (sk + 1) / 2 = v_vec 1 by dsimp [v_vec]; rw [hsk_rw]; ring),
    pch_two_mul_eq p (show (sk + (k : ℂ)) / 2 = u_vec 2 by dsimp [u_vec]; rw [hsk_rw]; ring)
      (show (sk + (k : ℂ) + 1) / 2 = a + bc + (k : ℂ) by rw [hsk_rw, hab_c]; ring)] at hsk_full
  have hsk_rel : pch p (v_vec 0) * pch p (v_vec 1) *
        pch k (((k + 2 * p : ℕ) : ℂ) + a + ac + b + bc - 1) =
      pch k sk * pch p (u_vec 2) * pch p (a + bc + (k : ℂ)) :=
    mul_left_cancel₀ (pow_ne_zero p (by norm_num : (4 : ℂ) ≠ 0)) (by linear_combination hsk_full)
  have hz_rel : (-1 : ℂ) ^ p * (ρ ^ 2) ^ p = (4 : ℂ) ^ p * (-(ρ ^ 2) / 4) ^ p := by
    rw [show -(ρ ^ 2) / 4 = (-1 : ℂ) * (ρ ^ 2) * (4 : ℂ)⁻¹ by ring, mul_pow, mul_pow, inv_pow]
    field_simp [pow_ne_zero p (by norm_num : (4 : ℂ) ≠ 0)]
  have hacc_eq : pch p ((k : ℂ) + a + cc + 1 / 2) = pch p (v_vec 4) := by
    congr 1; dsimp [v_vec]; rw [add_assoc (k : ℂ), hac_c]; ring
  dsimp only [pch] at haam hv_ne hbbm_dup habm_dup hsk_rel hacc_eq ⊢
  rw [chConnCoeff_add_two_mul, pch_add_two_mul k p (a + ac), pch_add_two_mul k p (b + bc),
    show (k : ℂ) + (a + ac) = (k : ℂ) + a + ac by ring,
    show (k : ℂ) + (b + bc) = (k : ℂ) + b + bc by ring, hacc_eq,
    congrArg (fun z ↦ (ascPochhammer ℂ p).eval z) (sub_of_im_eq hbc),
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_five]
  exact ch_genFun_one_col_alg (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos haa k)
    haam (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hbb k)
    (pch_ch_denom_ne_zero ha hc k) (pow_ne_zero p (by norm_num))
    (Nat.cast_ne_zero.mpr p.factorial_ne_zero)
    (Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hab_pos k p)
    (hv_ne 0) (hv_ne 1) (hv_ne 2) (hv_ne 3) (hv_ne 4) hbbm_dup habm_dup hsk_rel
    (by rw [pow_add, pow_mul]) hz_rel

/-- First generalized generating function for continuous Hahn polynomials (`HasSum` form,
Theorem 4.3): for `ρ : ℂ`, `x : ℝ`, and `a, b, c : ℂ` with `0 < a.re`,
`0 < b.re`, `0 < c.re`, `a.im = b.im = c.im`, and `a.re + b.re ≠ 1 / 2`,
`∑' k, ((k + a + ā + b + b̄ - 1)_k / ((a + ā)_k (b + b̄)_k (k + a + ā + c + c̄ - 1)_k)) * ρ^k *`
`₄F₅((Re a + Re b + k)/2, (Re a + Re b + k + 1)/2, Re a + Re b + k - 1/2, Re b - Re c;`
`Re a + Re b + (k-1)/2, Re a + Re b + k/2, Re b + k/2, Re b + (k+1)/2, Re a + Re c + k + 1/2;`
`-ρ^2 / 4) * p_k(x; a, c, ā, c̄) =`
`₁F₁(a + i x; a + ā; -i ρ) * ₁F₁(b̄ - i x; b + b̄; i ρ)`. -/
theorem hasSum_ch_genFun_one (ρ : ℂ) (x : ℝ) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re)
    (hab : a.im = b.im) (hbc : b.im = c.im) (hne : a.re + b.re ≠ 1 / 2) :
    HasSum (fun k : ℕ ↦
        (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) /
          ((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) *
            (ascPochhammer ℂ k).eval (b + starRingEnd ℂ b) * (ascPochhammer ℂ k).eval
              ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1)) * ρ ^ k *
          Hypergeometric.generalized
            ![((a.re : ℂ) + (b.re : ℂ) + (k : ℂ)) / 2,
              ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) + 1) / 2,
              (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2, (b.re : ℂ) - (c.re : ℂ)]
            ![(a.re : ℂ) + (b.re : ℂ) + ((k : ℂ) - 1) / 2,
              (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) / 2, (b.re : ℂ) + (k : ℂ) / 2,
              (b.re : ℂ) + ((k : ℂ) + 1) / 2, (a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2]
            (-(ρ ^ 2) / 4) *
          (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
            (x : ℂ))
      (Complex.kummerM (a + Complex.I * (x : ℂ)) (a + starRingEnd ℂ a) (-Complex.I * ρ) *
        Complex.kummerM (starRingEnd ℂ b - Complex.I * (x : ℂ)) (b + starRingEnd ℂ b)
          (Complex.I * ρ)) := by
  refine (hasSum_ch_genFun_one_col ρ x ha hb hc hab hbc).congr_fun fun k ↦
    (ch_genFun_one_col_eq ρ x ha hb hc hab hbc k fun m h0 ↦ ?_).symm
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.conj_re,
    Complex.one_re, Complex.zero_re] at hre
  by_cases hkm : k + m = 0
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := ⟨by omega, by omega⟩
    exact hne (by norm_num at hre; linarith)
  · linarith [show (1 : ℝ) ≤ (k : ℝ) + (m : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hkm]

/-- First generalized generating function for continuous Hahn polynomials (`tsum` form,
Theorem 4.3). -/
theorem ch_genFun_one (ρ : ℂ) (x : ℝ) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re)
    (hab : a.im = b.im) (hbc : b.im = c.im) (hne : a.re + b.re ≠ 1 / 2) :
    Complex.kummerM (a + Complex.I * (x : ℂ)) (a + starRingEnd ℂ a) (-Complex.I * ρ) *
        Complex.kummerM (starRingEnd ℂ b - Complex.I * (x : ℂ)) (b + starRingEnd ℂ b)
          (Complex.I * ρ) = ∑' k : ℕ,
        (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) /
          ((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) *
            (ascPochhammer ℂ k).eval (b + starRingEnd ℂ b) * (ascPochhammer ℂ k).eval
              ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1)) * ρ ^ k *
          Hypergeometric.generalized
            ![((a.re : ℂ) + (b.re : ℂ) + (k : ℂ)) / 2,
              ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) + 1) / 2,
              (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2, (b.re : ℂ) - (c.re : ℂ)]
            ![(a.re : ℂ) + (b.re : ℂ) + ((k : ℂ) - 1) / 2,
              (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) / 2, (b.re : ℂ) + (k : ℂ) / 2,
              (b.re : ℂ) + ((k : ℂ) + 1) / 2, (a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2]
            (-(ρ ^ 2) / 4) * (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a)
              (starRingEnd ℂ c) k).eval (x : ℂ) :=
  (hasSum_ch_genFun_one ρ x ha hb hc hab hbc hne).tsum_eq.symm

/-- Counterexample showing that `a.re + b.re ≠ 1 / 2` cannot be omitted in `ch_genFun_one`: at
`a = 1 / 4`, `b = 1 / 4`, `c = 5 / 4`, `x = 0`, `ρ = 1` (satisfying `0 < a.re, b.re, c.re` and
`a.im = b.im = c.im`), the `k = 0` first lower parameter `a.re + b.re - 1 / 2` vanishes,
collapsing `${}_4F_5(\dots; 0, \dots; -1/4)` to `1` whereas the true `k = 0` column sum is
`5 / 4`. -/
theorem not_ch_genFun_one_re_sum_eq_half :
    0 < (1 / 4 : ℂ).re ∧ 0 < (1 / 4 : ℂ).re ∧ 0 < (5 / 4 : ℂ).re ∧
      (1 / 4 : ℂ).im = (1 / 4 : ℂ).im ∧ (1 / 4 : ℂ).im = (5 / 4 : ℂ).im ∧
      (1 / 4 : ℂ).re + (1 / 4 : ℂ).re = 1 / 2 ∧
      Complex.kummerM ((1 / 4 : ℂ) + Complex.I * ((0 : ℝ) : ℂ))
          ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) (-Complex.I * (1 : ℂ)) *
        Complex.kummerM (starRingEnd ℂ (1 / 4 : ℂ) - Complex.I * ((0 : ℝ) : ℂ))
          ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) (Complex.I * (1 : ℂ)) ≠ ∑' k : ℕ,
          (ascPochhammer ℂ k).eval ((k : ℂ) + (1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) +
              (1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) - 1) /
            ((ascPochhammer ℂ k).eval ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
              (ascPochhammer ℂ k).eval ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
              (ascPochhammer ℂ k).eval ((k : ℂ) + (1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) +
                (5 / 4 : ℂ) + starRingEnd ℂ (5 / 4 : ℂ) - 1)) * (1 : ℂ) ^ k *
            Hypergeometric.generalized
              ![(((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + (k : ℂ)) / 2,
                (((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + (k : ℂ) + 1) / 2,
                ((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + (k : ℂ) - 1 / 2,
                ((1 / 4 : ℂ).re : ℂ) - ((5 / 4 : ℂ).re : ℂ)]
              ![((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + ((k : ℂ) - 1) / 2,
                ((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + (k : ℂ) / 2,
                ((1 / 4 : ℂ).re : ℂ) + (k : ℂ) / 2, ((1 / 4 : ℂ).re : ℂ) + ((k : ℂ) + 1) / 2,
                ((1 / 4 : ℂ).re : ℂ) + ((5 / 4 : ℂ).re : ℂ) + (k : ℂ) + 1 / 2]
              (-((1 : ℂ) ^ 2) / 4) * (Polynomial.continuousHahnPoly (1 / 4) (5 / 4)
                (starRingEnd ℂ (1 / 4)) (starRingEnd ℂ (5 / 4)) k).eval ((0 : ℝ) : ℂ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num, fun heq ↦ ?_⟩
  let a : ℂ := 1 / 4; let b : ℂ := 1 / 4; let c : ℂ := 5 / 4; let x : ℝ := 0; let ρ : ℂ := 1
  have hcol_hasSum := hasSum_ch_genFun_one_col ρ x (a := a) (b := b) (c := c)
    (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
  have hcol_succ (k : ℕ) : chColTerm ρ x a b c (k + 1) = chGenOneTerm ρ x a b c (k + 1) :=
    ch_genFun_one_col_eq ρ x (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num) (k + 1)
      fun m h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.conj_re,
          Complex.one_re, Complex.zero_re] at hre
        norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hlit_sum : Summable (chGenOneTerm ρ x a b c) := (summable_nat_add_iff 1).mp
    ((hcol_hasSum.summable.comp_injective (add_left_injective 1)).congr hcol_succ)
  have hcol_tsum := hcol_hasSum.tsum_eq.trans heq
  rw [hcol_hasSum.summable.tsum_eq_zero_add, hlit_sum.tsum_eq_zero_add] at hcol_tsum
  have h0_eq : chColTerm ρ x a b c 0 = chGenOneTerm ρ x a b c 0 := by
    linear_combination hcol_tsum - tsum_congr hcol_succ
  have hcol0 : chColTerm ρ x a b c 0 = 5 / 4 := by
    have hsupp : ∀ p ∉ Finset.range 2, (ρ ^ (0 + 2 * p) /
          (pch (0 + 2 * p) (a + starRingEnd ℂ a) * pch (0 + 2 * p) (b + starRingEnd ℂ b))) *
          (chConnCoeff a b c (0 + 2 * p) 0 * (Polynomial.continuousHahnPoly a c
            (starRingEnd ℂ a) (starRingEnd ℂ c) 0).eval (x : ℂ)) = 0 := fun p hp ↦ by
      rw [chConnCoeff_add_two_mul, show b - c = -((1 : ℕ) : ℂ) by dsimp [b, c]; norm_num,
        ascPochhammer_eval_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hp; omega)]
      simp
    have h2 : (ascPochhammer ℂ 2).eval (1 / 2 : ℂ) = 3 / 4 := by
      rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num
    have hc14 : starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have hc54 : starRingEnd ℂ (5 / 4 : ℂ) = 5 / 4 := by
      rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    dsimp only [chColTerm]; rw [tsum_eq_sum hsupp, sum_range_succ, sum_range_one,
      chConnCoeff_add_two_mul a b c 0 0, chConnCoeff_add_two_mul a b c 0 1]
    dsimp only [a, b, c, ρ, pch]; rw [hc14, hc54]; simp [continuousHahnPoly_zero]; norm_num [h2]
  have hlit0 : chGenOneTerm ρ x a b c 0 = 1 := by
    dsimp only [chGenOneTerm, pch]; rw [Hypergeometric.generalized_eq_one_of_upper_zero _
      (-(ρ ^ 2) / 4) (i₀ := 2) (by simp [a, b]; norm_num)]; simp [ρ, continuousHahnPoly_zero]
  rw [hcol0, hlit0] at h0_eq; norm_num at h0_eq

/-! ### 5. Second Generalized Continuous Hahn Generating Function (Theorem 4.4) -/

private lemma ch_genFun_two_col_alg {sk_k2p sk2pk sk_2k abk_h_p abk_p aak aam abk abm Ik2p Ik
    ρk2p ρk ρ2p mIrk sck accp abkp f4p fp bc_p pk : ℂ} {p : ℕ}
    (haak : aak ≠ 0) (haam : aam ≠ 0) (habk : abk ≠ 0) (habm : abm ≠ 0) (hsck : sck ≠ 0)
    (haccp : accp ≠ 0) (habkp : abkp ≠ 0) (hf4p : f4p ≠ 0) (hfp : fp ≠ 0) (hIk : Ik ≠ 0)
    (hsk : sk_k2p * sk2pk = sk_2k * (f4p * abk_h_p * abk_p)) (hab : abkp = abk_p)
    (hIp : Ik2p = Ik * (-1 : ℂ) ^ p) (hIinv : Ik * mIrk = ρk) (hrho : ρk2p = ρk * ρ2p) :
    (sk_k2p / (aak * aam * (abk * abm) * Ik2p) * ρk2p) *
        (((-1 : ℂ) ^ p * sk2pk * aam * abm * bc_p / (f4p * fp * sck * accp * abkp)) * pk) =
      sk_2k / (aak * abk * sck) * ((fp⁻¹ * abk_h_p * bc_p * accp⁻¹) * ρ2p) * mIrk * pk := by
  have hm1 : (-1 : ℂ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  have habk_p : abk_p ≠ 0 := hab ▸ habkp
  rw [hab, hIp, hrho, ← hIinv, show (sk_k2p / (aak * aam * (abk * abm) * (Ik * (-1 : ℂ) ^ p)) *
      (Ik * mIrk * ρ2p)) * (((-1 : ℂ) ^ p * sk2pk * aam * abm * bc_p /
        (f4p * fp * sck * accp * abk_p)) * pk) =
      (sk_k2p * sk2pk) * (mIrk * ρ2p * bc_p * pk / (aak * abk * f4p * fp * sck * accp * abk_p))
      by field_simp [haak, haam, habk, habm, hsck, haccp, habk_p, hf4p, hfp, hIk, hm1], hsk]
  field_simp [haak, habk, hsck, haccp, habk_p, hf4p, hfp]

/-- Second generalized generating function for continuous Hahn polynomials (`HasSum` form,
Theorem 4.4): for `‖ρ‖ < 1`, `x : ℝ`, and `a, b, c : ℂ` with
`0 < a.re`, `0 < b.re`, `0 < c.re`, and `a.im = b.im = c.im`,
`∑' k, ((a + ā + b + b̄ - 1)_{2k} / ((a + ā)_k (Re a + Re b)_k (a + ā + c + c̄ + k - 1)_k)) *`
`₂F₁(Re a + Re b + k - 1/2, Re b - Re c; Re a + Re c + k + 1/2; ρ^2) * (-i ρ)^k *`
`p_k(x; a, c, ā, c̄) =`
`(1 - ρ)^(1 - (a + ā) - (b + b̄)) *`
`₃F₂(Re a + Re b - 1/2, Re a + Re b, a + i x; a + ā, a + b̄; -4ρ/(1-ρ)^2)`. -/
theorem hasSum_ch_genFun_two {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℝ) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hab : a.im = b.im) (hbc : b.im = c.im) :
    HasSum (fun k : ℕ ↦
        (ascPochhammer ℂ (2 * k)).eval (a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) /
          ((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) * (ascPochhammer ℂ k).eval
              ((a.re : ℂ) + (b.re : ℂ)) * (ascPochhammer ℂ k).eval
              (a + starRingEnd ℂ a + c + starRingEnd ℂ c + (k : ℂ) - 1)) *
          ordinaryHypergeometric ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2)
            ((b.re : ℂ) - (c.re : ℂ)) ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2) (ρ ^ 2) *
          (-Complex.I * ρ) ^ k * (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a)
            (starRingEnd ℂ c) k).eval (x : ℂ))
      ((1 - ρ) ^ (1 - (a + starRingEnd ℂ a) - (b + starRingEnd ℂ b)) *
        Hypergeometric.generalizedSlit
          ![(a.re : ℂ) + (b.re : ℂ) - 1 / 2, (a.re : ℂ) + (b.re : ℂ), a + Complex.I * (x : ℂ)]
          ![a + starRingEnd ℂ a, a + starRingEnd ℂ b] (-4 * ρ / (1 - ρ) ^ 2)) := by
  let ac := starRingEnd ℂ a; let bc := starRingEnd ℂ b; let cc := starRingEnd ℂ c
  let s : ℂ := a + ac + b + bc - 1
  have ha_sum := add_conj_eq a; have hb_sum := add_conj_eq b
  have hab_c := add_conj_of_im_eq hab; have hac_c := add_conj_of_im_eq (hab.trans hbc)
  have haa : 0 < (a + ac).re := by simp [ac]; linarith
  have hab_pos : 0 < (a + bc).re := by simp [bc]; linarith
  let Kac := max 1 ((a + ac).re⁻¹); let Kab := max 1 ((a + bc).re⁻¹)
  have hrow : HasSum
      (fun n : ℕ ↦ (pch n s / (pch n (a + ac) * pch n (a + bc) * I ^ n) * ρ ^ n) *
        (Polynomial.continuousHahnPoly a b ac bc n).eval (x : ℂ))
      ((1 - ρ) ^ (1 - (a + ac) - (b + bc)) * Hypergeometric.generalizedSlit
        ![(a.re : ℂ) + (b.re : ℂ) - 1 / 2, (a.re : ℂ) + (b.re : ℂ), a + I * (x : ℂ)]
        ![a + ac, a + bc] (-4 * ρ / (1 - ρ) ^ 2)) := by
    have h0 := hasSum_chPoly_genFun_three a b ac bc (x : ℂ) hρ
      (add_natCast_ne_zero_of_re_pos haa) (add_natCast_ne_zero_of_re_pos hab_pos)
    rw [show a + b + ac + bc - 1 = s by dsimp [s]; ring,
      show 1 - a - b - ac - bc = 1 - (a + ac) - (b + bc) by ring,
      show s / 2 = (a.re : ℂ) + (b.re : ℂ) - 1 / 2 by
        dsimp [s]; linear_combination (ha_sum + hb_sum) / 2,
      show (a + b + ac + bc) / 2 = (a.re : ℂ) + (b.re : ℂ) by
        linear_combination (ha_sum + hb_sum) / 2] at h0
    exact h0.congr_fun fun n ↦ by dsimp only [pch]; ring
  refine hasSum_ch_connect_col ha hb hc hab hbc
    (fun n ↦ pch n s / (pch n (a + ac) * pch n (a + bc) * I ^ n) * ρ ^ n)
    (fun τ ↦ ?_) hrow fun k ↦ ?_
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((Hypergeometric.summable_one_add_nat_rpow_mul_pow (τ + ‖s‖ + 2) hρ).mul_left (Kac * Kab))
    have hnf : (n ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr n.factorial_pos).ne'
    have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow,
      mul_one, div_eq_mul_inv, mul_inv, Real.rpow_add h1n, Real.rpow_add h1n,
      show (1 + (n : ℝ)) ^ (2 : ℝ) = ((1 + (n : ℝ)) ^ (2 : ℕ)) by norm_cast]
    have _ := Hypergeometric.norm_ascPochhammer_le s n
    have _ := Hypergeometric.inv_norm_ascPochhammer_le haa n
    have _ := Hypergeometric.inv_norm_ascPochhammer_le hab_pos n
    calc _ ≤ (n ! : ℝ) * (1 + (n : ℝ)) ^ τ * (((n ! : ℝ) * (1 + (n : ℝ)) ^ ‖s‖) *
            ((Kac * (1 + (n : ℝ)) / (n ! : ℝ)) * (Kab * (1 + (n : ℝ)) / (n ! : ℝ))) * ‖ρ‖ ^ n) :=
          by dsimp only [Kac, Kab]; gcongr
      _ = _ := by field_simp [hnf]
  · have hρ2 : ‖ρ ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg ρ) hρ two_ne_zero
    rw [← (hasSum_ordinaryHypergeometric ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2)
        ((b.re : ℂ) - (c.re : ℂ)) ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2) hρ2).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun p ↦ ?_
    have haam : pch (2 * p) ((k : ℂ) + a + ac) ≠ 0 :=
      (add_assoc (k : ℂ) a ac).symm ▸ pch_add_nat_ne_zero haa k (2 * p)
    have habm : pch (2 * p) ((k : ℂ) + a + bc) ≠ 0 :=
      (add_assoc (k : ℂ) a bc).symm ▸ pch_add_nat_ne_zero hab_pos k (2 * p)
    have haccp : pch p ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2) ≠ 0 :=
      Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by
        simp only [one_div, add_re, ofReal_re, natCast_re, inv_re, re_ofNat, normSq_ofNat,
          div_self_mul_self']; positivity) p
    have hsk_full : pch (k + 2 * p) s * pch k (((k + 2 * p : ℕ) : ℂ) + a + ac + b + bc - 1) =
        pch (2 * k) s * pch (2 * p) (s + ((2 * k : ℕ) : ℂ)) := by
      have h1 := Hypergeometric.ascPochhammer_eval_add (k + 2 * p) k s
      rw [show (k + 2 * p) + k = 2 * k + 2 * p by omega] at h1
      rw [pch, pch, pch, pch, ← Hypergeometric.ascPochhammer_eval_add (2 * k) (2 * p) s, h1]
      congr 2; dsimp [s]; push_cast; ring
    have h2ks : s + ((2 * k : ℕ) : ℂ) = 2 * ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ)) - 1 := by
      dsimp [s]; push_cast; linear_combination ha_sum + hb_sum
    rw [pch_two_mul_eq p (show (s + ((2 * k : ℕ) : ℂ)) / 2 =
        (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2 by rw [h2ks]; ring)
      (show (s + ((2 * k : ℕ) : ℂ) + 1) / 2 =
        (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) by rw [h2ks]; ring)] at hsk_full
    have hacc_eq : pch p ((k : ℂ) + a + cc + 1 / 2) =
        pch p ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2) :=
      congrArg (pch p) (by rw [add_assoc (k : ℂ), hac_c]; ring)
    have hsck_eq : pch k ((k : ℂ) + a + ac + c + cc - 1) =
        pch k (a + ac + c + cc + (k : ℂ) - 1) := congrArg (pch k) (by ring)
    have hab_c' : pch k (a + bc) = pch k ((a.re : ℂ) + (b.re : ℂ)) := congrArg (pch k) hab_c
    dsimp only [pch] at haam habm haccp hsk_full hacc_eq hsck_eq hab_c' ⊢
    rw [chConnCoeff_add_two_mul, pch_add_two_mul k p (a + ac), pch_add_two_mul k p (a + bc),
      show (k : ℂ) + (a + ac) = (k : ℂ) + a + ac by ring,
      show (k : ℂ) + (a + bc) = (k : ℂ) + a + bc by ring, hacc_eq,
      congrArg (fun z ↦ (ascPochhammer ℂ p).eval z) (sub_of_im_eq hbc), hsck_eq, hab_c',
      ordinaryHypergeometricCoefficient]
    exact ch_genFun_two_col_alg (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos haa k) haam
      (hab_c' ▸ Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab_pos k) habm
      (hsck_eq ▸ pch_ch_denom_ne_zero ha hc k) haccp
      (Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hab_pos k p)
      (pow_ne_zero p (by norm_num)) (Nat.cast_ne_zero.mpr p.factorial_ne_zero)
      (pow_ne_zero k Complex.I_ne_zero) hsk_full (by rw [hab_c])
      (by rw [pow_add, pow_mul, Complex.I_sq]) (by rw [mul_pow, ← mul_assoc, ← mul_pow,
        show I * (-I) = (1 : ℂ) by rw [mul_neg, Complex.I_mul_I]; ring, one_pow, one_mul])
      (by rw [pow_add, pow_mul])

/-- Second generalized generating function for continuous Hahn polynomials (`tsum` form,
Theorem 4.4). -/
theorem ch_genFun_two {ρ : ℂ} (hρ : ‖ρ‖ < 1) (x : ℝ) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hab : a.im = b.im) (hbc : b.im = c.im) :
    (1 - ρ) ^ (1 - (a + starRingEnd ℂ a) - (b + starRingEnd ℂ b)) *
        Hypergeometric.generalizedSlit
          ![(a.re : ℂ) + (b.re : ℂ) - 1 / 2, (a.re : ℂ) + (b.re : ℂ), a + Complex.I * (x : ℂ)]
          ![a + starRingEnd ℂ a, a + starRingEnd ℂ b] (-4 * ρ / (1 - ρ) ^ 2) = ∑' k : ℕ,
        (ascPochhammer ℂ (2 * k)).eval (a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) /
          ((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) * (ascPochhammer ℂ k).eval
              ((a.re : ℂ) + (b.re : ℂ)) * (ascPochhammer ℂ k).eval
              (a + starRingEnd ℂ a + c + starRingEnd ℂ c + (k : ℂ) - 1)) *
          ordinaryHypergeometric ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2)
            ((b.re : ℂ) - (c.re : ℂ)) ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2) (ρ ^ 2) *
          (-Complex.I * ρ) ^ k * (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a)
            (starRingEnd ℂ c) k).eval (x : ℂ) :=
  (hasSum_ch_genFun_two hρ x ha hb hc hab hbc).tsum_eq.symm

end Papers.arxiv_1405_1918

end
