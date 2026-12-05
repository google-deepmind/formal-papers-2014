module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongmin Xu and Xu You, "Inequalities for
   Euler-Mascheroni constant", arXiv:1407.3865 (v1), https://arxiv.org/abs/1407.3865. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytical Preliminaries for Continued-Fraction Bounds on the Euler–Mascheroni Constant

Foundational analytic lemmas used in the formalization of Hongmin Xu and Xu You,
"Inequalities for Euler-Mascheroni constant" (`arXiv:1407.3865v1`):

1. **Mortici's convergence-rate lemma** (in extended reals `EReal`, real powers, and natural
   powers, together with a sharpness witness showing necessity of `x n → 0`).
2. **Strict midpoint convexity integral inequality** for `C²` and twice-differentiable functions
   on unit intervals, specializations to `x ↦ 1 / x ^ p`, and the two-sided telescoping
   tail-comparison framework from negative derivative bounds.
3. **Logarithmic power series and truncation bound** for `log (1 + 1 / x) - 1 / (x + 1)`
   together with an `O(1 / n)` convergence helper.

## Main declarations

All declarations live in `namespace Papers.«arxiv-1407.3865»`:

* `tendsto_ereal_rpow_sub_one_mul_of_tendsto_rpow_mul_sub`,
  `tendsto_rpow_sub_one_mul_of_tendsto_rpow_mul_sub`,
  `tendsto_pow_mul_of_tendsto_pow_succ_mul_sub`, `not_mortici_of_not_tendsto_zero`
* `midpoint_lt_integral_unit_of_iteratedDeriv_two_pos`,
  `midpoint_lt_integral_unit_of_deriv2_pos_on`, `inv_add_half_pow_lt_integral_inv_pow`,
  `integral_inv_pow_add_one_lt_inv_add_one_pow`, `integral_inv_pow_eq_sub`,
  `step_bounds_of_neg_deriv_bounds`, `step_integral_bounds_of_neg_deriv_bounds`,
  `two_sided_tail_bounds_of_neg_deriv_bounds`, `two_sided_tail_bounds_of_direct_deriv_bounds`
* `logStepTrunc`, `logStepTrunc_def`, `logStepTrunc_zero`, `logStepTrunc_one`,
  `logStepTrunc_succ`, `hasSum_log_one_add_inv_sub_inv_succ`,
  `abs_log_one_add_inv_sub_inv_succ_sub_logStepTrunc_le`,
  `tendsto_atTop_of_eventually_abs_sub_le_div`

## Source correspondence

Read against `main.tex` (`arXiv:1407.3865v1`):

* Section 2, Lemma 1 (lines 166–175):
  `tendsto_ereal_rpow_sub_one_mul_of_tendsto_rpow_mul_sub`,
  `tendsto_rpow_sub_one_mul_of_tendsto_rpow_mul_sub`,
  `tendsto_pow_mul_of_tendsto_pow_succ_mul_sub`, `not_mortici_of_not_tendsto_zero`.
* Section 2, Eq. (2.8) and remainder bounds (lines 188–191, 232–235): `logStepTrunc`,
  `logStepTrunc_def`, `logStepTrunc_zero`, `logStepTrunc_one`, `logStepTrunc_succ`,
  `hasSum_log_one_add_inv_sub_inv_succ`, `abs_log_one_add_inv_sub_inv_succ_sub_logStepTrunc_le`,
  `tendsto_atTop_of_eventually_abs_sub_le_div`.
* Section 3, Lemma 2 and tail bounds (lines 345–358, Eq. 3.1, 3.4, 3.7, 3.9):
  `midpoint_lt_integral_unit_of_iteratedDeriv_two_pos`,
  `midpoint_lt_integral_unit_of_deriv2_pos_on`, `inv_add_half_pow_lt_integral_inv_pow`,
  `integral_inv_pow_add_one_lt_inv_add_one_pow`, `integral_inv_pow_eq_sub`,
  `step_bounds_of_neg_deriv_bounds`, `step_integral_bounds_of_neg_deriv_bounds`,
  `two_sided_tail_bounds_of_neg_deriv_bounds`, `two_sided_tail_bounds_of_direct_deriv_bounds`.
-/

public section

open Filter Topology

namespace Papers.arxiv_1407_3865

/-! ### Mortici's lemma on convergence rates -/

/-- Mean-value step bounds on `t ↦ t ^ (-(s - 1))` over `[m, m + 1]` for `m ≥ 1` and `s > 1`. -/
private lemma rpow_neg_step_bounds {s : ℝ} (hs : 1 < s) {m : ℕ} (hm : 1 ≤ m) :
    (s - 1) * ((m : ℝ) + 1) ^ (-s) ≤
      (m : ℝ) ^ (-(s - 1)) - ((m : ℝ) + 1) ^ (-(s - 1)) ∧
      (m : ℝ) ^ (-(s - 1)) - ((m : ℝ) + 1) ^ (-(s - 1)) ≤ (s - 1) * (m : ℝ) ^ (-s) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlt : (m : ℝ) < (m : ℝ) + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-(s - 1))) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    refine ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ?_
    exact (hm_pos.trans_le ht.1).ne'
  have hderiv : ∀ t ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt (fun u : ℝ ↦ u ^ (-(s - 1))) (-(s - 1) * t ^ (-s)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := (hm_pos.trans ht.1).ne'
    simpa [show -(s - 1) - 1 = -s by ring] using
      Real.hasDerivAt_rpow_const (p := -(s - 1)) (Or.inl ht_ne)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ t ^ (-(s - 1))) (fun t ↦ -(s - 1) * t ^ (-s)) hlt hcont hderiv
  have hdiff : (m : ℝ) ^ (-(s - 1)) - ((m : ℝ) + 1) ^ (-(s - 1)) = (s - 1) * c ^ (-s) := by
    rw [show ((m : ℝ) + 1) - (m : ℝ) = 1 by ring, div_one] at hslope
    linarith
  have hc_pos : 0 < c := hm_pos.trans hc.1
  have hs_neg : -s ≤ 0 := by linarith
  have hs_sub : 0 ≤ s - 1 := sub_nonneg.mpr hs.le
  rw [hdiff]
  refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le hs_neg) hs_sub,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm_pos hc.1.le hs_neg) hs_sub⟩

/-- Asymptotic step normalization
`((n + 1 : ℝ) ^ s) * ((n + 1) ^ (1 - s) - (n + 2) ^ (1 - s)) → s - 1`. -/
private lemma tendsto_rpow_mul_rpow_neg_step {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ s *
        (((n + 1 : ℕ) : ℝ) ^ (-(s - 1)) - ((n + 2 : ℕ) : ℝ) ^ (-(s - 1))))
      atTop (𝓝 (s - 1)) := by
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv_raw : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      simpa only [one_div] using tendsto_const_nhds.sub hinv_raw
    rw [sub_zero] at hinv
    refine hinv.congr fun n ↦ ?_
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hn2]
    ring
  have hlow : Tendsto (fun n : ℕ ↦
      (s - 1) * (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ s) atTop (𝓝 (s - 1)) := by
    have hr := (hratio.rpow_const (p := s) (Or.inl one_ne_zero)).const_mul (s - 1)
    simpa [Real.one_rpow] using hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hb := (rpow_neg_step_bounds hs hm1).1
    rw [show (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) by push_cast; ring] at hb
    refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hn1_pos.le s)).trans_eq' ?_
    rw [← mul_assoc, mul_comm (((n + 1 : ℕ) : ℝ) ^ s) (s - 1), mul_assoc,
      Real.rpow_neg hn2_pos.le, ← div_eq_mul_inv, Real.div_rpow hn1_pos.le hn2_pos.le]
  · have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
    have hb := (rpow_neg_step_bounds hs hm1).2
    rw [show (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) by push_cast; ring] at hb
    refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hn1_pos.le s)).trans_eq ?_
    rw [← mul_assoc, mul_comm (((n + 1 : ℕ) : ℝ) ^ s) (s - 1), mul_assoc,
      Real.rpow_neg hn1_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn1_pos s).ne', mul_one]

/-- Real-valued convergence-rate lemma: if `x n → 0`, `1 < s`, and
`n ^ s * (x n - x (n + 1)) → l`, then `n ^ (s - 1) * x n → l / (s - 1)`. -/
theorem tendsto_rpow_sub_one_mul_of_tendsto_rpow_mul_sub
    {x : ℕ → ℝ} {s l : ℝ} (hx : Tendsto x atTop (𝓝 0)) (hs : 1 < s)
    (hl : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1))) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * x n) atTop (𝓝 (l / (s - 1))) := by
  let a : ℕ → ℝ := fun n ↦ x (n + 1)
  let b : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-(s - 1))
  let L : ℝ := l / (s - 1)
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hb_anti : StrictAnti b := fun i j hij ↦ by
    have hi_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hij_r : ((i + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
    exact Real.rpow_lt_rpow_of_neg hi_pos hij_r (by linarith : -(s - 1) < 0)
  have hb_zero : Tendsto b atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ha_zero : Tendsto a atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mpr hx
  have hnum : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ s * (a n - a (n + 1))) atTop (𝓝 l) := by
    simpa [a] using (tendsto_add_atTop_iff_nat 1).mpr hl
  have hden : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ s * (b n - b (n + 1)))
      atTop (𝓝 (s - 1)) := by
    refine (tendsto_rpow_mul_rpow_neg_step hs).congr fun n ↦ ?_
    simp only [b]
  have hquot : Tendsto (fun n ↦ (a n - a (n + 1)) / (b n - b (n + 1))) atTop (𝓝 L) := by
    refine (hnum.div hden (sub_ne_zero.mpr hs.ne')).congr fun n ↦ ?_
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    dsimp only [Pi.div_apply]
    field_simp [hn_pos.ne']
  have hstolz : Tendsto (fun n ↦ a n / b n) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hquot (ε / 2) (half_pos hε)
    have hstep : ∀ k ≥ N,
        |(a k - a (k + 1)) - (b k - b (k + 1)) * L| ≤ (ε / 2) * (b k - b (k + 1)) := by
      intro k hk
      have hbk : 0 < b k - b (k + 1) := sub_pos.mpr (hb_anti (Nat.lt_succ_self k))
      have hlt : |(a k - a (k + 1)) / (b k - b (k + 1)) - L| < ε / 2 := by
        simpa [Real.dist_eq] using hN k hk
      have hid : (b k - b (k + 1)) * ((a k - a (k + 1)) / (b k - b (k + 1)) - L) =
          (a k - a (k + 1)) - (b k - b (k + 1)) * L := by
        field_simp [hbk.ne']
      rw [← hid, abs_mul, abs_of_pos hbk, mul_comm]
      exact mul_le_mul_of_nonneg_right hlt.le hbk.le
    refine ⟨N, fun n hn ↦ ?_⟩
    have htel : ∀ d : ℕ,
        |(a n - a (n + d)) - (b n - b (n + d)) * L| ≤ (ε / 2) * (b n - b (n + d)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        have hsplit : (a n - a (n + d + 1)) - (b n - b (n + d + 1)) * L =
            ((a n - a (n + d)) - (b n - b (n + d)) * L) +
              ((a (n + d) - a (n + d + 1)) - (b (n + d) - b (n + d + 1)) * L) := by ring
        rw [hsplit]
        exact (abs_add_le _ _).trans
          ((add_le_add ih (hstep (n + d) (hn.trans (Nat.le_add_right n d)))).trans_eq (by ring))
    have han_shift : Tendsto (fun d ↦ a (n + d)) atTop (𝓝 0) :=
      ((tendsto_add_atTop_iff_nat n).mpr ha_zero).congr fun d ↦ by rw [Nat.add_comm]
    have hbn_shift : Tendsto (fun d ↦ b (n + d)) atTop (𝓝 0) :=
      ((tendsto_add_atTop_iff_nat n).mpr hb_zero).congr fun d ↦ by rw [Nat.add_comm]
    have hlhs : Tendsto (fun d ↦ |(a n - a (n + d)) - (b n - b (n + d)) * L|)
        atTop (𝓝 |a n - b n * L|) := by
      simpa using ((tendsto_const_nhds.sub han_shift).sub
        ((tendsto_const_nhds.sub hbn_shift).mul_const L)).abs
    have hrhs : Tendsto (fun d ↦ (ε / 2) * (b n - b (n + d))) atTop (𝓝 ((ε / 2) * b n)) := by
      simpa using (tendsto_const_nhds.sub hbn_shift).const_mul (ε / 2)
    have hbound : |a n - b n * L| ≤ (ε / 2) * b n :=
      le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall htel)
    have hbn_pos : 0 < b n := hb_pos n
    have hid_n : a n / b n - L = (a n - b n * L) / b n := by field_simp [hbn_pos.ne']
    rw [Real.dist_eq, hid_n, abs_div, abs_of_pos hbn_pos]
    calc |a n - b n * L| / b n
        ≤ ((ε / 2) * b n) / b n := div_le_div_of_nonneg_right hbound hbn_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) hbn_pos.ne'
      _ < ε := half_lt_self hε
  refine (tendsto_add_atTop_iff_nat 1).mp (hstolz.congr fun n ↦ ?_)
  have hn_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [b, a, div_eq_mul_inv, Real.rpow_neg hn_nonneg, inv_inv, mul_comm]

/-- Infinite (`+∞`) case of the convergence-rate lemma on `ℝ`. -/
private lemma tendsto_rpow_sub_one_mul_atTop_of_tendsto_rpow_mul_sub_atTop
    {x : ℕ → ℝ} {s : ℝ} (hx : Tendsto x atTop (𝓝 0)) (hs : 1 < s)
    (hl : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1))) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * x n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM_le : M ≤ M' := le_max_left M 1
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hl (M' * (s - 1))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn₀ : N₀ ≤ n := le_of_max_le_left hn
  have hn₁ : 1 ≤ n := le_of_max_le_right hn
  have hstep : ∀ m : ℕ, n ≤ m →
      M' * ((m : ℝ) ^ (-(s - 1)) - ((m + 1 : ℕ) : ℝ) ^ (-(s - 1))) ≤ x m - x (m + 1) := by
    intro m hm
    have hm₁ : 1 ≤ m := hn₁.trans hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm₁
    have h1 : M' * (s - 1) * (m : ℝ) ^ (-s) ≤ x m - x (m + 1) := by
      refine (mul_le_mul_of_nonneg_right (hN₀ m (hn₀.trans hm))
        (Real.rpow_nonneg hm_pos.le (-s))).trans_eq ?_
      rw [mul_comm ((m : ℝ) ^ s) (x m - x (m + 1)), mul_assoc, Real.rpow_neg hm_pos.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hm_pos s).ne', mul_one]
    have h2 : ((m : ℝ) ^ (-(s - 1)) - ((m + 1 : ℕ) : ℝ) ^ (-(s - 1))) ≤
        (s - 1) * (m : ℝ) ^ (-s) := by
      simpa [Nat.cast_add, Nat.cast_one] using (rpow_neg_step_bounds hs hm₁).2
    exact ((mul_le_mul_of_nonneg_left h2 hM'_pos.le).trans_eq (by ring)).trans h1
  have htel : ∀ d : ℕ,
      M' * ((n : ℝ) ^ (-(s - 1)) - ((n + d : ℕ) : ℝ) ^ (-(s - 1))) ≤ x n - x (n + d) := by
    intro d; induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc]; linarith [hstep (n + d) (Nat.le_add_right n d)]
  have hleft : Tendsto (fun d : ℕ ↦ M' * ((n : ℝ) ^ (-(s - 1)) - ((n + d : ℕ) : ℝ) ^ (-(s - 1))))
      atTop (𝓝 (M' * (n : ℝ) ^ (-(s - 1)))) := by
    have hadd : Tendsto (fun d : ℕ ↦ ((n + d : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat n).congr fun d ↦ Nat.add_comm d n)
    simpa using (tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
      hadd)).const_mul M'
  have hright : Tendsto (fun d : ℕ ↦ x n - x (n + d)) atTop (𝓝 (x n)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_add_atTop_iff_nat n).mpr hx |>.congr fun d ↦ by rw [Nat.add_comm])
  have hx_lb : M' * (n : ℝ) ^ (-(s - 1)) ≤ x n := le_of_tendsto_of_tendsto' hleft hright htel
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₁
  have hmul := mul_le_mul_of_nonneg_left hx_lb (Real.rpow_nonneg hn_pos.le (s - 1))
  have hid : (n : ℝ) ^ (s - 1) * (M' * (n : ℝ) ^ (-(s - 1))) = M' := by
    rw [mul_left_comm, Real.rpow_neg hn_pos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos (s - 1)).ne', mul_one]
  linarith

/-- Extended-real convergence-rate lemma (Mortici's lemma): if `x n → 0`, `1 < s`, and
`((n : ℝ) ^ s * (x n - x (n + 1)) : EReal) → l` in `EReal = [-∞, +∞]`, then
`((n : ℝ) ^ (s - 1) * x n : EReal) → l / ((s - 1 : ℝ) : EReal)`. -/
theorem tendsto_ereal_rpow_sub_one_mul_of_tendsto_rpow_mul_sub
    {x : ℕ → ℝ} {s : ℝ} {l : EReal}
    (hx : Tendsto x atTop (𝓝 0)) (hs : 1 < s)
    (hl : Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ s * (x n - x (n + 1)) : ℝ) : EReal))
      atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ (s - 1) * x n : ℝ) : EReal))
      atTop (𝓝 (l / ((s - 1 : ℝ) : EReal))) := by
  have hs_pos : (0 : EReal) < ((s - 1 : ℝ) : EReal) := EReal.coe_pos.mpr (sub_pos.mpr hs)
  have hs_ne_top : ((s - 1 : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  induction l using EReal.rec with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top hs_pos hs_ne_top, EReal.tendsto_coe_nhds_bot_iff]
    rw [EReal.tendsto_coe_nhds_bot_iff] at hl
    have hy_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * ((-x n) - (-x (n + 1)))) atTop atTop :=
      (tendsto_neg_atBot_atTop.comp hl).congr fun n ↦ by dsimp only [Function.comp_apply]; ring
    have hres := tendsto_rpow_sub_one_mul_atTop_of_tendsto_rpow_mul_sub_atTop
      (by simpa using hx.neg) hs hy_top
    exact (tendsto_neg_atTop_atBot.comp hres).congr fun n ↦ by
      dsimp only [Function.comp_apply]; ring
  | coe r =>
    rw [← EReal.coe_div, EReal.tendsto_coe]
    exact tendsto_rpow_sub_one_mul_of_tendsto_rpow_mul_sub hx hs (EReal.tendsto_coe.mp hl)
  | top =>
    rw [EReal.top_div_of_pos_ne_top hs_pos hs_ne_top, EReal.tendsto_coe_nhds_top_iff]
    exact tendsto_rpow_sub_one_mul_atTop_of_tendsto_rpow_mul_sub_atTop hx hs
      (EReal.tendsto_coe_nhds_top_iff.mp hl)

/-- Natural-power specialization of the convergence-rate lemma: if `x n → 0`, `1 ≤ m`, and
`n ^ (m + 1) * (x n - x (n + 1)) → l`, then `n ^ m * x n → l / (m : ℝ)`. -/
theorem tendsto_pow_mul_of_tendsto_pow_succ_mul_sub
    {x : ℕ → ℝ} {m : ℕ} {l : ℝ} (hx : Tendsto x atTop (𝓝 0)) (hm : 1 ≤ m)
    (hl : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (m + 1) * (x n - x (n + 1))) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * x n) atTop (𝓝 (l / (m : ℝ))) := by
  have hs : 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_add_of_pos_left hm
  have hl' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((m : ℝ) + 1) * (x n - x (n + 1))) atTop (𝓝 l) :=
    hl.congr fun n ↦ by
      rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hres := tendsto_rpow_sub_one_mul_of_tendsto_rpow_mul_sub hx hs hl'
  rw [add_sub_cancel_right] at hres
  exact hres.congr fun n ↦ by rw [Real.rpow_natCast]

/-- Sharpness witness: the convergence hypothesis `x n → 0` cannot be omitted in the
convergence-rate lemma (`x n = 1`, `s = 2`, `l = 0`). -/
theorem not_mortici_of_not_tendsto_zero :
    ∃ (x : ℕ → ℝ) (s l : ℝ), 1 < s ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * (x n - x (n + 1))) atTop (𝓝 l) ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) * x n) atTop (𝓝 (l / (s - 1))) := by
  refine ⟨fun _ ↦ 1, 2, 0, by norm_num, ?_, ?_⟩
  · simp
  · have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - 1) * 1) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.congr fun n ↦ ?_
      norm_num
    exact not_tendsto_nhds_of_tendsto_atTop htop (0 / (2 - 1))

/-! ### Strict midpoint convexity inequality and two-sided tail-comparison bounds -/

/-- Interval-local strict midpoint integral inequality on `[a, a + 1]`: if `f` is continuous on
`[a, a + 1]`, differentiable on `(a, a + 1)` with differentiable first derivative and strictly
positive second derivative on `(a, a + 1)`, then `f (a + 1 / 2) < ∫ x in a..(a + 1), f x`. -/
theorem midpoint_lt_integral_unit_of_deriv2_pos_on
    {f : ℝ → ℝ} {a : ℝ} (hfc : ContinuousOn f (Set.Icc a (a + 1)))
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a (a + 1)))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a (a + 1)))
    (hpos : ∀ x ∈ Set.Ioo a (a + 1), 0 < deriv (deriv f) x) :
    f (a + 1 / 2) < ∫ x in a..(a + 1), f x := by
  have hab : a < a + 1 := by linarith
  have hderiv_mono : StrictMonoOn (deriv f) (Set.Ioo a (a + 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a (a + 1)) hf2.continuousOn fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    exact hpos x hx
  set m : ℝ := a + 1 / 2
  have hm_mem : m ∈ Set.Ioo a (a + 1) := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  let L : ℝ → ℝ := fun x ↦ f m + deriv f m * (x - m)
  have hL_cont : ContinuousOn L (Set.Icc a (a + 1)) := (Continuous.continuousOn (by fun_prop))
  have hL_lt : ∀ x ∈ Set.Icc a (a + 1), x ≠ m → L x < f x := by
    intro x hx hxm
    rcases lt_or_gt_of_ne hxm with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt
        (hfc.mono (Set.Icc_subset_Icc hx.1 hm_mem.2.le))
        (hf1.mono (Set.Ioo_subset_Ioo hx.1 hm_mem.2.le))
      have hc_mem : c ∈ Set.Ioo a (a + 1) := ⟨hx.1.trans_lt hc.1, hc.2.trans hm_mem.2⟩
      have hdm : deriv f c < deriv f m := hderiv_mono hc_mem hm_mem hc.2
      rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt)] at hdm
      dsimp only [L]
      linarith
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hgt
        (hfc.mono (Set.Icc_subset_Icc hm_mem.1.le hx.2))
        (hf1.mono (Set.Ioo_subset_Ioo hm_mem.1.le hx.2))
      have hc_mem : c ∈ Set.Ioo a (a + 1) := ⟨hm_mem.1.trans hc.1, hc.2.trans_le hx.2⟩
      have hdm : deriv f m < deriv f c := hderiv_mono hm_mem hc_mem hc.1
      rw [hslope, lt_div_iff₀ (sub_pos.mpr hgt)] at hdm
      dsimp only [L]
      linarith
  have hL_le : ∀ x ∈ Set.Ioc a (a + 1), L x ≤ f x := fun x hx ↦ by
    by_cases hxm : x = m
    · subst hxm; simp [L]
    · exact (hL_lt x ⟨hx.1.le, hx.2⟩ hxm).le
  have hq_mem : a + 3 / 4 ∈ Set.Icc a (a + 1) := ⟨by linarith, by linarith⟩
  have hq_ne : a + 3 / 4 ≠ m := by dsimp only [m]; linarith
  have hint_lt : (∫ x in a..(a + 1), L x) < ∫ x in a..(a + 1), f x :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab hL_cont hfc hL_le
      ⟨a + 3 / 4, hq_mem, hL_lt (a + 3 / 4) hq_mem hq_ne⟩
  have hL_int : ∫ x in a..(a + 1), L x = f m := by
    have hlin : IntervalIntegrable (fun x : ℝ ↦ deriv f m * (x - m)) MeasureTheory.volume
        a (a + 1) :=
      (Continuous.intervalIntegrable (by fun_prop) a (a + 1))
    dsimp only [L]
    rw [intervalIntegral.integral_add intervalIntegrable_const hlin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable a (a + 1))
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    dsimp only [m]
    ring
  rwa [hL_int] at hint_lt

/-- Global `C²` strict midpoint integral inequality on `[a, a + 1]`: if `f : ℝ → ℝ` is `C²` with
strictly positive second derivative everywhere, then `f (a + 1 / 2) < ∫ x in a..(a + 1), f x`. -/
theorem midpoint_lt_integral_unit_of_iteratedDeriv_two_pos
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hpos : ∀ x : ℝ, 0 < iteratedDeriv 2 f x) (a : ℝ) :
    f (a + 1 / 2) < ∫ x in a..(a + 1), f x := by
  refine midpoint_lt_integral_unit_of_deriv2_pos_on hf.continuous.continuousOn
    (hf.differentiable (by norm_num)).differentiableOn
    hf.differentiable_deriv_two.differentiableOn fun x _ ↦ ?_
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using hpos x

/-- Derivative of `t ↦ 1 / (t + c) ^ k` away from `t = -c`. -/
private lemma hasDerivAt_inv_add_pow {k : ℕ} (hk : 1 ≤ k) {c x : ℝ} (hxc : 0 < x + c) :
    HasDerivAt (fun t : ℝ ↦ 1 / (t + c) ^ k) (-(k : ℝ) / (x + c) ^ (k + 1)) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (t + c) ^ k) ((k : ℝ) * (x + c) ^ (k - 1)) x := by
    simpa using ((hasDerivAt_id' x).add_const c).fun_pow k
  have hdiv := hpow.inv (pow_ne_zero k hxc.ne')
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv ?_
  have hxc_ne : (x + c) ^ k ≠ 0 := pow_ne_zero k hxc.ne'
  have hk1 : k - 1 + (k + 1) = 2 * k := by omega
  field_simp [hxc_ne]
  rw [← pow_add, hk1, pow_mul']

/-- Limit `1 / (x + c) ^ k → 0` as `x → +∞` for `1 ≤ k`. -/
private lemma tendsto_inv_add_pow_zero {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ 1 / (x + c) ^ k) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ (x + c) ^ k) atTop atTop :=
    (tendsto_pow_atTop (Nat.pos_iff_ne_zero.mp hk)).comp
      (tendsto_id.atTop_add tendsto_const_nhds)
  exact (tendsto_inv_atTop_zero.comp hpow).congr fun _ ↦ (one_div _).symm

/-- Inverse-power midpoint inequality: for `1 ≤ p` and `0 < a`,
`1 / (a + 1 / 2) ^ p < ∫ x in a..(a + 1), (1 / x ^ p)`. -/
theorem inv_add_half_pow_lt_integral_inv_pow {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a) :
    1 / (a + 1 / 2) ^ p < ∫ x in a..(a + 1), (1 / x ^ p) := by
  let f : ℝ → ℝ := fun x ↦ 1 / x ^ p
  let f' : ℝ → ℝ := fun x ↦ -(p : ℝ) / x ^ (p + 1)
  have hcont : ContinuousOn f (Set.Icc a (a + 1)) :=
    continuousOn_const.div (continuous_pow p).continuousOn fun x hx ↦
      pow_ne_zero p (ha.trans_le hx.1).ne'
  have hf_deriv : ∀ x ∈ Set.Ioo a (a + 1), HasDerivAt f (f' x) x := fun x hx ↦ by
    simpa [f, f'] using hasDerivAt_inv_add_pow hp (c := 0) (by linarith [hx.1])
  have hf1 : DifferentiableOn ℝ f (Set.Ioo a (a + 1)) := fun x hx ↦
    (hf_deriv x hx).differentiableAt.differentiableWithinAt
  have heq_on : Set.EqOn (deriv f) f' (Set.Ioo a (a + 1)) := fun x hx ↦ (hf_deriv x hx).deriv
  have hf'_deriv : ∀ x ∈ Set.Ioo a (a + 1),
      HasDerivAt f' ((p : ℝ) * ((p : ℝ) + 1) / x ^ (p + 2)) x := fun x hx ↦ by
    have hd := (hasDerivAt_inv_add_pow (Nat.le_add_left 1 p) (c := 0) (x := x)
      (by linarith [hx.1])).const_mul (-(p : ℝ))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [f', div_eq_mul_inv])).congr_deriv ?_
    push_cast; ring
  have hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a (a + 1)) := by
    rw [differentiableOn_congr heq_on]
    exact fun x hx ↦ (hf'_deriv x hx).differentiableAt.differentiableWithinAt
  have hpos : ∀ x ∈ Set.Ioo a (a + 1), 0 < deriv (deriv f) x := by
    intro x hx
    have hev : deriv f =ᶠ[𝓝 x] f' :=
      heq_on.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
    rw [hev.deriv_eq, (hf'_deriv x hx).deriv]
    have hx_pos : 0 < x := ha.trans hx.1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    positivity
  exact midpoint_lt_integral_unit_of_deriv2_pos_on hcont hf1 hf2 hpos

/-- Strict antitonicity upper bound on unit-interval integrals of `x ↦ 1 / x ^ p`: for `1 ≤ p` and
`0 ≤ a`, `(∫ x in (a + 1)..(a + 2), (1 / x ^ p)) < 1 / (a + 1) ^ p`. -/
theorem integral_inv_pow_add_one_lt_inv_add_one_pow {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in (a + 1)..(a + 2), (1 / x ^ p)) < 1 / (a + 1) ^ p := by
  have hab : a + 1 < a + 2 := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hp_ne : p ≠ 0 := Nat.pos_iff_ne_zero.mp hp
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / x ^ p) (Set.Icc (a + 1) (a + 2)) :=
    continuousOn_const.div (continuous_pow p).continuousOn fun x hx ↦
      pow_ne_zero p (ha1.trans_le hx.1).ne'
  have hle : ∀ x ∈ Set.Ioc (a + 1) (a + 2), 1 / x ^ p ≤ 1 / (a + 1) ^ p := fun x hx ↦
    one_div_le_one_div_of_le (pow_pos ha1 p) (pow_le_pow_left₀ ha1.le hx.1.le p)
  have hex : ∃ x ∈ Set.Icc (a + 1) (a + 2), 1 / x ^ p < 1 / (a + 1) ^ p := by
    refine ⟨a + 2, ⟨by linarith, le_rfl⟩, ?_⟩
    exact one_div_lt_one_div_of_lt (pow_pos ha1 p) (pow_lt_pow_left₀ hab ha1.le hp_ne)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab hcont continuousOn_const hle hex
  simpa [show a + 2 - (a + 1) = 1 by ring] using hlt

/-- Exact evaluation of `∫ x in a..b, 1 / x ^ (p + 1)` for `1 ≤ p` and `0 < a ≤ b`. -/
theorem integral_inv_pow_eq_sub {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (1 / x ^ (p + 1))) = (1 / (p : ℝ)) * (1 / a ^ p - 1 / b ^ p) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h ↦ absurd h.1 (not_le_of_gt ha)
  have hne : (-((p : ℤ) + 1) : ℤ) ≠ -1 := by omega
  have hiz := integral_zpow (a := a) (b := b) (n := -((p : ℤ) + 1)) (Or.inr ⟨hne, h0⟩)
  have hfun : (fun x : ℝ ↦ 1 / x ^ (p + 1)) = fun x : ℝ ↦ x ^ (-((p : ℤ) + 1)) := by
    ext x
    rw [zpow_neg, one_div, ← zpow_natCast]
    push_cast
    rfl
  rw [hfun, hiz]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  have ha_ne : a ≠ 0 := ha.ne'
  have hb_ne : b ≠ 0 := (ha.trans_le hab).ne'
  rw [show -((p : ℤ) + 1) + 1 = -(p : ℤ) by ring, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  push_cast
  field_simp [hp_ne, ha_ne, hb_ne]
  ring

/-- Positivity on `[1, ∞)` from strictly negative derivative on `[1, ∞)` and limit `0` at `+∞`. -/
private lemma pos_of_hasDerivAt_neg_of_tendsto_zero {F F' : ℝ → ℝ}
    (hF0 : Tendsto F atTop (𝓝 0))
    (hFd : ∀ x : ℝ, 1 ≤ x → HasDerivAt F (F' x) x)
    (hFneg : ∀ x : ℝ, 1 ≤ x → F' x < 0)
    {m : ℝ} (hm : 1 ≤ m) : 0 < F m := by
  have hanti : ∀ {a b : ℝ}, 1 ≤ a → a < b → F b < F a := by
    intro a b ha hab
    have hcont : ContinuousOn F (Set.Icc a b) := fun x hx ↦
      (hFd x (ha.trans hx.1)).continuousAt.continuousWithinAt
    have hder : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x := fun x hx ↦
      hFd x (ha.trans hx.1.le)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hab hcont hder
    have hc_neg : F' c < 0 := hFneg c (ha.trans hc.1.le)
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [eq_div_iff hba.ne'] at hslope
    nlinarith
  have hm1 : F (m + 1) < F m := hanti hm (by linarith)
  have hnonneg : 0 ≤ F (m + 1) := by
    refine le_of_tendsto hF0 ((eventually_ge_atTop (m + 1)).mono fun y hy ↦ ?_)
    rcases hy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hanti (by linarith) hlt).le
  exact lt_of_le_of_lt hnonneg hm1

/-- Stepwise two-sided bounds on `h m` (`m ≥ 1`) from negative derivative bounds of order
`p + 2`. -/
theorem step_bounds_of_neg_deriv_bounds {h h' : ℝ → ℝ} {D : ℝ} {p : ℕ}
    (hh : Tendsto h atTop (𝓝 0)) (hD : 0 < D) (hp : 1 ≤ p)
    (hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt h (h' x) x)
    (hlo : ∀ x : ℝ, 1 ≤ x → D / (x + 1) ^ (p + 2) < -h' x)
    (hhi : ∀ x : ℝ, 1 ≤ x → -h' x < D / (x + 1 / 2) ^ (p + 2))
    {m : ℝ} (hm : 1 ≤ m) :
    (D / (p + 1 : ℝ)) * (1 / (m + 1) ^ (p + 1)) < h m ∧
      h m < (D / (p + 1 : ℝ)) * (1 / (m + 1 / 2) ^ (p + 1)) := by
  have hp_pos : (0 : ℝ) < p + 1 := by positivity
  have h_inv_shift_deriv : ∀ {c x : ℝ}, 0 < x + c →
      HasDerivAt (fun t : ℝ ↦ (D / (p + 1 : ℝ)) * (1 / (t + c) ^ (p + 1)))
        (-D / (x + c) ^ (p + 2)) x := fun hxc ↦ by
    have hd1 := (hasDerivAt_inv_add_pow (Nat.le_add_left 1 p) hxc).const_mul (D / (p + 1 : ℝ))
    refine hd1.congr_deriv ?_
    push_cast
    field_simp [hp_pos.ne']
  have h_inv_shift_zero : ∀ c : ℝ,
      Tendsto (fun x : ℝ ↦ (D / (p + 1 : ℝ)) * (1 / (x + c) ^ (p + 1))) atTop (𝓝 0) := fun c ↦ by
    simpa using (tendsto_inv_add_pow_zero (Nat.le_add_left 1 p) c).const_mul (D / (p + 1 : ℝ))
  refine ⟨?_, ?_⟩
  · let F : ℝ → ℝ := fun x ↦ h x - (D / (p + 1 : ℝ)) * (1 / (x + 1) ^ (p + 1))
    let F' : ℝ → ℝ := fun x ↦ h' x + D / (x + 1) ^ (p + 2)
    have hF0 : Tendsto F atTop (𝓝 0) := by
      dsimp only [F]
      simpa using hh.sub (h_inv_shift_zero 1)
    have hFd : ∀ x : ℝ, 1 ≤ x → HasDerivAt F (F' x) x := fun x hx ↦ by
      have hsub := (hd x hx).sub (h_inv_shift_deriv (c := 1) (x := x) (by linarith))
      refine hsub.congr_deriv ?_
      dsimp only [F']
      ring
    have hFneg : ∀ x : ℝ, 1 ≤ x → F' x < 0 := fun x hx ↦ by dsimp only [F']; linarith [hlo x hx]
    have hpos := pos_of_hasDerivAt_neg_of_tendsto_zero hF0 hFd hFneg hm
    dsimp only [F] at hpos
    linarith
  · let G : ℝ → ℝ := fun x ↦ (D / (p + 1 : ℝ)) * (1 / (x + 1 / 2) ^ (p + 1)) - h x
    let G' : ℝ → ℝ := fun x ↦ -D / (x + 1 / 2) ^ (p + 2) - h' x
    have hG0 : Tendsto G atTop (𝓝 0) := by
      dsimp only [G]
      simpa using (h_inv_shift_zero (1 / 2)).sub hh
    have hGd : ∀ x : ℝ, 1 ≤ x → HasDerivAt G (G' x) x := fun x hx ↦
      (h_inv_shift_deriv (c := 1 / 2) (x := x) (by linarith)).sub (hd x hx)
    have hGneg : ∀ x : ℝ, 1 ≤ x → G' x < 0 := fun x hx ↦ by
      dsimp only [G']
      linarith [hhi x hx, show -D / (x + 1 / 2) ^ (p + 2) = -(D / (x + 1 / 2) ^ (p + 2)) by ring]
    have hpos := pos_of_hasDerivAt_neg_of_tendsto_zero hG0 hGd hGneg hm
    dsimp only [G] at hpos
    linarith

/-- Stepwise integral bounds on `h m` (`m ≥ 1`) combining `step_bounds_of_neg_deriv_bounds` with
unit-interval integral bounds for `x ↦ 1 / x ^ (p + 1)`. -/
theorem step_integral_bounds_of_neg_deriv_bounds {h h' : ℝ → ℝ} {D : ℝ} {p : ℕ}
    (hh : Tendsto h atTop (𝓝 0)) (hD : 0 < D) (hp : 1 ≤ p)
    (hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt h (h' x) x)
    (hlo : ∀ x : ℝ, 1 ≤ x → D / (x + 1) ^ (p + 2) < -h' x)
    (hhi : ∀ x : ℝ, 1 ≤ x → -h' x < D / (x + 1 / 2) ^ (p + 2))
    {m : ℝ} (hm : 1 ≤ m) :
    (D / (p + 1 : ℝ)) * (∫ x in (m + 1)..(m + 2), (1 / x ^ (p + 1))) < h m ∧
      h m < (D / (p + 1 : ℝ)) * (∫ x in m..(m + 1), (1 / x ^ (p + 1))) := by
  obtain ⟨hs_lo, hs_hi⟩ := step_bounds_of_neg_deriv_bounds hh hD hp hd hlo hhi hm
  have hD_pos : 0 < D / (p + 1 : ℝ) := div_pos hD (by positivity)
  have hint_lo := integral_inv_pow_add_one_lt_inv_add_one_pow (Nat.le_add_left 1 p)
    (by linarith : 0 ≤ m)
  have hint_hi := inv_add_half_pow_lt_integral_inv_pow (Nat.le_add_left 1 p)
    (by linarith : 0 < m)
  exact ⟨(mul_lt_mul_of_pos_left hint_lo hD_pos).trans hs_lo,
    hs_hi.trans (mul_lt_mul_of_pos_left hint_hi hD_pos)⟩

/-- Shared telescoping tail-comparison engine from strict step-difference bounds on `h`. -/
private lemma two_sided_tail_bounds_of_step_diff_bounds {h : ℝ → ℝ} {C : ℝ} {p : ℕ}
    {u : ℕ → ℝ} {γ : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hu : Tendsto u atTop (𝓝 γ)) (hstep : ∀ m : ℕ, 1 ≤ m → u (m + 1) - u m = h m)
    (hlo : ∀ m : ℝ, 1 ≤ m → C * (1 / (m + 1) ^ p - 1 / (m + 2) ^ p) < h m)
    (hhi : ∀ m : ℝ, 1 ≤ m → h m < C * (1 / m ^ p - 1 / (m + 1) ^ p))
    {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun j : ℕ ↦ h (n + j : ℕ)) (γ - u n) ∧
      C * (1 / ((n : ℝ) + 1) ^ p) < γ - u n ∧ γ - u n < C * (1 / (n : ℝ) ^ p) := by
  have hp_ne : p ≠ 0 := Nat.pos_iff_ne_zero.mp hp
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, h (n + j : ℕ) = u (n + N) - u n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← Nat.add_assoc,
        ← hstep (n + N) (hn.trans (Nat.le_add_right n N))]
      ring
  have hsum_tendsto : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, h (n + j : ℕ))
      atTop (𝓝 (γ - u n)) := by
    have hu_shift : Tendsto (fun N : ℕ ↦ u (n + N) - u n) atTop (𝓝 (γ - u n)) :=
      ((tendsto_add_atTop_iff_nat n).mpr hu |>.congr fun N ↦ by rw [Nat.add_comm]).sub
        tendsto_const_nhds
    exact hu_shift.congr fun N ↦ (hpart N).symm
  have h_pos : ∀ j : ℕ, 0 < h (n + j : ℕ) := by
    intro j
    have hm1 : (1 : ℝ) ≤ (n + j : ℕ) := by exact_mod_cast hn.trans (Nat.le_add_right n j)
    have hdiff_nn :
        0 ≤ C * (1 / (((n + j : ℕ) : ℝ) + 1) ^ p - 1 / (((n + j : ℕ) : ℝ) + 2) ^ p) := by
      refine mul_nonneg hC (sub_nonneg.mpr ?_)
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) p)
    exact lt_of_le_of_lt hdiff_nn (hlo (n + j : ℕ) hm1)
  have hhas_sum : HasSum (fun j : ℕ ↦ h (n + j : ℕ)) (γ - u n) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ (h_pos j).le) (γ - u n)).mpr hsum_tendsto
  let aLo : ℕ → ℝ := fun j ↦
    C * (1 / ((n : ℝ) + j + 1) ^ p - 1 / ((n : ℝ) + j + 2) ^ p)
  let aHi : ℕ → ℝ := fun j ↦
    C * (1 / ((n : ℝ) + j) ^ p - 1 / ((n : ℝ) + j + 1) ^ p)
  have ha_sum : ∀ (c : ℝ) (N : ℕ),
      ∑ j ∈ Finset.range N, C * (1 / ((n : ℝ) + j + c) ^ p - 1 / ((n : ℝ) + j + 1 + c) ^ p) =
        C * (1 / ((n : ℝ) + c) ^ p - 1 / ((n : ℝ) + N + c) ^ p) := fun c N ↦ by
    rw [← Finset.mul_sum]
    have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((n : ℝ) + k + c) ^ p) N
    simpa [Nat.cast_add, add_assoc, add_left_comm] using congrArg (C * ·) hsub
  have hlo_j : ∀ j : ℕ, aLo j < h (n + j : ℕ) := fun j ↦ by
    have hm1 : (1 : ℝ) ≤ (n + j : ℕ) := by exact_mod_cast hn.trans (Nat.le_add_right n j)
    simpa [aLo, Nat.cast_add, add_assoc] using hlo (n + j : ℕ) hm1
  have hhi_j : ∀ j : ℕ, h (n + j : ℕ) < aHi j := fun j ↦ by
    have hm1 : (1 : ℝ) ≤ (n + j : ℕ) := by exact_mod_cast hn.trans (Nat.le_add_right n j)
    simpa [aHi, Nat.cast_add, add_assoc] using hhi (n + j : ℕ) hm1
  have htail_zero : ∀ c : ℝ,
      Tendsto (fun N : ℕ ↦ C * (1 / ((n : ℝ) + N + c) ^ p)) atTop (𝓝 0) := by
    intro c
    have hpow : Tendsto (fun N : ℕ ↦ ((n : ℝ) + N + c) ^ p) atTop atTop :=
      (tendsto_pow_atTop hp_ne).comp
        ((tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    simpa [mul_zero] using ((tendsto_inv_atTop_zero.comp hpow).congr fun _ ↦
      (one_div _).symm).const_mul C
  refine ⟨hhas_sum, ?_, ?_⟩
  · set δ : ℝ := h n - aLo 0
    have hδ : 0 < δ := sub_pos.mpr (by simpa using hlo_j 0)
    have hbound : ∀ N : ℕ, 1 ≤ N →
        ∑ j ∈ Finset.range N, aLo j + δ ≤ ∑ j ∈ Finset.range N, h (n + j : ℕ) := by
      intro N hN
      obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest := Finset.sum_le_sum (s := Finset.range N') fun x _ ↦ (hlo_j (x + 1)).le
      dsimp only [δ]; simp only [add_zero] at hrest ⊢; linarith
    have hlim_lo : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, aLo j + δ)
        atTop (𝓝 (C * (1 / ((n : ℝ) + 1) ^ p) + δ)) := by
      have ht := ((tendsto_const_nhds (x := C * (1 / ((n : ℝ) + 1) ^ p))).sub
        (htail_zero 1)).add (tendsto_const_nhds (x := δ))
      rw [sub_zero] at ht
      refine ht.congr fun N ↦ ?_
      have hs1 := ha_sum 1 N
      simp only [show ∀ j : ℕ, (n : ℝ) + j + 1 + 1 = (n : ℝ) + j + 2 from fun j ↦ by ring] at hs1
      rw [show ∑ j ∈ Finset.range N, aLo j = C * (1 / ((n : ℝ) + 1) ^ p - 1 / ((n : ℝ) + N + 1) ^ p)
        from hs1, mul_sub]
    have hle := le_of_tendsto_of_tendsto hlim_lo hsum_tendsto (eventually_ge_atTop 1 |>.mono hbound)
    linarith
  · set δ : ℝ := aHi 0 - h n
    have hδ : 0 < δ := sub_pos.mpr (by simpa using hhi_j 0)
    have hbound : ∀ N : ℕ, 1 ≤ N →
        ∑ j ∈ Finset.range N, h (n + j : ℕ) + δ ≤ ∑ j ∈ Finset.range N, aHi j := by
      intro N hN
      obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest := Finset.sum_le_sum (s := Finset.range N') fun x _ ↦ (hhi_j (x + 1)).le
      dsimp only [δ]; simp only [add_zero] at hrest ⊢; linarith
    have hlim_hi : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, aHi j)
        atTop (𝓝 (C * (1 / (n : ℝ) ^ p))) := by
      have ht := (tendsto_const_nhds (x := C * (1 / (n : ℝ) ^ p))).sub (htail_zero 0)
      rw [sub_zero] at ht
      refine ht.congr fun N ↦ ?_
      have hs0 := ha_sum 0 N
      simp only [add_zero] at hs0 ⊢
      rw [show ∑ j ∈ Finset.range N, aHi j = C * (1 / (n : ℝ) ^ p - 1 / ((n : ℝ) + N) ^ p)
        from hs0, mul_sub]
    have hle := le_of_tendsto_of_tendsto (hsum_tendsto.add tendsto_const_nhds) hlim_hi
      (eventually_ge_atTop 1 |>.mono hbound)
    linarith

/-- Two-sided telescoping tail bounds from negative derivative bounds of order `p + 2`: if
`h m = u (m + 1) - u m` with `u m → γ` and
`D / (x + 1) ^ (p + 2) < -h' x < D / (x + 1 / 2) ^ (p + 2)`, then `∑' j, h (n + j) = γ - u n`
lies strictly between `(D / (p * (p + 1))) / (n + 1) ^ p` and `(D / (p * (p + 1))) / n ^ p`. -/
theorem two_sided_tail_bounds_of_neg_deriv_bounds {h h' : ℝ → ℝ} {D : ℝ} {p : ℕ}
    {u : ℕ → ℝ} {γ : ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hD : 0 < D) (hp : 1 ≤ p)
    (hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt h (h' x) x)
    (hlo : ∀ x : ℝ, 1 ≤ x → D / (x + 1) ^ (p + 2) < -h' x)
    (hhi : ∀ x : ℝ, 1 ≤ x → -h' x < D / (x + 1 / 2) ^ (p + 2))
    (hu : Tendsto u atTop (𝓝 γ)) (hstep : ∀ m : ℕ, 1 ≤ m → u (m + 1) - u m = h m)
    {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun j : ℕ ↦ h (n + j : ℕ)) (γ - u n) ∧
      (D / ((p : ℝ) * (p + 1 : ℝ))) * (1 / ((n : ℝ) + 1) ^ p) < γ - u n ∧
      γ - u n < (D / ((p : ℝ) * (p + 1 : ℝ))) * (1 / (n : ℝ) ^ p) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp)
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have hC_nn : 0 ≤ D / ((p : ℝ) * (p + 1 : ℝ)) := by positivity
  have h_lo_step : ∀ m : ℝ, 1 ≤ m →
      (D / ((p : ℝ) * (p + 1 : ℝ))) * (1 / (m + 1) ^ p - 1 / (m + 2) ^ p) < h m := by
    intro m hm
    have hsi := (step_integral_bounds_of_neg_deriv_bounds hh hD hp hd hlo hhi hm).1
    have hev := integral_inv_pow_eq_sub hp (by linarith : 0 < m + 1) (by linarith : m + 1 ≤ m + 2)
    rw [hev] at hsi
    refine hsi.trans_eq' ?_
    field_simp [hp_ne, hp1_ne]
  have h_hi_step : ∀ m : ℝ, 1 ≤ m →
      h m < (D / ((p : ℝ) * (p + 1 : ℝ))) * (1 / m ^ p - 1 / (m + 1) ^ p) := by
    intro m hm
    have hsi := (step_integral_bounds_of_neg_deriv_bounds hh hD hp hd hlo hhi hm).2
    have hev := integral_inv_pow_eq_sub hp (by linarith : 0 < m) (by linarith : m ≤ m + 1)
    rw [hev] at hsi
    refine hsi.trans_eq ?_
    field_simp [hp_ne, hp1_ne]
  exact two_sided_tail_bounds_of_step_diff_bounds hC_nn hp hu hstep h_lo_step h_hi_step hn

/-- Direct termwise telescoping tail bounds from difference-of-powers bounds on `-h' x`: if
`h m = u (m + 1) - u m` with `u m → γ` and
`C * p * (1 / (x + 1) ^ (p + 1) - 1 / (x + 2) ^ (p + 1)) < -h' x <`
`C * p * (1 / x ^ (p + 1) - 1 / (x + 1) ^ (p + 1))`, then
`C / (n + 1) ^ p < γ - u n < C / n ^ p` for all `n ≥ 1`. -/
theorem two_sided_tail_bounds_of_direct_deriv_bounds {h h' : ℝ → ℝ} {C : ℝ} {p : ℕ}
    {u : ℕ → ℝ} {γ : ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hC : 0 < C) (hp : 1 ≤ p)
    (hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt h (h' x) x)
    (hlo : ∀ x : ℝ, 1 ≤ x →
      C * (p : ℝ) * (1 / (x + 1) ^ (p + 1) - 1 / (x + 2) ^ (p + 1)) < -h' x)
    (hhi : ∀ x : ℝ, 1 ≤ x →
      -h' x < C * (p : ℝ) * (1 / x ^ (p + 1) - 1 / (x + 1) ^ (p + 1)))
    (hu : Tendsto u atTop (𝓝 γ)) (hstep : ∀ m : ℕ, 1 ≤ m → u (m + 1) - u m = h m)
    {n : ℕ} (hn : 1 ≤ n) :
    C * (1 / ((n : ℝ) + 1) ^ p) < γ - u n ∧ γ - u n < C * (1 / (n : ℝ) ^ p) := by
  have h_inv_deriv : ∀ {c x : ℝ}, 0 < x + c →
      HasDerivAt (fun t : ℝ ↦ 1 / (t + c) ^ p) (-(p : ℝ) / (x + c) ^ (p + 1)) x :=
    fun hxc ↦ hasDerivAt_inv_add_pow hp hxc
  have h_inv_zero : ∀ c : ℝ, Tendsto (fun x : ℝ ↦ 1 / (x + c) ^ p) atTop (𝓝 0) :=
    tendsto_inv_add_pow_zero hp
  have h_lo_step : ∀ m : ℝ, 1 ≤ m → C * (1 / (m + 1) ^ p - 1 / (m + 2) ^ p) < h m := by
    intro m hm
    let F : ℝ → ℝ := fun x ↦ h x - C * (1 / (x + 1) ^ p - 1 / (x + 2) ^ p)
    let F' : ℝ → ℝ := fun x ↦ h' x + C * (p : ℝ) * (1 / (x + 1) ^ (p + 1) - 1 / (x + 2) ^ (p + 1))
    have hF0 : Tendsto F atTop (𝓝 0) := by
      dsimp only [F]; simpa using hh.sub (((h_inv_zero 1).sub (h_inv_zero 2)).const_mul C)
    have hFd : ∀ x : ℝ, 1 ≤ x → HasDerivAt F (F' x) x := fun x hx ↦ by
      refine ((hd x hx).sub (((h_inv_deriv (c := 1) (x := x) (by linarith)).sub
        (h_inv_deriv (c := 2) (x := x) (by linarith))).const_mul C)).congr_deriv ?_
      dsimp only [F']; ring
    have hpos := pos_of_hasDerivAt_neg_of_tendsto_zero hF0 hFd
      (fun x hx ↦ by dsimp only [F']; linarith [hlo x hx]) hm
    dsimp only [F] at hpos; linarith
  have h_hi_step : ∀ m : ℝ, 1 ≤ m → h m < C * (1 / m ^ p - 1 / (m + 1) ^ p) := by
    intro m hm
    let G : ℝ → ℝ := fun x ↦ C * (1 / x ^ p - 1 / (x + 1) ^ p) - h x
    let G' : ℝ → ℝ := fun x ↦ -C * (p : ℝ) * (1 / x ^ (p + 1) - 1 / (x + 1) ^ (p + 1)) - h' x
    have hG0 : Tendsto G atTop (𝓝 0) := by
      dsimp only [G]
      have h0 : Tendsto (fun x : ℝ ↦ 1 / x ^ p) atTop (𝓝 0) := by simpa using h_inv_zero 0
      simpa using ((h0.sub (h_inv_zero 1)).const_mul C).sub hh
    have hGd : ∀ x : ℝ, 1 ≤ x → HasDerivAt G (G' x) x := fun x hx ↦ by
      have hd0 : HasDerivAt (fun t : ℝ ↦ 1 / t ^ p) (-(p : ℝ) / x ^ (p + 1)) x := by
        simpa using h_inv_deriv (c := 0) (x := x) (by linarith)
      refine (((hd0.sub (h_inv_deriv (c := 1) (x := x) (by linarith))).const_mul C).sub
        (hd x hx)).congr_deriv ?_
      dsimp only [G']; ring
    have hGneg : ∀ x : ℝ, 1 ≤ x → G' x < 0 := fun x hx ↦ by
      dsimp only [G']
      linarith [hhi x hx, show -C * (p : ℝ) * (1 / x ^ (p + 1) - 1 / (x + 1) ^ (p + 1)) =
        -(C * (p : ℝ) * (1 / x ^ (p + 1) - 1 / (x + 1) ^ (p + 1))) by ring]
    have hpos := pos_of_hasDerivAt_neg_of_tendsto_zero hG0 hGd hGneg hm
    dsimp only [G] at hpos; linarith
  exact (two_sided_tail_bounds_of_step_diff_bounds hC.le hp hu hstep h_lo_step h_hi_step hn).2

/-! ### Logarithmic power series and quantitative truncation bound -/

/-- Partial sum `∑ m ∈ Finset.Icc 2 M, (-1) ^ m * ((m - 1) / m) * (1 / x) ^ m` of the series
for `log (1 + 1 / x) - 1 / (x + 1)`. -/
noncomputable def logStepTrunc (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 M, (-1 : ℝ) ^ m * (((m : ℝ) - 1) / (m : ℝ)) * (1 / x) ^ m

/-- Defining formula for `logStepTrunc`. -/
theorem logStepTrunc_def (M : ℕ) (x : ℝ) :
    logStepTrunc M x =
      ∑ m ∈ Finset.Icc 2 M, (-1 : ℝ) ^ m * (((m : ℝ) - 1) / (m : ℝ)) * (1 / x) ^ m := by rfl

/-- At `M = 0`, `logStepTrunc 0 x` vanishes. -/
@[simp, grind =] theorem logStepTrunc_zero (x : ℝ) : logStepTrunc 0 x = 0 := by
  simp [logStepTrunc]

/-- At `M = 1`, `logStepTrunc 1 x` vanishes. -/
@[grind =] theorem logStepTrunc_one (x : ℝ) : logStepTrunc 1 x = 0 := by
  simp [logStepTrunc]

/-- Step recurrence for `logStepTrunc (M + 1) x`. -/
@[simp, grind =] theorem logStepTrunc_succ (M : ℕ) (x : ℝ) :
    logStepTrunc (M + 1) x =
      logStepTrunc M x + (-1 : ℝ) ^ (M + 1) * ((M : ℝ) / ((M : ℝ) + 1)) * (1 / x) ^ (M + 1) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [logStepTrunc_one]
  · have h2 : 2 ≤ M + 1 := by omega
    rw [logStepTrunc_def, logStepTrunc_def]
    have hIcc : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    push_cast
    ring

/-- Power series expansion of `log (1 + 1 / x) - 1 / (x + 1)` for `1 < x`. -/
theorem hasSum_log_one_add_inv_sub_inv_succ {x : ℝ} (hx : 1 < x) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ (j + 2) * ((j + 1 : ℝ) / (j + 2 : ℝ)) * (1 / x) ^ (j + 2))
      (Real.log (1 + 1 / x) - 1 / (x + 1)) := by
  let t : ℝ := 1 / x
  have hx_pos : 0 < x := by linarith
  have ht_pos : 0 < t := one_div_pos.mpr hx_pos
  have ht_lt : t < 1 := (div_lt_one hx_pos).mpr hx
  have hneg_t_abs : |-t| < 1 := by rw [abs_neg, abs_of_pos ht_pos]; exact ht_lt
  have hlog_raw : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * t ^ (n + 1) / ((n : ℝ) + 1))
      (Real.log (1 + t)) := by
    have h0 := (Real.hasSum_pow_div_log_of_abs_lt_one hneg_t_abs).neg
    rw [sub_neg_eq_add, neg_neg] at h0
    refine h0.congr_fun fun n ↦ ?_
    rw [← neg_one_mul t, mul_pow, pow_succ (-1 : ℝ) n]
    ring
  have hlog_shift : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ (j + 1) * t ^ (j + 2) / ((j : ℝ) + 2))
      (Real.log (1 + t) - t) := by
    have hs := (hasSum_nat_add_iff 1
      (f := fun n : ℕ ↦ (-1 : ℝ) ^ n * t ^ (n + 1) / ((n : ℝ) + 1))
      (g := Real.log (1 + t) - t)).mpr (by simpa using hlog_raw)
    refine hs.congr_fun fun j ↦ ?_
    push_cast
    ring
  have hgeom_raw : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * t ^ (n + 1)) (1 / (x + 1)) := by
    have h0 := (hasSum_geometric_of_abs_lt_one hneg_t_abs).mul_left t
    have hlim : t * (1 - -t)⁻¹ = 1 / (x + 1) := by
      dsimp only [t]
      field_simp [hx_pos.ne', (by linarith : x + 1 ≠ 0)]
      ring
    rw [hlim] at h0
    refine h0.congr_fun fun n ↦ ?_
    rw [neg_pow]
    ring
  have hgeom_shift : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ (j + 1) * t ^ (j + 2)) (1 / (x + 1) - t) := by
    have hs := (hasSum_nat_add_iff 1
      (f := fun n : ℕ ↦ (-1 : ℝ) ^ n * t ^ (n + 1))
      (g := 1 / (x + 1) - t)).mpr (by simpa using hgeom_raw)
    exact hs.congr_fun fun j ↦ by ring
  have hsub := hlog_shift.sub hgeom_shift
  have hlim_eq :
      (Real.log (1 + t) - t) - (1 / (x + 1) - t) = Real.log (1 + 1 / x) - 1 / (x + 1) := by
    dsimp only [t]; ring
  rw [hlim_eq] at hsub
  refine hsub.congr_fun fun j ↦ ?_
  have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
  rw [pow_succ (-1 : ℝ) (j + 1)]
  dsimp only [t]
  field_simp [hj2]
  ring

/-- Polynomial telescoping identity for the derivative of the logarithmic remainder. -/
private lemma logStepTrunc_deriv_poly (M : ℕ) (t : ℝ) :
    (1 + t) ^ 2 * (∑ m ∈ Finset.Icc 2 M, (-1 : ℝ) ^ m * ((m : ℝ) - 1) * t ^ (m - 1)) =
      t + (-1 : ℝ) ^ M * ((M : ℝ) * t ^ M + ((M : ℝ) - 1) * t ^ (M + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    · have hIcc : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [pow_succ (-1 : ℝ) M]
      ring

/-- Quantitative truncation bound for `logStepTrunc`: for `1 ≤ M` and `1 ≤ x`,
`|(Real.log (1 + 1 / x) - 1 / (x + 1)) - logStepTrunc M x| ≤ 2 / x ^ (M + 1)`. -/
theorem abs_log_one_add_inv_sub_inv_succ_sub_logStepTrunc_le
    {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 1 ≤ x) :
    |(Real.log (1 + 1 / x) - 1 / (x + 1)) - logStepTrunc M x| ≤ 2 / x ^ (M + 1) := by
  let u : ℝ := 1 / x
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hu_pos : 0 < u := one_div_pos.mpr hx_pos
  have hu_le : u ≤ 1 := (div_le_one hx_pos).mpr hx
  let G : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t / (1 + t) -
    ∑ m ∈ Finset.Icc 2 M, (-1 : ℝ) ^ m * (((m : ℝ) - 1) / (m : ℝ)) * t ^ m
  let G' : ℝ → ℝ := fun t ↦
    (-1 : ℝ) ^ (M + 1) * ((M : ℝ) * t ^ M + ((M : ℝ) - 1) * t ^ (M + 1)) / (1 + t) ^ 2
  let H : ℝ → ℝ := fun t ↦
    ((M : ℝ) / ((M : ℝ) + 1)) * t ^ (M + 1) + (((M : ℝ) - 1) / ((M : ℝ) + 2)) * t ^ (M + 2)
  let H' : ℝ → ℝ := fun t ↦ (M : ℝ) * t ^ M + ((M : ℝ) - 1) * t ^ (M + 1)
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt G (G' t) t := by
    intro t ht
    have h1t_pos : 0 < 1 + t := by linarith [ht.1]
    have hlog := ((hasDerivAt_id' t).const_add 1).log h1t_pos.ne'
    have hrat := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h1t_pos.ne'
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ∑ m ∈ Finset.Icc 2 M, (-1 : ℝ) ^ m * (((m : ℝ) - 1) / (m : ℝ)) * s ^ m)
        (∑ m ∈ Finset.Icc 2 M, (-1 : ℝ) ^ m * ((m : ℝ) - 1) * t ^ (m - 1)) t := by
      refine HasDerivAt.fun_sum fun m hm ↦ ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ((hasDerivAt_pow m t).const_mul _).congr_deriv ?_
      field_simp [hm_ne]
    refine ((hlog.sub hrat).sub hsum).congr_deriv ?_
    dsimp only [G']
    have hpoly := logStepTrunc_deriv_poly M t
    field_simp [h1t_pos.ne', pow_ne_zero 2 h1t_pos.ne']
    rw [pow_succ (-1 : ℝ) M]; linarith [hpoly]
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (H' t) t := fun t ↦ by
    have h1 := ((hasDerivAt_pow (M + 1) t).const_mul ((M : ℝ) / ((M : ℝ) + 1)))
    have h2 := ((hasDerivAt_pow (M + 2) t).const_mul (((M : ℝ) - 1) / ((M : ℝ) + 2)))
    refine (h1.add h2).congr_deriv ?_
    dsimp only [H']; push_cast; field_simp [(by positivity : (M : ℝ) + 1 ≠ 0),
      (by positivity : (M : ℝ) + 2 ≠ 0)]
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hM)
  have hderiv_le : ∀ t ∈ Set.Icc (0 : ℝ) u, |G' t| ≤ H' t := fun t ht ↦ by
    have ht_nn : 0 ≤ t := ht.1
    have hH'_nn : 0 ≤ H' t := by dsimp only [H']; positivity
    dsimp only [G']
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hH'_nn, abs_of_nonneg (sq_nonneg (1 + t))]
    exact div_le_self hH'_nn (by nlinarith)
  have hG0 : G 0 = 0 := by
    have hsum0 : ∑ m ∈ Finset.Icc 2 M,
        (-1 : ℝ) ^ m * (((m : ℝ) - 1) / (m : ℝ)) * (0 : ℝ) ^ m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [zero_pow (by have := (Finset.mem_Icc.mp hm).1; omega : m ≠ 0)]
    simp [G, hsum0]
  have hH0 : H 0 = 0 := by simp [H]
  have hsgn_le : ∀ s : ℝ, |s| = 1 → s * G u ≤ H u := fun s hs ↦ by
    have hmono : MonotoneOn (fun t ↦ H t - s * G t) (Set.Icc 0 u) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
        (fun t ht ↦ ((hH_deriv t).sub
          ((hG_deriv t ht).const_mul s)).continuousAt.continuousWithinAt)
        (fun t ht ↦ ((hH_deriv t).sub
          ((hG_deriv t (interior_subset ht)).const_mul s)).hasDerivWithinAt)
        fun t ht ↦ ?_
      have hsg : s * G' t ≤ |G' t| := by simpa [abs_mul, hs] using le_abs_self (s * G' t)
      linarith [hderiv_le t (interior_subset ht)]
    have hle := hmono ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
    dsimp only at hle; rw [hH0, hG0, mul_zero, sub_zero] at hle; linarith
  have habs_Gu : |G u| ≤ H u := abs_le.mpr
    ⟨by linarith [hsgn_le (-1) (by norm_num)], by simpa using hsgn_le 1 (by norm_num)⟩
  have hHu_le : H u ≤ 2 / x ^ (M + 1) := by
    have hc1 : (M : ℝ) / ((M : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hc2 : ((M : ℝ) - 1) / ((M : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hu_pow : u ^ (M + 2) ≤ u ^ (M + 1) := by
      rw [pow_succ u (M + 1)]
      exact mul_le_of_le_one_right (pow_nonneg hu_pos.le (M + 1)) hu_le
    have hbound : H u ≤ u ^ (M + 1) + u ^ (M + 1) := by
      dsimp only [H]
      have h1 := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hu_pos.le (M + 1))
      have h2 := (mul_le_mul_of_nonneg_right hc2 (pow_nonneg hu_pos.le (M + 2))).trans
        (by simpa only [one_mul] using hu_pow)
      linarith
    refine hbound.trans_eq ?_
    dsimp only [u]; rw [one_div, inv_pow, div_eq_mul_inv]; ring
  have hGu_eq : G u = (Real.log (1 + 1 / x) - 1 / (x + 1)) - logStepTrunc M x := by
    dsimp only [G, u]
    rw [logStepTrunc_def, show 1 / x / (1 + 1 / x) = 1 / (x + 1) by
      field_simp [hx_pos.ne', (by linarith : x + 1 ≠ 0)]]
  rw [← hGu_eq]; exact habs_Gu.trans hHu_le

/-- Convergence from an `O(1 / n)` absolute error bound: if `∃ C, ∀ᶠ n in atTop, |f n - c| ≤ C / n`,
then `f n → c` as `n → ∞`. -/
theorem tendsto_atTop_of_eventually_abs_sub_le_div {f : ℕ → ℝ} {c : ℝ}
    (h : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |f n - c| ≤ C / (n : ℝ)) :
    Tendsto f atTop (𝓝 c) := by
  obtain ⟨C, hC⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiv : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hdiv
  simpa only [Real.norm_eq_abs] using hC

end Papers.arxiv_1407_3865
