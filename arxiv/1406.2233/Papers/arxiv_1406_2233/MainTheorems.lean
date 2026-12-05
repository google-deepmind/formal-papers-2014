module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Erdelyi, "The Mahler measure of the
   Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_2233.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_1406_2233.FullCircleSieve
import Papers.arxiv_1406_2233.RootDiscrepancy
import Papers.arxiv_1406_2233.RudinShapiroRoots
import Papers.arxiv_1406_2233.SubarcLowerBound

/-!
# Main Theorems on the Mahler Measure of the Rudin–Shapiro Polynomials

This module proves Theorems 2.1, 2.2, and 2.3 from Sections 2 and 4 of Tamás Erdélyi,
*The Mahler measure of the Rudin-Shapiro polynomials* (`main.tex`,
`arXiv:1406.2233v1`, lines 151–183 and 321–393):

- `natDegree_rudinShapiroP_add_one`, `natDegree_rudinShapiroQ_add_one`: degree relations
  `deg(P_n) + 1 = deg(Q_n) + 1 = 2^n`.
- `arcMahlerMeasure_rudinShapiroQ_eq_rudinShapiroP_shift`,
  `arcMahlerMeasure_rudinShapiroQ_zero_two_pi`: exact shift symmetry
  `M_0(Q_n, [α, β]) = M_0(P_n, [α + π, β + π])` and full-circle equality
  `M_0(Q_n, [0, 2π]) = M_0(P_n, [0, 2π])`.
- `mahlerMeasure_rudinShapiro_ge_exp_neg_227`, `exists_mahlerMeasure_rudinShapiro_ge`:
  **Theorem 2.1**, establishing `M_0(P_n, [0, 2π]) = M_0(Q_n, [0, 2π]) ≥ c₁ √(2^n)` with explicit
  constant `c₁ = exp (-227)`.
- `exists_tsum_circleMoment_div_lt`: **Theorem 2.2**, establishing uniform boundedness of the
  logarithmic moment series `∑' k, I_{k+1}(\widetilde{P}_n) / (k + 1) < L` across all `n : ℕ`.
- `exists_subarc_mahlerMeasure_rudinShapiro_ge`, `exists_subarc_satisfying_theorem_2_3`:
  **Theorem 2.3** (`M_0(P_n, [α, β]) ≥ c₂ √(2^n)` and `M_0(Q_n, [α, β]) ≥ c₂ √(2^n)` on subarcs
  of length `(log N)^{3/2} / N^{1/2} ≤ β - α ≤ 2π` when `32π / N ≤ (log N)^{3/2} / N^{1/2}`),
  together with an intended-domain witness showing that the subarc length hypothesis is inhabited
  for all `n ≥ 7`.
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex MeasureTheory Real

section DegreesAndShift

/-- For every `n : ℕ`, `(rudinShapiroP n).natDegree + 1 = 2 ^ n`. -/
theorem natDegree_rudinShapiroP_add_one (n : ℕ) : (rudinShapiroP n).natDegree + 1 = 2 ^ n := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [natDegree_rudinShapiroP]
  omega

/-- For every `n : ℕ`, `(rudinShapiroQ n).natDegree + 1 = 2 ^ n`. -/
theorem natDegree_rudinShapiroQ_add_one (n : ℕ) : (rudinShapiroQ n).natDegree + 1 = 2 ^ n := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [natDegree_rudinShapiroQ]
  omega

private lemma norm_eval_rudinShapiroQ_exp_eq (n : ℕ) (t : ℝ) :
    ‖(rudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ =
      ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t + Real.pi : ℝ)))‖ := by
  have hnorm : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
  rw [norm_rudinShapiroQ_eq_norm_rudinShapiroP_neg hnorm n]
  have hexp : -Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * ((t + Real.pi : ℝ) : ℂ)) := by
    rw [show Complex.I * ((t + Real.pi : ℝ) : ℂ) =
        Complex.I * (t : ℂ) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hexp]

private lemma norm_eval_rudinShapiroP_exp_periodic (n : ℕ) (t : ℝ) :
    ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)))‖ =
      ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ := by
  have hexp : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) := by
    rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Exact shift symmetry `M_0(Q_n, [α, β]) = M_0(P_n, [α + π, β + π])`. -/
theorem arcMahlerMeasure_rudinShapiroQ_eq_rudinShapiroP_shift (n : ℕ) (α β : ℝ) :
    arcMahlerMeasure (rudinShapiroQ n) α β =
      arcMahlerMeasure (rudinShapiroP n) (α + Real.pi) (β + Real.pi) := by
  by_cases hαβ : α < β
  · have hshift : α + Real.pi < β + Real.pi := by linarith
    rw [arcMahlerMeasure_def_of_ne_zero (rudinShapiroQ_ne_zero n) hαβ,
      arcMahlerMeasure_def_of_ne_zero (rudinShapiroP_ne_zero n) hshift]
    have hcongr : ∫ t in α..β, Real.log ‖(rudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ =
        ∫ t in α..β, Real.log ‖(rudinShapiroP n).eval
          (Complex.exp (Complex.I * ((t + Real.pi : ℝ) : ℂ)))‖ :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [norm_eval_rudinShapiroQ_exp_eq]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖) Real.pi
      (a := α) (b := β)
    rw [hcongr, hcomp]
    congr 2
    ring
  · have hle : β ≤ α := not_lt.mp hαβ
    rw [arcMahlerMeasure_of_le hle, arcMahlerMeasure_of_le (by linarith)]

/-- Full-circle Mahler measure equality `M_0(Q_n, [0, 2π]) = M_0(P_n, [0, 2π])`. -/
theorem arcMahlerMeasure_rudinShapiroQ_zero_two_pi (n : ℕ) :
    arcMahlerMeasure (rudinShapiroQ n) 0 (2 * Real.pi) =
      arcMahlerMeasure (rudinShapiroP n) 0 (2 * Real.pi) := by
  rw [arcMahlerMeasure_rudinShapiroQ_eq_rudinShapiroP_shift n 0 (2 * Real.pi), zero_add]
  rw [arcMahlerMeasure_def_of_ne_zero (rudinShapiroP_ne_zero n)
      (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi + Real.pi),
    arcMahlerMeasure_def_of_ne_zero (rudinShapiroP_ne_zero n) Real.two_pi_pos]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖)
      volume Real.pi (2 * Real.pi) := by
    simpa only [← unitExp_def] using
      intervalIntegrable_log_eval_unitExp (rudinShapiroP n) Real.pi (2 * Real.pi)
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖)
      volume (2 * Real.pi) (2 * Real.pi + Real.pi) := by
    simpa only [← unitExp_def] using
      intervalIntegrable_log_eval_unitExp (rudinShapiroP n) (2 * Real.pi) (2 * Real.pi + Real.pi)
  have hint0 : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖)
      volume 0 Real.pi := by
    simpa only [← unitExp_def] using
      intervalIntegrable_log_eval_unitExp (rudinShapiroP n) 0 Real.pi
  have hshift_tail : ∫ t in (0 : ℝ)..Real.pi,
      Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ =
      ∫ t in (2 * Real.pi)..(2 * Real.pi + Real.pi),
        Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ := by
    have hcongr : ∫ t in (0 : ℝ)..Real.pi,
        Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ =
        ∫ t in (0 : ℝ)..Real.pi,
          Real.log ‖(rudinShapiroP n).eval
            (Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)))‖ :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [norm_eval_rudinShapiroP_exp_periodic]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖)
      (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, add_comm Real.pi (2 * Real.pi)] at hcomp
    rw [hcongr, hcomp]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hsplit0 := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
  congr 1
  have hlen : 2 * Real.pi + Real.pi - Real.pi = 2 * Real.pi - 0 := by ring
  rw [hlen, ← hsplit1, ← hshift_tail, add_comm, ← hsplit0]

end DegreesAndShift

section Theorem21

/-- **Theorem 2.1 (explicit constant)** (`main.tex`, lines 151–159): for every `n : ℕ`,
`M_0(P_n, [0, 2π]) = M_0(Q_n, [0, 2π]) ≥ exp (-227) * √(2^n)`. -/
theorem mahlerMeasure_rudinShapiro_ge_exp_neg_227 (n : ℕ) :
    arcMahlerMeasure (rudinShapiroP n) 0 (2 * Real.pi) =
        arcMahlerMeasure (rudinShapiroQ n) 0 (2 * Real.pi) ∧
      Real.exp (-227) * Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤
        arcMahlerMeasure (rudinShapiroP n) 0 (2 * Real.pi) := by
  refine ⟨(arcMahlerMeasure_rudinShapiroQ_zero_two_pi n).symm, ?_⟩
  obtain ⟨m, τ, hm, hτ, hτ1, hτm, hmesh, hgood⟩ := exists_fullCircle_rudinShapiro_nodes n
  set N : ℕ := 2 ^ n
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdeg : (rudinShapiroP n).natDegree ≤ N := by
    rw [natDegree_rudinShapiroP]; omega
  have hγ_pos : 0 < Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1) := by
    have h1 := sin_sq_pi_div_eight_ge_one_sixteenth
    positivity
  have hne : ∀ j ∈ Finset.Icc 1 m,
      (rudinShapiroP n).eval (Complex.exp (Complex.I * τ j)) ≠ 0 := fun j hj ↦ by
    have hgj := hgood j hj
    intro h0
    rw [h0, norm_zero, zero_pow (by norm_num)] at hgj
    linarith
  have hquad := fullCircle_log_quadrature_bound_nine_mul_complex hN1 hm
    (A := 4 * Real.pi) (by positivity) (rudinShapiroP n) hdeg τ hτ.monotoneOn hτ1 hτm hmesh hne
  have hlog_node : ∀ j ∈ Finset.Icc 1 m,
      (1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)) ≤
        Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * τ j))‖ := fun j hj ↦ by
    have hgj := hgood j hj
    have hn_pos : 0 < ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * τ j))‖ :=
      norm_pos_iff.mpr (hne j hj)
    have hlog := Real.log_le_log hγ_pos hgj
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlhs_ge : (2 * Real.pi) *
      ((1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1))) ≤
      ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
        Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * τ j))‖ := by
    calc (2 * Real.pi) *
          ((1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)))
      _ = ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
            ((1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1))) := by
          rw [← Finset.sum_mul, sum_fullCircle_weights_eq_two_pi τ hm]
      _ ≤ ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
            Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * τ j))‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_left (hlog_node j hj)
            (half_sub_τExt_nonneg hm hτ.monotoneOn hτ1 hτm hj)
  have hint_ge : (1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)) - 18 ≤
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ := by
    have h1 : (2 * Real.pi) *
        ((1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)) - 18) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ := by
      linarith
    rw [mul_comm (2 * Real.pi)⁻¹, le_mul_inv_iff₀ Real.two_pi_pos]
    linarith
  have hlog_N : (1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1)) =
      (1 / 2 : ℝ) * Real.log (Real.sin (Real.pi / 8) ^ 2) + (1 / 2 : ℝ) * Real.log 2 +
        Real.log (Real.sqrt (N : ℝ)) := by
    have hN_eq : (2 : ℝ) ^ (n + 1) = 2 * (N : ℝ) := by
      dsimp [N]; push_cast; ring
    have hsin_pos : 0 < Real.sin (Real.pi / 8) ^ 2 := by
      linarith [sin_sq_pi_div_eight_ge_one_sixteenth]
    rw [hN_eq, Real.log_mul hsin_pos.ne' (by positivity),
      Real.log_mul (by norm_num) hN_pos.ne', Real.sqrt_eq_rpow,
      Real.log_rpow hN_pos]
    ring
  have hlog_sin : -4 * Real.log 2 ≤ Real.log (Real.sin (Real.pi / 8) ^ 2) := by
    have h1 : Real.log (1 / 16 : ℝ) ≤ Real.log (Real.sin (Real.pi / 8) ^ 2) :=
      Real.log_le_log (by norm_num) sin_sq_pi_div_eight_ge_one_sixteenth
    have h16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith
  have hexp_ge : -227 + Real.log (Real.sqrt (N : ℝ)) ≤
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ := by
    have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  rw [arcMahlerMeasure_def_of_ne_zero (rudinShapiroP_ne_zero n) Real.two_pi_pos, sub_zero]
  calc Real.exp (-227) * Real.sqrt (N : ℝ)
    _ = Real.exp (-227 + Real.log (Real.sqrt (N : ℝ))) := by
        rw [Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr hN_pos)]
    _ ≤ Real.exp ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * t))‖) :=
        Real.exp_le_exp.mpr hexp_ge

/-- **Theorem 2.1** (`main.tex`, lines 151–157): there exists an absolute constant `c₁ > 0` such
that `M_0(P_n, [0, 2π]) = M_0(Q_n, [0, 2π]) ≥ c₁ √(2^n)` for every `n : ℕ`. -/
theorem exists_mahlerMeasure_rudinShapiro_ge :
    ∃ c₁ > 0, ∀ n : ℕ,
      arcMahlerMeasure (rudinShapiroP n) 0 (2 * Real.pi) =
          arcMahlerMeasure (rudinShapiroQ n) 0 (2 * Real.pi) ∧
        c₁ * Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤
          arcMahlerMeasure (rudinShapiroP n) 0 (2 * Real.pi) :=
  ⟨Real.exp (-227), Real.exp_pos _, mahlerMeasure_rudinShapiro_ge_exp_neg_227⟩

end Theorem21

section Theorem22

private lemma norm_eval_normRudinShapiroP_le_one (n : ℕ) (t : ℝ) :
    ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ ≤ 1 := by
  have hnorm : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
  have hpar := norm_sq_normRudinShapiroP_add_norm_sq_normRudinShapiroQ hnorm n
  have hsq : ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ ^ 2 ≤ 1 := by
    linarith [sq_nonneg ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖]
  nlinarith [norm_nonneg ((normRudinShapiroP n).eval (Complex.exp (Complex.I * t)))]

private lemma circleMoment_normRudinShapiroQ_eq (n : ℕ) {q : ℝ} (hq : 0 < q) :
    circleMoment (normRudinShapiroQ n) q = circleMoment (normRudinShapiroP n) q := by
  rw [circleMoment_eq_integral hq, circleMoment_eq_integral hq]
  congr 1
  have hcongr1 : ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ q =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * ((t + Real.pi : ℝ) : ℂ)))‖ ^ q := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [eval_normRudinShapiroQ, eval_normRudinShapiroP, norm_mul,
      norm_eval_rudinShapiroQ_exp_eq]
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun t : ℝ ↦ ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ q)
    Real.pi (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [zero_add] at hcomp
  rw [hcongr1, hcomp]
  have hint_fn : ∀ a b : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ q)
      volume a b := fun a b ↦ by
    have hc : Continuous (fun t : ℝ ↦
        ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖) := by fun_prop
    exact (hc.rpow_const fun _ ↦ Or.inr hq.le).intervalIntegrable a b
  have hper_fn : ∀ t : ℝ,
      ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)))‖ ^ q =
        ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ q := fun t ↦ by
    simp only [eval_normRudinShapiroP, norm_mul, norm_eval_rudinShapiroP_exp_periodic]
  have htail : ∫ t in (0 : ℝ)..Real.pi,
      ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ q =
      ∫ t in (2 * Real.pi)..(2 * Real.pi + Real.pi),
        ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ q := by
    have h1 : ∫ t in (0 : ℝ)..Real.pi,
        ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ q =
        ∫ t in (0 : ℝ)..Real.pi,
          ‖(normRudinShapiroP n).eval
            (Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)))‖ ^ q :=
      intervalIntegral.integral_congr fun t _ ↦ (hper_fn t).symm
    have h2 := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ q)
      (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, add_comm Real.pi (2 * Real.pi)] at h2
    exact h1.trans h2
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_fn Real.pi (2 * Real.pi)) (hint_fn (2 * Real.pi) (2 * Real.pi + Real.pi))
  have hsplit0 := intervalIntegral.integral_add_adjacent_intervals
    (hint_fn 0 Real.pi) (hint_fn Real.pi (2 * Real.pi))
  rw [← hsplit1, ← htail, add_comm, ← hsplit0]

private lemma circleMoment_normRudinShapiroP_nonneg (n : ℕ) {q : ℝ} (hq : 0 < q) :
    0 ≤ circleMoment (normRudinShapiroP n) q := by
  rw [circleMoment_eq_integral hq]
  exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)

private lemma circleMoment_normRudinShapiroP_antitone (n : ℕ) {q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    circleMoment (normRudinShapiroP n) q₂ ≤ circleMoment (normRudinShapiroP n) q₁ := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq
  rw [circleMoment_eq_integral hq₁, circleMoment_eq_integral hq₂]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ ?_)
    (inv_nonneg.mpr Real.two_pi_pos.le)
  · have hc : Continuous (fun t : ℝ ↦
        ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖) := by fun_prop
    exact (hc.rpow_const fun _ ↦ Or.inr hq₂.le).intervalIntegrable _ _
  · have hc : Continuous (fun t : ℝ ↦
        ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖) := by fun_prop
    exact (hc.rpow_const fun _ ↦ Or.inr hq₁.le).intervalIntegrable _ _
  · intro t _
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _)
      (norm_eval_normRudinShapiroP_le_one n t) hq₁.le hq

private lemma circleMoment_normRudinShapiroP_le_one (n : ℕ) {q : ℝ} (hq : 0 < q) :
    circleMoment (normRudinShapiroP n) q ≤ 1 := by
  rw [circleMoment_eq_integral hq]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hc : Continuous (fun t : ℝ ↦
      ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖) := by fun_prop
  have hint :=
    (hc.rpow_const fun _ ↦ Or.inr hq.le).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint hint1 fun t _ ↦
    Real.rpow_le_one (norm_nonneg _) (norm_eval_normRudinShapiroP_le_one n t) hq.le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hmono
  calc (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ ^ q
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'

private lemma sum_even_circleMoment_div_le (n K : ℕ) :
    ∑ m ∈ Finset.range K,
      circleMoment (normRudinShapiroP n) (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1) ≤ 455 := by
  have h21 := (mahlerMeasure_rudinShapiro_ge_exp_neg_227 n).2
  have hnorm_ge : Real.exp (-227) / Real.sqrt 2 ≤
      arcMahlerMeasure (normRudinShapiroP n) 0 (2 * Real.pi) := by
    rw [normRudinShapiroP_def, arcMahlerMeasure_const_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    have hpow_eq : (2 : ℝ) ^ (-((n + 1 : ℝ) / 2)) * Real.sqrt ((2 ^ n : ℕ) : ℝ) =
        (Real.sqrt 2)⁻¹ := by
      have h1 : Real.sqrt ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have h2 : (Real.sqrt 2)⁻¹ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two]
      rw [h1, h2, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left h21 (Real.rpow_nonneg zero_le_two (-((n + 1 : ℝ) / 2)))
    calc Real.exp (-227) / Real.sqrt 2
      _ = (2 : ℝ) ^ (-((n + 1 : ℝ) / 2)) * (Real.exp (-227) * Real.sqrt ((2 ^ n : ℕ) : ℝ)) := by
          rw [div_eq_mul_inv, mul_left_comm, hpow_eq]
      _ ≤ (2 : ℝ) ^ (-((n + 1 : ℝ) / 2)) * arcMahlerMeasure (rudinShapiroP n) 0 (2 * Real.pi) :=
          hmul
  have hint_neg2 : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (-2 * Real.log ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖) ≤ 455 := by
    have hlog := Real.log_le_log (by positivity) hnorm_ge
    rw [arcMahlerMeasure_def_of_ne_zero (normRudinShapiroP_ne_zero n) Real.two_pi_pos,
      Real.log_exp, sub_zero, Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr zero_lt_two).ne',
      Real.log_exp, Real.sqrt_eq_rpow, Real.log_rpow zero_lt_two] at hlog
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    set I : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖
    have hI : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (-2 * Real.log ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖) =
        -2 * ((2 * Real.pi)⁻¹ * I) := by
      rw [intervalIntegral.integral_const_mul]
      change (2 * Real.pi)⁻¹ * (-2 * I) = -2 * ((2 * Real.pi)⁻¹ * I)
      ring
    rw [hI]
    change -227 - 1 / 2 * Real.log 2 ≤ (2 * Real.pi)⁻¹ * I at hlog
    linarith
  have hsum_eq : ∑ m ∈ Finset.range K,
      circleMoment (normRudinShapiroP n) (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1) =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ∑ m ∈ Finset.range K,
          ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) /
            ((m : ℝ) + 1) := by
    have hint_sum_eq :
        (∫ t in (0 : ℝ)..(2 * Real.pi), ∑ m ∈ Finset.range K,
          ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) /
            ((m : ℝ) + 1)) =
        ∑ m ∈ Finset.range K, ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) /
            ((m : ℝ) + 1) := by
      let g : ℕ → ℝ → ℝ := fun m t ↦
        ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) /
          ((m : ℝ) + 1)
      change (∫ t in (0 : ℝ)..(2 * Real.pi), ∑ m ∈ Finset.range K, g m t) =
        ∑ m ∈ Finset.range K, ∫ t in (0 : ℝ)..(2 * Real.pi), g m t
      induction K with
      | zero => simp
      | succ d ih =>
        have hint_sum : IntervalIntegrable
            (fun t ↦ ∑ m ∈ Finset.range d, g m t) volume 0 (2 * Real.pi) :=
          (by fun_prop : Continuous fun t ↦ ∑ m ∈ Finset.range d, g m t).intervalIntegrable _ _
        have hint_last : IntervalIntegrable (g d) volume 0 (2 * Real.pi) :=
          (by dsimp [g]; fun_prop : Continuous (g d)).intervalIntegrable _ _
        have hfun : (fun t ↦ ∑ m ∈ Finset.range (d + 1), g m t) =
            fun t ↦ (∑ m ∈ Finset.range d, g m t) + g d t := by
          funext t; exact Finset.sum_range_succ _ d
        rw [hfun, Finset.sum_range_succ, intervalIntegral.integral_add hint_sum hint_last, ih]
    have hterm : ∀ m ∈ Finset.range K,
        circleMoment (normRudinShapiroP n) (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1) =
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) /
              ((m : ℝ) + 1) := fun m _ ↦ by
      have hm_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      rw [← circleMoment_normRudinShapiroQ_eq n hm_pos, circleMoment_eq_integral hm_pos,
        intervalIntegral.integral_div]
      have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * ((m : ℝ) + 1)) =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [show (2 * ((m : ℝ) + 1) : ℝ) = ((2 * (m + 1) : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hcongr]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hint_sum_eq]
  have hint_P : IntervalIntegrable (fun t : ℝ ↦
      -2 * Real.log ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖)
      volume 0 (2 * Real.pi) := by
    simpa only [← unitExp_def] using
      (intervalIntegrable_log_eval_unitExp (normRudinShapiroP n) 0 (2 * Real.pi)).const_mul (-2)
  have hint_Qsum : IntervalIntegrable (fun t : ℝ ↦
      ∑ m ∈ Finset.range K,
        ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) /
          ((m : ℝ) + 1)) volume 0 (2 * Real.pi) := by
    have hc : Continuous (fun t : ℝ ↦ ∑ m ∈ Finset.range K,
        ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) /
          ((m : ℝ) + 1)) := by fun_prop
    exact hc.intervalIntegrable 0 (2 * Real.pi)
  have hae_le : (fun t : ℝ ↦ ∑ m ∈ Finset.range K,
      ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) /
        ((m : ℝ) + 1)) ≤ᵐ[volume.restrict (Set.Icc 0 (2 * Real.pi))]
      fun t : ℝ ↦ -2 * Real.log ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ := by
    change ∀ᵐ (t : ℝ) ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi))),
      (∑ m ∈ Finset.range K,
        ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ (2 * (m + 1)) /
          ((m : ℝ) + 1)) ≤
        -2 * Real.log ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * (t : ℂ)))‖
    rw [ae_restrict_iff' measurableSet_Icc]
    have hfin := finite_unitExp_roots (normRudinShapiroP_ne_zero n) 0 (2 * Real.pi)
    filter_upwards [compl_mem_ae_iff.mpr (hfin.countable.measure_zero volume)] with t ht hmem
    have hPne : (normRudinShapiroP n).eval (Complex.exp (Complex.I * t)) ≠ 0 := fun h0 ↦
      ht ⟨hmem, by simpa only [unitExp_def] using h0⟩
    have hnorm : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
    have hpar := norm_sq_normRudinShapiroP_add_norm_sq_normRudinShapiroQ hnorm n
    set u : ℝ := ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ 2
    have hP_pos : 0 < ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ :=
      norm_pos_iff.mpr hPne
    have hu_nonneg : 0 ≤ u := sq_nonneg _
    have hu_lt : u < 1 := by nlinarith [sq_pos_of_pos hP_pos]
    have hhas := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hu_lt⟩)
    have hlog_eq : -Real.log (1 - u) =
        -2 * Real.log ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ := by
      have h1u : 1 - u = ‖(normRudinShapiroP n).eval (Complex.exp (Complex.I * t))‖ ^ 2 := by
        linarith
      rw [h1u, ← Real.rpow_two, Real.log_rpow hP_pos]
      ring
    have hsum_le : ∑ m ∈ Finset.range K, u ^ (m + 1) / ((m : ℝ) + 1) ≤ -Real.log (1 - u) :=
      hhas.summable.sum_le_tsum (Finset.range K) (fun m _ ↦ by positivity) |>.trans_eq
        hhas.tsum_eq
    have hterm_u : ∑ m ∈ Finset.range K,
        ‖(normRudinShapiroQ n).eval (Complex.exp (Complex.I * t))‖ ^ (2 * (m + 1)) /
          ((m : ℝ) + 1) =
        ∑ m ∈ Finset.range K, u ^ (m + 1) / ((m : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [u]
      rw [pow_mul]
    rw [hterm_u, ← hlog_eq]
    exact hsum_le
  have hint_le := intervalIntegral.integral_mono_ae_restrict Real.two_pi_pos.le hint_Qsum hint_P
    hae_le
  rw [hsum_eq]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)).trans hint_neg2

/-- **Theorem 2.2** (`main.tex`, lines 170–173): there exists an absolute constant `L < ∞`
independent of `n` such that for all `n : ℕ`, the series `∑' k, I_{k+1}(\widetilde{P}_n) / (k + 1)`
converges and is strictly less than `L`. -/
theorem exists_tsum_circleMoment_div_lt :
    ∃ L : ℝ, ∀ n : ℕ,
      Summable (fun k : ℕ ↦ circleMoment (normRudinShapiroP n) ((k : ℝ) + 1) / ((k : ℝ) + 1)) ∧
        (∑' k : ℕ, circleMoment (normRudinShapiroP n) ((k : ℝ) + 1) / ((k : ℝ) + 1)) < L := by
  refine ⟨457, fun n ↦ ?_⟩
  let f : ℕ → ℝ := fun k ↦ circleMoment (normRudinShapiroP n) ((k : ℝ) + 1) / ((k : ℝ) + 1)
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    div_nonneg (circleMoment_normRudinShapiroP_nonneg n (by positivity)) (by positivity)
  have hsum_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, f k ≤ 456 := fun K ↦ by
    have hsub : Finset.range K ⊆ Finset.range (2 * K + 1) :=
      Finset.range_mono (by omega : K ≤ 2 * K + 1)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nn _).trans ?_
    have hpair_sum : ∀ M : ℕ,
        ∑ k ∈ Finset.range (2 * M + 1), f k ≤
          1 + ∑ m ∈ Finset.range M,
            circleMoment (normRudinShapiroP n) (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1) := by
      intro M
      induction M with
      | zero =>
        simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
          Finset.sum_empty, add_zero]
        dsimp [f]
        simpa using circleMoment_normRudinShapiroP_le_one n (by positivity : (0 : ℝ) < 1)
      | succ d ih =>
        rw [show 2 * (d + 1) + 1 = (2 * d + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := d)]
        have h_even : f (2 * d + 1) =
            (1 / 2 : ℝ) *
              (circleMoment (normRudinShapiroP n) (2 * ((d : ℝ) + 1)) / ((d : ℝ) + 1)) := by
          dsimp [f]
          have h1 : (((2 * d + 1 : ℕ) : ℝ) + 1) = 2 * ((d : ℝ) + 1) := by push_cast; ring
          rw [h1]
          field_simp
        have h_odd : f ((2 * d + 1) + 1) ≤
            (1 / 2 : ℝ) *
              (circleMoment (normRudinShapiroP n) (2 * ((d : ℝ) + 1)) / ((d : ℝ) + 1)) := by
          dsimp [f]
          have h1 : ((((2 * d + 1) + 1 : ℕ) : ℝ) + 1) = 2 * ((d : ℝ) + 1) + 1 := by
            push_cast; ring
          rw [h1]
          have hden : 2 * ((d : ℝ) + 1) ≤ 2 * ((d : ℝ) + 1) + 1 := by linarith
          have hmom := circleMoment_normRudinShapiroP_antitone n
            (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + 1)) hden
          calc circleMoment (normRudinShapiroP n) (2 * ((d : ℝ) + 1) + 1) /
                (2 * ((d : ℝ) + 1) + 1)
            _ ≤ circleMoment (normRudinShapiroP n) (2 * ((d : ℝ) + 1)) /
                  (2 * ((d : ℝ) + 1) + 1) :=
                div_le_div_of_nonneg_right hmom (by positivity)
            _ ≤ circleMoment (normRudinShapiroP n) (2 * ((d : ℝ) + 1)) /
                  (2 * ((d : ℝ) + 1)) :=
                div_le_div_of_nonneg_left
                  (circleMoment_normRudinShapiroP_nonneg n (by positivity))
                  (by positivity) hden
            _ = (1 / 2 : ℝ) *
                  (circleMoment (normRudinShapiroP n) (2 * ((d : ℝ) + 1)) / ((d : ℝ) + 1)) := by
                field_simp
        linarith
    exact (hpair_sum K).trans (by linarith [sum_even_circleMoment_div_le n K])
  have hlt : (∑' k : ℕ, f k) < 457 :=
    (Real.tsum_le_of_sum_range_le hf_nn hsum_le).trans_lt (by norm_num)
  exact ⟨summable_of_sum_range_le hf_nn hsum_le, hlt⟩

end Theorem22

section Theorem23

/-- **Theorem 2.3** (`main.tex`, lines 178–183 and 360–393): there exists an absolute constant
`c₂ > 0` such that for every `n : ℕ` and every interval `[α, β]` satisfying
`32π / 2^n ≤ (log(2^n))^{3/2} / (2^n)^{1/2} ≤ β - α ≤ 2π`, both
`M_0(P_n, [α, β]) ≥ c₂ √(2^n)` and `M_0(Q_n, [α, β]) ≥ c₂ √(2^n)` hold. -/
theorem exists_subarc_mahlerMeasure_rudinShapiro_ge :
    ∃ c₂ > 0, ∀ (n : ℕ) (α β : ℝ),
      32 * Real.pi / ((2 ^ n : ℕ) : ℝ) ≤
        (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) →
      (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ β - α →
      β - α ≤ 2 * Real.pi →
      c₂ * Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤ arcMahlerMeasure (rudinShapiroP n) α β ∧
        c₂ * Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤ arcMahlerMeasure (rudinShapiroQ n) α β := by
  refine ⟨Real.exp (-1890002), Real.exp_pos _, ?_⟩
  have hp : ∀ (n : ℕ) (α β : ℝ),
      32 * Real.pi / ((2 ^ n : ℕ) : ℝ) ≤
        (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) →
      (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ β - α →
      β - α ≤ 2 * Real.pi →
      Real.exp (-1890002) * Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤
        arcMahlerMeasure (rudinShapiroP n) α β := by
    intro n α β h32 hlo hhi
    have hn7 : 7 ≤ n := seven_le_of_thirty_two_pi_div_le h32
    by_cases hle : β - α ≤ Real.pi
    · exact subarc_rudinShapiroP_ge_of_le_pi hn7 hlo hle
    · push Not at hle
      set γ : ℝ := (α + β) / 2
      have hpi2 := log_pow_three_halves_div_sqrt_le_pi_div_two hn7
      have hlen1 : (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) /
          ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ γ - α := by
        have : γ - α = (β - α) / 2 := by dsimp [γ]; ring
        linarith
      have hlen2 : (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) /
          ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ β - γ := by
        have : β - γ = (β - α) / 2 := by dsimp [γ]; ring
        linarith
      have hhalf1 : γ - α ≤ Real.pi := by dsimp [γ]; linarith
      have hhalf2 : β - γ ≤ Real.pi := by dsimp [γ]; linarith
      have h1 := subarc_rudinShapiroP_ge_of_le_pi hn7 hlen1 hhalf1
      have h2 := subarc_rudinShapiroP_ge_of_le_pi hn7 hlen2 hhalf2
      have hαγ : α < γ := by dsimp [γ]; linarith [Real.pi_pos]
      have hγβ : γ < β := by dsimp [γ]; linarith [Real.pi_pos]
      have hαβ : α < β := lt_trans hαγ hγβ
      set B : ℝ := Real.exp (-1890002) * Real.sqrt ((2 ^ n : ℕ) : ℝ)
      have hB_nn : 0 ≤ B := by positivity
      have hmul_rpow := arcMahlerMeasure_rpow_sub_eq_mul (rudinShapiroP_ne_zero n) hαγ hγβ
      have h1r := Real.rpow_le_rpow hB_nn h1 (sub_nonneg.mpr hαγ.le)
      have h2r := Real.rpow_le_rpow hB_nn h2 (sub_nonneg.mpr hγβ.le)
      have hrpow_B : B ^ (β - α) ≤ arcMahlerMeasure (rudinShapiroP n) α β ^ (β - α) := by
        have hadd : B ^ (β - α) = B ^ (γ - α) * B ^ (β - γ) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1; ring
        rw [hadd, hmul_rpow]
        exact mul_le_mul h1r h2r (Real.rpow_nonneg hB_nn _)
          (Real.rpow_nonneg (arcMahlerMeasure_nonneg _ _ _) _)
      have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hB_nn _) hrpow_B
        (inv_nonneg.mpr (sub_nonneg.mpr hαβ.le))
      have hne0 : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
      rwa [← Real.rpow_mul hB_nn, mul_inv_cancel₀ hne0, Real.rpow_one,
        ← Real.rpow_mul (arcMahlerMeasure_nonneg _ _ _), mul_inv_cancel₀ hne0,
        Real.rpow_one] at hinv
  intro n α β h32 hlo hhi
  refine ⟨hp n α β h32 hlo hhi, ?_⟩
  rw [arcMahlerMeasure_rudinShapiroQ_eq_rudinShapiroP_shift]
  exact hp n (α + Real.pi) (β + Real.pi) h32 (by linarith) (by linarith)

/-- Intended-domain joint non-vacuity check for Theorem 2.3: for every `n ≥ 7`, the interval
`[0, 2π]` satisfies `32π / 2^n ≤ (log(2^n))^{3/2} / (2^n)^{1/2} ≤ 2π - 0 ≤ 2π`. -/
theorem exists_subarc_satisfying_theorem_2_3 {n : ℕ} (hn : 7 ≤ n) :
    ∃ α β : ℝ,
      32 * Real.pi / ((2 ^ n : ℕ) : ℝ) ≤
        (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ∧
      (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ β - α ∧
      β - α ≤ 2 * Real.pi := by
  refine ⟨0, 2 * Real.pi, ?_, ?_, by linarith⟩
  · set N : ℝ := ((2 ^ n : ℕ) : ℝ)
    set logN : ℝ := Real.log N
    have hN_pos : 0 < N := by positivity
    have hN128 : (128 : ℝ) ≤ N := by
      have h1 : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      dsimp [N]
      exact_mod_cast (by norm_num : 128 = 2 ^ 7).symm ▸ h1
    have hlogN_ge : 4.8 ≤ logN := by
      have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp [logN, N]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      nlinarith [Real.log_two_gt_d9]
    have h120 : (101 : ℝ) ^ 2 ≤ (Real.sqrt N * (logN * Real.sqrt logN)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt (by linarith)]
      have hlog3 : 110 ≤ logN ^ 3 := by
        calc (110 : ℝ) ≤ 4.8 ^ 3 := by norm_num
          _ ≤ logN ^ 3 := pow_le_pow_left₀ (by norm_num) hlogN_ge 3
      nlinarith
    have hmul_ge : 101 ≤ Real.sqrt N * (logN * Real.sqrt logN) := by
      have ha : 0 ≤ Real.sqrt N * (logN * Real.sqrt logN) :=
        mul_nonneg (Real.sqrt_nonneg N)
          (mul_nonneg (by linarith : 0 ≤ logN) (Real.sqrt_nonneg logN))
      exact (pow_le_pow_iff_left₀ (by norm_num) ha (by norm_num : 2 ≠ 0)).mp h120
    have h32 : 32 * Real.pi ≤ 101 := by linarith [Real.pi_lt_d2]
    have hdiv_ge : 32 * Real.pi / N ≤
        logN * Real.sqrt logN / Real.sqrt N := by
      rw [div_le_div_iff₀ hN_pos (Real.sqrt_pos.mpr hN_pos)]
      calc 32 * Real.pi * Real.sqrt N ≤ 101 * Real.sqrt N :=
            mul_le_mul_of_nonneg_right h32 (Real.sqrt_nonneg N)
        _ ≤ Real.sqrt N * (logN * Real.sqrt logN) * Real.sqrt N :=
            mul_le_mul_of_nonneg_right hmul_ge (Real.sqrt_nonneg N)
        _ = logN * Real.sqrt logN * (Real.sqrt N * Real.sqrt N) := by ring
        _ = logN * Real.sqrt logN * N := by rw [Real.mul_self_sqrt hN_pos.le]
    rwa [rpow_three_halves_eq_mul_sqrt (by linarith), ← Real.sqrt_eq_rpow]
  · calc (Real.log ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((2 ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
      _ ≤ Real.pi / 2 := log_pow_three_halves_div_sqrt_le_pi_div_two hn
      _ ≤ 2 * Real.pi - 0 := by linarith [Real.pi_pos]

end Theorem23

end Papers.arxiv_1406_2233
