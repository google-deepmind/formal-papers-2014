module

public import Papers.arxiv_1404_6600.Defs

import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Papers.arxiv_1404_6600.AzizRather
import Papers.arxiv_1404_6600.MinimumModulus

/-!
# Refined Polar Derivative Inequalities for Lacunary Polynomials with Restricted Zeros

This module proves the minimum-modulus derivative and polar-derivative lower bounds on the unit
circle, the Aziz–Shah lacunary derivative inequality, the main refined unit-circle polar derivative
inequality involving $A_\mu$ and $m = \min_{|z| = k} |P(z)|$ (independent of Laguerre's
root-containment theorem), the Dewan–Singh–Lal polar derivative bound, and an explicit cubic
lacunary witness demonstrating strict refinement.

## Main declarations

* `Papers.«arxiv-1404.6600».circleInfNorm_mul_natDegree_mul_pow_le_norm_eval_derivative`,
  `Papers.«arxiv-1404.6600».norm_eval_derivative_conjReverse_le_pow_mul_sub_circleInfNorm`,
  `Papers.«arxiv-1404.6600».norm_eval_polarDeriv_ge_mul_circleInfNorm`: exterior derivative lower
  bound $m n |z|^{n - 1} / k^n \le |P'(z)|$ for $|z| \ge k$, refined conjugate-reciprocal
  derivative bound $|(P^{*,n})'(z)| \le k^\mu |P'(z)| - m n / k^{n - \mu}$ on $|z| = 1$, and
  pointwise polar derivative bound $|\alpha| m n / k^n \le |D_\alpha P(z)|$ for
  $|\alpha| \ge k^\mu$.
* `Papers.«arxiv-1404.6600».natDegree_div_one_add_pow_mul_add_circleInfNorm_le_derivative`,
  `Papers.«arxiv-1404.6600».circleSupNorm_derivative_ge_aziz_shah`: pointwise and unit-circle
  supremum forms of the Aziz–Shah lacunary derivative inequality
  $\frac{n}{1 + k^\mu} (\max_{|z| = 1} |P(z)| + m / k^{n - \mu}) \le \max_{|z| = 1} |P'(z)|$.
* `Papers.«arxiv-1404.6600».norm_eval_polarDeriv_ge_refined_of_ne_monomial`,
  `Papers.«arxiv-1404.6600».circleSupNorm_polarDeriv_ge_of_ne_monomial`,
  `Papers.«arxiv-1404.6600».circleSupNorm_polarDeriv_ge`,
  `Papers.«arxiv-1404.6600».circleSupNorm_polarDeriv_ge_dewan`: refined pointwise and unit-circle
  supremum lower bounds for $D_\alpha P(z)$ when $|\alpha| \ge k^\mu$, together with the
  Dewan–Singh–Lal bound as a corollary.
* `Papers.«arxiv-1404.6600».theorem_t1_strict_refinement_witness`: explicit cubic lacunary
  polynomial $P(z) = 4 z^3 + z$ ($n = 3$, $\mu = 2$, $k = 3 / 4$, $\alpha = 1$) inhabiting all
  hypotheses with $A_2 = 17 / 32 < 9 / 16 = k^2$ and strictly positive refinement term over the
  Dewan–Singh–Lal bound.

## Source correspondence

* `main.tex` (`arXiv:1404.6600v1`):
  - Section 1 (Equation (1.3), Aziz–Shah lacunary derivative inequality):
    `Papers.«arxiv-1404.6600».natDegree_div_one_add_pow_mul_add_circleInfNorm_le_derivative`,
    `Papers.«arxiv-1404.6600».circleSupNorm_derivative_ge_aziz_shah`.
  - Section 1 (Equation (1.4), Dewan–Singh–Lal polar derivative inequality):
    `Papers.«arxiv-1404.6600».circleSupNorm_polarDeriv_ge_dewan`.
  - Section 1 & Section 3 (Theorem 1.1, Equations (1.5)–(1.6), Equations (3.1)–(3.7)):
    `Papers.«arxiv-1404.6600».norm_eval_polarDeriv_ge_refined_of_ne_monomial`,
    `Papers.«arxiv-1404.6600».circleSupNorm_polarDeriv_ge_of_ne_monomial`,
    `Papers.«arxiv-1404.6600».circleSupNorm_polarDeriv_ge`,
    `Papers.«arxiv-1404.6600».theorem_t1_strict_refinement_witness`.
  - Section 2 (Lemma 2.5, Equations (2.10), (2.12), (2.13)):
    `Papers.«arxiv-1404.6600».circleInfNorm_mul_natDegree_mul_pow_le_norm_eval_derivative`,
    `Papers.«arxiv-1404.6600».norm_eval_derivative_conjReverse_le_pow_mul_sub_circleInfNorm`,
    `Papers.«arxiv-1404.6600».norm_eval_polarDeriv_ge_mul_circleInfNorm`.

## Formalization notes

* In `arXiv:1404.6600v1`, Theorem 1.1 (Equation (1.5)) states the refined polar derivative bound in
  terms of $A_\mu$ (Equation (1.6)) for every polynomial
  $P(z) = a_n z^n + \sum_{j = \mu}^n a_{n - j} z^{n - j}$ ($1 \le \mu \le n$) of degree $n$
  having all its zeros in $|z| \le k \le 1$. On the monomial boundary $P(z) = a_n z^n$
  ($a_n \ne 0$), $m = \min_{|z| = k} |P(z)| = |a_n| k^n$ and $a_{n - \mu} = 0$, so the
  denominator $n (|a_n| - m / k^n) k^{\mu - 1} + \mu |a_{n - \mu}|$ of $A_\mu$ vanishes, while
  $\max_{|z| = 1} |P(z)| = |a_n| = m / k^n$ causes the two summands containing $A_\mu$ in
  Equation (1.5) to cancel algebraically (`Papers.«arxiv-1404.6600».circleSupNorm_polarDeriv_ge`).
  For non-monomials $P(z) \ne a_n z^n$,
  `Papers.«arxiv-1404.6600».norm_eval_polarDeriv_ge_refined_of_ne_monomial` and
  `Papers.«arxiv-1404.6600».circleSupNorm_polarDeriv_ge_of_ne_monomial` certify strict positivity of
  the denominator of $A_\mu$ alongside the inequality.
* In Section 3 of `arXiv:1404.6600v1`, the final unnumbered display at the end of the proof of
  Theorem 1.1 (line 268 of `main.tex`) has a typographical minus sign before
  $\frac{n(|\alpha| + 1)}{k^{n - \mu}(1 + k^\mu)} m$, whereas the preceding display (line 264)
  and Theorem 1.1 (Equation (1.5)) itself have a plus sign; rearranging line 264 yields the plus
  sign in Equation (1.5).
-/

public section

open scoped Polynomial

open Polynomial

namespace Papers.arxiv_1404_6600

private lemma exists_norm_eq_and_norm_sub_mul_eq {W B : ℂ} (hB_pos : 0 < ‖B‖) (hBW : ‖B‖ ≤ ‖W‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ w : ℂ, ‖w‖ = r ∧ ‖W - w * B‖ = ‖W‖ - r * ‖B‖ := by
  have hW_pos : 0 < ‖W‖ := hB_pos.trans_le hBW
  have hB_ne : B ≠ 0 := norm_ne_zero_iff.mp hB_pos.ne'
  have hWn_ne : (‖W‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW_pos.ne'
  let w : ℂ := (r : ℂ) * (W / (‖W‖ : ℂ)) * ((‖B‖ : ℂ) / B)
  refine ⟨w, ?_, ?_⟩
  · dsimp [w]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr0, norm_div, Complex.norm_of_nonneg hW_pos.le,
      div_self hW_pos.ne', mul_one, norm_div, Complex.norm_of_nonneg hB_pos.le, div_self hB_pos.ne',
      mul_one]
  · have hmul : w * B = ((r * ‖B‖ / ‖W‖ : ℝ) : ℂ) * W := by
      dsimp [w]
      push_cast
      field_simp [hB_ne, hWn_ne]
    have hsub : W - w * B = ((1 - r * ‖B‖ / ‖W‖ : ℝ) : ℂ) * W := by
      rw [hmul]
      push_cast
      ring
    have hle1 : r * ‖B‖ / ‖W‖ ≤ 1 :=
      (div_le_one hW_pos).mpr ((mul_le_of_le_one_left hB_pos.le hr1).trans hBW)
    rw [hsub, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hle1)]
    field_simp [hW_pos.ne']

private lemma add_le_of_forall_Ioo_mul_le {A B C : ℝ}
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, A + r * B ≤ C) :
    A + B ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hB1 : 0 < |B| + 1 := by positivity
  let δ : ℝ := min (1 / 2) (ε / (|B| + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hB1)
  have hr_mem : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left (1 / 2) (ε / (|B| + 1))], by linarith⟩
  have hle := h (1 - δ) hr_mem
  have hδ_abs : δ * |B| ≤ ε := by
    calc
      δ * |B| ≤ δ * (|B| + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ ≤ (ε / (|B| + 1)) * (|B| + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) hB1.le
      _ = ε := div_mul_cancel₀ ε hB1.ne'
  have hδB : δ * B ≤ δ * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hδ_pos.le
  linarith

private lemma coeff_sub_C_mul_X_pow_of_pos {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (p : ℂ[X])
    (c : ℂ) :
    (p - C c * X ^ n).coeff (n - j) = p.coeff (n - j) := by
  rw [coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero, sub_zero]

/-! ### Minimum-Modulus Polar Derivative Lower Bound -/

section MinimumModulusPolarDeriv

/-- Exterior derivative lower bound in terms of the circle minimum modulus: if `p : ℂ[X]` has
degree `p.natDegree = n ≥ 1` and all complex roots in `‖r‖ ≤ k` (`k > 0`), then
`circleInfNorm k p * (n : ℝ) * ‖z‖ ^ (n - 1) / k ^ n ≤ ‖p.derivative.eval z‖` whenever `k ≤ ‖z‖`. -/
theorem circleInfNorm_mul_natDegree_mul_pow_le_norm_eval_derivative {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 < k)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {z : ℂ} (hz : k ≤ ‖z‖) :
    circleInfNorm k p * (n : ℝ) * ‖z‖ ^ (n - 1) / k ^ n ≤ ‖p.derivative.eval z‖ := by
  let m : ℝ := circleInfNorm k p
  rcases eq_or_lt_of_le (circleInfNorm_nonneg k p) with hm0 | hm_pos
  · change m * (n : ℝ) * ‖z‖ ^ (n - 1) / k ^ n ≤ ‖p.derivative.eval z‖
    rw [show m = 0 from hm0.symm, zero_mul, zero_mul, zero_div]
    exact norm_nonneg _
  · by_contra! hlt
    have hz_pos : 0 < ‖z‖ := hk0.trans_le hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let w : ℂ := (k : ℂ) ^ n * p.derivative.eval z / ((m : ℂ) * (n : ℂ) * z ^ (n - 1))
    have hw_lt1 : ‖w‖ < 1 := by
      dsimp [w]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hk0.le, norm_mul, norm_mul,
        Complex.norm_of_nonneg hm_pos.le, Complex.norm_natCast, norm_pow,
        div_lt_one (mul_pos (mul_pos hm_pos hn_pos) (pow_pos hz_pos (n - 1)))]
      exact (lt_div_iff₀' (pow_pos hk0 n)).mp hlt
    obtain ⟨hF_deg, hF_roots⟩ :=
      natDegree_and_rootSet_sub_circleInfNorm_mul_X_pow hp_deg hn hk0 hroots hm_pos hw_lt1
    let F : ℂ[X] := p - C ((m : ℂ) * w / (k : ℂ) ^ n) * X ^ n
    have hFz : F.derivative.eval z = 0 := by
      simp only [F, derivative_sub, derivative_mul, derivative_C, zero_mul, derivative_X_pow,
        zero_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      dsimp [w]
      have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkn_ne : (k : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hk0.ne')
      have hzn_ne : z ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hz_ne
      field_simp [hm_ne, hn_ne, hkn_ne, hzn_ne]
      ring
    have hF_deg_pos : 0 < F.degree := natDegree_pos_iff_degree_pos.mp (hF_deg ▸ hn)
    have hF'_ne : F.derivative ≠ 0 := derivative_ne_zero.mpr (hF_deg.trans_ne (by omega))
    have hz_mem : z ∈ F.derivative.rootSet ℂ :=
      (mem_rootSet_of_ne hF'_ne).mpr (by simpa using hFz)
    have hsub_ball : F.rootSet ℂ ⊆ Metric.ball (0 : ℂ) k := fun r hr ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hF_roots r hr
    have hz_ball : z ∈ Metric.ball (0 : ℂ) k :=
      (convex_ball (0 : ℂ) k).convexHull_subset_iff.mpr hsub_ball
        (rootSet_derivative_subset_convexHull_rootSet hF_deg_pos hz_mem)
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    exact hz_ball.not_ge hz

/-- Minimum-modulus refinement of the unit-circle conjugate-reciprocal derivative inequality for
lacunary polynomials: if `p : ℂ[X]` has degree `p.natDegree = n` (`1 ≤ μ ≤ n`),
`p.coeff (n - j) = 0` for `1 ≤ j < μ`, and all complex roots in `‖r‖ ≤ k` (`0 < k ≤ 1`), then on
`‖z‖ = 1`,
`‖(p.conjReverse n).derivative.eval z‖ ≤
  k ^ μ * ‖p.derivative.eval z‖ - circleInfNorm k p * (n : ℝ) / k ^ (n - μ)`. -/
theorem norm_eval_derivative_conjReverse_le_pow_mul_sub_circleInfNorm {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p.conjReverse n).derivative.eval z‖ ≤
      k ^ μ * ‖p.derivative.eval z‖ - circleInfNorm k p * (n : ℝ) / k ^ (n - μ) := by
  let m : ℝ := circleInfNorm k p
  rcases eq_or_lt_of_le (circleInfNorm_nonneg k p) with hm0 | hm_pos
  · change ‖(p.conjReverse n).derivative.eval z‖ ≤
      k ^ μ * ‖p.derivative.eval z‖ - m * (n : ℝ) / k ^ (n - μ)
    rw [show m = 0 from hm0.symm, zero_mul, zero_div, sub_zero]
    exact norm_eval_derivative_conjReverse_le_pow_mul hp_deg hμ1 hμn hlac hk0 hk1 hroots hz
  · have hn : 1 ≤ n := hμ1.trans hμn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hkn_pos : 0 < k ^ n := pow_pos hk0 n
    have hp'_lb := circleInfNorm_mul_natDegree_mul_pow_le_norm_eval_derivative hp_deg hn hk0
      hroots (hz.symm ▸ hk1)
    rw [hz, one_pow, mul_one] at hp'_lb
    let W : ℂ := p.derivative.eval z
    let B : ℂ := ((m : ℂ) / (k : ℂ) ^ n) * (n : ℂ) * z ^ (n - 1)
    have hB_norm : ‖B‖ = m * (n : ℝ) / k ^ n := by
      dsimp [B]
      rw [norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg hm_pos.le, norm_pow,
        Complex.norm_of_nonneg hk0.le, Complex.norm_natCast, norm_pow, hz, one_pow, mul_one,
        div_mul_eq_mul_div]
    have hB_pos : 0 < ‖B‖ := hB_norm ▸ div_pos (mul_pos hm_pos hn_pos) hkn_pos
    have hBW : ‖B‖ ≤ ‖W‖ := hB_norm ▸ hp'_lb
    rw [le_sub_iff_add_le]
    refine add_le_of_forall_Ioo_mul_le fun r hr ↦ ?_
    obtain ⟨w, hw_norm, hw_align⟩ :=
      exists_norm_eq_and_norm_sub_mul_eq hB_pos hBW hr.1.le hr.2.le
    have hw_lt1 : ‖w‖ < 1 := hw_norm ▸ hr.2
    obtain ⟨hF_deg, hF_roots⟩ :=
      natDegree_and_rootSet_sub_circleInfNorm_mul_X_pow hp_deg hn hk0 hroots hm_pos hw_lt1
    let c : ℂ := (m : ℂ) * w / (k : ℂ) ^ n
    let F : ℂ[X] := p - C c * X ^ n
    have hF_lac : ∀ j, 1 ≤ j → j < μ → F.coeff (n - j) = 0 := fun j hj1 hjμ ↦ by
      rw [coeff_sub_C_mul_X_pow_of_pos hn hj1, hlac j hj1 hjμ]
    have hF_aziz := norm_eval_derivative_conjReverse_le_pow_mul hF_deg hμ1 hμn hF_lac hk0 hk1
      (fun ζ hζ ↦ (hF_roots ζ hζ).le) hz
    have hF_cr : (F.conjReverse n).derivative = (p.conjReverse n).derivative := by
      dsimp [F]
      rw [C_mul_X_pow_eq_monomial, conjReverse_sub, conjReverse_monomial le_rfl, Nat.sub_self,
        monomial_zero_left, derivative_sub, derivative_C, sub_zero]
    have hF_deriv : ‖F.derivative.eval z‖ = ‖W‖ - r * (m * (n : ℝ) / k ^ n) := by
      have heq : F.derivative.eval z = W - w * B := by
        simp only [F, W, B, c, derivative_sub, derivative_mul, derivative_C, zero_mul,
          derivative_X_pow, zero_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        ring
      rw [heq, hw_align, hB_norm]
    rw [hF_cr, hF_deriv] at hF_aziz
    have hk_pow : k ^ n = k ^ (n - μ) * k ^ μ := by rw [← pow_add, Nat.sub_add_cancel hμn]
    have hscale : k ^ μ * (m * (n : ℝ) / k ^ n) = m * (n : ℝ) / k ^ (n - μ) := by
      rw [hk_pow]
      field_simp [pow_ne_zero (n - μ) hk0.ne', pow_ne_zero μ hk0.ne']
    rw [mul_sub, mul_left_comm (k ^ μ) r, hscale] at hF_aziz
    dsimp [W, m] at hF_aziz
    linarith

/-- Pointwise unit-circle polar derivative lower bound in terms of the circle minimum modulus: if
`p : ℂ[X]` has degree `p.natDegree = n` (`1 ≤ μ ≤ n`), `p.coeff (n - j) = 0` for `1 ≤ j < μ`, all
complex roots in `‖r‖ ≤ k` (`0 < k ≤ 1`), and `k ^ μ ≤ ‖α‖`, then on `‖z‖ = 1`,
`‖α‖ * circleInfNorm k p * (n : ℝ) / k ^ n ≤ ‖(polarDeriv n α p).eval z‖`. -/
theorem norm_eval_polarDeriv_ge_mul_circleInfNorm {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {α : ℂ} (hα : k ^ μ ≤ ‖α‖) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖α‖ * circleInfNorm k p * (n : ℝ) / k ^ n ≤ ‖(polarDeriv n α p).eval z‖ := by
  have hn : 1 ≤ n := hμ1.trans hμn
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  have hpolar := norm_mul_derivative_sub_conjReverse_le_polarDeriv hdeg α hz
  have hcr := norm_eval_derivative_conjReverse_le_pow_mul_sub_circleInfNorm hp_deg hμ1 hμn hlac
    hk0 hk1 hroots hz
  have hp' := circleInfNorm_mul_natDegree_mul_pow_le_norm_eval_derivative hp_deg hn hk0 hroots
    (hz.symm ▸ hk1)
  rw [hz, one_pow, mul_one] at hp'
  have hmul : (‖α‖ - k ^ μ) * (circleInfNorm k p * (n : ℝ) / k ^ n) ≤
      (‖α‖ - k ^ μ) * ‖p.derivative.eval z‖ :=
    mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hα)
  have hk_pow : k ^ n = k ^ (n - μ) * k ^ μ := by rw [← pow_add, Nat.sub_add_cancel hμn]
  have hscale : circleInfNorm k p * (n : ℝ) / k ^ (n - μ) =
      k ^ μ * (circleInfNorm k p * (n : ℝ) / k ^ n) := by
    rw [hk_pow]
    field_simp [pow_ne_zero (n - μ) hk0.ne', pow_ne_zero μ hk0.ne']
  have hid : (‖α‖ - k ^ μ) * (circleInfNorm k p * (n : ℝ) / k ^ n) +
      k ^ μ * (circleInfNorm k p * (n : ℝ) / k ^ n) =
      ‖α‖ * circleInfNorm k p * (n : ℝ) / k ^ n := by ring
  linarith

end MinimumModulusPolarDeriv

/-! ### Aziz–Shah Lacunary Derivative Inequality -/

section AzizShahInequality

/-- Pointwise Aziz–Shah unit-circle derivative inequality for lacunary polynomials: if `p : ℂ[X]`
has degree `p.natDegree = n` (`1 ≤ μ ≤ n`), `p.coeff (n - j) = 0` for `1 ≤ j < μ`, and all complex
roots in `‖r‖ ≤ k` (`0 < k ≤ 1`), then on `‖z‖ = 1`,
`((n : ℝ) / (1 + k ^ μ)) * (‖p.eval z‖ + circleInfNorm k p / k ^ (n - μ)) ≤ ‖p.derivative.eval z‖`.
-/
theorem natDegree_div_one_add_pow_mul_add_circleInfNorm_le_derivative {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ((n : ℝ) / (1 + k ^ μ)) * (‖p.eval z‖ + circleInfNorm k p / k ^ (n - μ)) ≤
      ‖p.derivative.eval z‖ := by
  have hdeg : ∀ j > n, p.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hj)
  have hsum := natDegree_mul_norm_eval_le_add_conjReverse hdeg hz
  have hcr := norm_eval_derivative_conjReverse_le_pow_mul_sub_circleInfNorm hp_deg hμ1 hμn hlac
    hk0 hk1 hroots hz
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hid : (n : ℝ) * (‖p.eval z‖ + circleInfNorm k p / k ^ (n - μ)) =
      (n : ℝ) * ‖p.eval z‖ + circleInfNorm k p * (n : ℝ) / k ^ (n - μ) := by ring
  linarith

/-- **Aziz–Shah Lacunary Derivative Inequality**: if `p : ℂ[X]` has degree `p.natDegree = n`
(`1 ≤ μ ≤ n`), vanishing intermediate coefficients `p.coeff (n - j) = 0` for `1 ≤ j < μ`, and all
complex roots in `‖r‖ ≤ k` (`0 < k ≤ 1`), then
`((n : ℝ) / (1 + k ^ μ)) * (p.circleSupNorm + circleInfNorm k p / k ^ (n - μ)) ≤
  p.derivative.circleSupNorm`. -/
theorem circleSupNorm_derivative_ge_aziz_shah {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    ((n : ℝ) / (1 + k ^ μ)) * (p.circleSupNorm + circleInfNorm k p / k ^ (n - μ)) ≤
      p.derivative.circleSupNorm := by
  obtain ⟨z, hz, heq⟩ := p.exists_norm_eq_one_norm_eval_eq_circleSupNorm
  rw [← heq]
  exact (natDegree_div_one_add_pow_mul_add_circleInfNorm_le_derivative hp_deg hμ1 hμn hlac hk0 hk1
    hroots hz).trans (norm_eval_le_circleSupNorm_of_norm_eq_one hz)

end AzizShahInequality

/-! ### Main Refined Polar Derivative Inequality and Dewan–Singh–Lal Bound -/

section MainPolarDerivInequality

/-- Pointwise refined unit-circle lower bound for the polar derivative of a non-monomial lacunary
polynomial: if `p : ℂ[X]` (`p ≠ C (p.coeff n) * X ^ n`) has degree `p.natDegree = n` (`1 ≤ μ ≤ n`),
`p.coeff (n - j) = 0` for `1 ≤ j < μ`, all complex roots in `‖r‖ ≤ k` (`0 < k ≤ 1`), and
`k ^ μ ≤ ‖α‖`, then the denominator of `polarRefinementRatio n μ k p` is strictly positive and on
`‖z‖ = 1`,
`(n : ℝ) * ((‖α‖ - polarRefinementRatio n μ k p) / (1 + k ^ μ)) * ‖p.eval z‖ +
  (circleInfNorm k p * (n : ℝ) / k ^ n) *
    ((‖α‖ * k ^ μ + polarRefinementRatio n μ k p) / (1 + k ^ μ)) ≤
  ‖(polarDeriv n α p).eval z‖`. -/
theorem norm_eval_polarDeriv_ge_refined_of_ne_monomial {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) (hp_mon : p ≠ C (p.coeff n) * X ^ n)
    {α : ℂ} (hα : k ^ μ ≤ ‖α‖) {z : ℂ} (hz : ‖z‖ = 1) :
    0 < (n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ (μ - 1) +
        (μ : ℝ) * ‖p.coeff (n - μ)‖ ∧
      (n : ℝ) * ((‖α‖ - polarRefinementRatio n μ k p) / (1 + k ^ μ)) * ‖p.eval z‖ +
        (circleInfNorm k p * (n : ℝ) / k ^ n) *
          ((‖α‖ * k ^ μ + polarRefinementRatio n μ k p) / (1 + k ^ μ)) ≤
        ‖(polarDeriv n α p).eval z‖ := by
  obtain ⟨hden_pos, hA_le_k⟩ :=
    polarRefinementRatio_le_pow_of_ne_monomial hp_deg hμ1 hμn hlac hk0 hk1 hroots hp_mon
  have hA_le_α : polarRefinementRatio n μ k p ≤ ‖α‖ := hA_le_k.trans hα
  refine ⟨hden_pos, ?_⟩
  let m : ℝ := circleInfNorm k p
  rcases eq_or_lt_of_le (circleInfNorm_nonneg k p) with hm0 | hm_pos
  · have hA_eq : polarRefinementRatio n μ k p = azizRatherRatio n μ k p := by
      rw [polarRefinementRatio_def, ← hm0, zero_div, sub_zero, ← azizRatherRatio_def]
    rw [← hm0, zero_mul, zero_div, zero_mul, add_zero, hA_eq]
    exact norm_eval_polarDeriv_ge_of_azizRatherRatio_le hp_deg hμ1 hμn hlac hk0 hk1 hroots
      (hA_eq ▸ hA_le_α) hz
  · have hn : 1 ≤ n := hμ1.trans hμn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hkn_pos : 0 < k ^ n := pow_pos hk0 n
    have hα_pos : 0 < ‖α‖ := (pow_pos hk0 μ).trans_le hα
    let W : ℂ := (polarDeriv n α p).eval z
    let B : ℂ := (n : ℂ) * α * ((m : ℂ) / (k : ℂ) ^ n) * z ^ (n - 1)
    have hB_norm : ‖B‖ = ‖α‖ * m * (n : ℝ) / k ^ n := by
      dsimp [B]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_div,
        Complex.norm_of_nonneg hm_pos.le, norm_pow, Complex.norm_of_nonneg hk0.le, norm_pow, hz,
        one_pow, mul_one]
      ring
    have hB_pos : 0 < ‖B‖ :=
      hB_norm ▸ div_pos (mul_pos (mul_pos hα_pos hm_pos) hn_pos) hkn_pos
    have hBW : ‖B‖ ≤ ‖W‖ :=
      hB_norm ▸ norm_eval_polarDeriv_ge_mul_circleInfNorm hp_deg hμ1 hμn hlac hk0 hk1 hroots hα hz
    refine add_le_of_forall_Ioo_mul_le fun r hr ↦ ?_
    obtain ⟨w, hw_norm, hw_align⟩ :=
      exists_norm_eq_and_norm_sub_mul_eq hB_pos hBW hr.1.le hr.2.le
    have hw_lt1 : ‖w‖ < 1 := hw_norm ▸ hr.2
    obtain ⟨hF_deg, hF_roots⟩ :=
      natDegree_and_rootSet_sub_circleInfNorm_mul_X_pow hp_deg hn hk0 hroots hm_pos hw_lt1
    let c : ℂ := (m : ℂ) * w / (k : ℂ) ^ n
    let F : ℂ[X] := p - C c * X ^ n
    have hc_norm : ‖c‖ = r * (m / k ^ n) := by
      dsimp [c]
      rw [norm_div, norm_mul, Complex.norm_of_nonneg hm_pos.le, hw_norm, norm_pow,
        Complex.norm_of_nonneg hk0.le]
      ring
    have hF_lac : ∀ j, 1 ≤ j → j < μ → F.coeff (n - j) = 0 := fun j hj1 hjμ ↦ by
      rw [coeff_sub_C_mul_X_pow_of_pos hn hj1, hlac j hj1 hjμ]
    have hF_sub_coeff : F.coeff (n - μ) = p.coeff (n - μ) :=
      coeff_sub_C_mul_X_pow_of_pos hn hμ1 p c
    have hF_top_ge : ‖p.coeff n‖ - m / k ^ n ≤ ‖F.coeff n‖ := by
      have hFn : F.coeff n = p.coeff n - c := by
        simp [F, coeff_X_pow]
      have htri : ‖p.coeff n‖ - ‖c‖ ≤ ‖F.coeff n‖ := by
        rw [hFn]
        have hadd := norm_add_le (p.coeff n - c) c
        rw [sub_add_cancel] at hadd
        linarith
      have hc_le : ‖c‖ ≤ m / k ^ n := by
        rw [hc_norm]
        exact mul_le_of_le_one_left (div_nonneg hm_pos.le hkn_pos.le) hr.2.le
      linarith
    have hF_ratio_le : azizRatherRatio n μ k F ≤ polarRefinementRatio n μ k p := by
      rw [azizRatherRatio_def, hF_sub_coeff, polarRefinementRatio_def]
      refine antitoneOn_lacunaryScaleFn hμ1 hk0.le hk1 (norm_nonneg (p.coeff (n - μ))) ?_ ?_
        hF_top_ge
      · exact hden_pos
      · have hle_term :
            (n : ℝ) * (‖p.coeff n‖ - m / k ^ n) * k ^ (μ - 1) ≤
              (n : ℝ) * ‖F.coeff n‖ * k ^ (μ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF_top_ge hn_pos.le)
            (pow_nonneg hk0.le (μ - 1))
        exact hden_pos.trans_le (add_le_add_left hle_term _)
    have hF_polar := norm_eval_polarDeriv_ge_of_azizRatherRatio_le hF_deg hμ1 hμn hF_lac hk0 hk1
      (fun ζ hζ ↦ (hF_roots ζ hζ).le) (hF_ratio_le.trans hA_le_α) hz
    have hF_eval_lb : ‖p.eval z‖ - r * (m / k ^ n) ≤ ‖F.eval z‖ := by
      have hFe : p.eval z = F.eval z + c * z ^ n := by
        simp [F]
      have htri := norm_add_le (F.eval z) (c * z ^ n)
      rw [← hFe, norm_mul, norm_pow, hz, one_pow, mul_one, hc_norm] at htri
      linarith
    have hPD_F : ‖(polarDeriv n α F).eval z‖ = ‖W‖ - r * (‖α‖ * m * (n : ℝ) / k ^ n) := by
      have heq : (polarDeriv n α F).eval z = W - w * B := by
        have hlin : polarDeriv n α F = polarDeriv n α p - polarDeriv n α (C c * X ^ n) :=
          map_sub (polarDeriv n α) p (C c * X ^ n)
        rw [hlin, C_mul_X_pow_eq_monomial, polarDeriv_monomial_self,
          ite_eq_right (by omega), eval_sub, eval_monomial]
        dsimp [W, B, c]
        ring
      rw [heq, hw_align, hB_norm]
    let A : ℝ := polarRefinementRatio n μ k p
    have hcoef_nn : 0 ≤ (n : ℝ) * ((‖α‖ - A) / (1 + k ^ μ)) :=
      mul_nonneg hn_pos.le (div_nonneg (sub_nonneg.mpr hA_le_α) (by positivity))
    have hstep1 : (n : ℝ) * ((‖α‖ - A) / (1 + k ^ μ)) * ‖F.eval z‖ ≤
        (n : ℝ) * ((‖α‖ - azizRatherRatio n μ k F) / (1 + k ^ μ)) * ‖F.eval z‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
      exact div_le_div_of_nonneg_right (sub_le_sub_left hF_ratio_le ‖α‖) (by positivity)
    have hstep2 : (n : ℝ) * ((‖α‖ - A) / (1 + k ^ μ)) * (‖p.eval z‖ - r * (m / k ^ n)) ≤
        (n : ℝ) * ((‖α‖ - A) / (1 + k ^ μ)) * ‖F.eval z‖ :=
      mul_le_mul_of_nonneg_left hF_eval_lb hcoef_nn
    have hcomb : (n : ℝ) * ((‖α‖ - A) / (1 + k ^ μ)) * (‖p.eval z‖ - r * (m / k ^ n)) ≤
        ‖W‖ - r * (‖α‖ * m * (n : ℝ) / k ^ n) :=
      (hstep2.trans hstep1).trans (hPD_F ▸ hF_polar)
    have h1k_ne : (1 + k ^ μ : ℝ) ≠ 0 := (by positivity : 0 < 1 + k ^ μ).ne'
    have hrearr :
        (n : ℝ) * ((‖α‖ - A) / (1 + k ^ μ)) * ‖p.eval z‖ +
          r * ((m * (n : ℝ) / k ^ n) * ((‖α‖ * k ^ μ + A) / (1 + k ^ μ))) =
        (n : ℝ) * ((‖α‖ - A) / (1 + k ^ μ)) * (‖p.eval z‖ - r * (m / k ^ n)) +
          r * (‖α‖ * m * (n : ℝ) / k ^ n) := by
      field_simp [hkn_pos.ne', h1k_ne]
      ring
    linarith [hcomb, hrearr]

private lemma polarDeriv_bound_split_eq {n μ : ℕ} (hμn : μ ≤ n) {k : ℝ} (hk0 : 0 < k)
    (α_norm A M m : ℝ) :
    (n : ℝ) * (α_norm - k ^ μ) / (1 + k ^ μ) * M +
      (n : ℝ) * (α_norm + 1) / (k ^ (n - μ) * (1 + k ^ μ)) * m +
      (n : ℝ) * ((k ^ μ - A) / (1 + k ^ μ)) * M +
      (n : ℝ) * (A - k ^ μ) / (k ^ n * (1 + k ^ μ)) * m =
    (n : ℝ) * ((α_norm - A) / (1 + k ^ μ)) * M +
      (m * (n : ℝ) / k ^ n) * ((α_norm * k ^ μ + A) / (1 + k ^ μ)) := by
  have hk_pow : k ^ n = k ^ (n - μ) * k ^ μ := by rw [← pow_add, Nat.sub_add_cancel hμn]
  have h1k_ne : (1 + k ^ μ : ℝ) ≠ 0 := (by positivity : 0 < 1 + k ^ μ).ne'
  rw [hk_pow]
  field_simp [pow_ne_zero (n - μ) hk0.ne', pow_ne_zero μ hk0.ne', h1k_ne]
  ring

/-- Unit-circle supremum polar derivative lower bound for non-monomial lacunary polynomials: if
`p : ℂ[X]` (`p ≠ C (p.coeff n) * X ^ n`) has degree `p.natDegree = n` (`1 ≤ μ ≤ n`),
`p.coeff (n - j) = 0` for `1 ≤ j < μ`, all complex roots in `‖r‖ ≤ k` (`0 < k ≤ 1`), and
`k ^ μ ≤ ‖α‖`, then the denominator of `polarRefinementRatio n μ k p` is strictly positive and
`(polarDeriv n α p).circleSupNorm` satisfies the refined bound over the Dewan–Singh–Lal estimate. -/
theorem circleSupNorm_polarDeriv_ge_of_ne_monomial {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) (hp_mon : p ≠ C (p.coeff n) * X ^ n)
    {α : ℂ} (hα : k ^ μ ≤ ‖α‖) :
    0 < (n : ℝ) * (‖p.coeff n‖ - circleInfNorm k p / k ^ n) * k ^ (μ - 1) +
        (μ : ℝ) * ‖p.coeff (n - μ)‖ ∧
      (n : ℝ) * (‖α‖ - k ^ μ) / (1 + k ^ μ) * p.circleSupNorm +
        (n : ℝ) * (‖α‖ + 1) / (k ^ (n - μ) * (1 + k ^ μ)) * circleInfNorm k p +
        (n : ℝ) * ((k ^ μ - polarRefinementRatio n μ k p) / (1 + k ^ μ)) * p.circleSupNorm +
        (n : ℝ) * (polarRefinementRatio n μ k p - k ^ μ) / (k ^ n * (1 + k ^ μ)) *
          circleInfNorm k p ≤
        (polarDeriv n α p).circleSupNorm := by
  obtain ⟨z, hz, heq⟩ := p.exists_norm_eq_one_norm_eval_eq_circleSupNorm
  obtain ⟨hden, hpt⟩ := norm_eval_polarDeriv_ge_refined_of_ne_monomial hp_deg hμ1 hμn hlac hk0 hk1
    hroots hp_mon hα hz
  refine ⟨hden, ?_⟩
  rw [polarDeriv_bound_split_eq hμn hk0, ← heq]
  exact hpt.trans (norm_eval_le_circleSupNorm_of_norm_eq_one hz)

/-- **Refined Polar Derivative Inequality for Lacunary Polynomials**: if `p : ℂ[X]` has degree
`p.natDegree = n` (`1 ≤ μ ≤ n`), vanishing intermediate coefficients `p.coeff (n - j) = 0` for
`1 ≤ j < μ`, all complex roots in `‖r‖ ≤ k` (`0 < k ≤ 1`), and `k ^ μ ≤ ‖α‖`, then
`(n : ℝ) * (‖α‖ - k ^ μ) / (1 + k ^ μ) * p.circleSupNorm +
  (n : ℝ) * (‖α‖ + 1) / (k ^ (n - μ) * (1 + k ^ μ)) * circleInfNorm k p +
  (n : ℝ) * ((k ^ μ - polarRefinementRatio n μ k p) / (1 + k ^ μ)) * p.circleSupNorm +
  (n : ℝ) * (polarRefinementRatio n μ k p - k ^ μ) / (k ^ n * (1 + k ^ μ)) *
    circleInfNorm k p ≤
  (polarDeriv n α p).circleSupNorm`. -/
theorem circleSupNorm_polarDeriv_ge {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {α : ℂ} (hα : k ^ μ ≤ ‖α‖) :
    (n : ℝ) * (‖α‖ - k ^ μ) / (1 + k ^ μ) * p.circleSupNorm +
      (n : ℝ) * (‖α‖ + 1) / (k ^ (n - μ) * (1 + k ^ μ)) * circleInfNorm k p +
      (n : ℝ) * ((k ^ μ - polarRefinementRatio n μ k p) / (1 + k ^ μ)) * p.circleSupNorm +
      (n : ℝ) * (polarRefinementRatio n μ k p - k ^ μ) / (k ^ n * (1 + k ^ μ)) *
        circleInfNorm k p ≤
      (polarDeriv n α p).circleSupNorm := by
  by_cases hp_mon : p = C (p.coeff n) * X ^ n
  · have hn : 1 ≤ n := hμ1.trans hμn
    let A : ℝ := polarRefinementRatio n μ k p
    change (n : ℝ) * (‖α‖ - k ^ μ) / (1 + k ^ μ) * p.circleSupNorm +
      (n : ℝ) * (‖α‖ + 1) / (k ^ (n - μ) * (1 + k ^ μ)) * circleInfNorm k p +
      (n : ℝ) * ((k ^ μ - A) / (1 + k ^ μ)) * p.circleSupNorm +
      (n : ℝ) * (A - k ^ μ) / (k ^ n * (1 + k ^ μ)) * circleInfNorm k p ≤
      (polarDeriv n α p).circleSupNorm
    have hSup : p.circleSupNorm = ‖p.coeff n‖ := by
      conv_lhs => rw [hp_mon]
      rw [circleSupNorm_C_mul, circleSupNorm_X_pow, mul_one]
    have hInf : circleInfNorm k p = ‖p.coeff n‖ * k ^ n := by
      conv_lhs => rw [hp_mon]
      exact circleInfNorm_C_mul_X_pow hk0.le (p.coeff n) n
    have hPD : (polarDeriv n α p).circleSupNorm = (n : ℝ) * ‖α‖ * ‖p.coeff n‖ := by
      conv_lhs => rw [hp_mon]
      rw [C_mul_X_pow_eq_monomial, polarDeriv_monomial_self, ite_eq_right (by omega),
        circleSupNorm_monomial, norm_mul, norm_mul, Complex.norm_natCast]
    rw [hSup, hInf, hPD]
    have hk_pow : k ^ n = k ^ (n - μ) * k ^ μ := by rw [← pow_add, Nat.sub_add_cancel hμn]
    have h1k_ne : (1 + k ^ μ : ℝ) ≠ 0 := (by positivity : 0 < 1 + k ^ μ).ne'
    refine le_of_eq ?_
    rw [hk_pow]
    field_simp [pow_ne_zero (n - μ) hk0.ne', pow_ne_zero μ hk0.ne', h1k_ne]
    ring
  · exact (circleSupNorm_polarDeriv_ge_of_ne_monomial hp_deg hμ1 hμn hlac hk0 hk1 hroots hp_mon
      hα).2

/-- **Dewan–Singh–Lal Polar Derivative Inequality**: if `p : ℂ[X]` has degree `p.natDegree = n`
(`1 ≤ μ ≤ n`), `p.coeff (n - j) = 0` for `1 ≤ j < μ`, all complex roots in `‖r‖ ≤ k` (`0 < k ≤ 1`),
and `k ^ μ ≤ ‖α‖`, then
`(n : ℝ) * (‖α‖ - k ^ μ) / (1 + k ^ μ) * p.circleSupNorm +
  (n : ℝ) * (‖α‖ + 1) / (k ^ (n - μ) * (1 + k ^ μ)) * circleInfNorm k p ≤
  (polarDeriv n α p).circleSupNorm`. -/
theorem circleSupNorm_polarDeriv_ge_dewan {n μ : ℕ} {p : ℂ[X]}
    (hp_deg : p.natDegree = n) (hμ1 : 1 ≤ μ) (hμn : μ ≤ n)
    (hlac : ∀ j, 1 ≤ j → j < μ → p.coeff (n - j) = 0) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hroots : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {α : ℂ} (hα : k ^ μ ≤ ‖α‖) :
    (n : ℝ) * (‖α‖ - k ^ μ) / (1 + k ^ μ) * p.circleSupNorm +
      (n : ℝ) * (‖α‖ + 1) / (k ^ (n - μ) * (1 + k ^ μ)) * circleInfNorm k p ≤
      (polarDeriv n α p).circleSupNorm := by
  have hmain := circleSupNorm_polarDeriv_ge hp_deg hμ1 hμn hlac hk0 hk1 hroots hα
  let A : ℝ := polarRefinementRatio n μ k p
  have hextra_nn :
      0 ≤ (n : ℝ) * ((k ^ μ - A) / (1 + k ^ μ)) * p.circleSupNorm +
        (n : ℝ) * (A - k ^ μ) / (k ^ n * (1 + k ^ μ)) * circleInfNorm k p := by
    have hfac :
        (n : ℝ) * ((k ^ μ - A) / (1 + k ^ μ)) * p.circleSupNorm +
          (n : ℝ) * (A - k ^ μ) / (k ^ n * (1 + k ^ μ)) * circleInfNorm k p =
        (n : ℝ) * ((k ^ μ - A) / (1 + k ^ μ)) *
          (p.circleSupNorm - circleInfNorm k p / k ^ n) := by
      have h1k_ne : (1 + k ^ μ : ℝ) ≠ 0 := (by positivity : 0 < 1 + k ^ μ).ne'
      field_simp [pow_ne_zero n hk0.ne', h1k_ne]
      ring
    rw [hfac]
    by_cases hp_mon : p = C (p.coeff n) * X ^ n
    · have hSup : p.circleSupNorm = ‖p.coeff n‖ := by
        conv_lhs => rw [hp_mon]
        rw [circleSupNorm_C_mul, circleSupNorm_X_pow, mul_one]
      have hInf : circleInfNorm k p = ‖p.coeff n‖ * k ^ n := by
        conv_lhs => rw [hp_mon]
        exact circleInfNorm_C_mul_X_pow hk0.le (p.coeff n) n
      rw [hSup, hInf, mul_div_cancel_right₀ _ (pow_ne_zero n hk0.ne'), sub_self, mul_zero]
    · have hA_le := (polarRefinementRatio_le_pow_of_ne_monomial hp_deg hμ1 hμn hlac hk0 hk1 hroots
        hp_mon).2
      have hMm := circleInfNorm_div_pow_le_circleSupNorm hp_deg (hμ1.trans hμn) hk0 hk1 hroots
      exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg n) (div_nonneg (sub_nonneg.mpr hA_le) (by positivity)))
        (sub_nonneg.mpr hMm)
  linarith

end MainPolarDerivInequality

/-! ### Non-Degenerate Intended-Domain Witness and Strict Refinement -/

section StrictRefinementWitness

/-- Explicit non-degenerate cubic lacunary witness `p = 4 * X ^ 3 + X` (`n = 3`, `μ = 2`) with
`k = 3 / 4` and `α = 1`: `p` satisfies every hypothesis of the refined polar derivative theorem with
strict root confinement `‖r‖ < k`, `circleInfNorm k p = 15 / 16`, `p.circleSupNorm = 5`,
`polarRefinementRatio 3 2 k p = 17 / 32 < 9 / 16 = k ^ 2`, and a strictly positive refinement gain
(`1 / 6 > 0`) over the Dewan–Singh–Lal lower bound. -/
theorem theorem_t1_strict_refinement_witness :
    let p : ℂ[X] := 4 * X ^ 3 + X
    let k : ℝ := 3 / 4
    let α : ℂ := 1
    p.natDegree = 3 ∧
      (∀ j, 1 ≤ j → j < 2 → p.coeff (3 - j) = 0) ∧
      p.coeff (3 - 2) ≠ 0 ∧
      p ≠ C (p.coeff 3) * X ^ 3 ∧
      0 < k ∧
      k < 1 ∧
      (∀ r ∈ p.rootSet ℂ, ‖r‖ < k) ∧
      k ^ 2 < ‖α‖ ∧
      circleInfNorm k p = 15 / 16 ∧
      p.circleSupNorm = 5 ∧
      polarRefinementRatio 3 2 k p < k ^ 2 ∧
      0 < (3 : ℝ) * ((k ^ 2 - polarRefinementRatio 3 2 k p) / (1 + k ^ 2)) * p.circleSupNorm +
        (3 : ℝ) * (polarRefinementRatio 3 2 k p - k ^ 2) / (k ^ 3 * (1 + k ^ 2)) *
          circleInfNorm k p := by
  dsimp only
  let p : ℂ[X] := 4 * X ^ 3 + X
  have hp_deg : p.natDegree = 3 := by
    dsimp [p]
    rw [show (4 * X ^ 3 : ℂ[X]) = C 4 * X ^ 3 by rw [C_ofNat],
      natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X_pow 3 4 (by norm_num)
    · rw [natDegree_X, natDegree_C_mul_X_pow 3 4 (by norm_num)]; omega
  have hp_c3 : p.coeff 3 = 4 := by
    simp [p, coeff_X_pow, coeff_X]
  have hp_c1 : p.coeff 1 = 1 := by
    simp [p, coeff_X_pow, coeff_X]
  have hp_lac : ∀ j, 1 ≤ j → j < 2 → p.coeff (3 - j) = 0 := by
    intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    simp [p, coeff_X_pow, coeff_X]
  have hp_nmon : p ≠ C (p.coeff 3) * X ^ 3 := by
    intro heq
    have h1 := congrArg (fun q : ℂ[X] ↦ q.coeff 1) heq
    rw [hp_c1, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero] at h1
    exact one_ne_zero h1
  have hp_roots : ∀ r ∈ p.rootSet ℂ, ‖r‖ < (3 / 4 : ℝ) := by
    intro r hr
    have hev : 4 * r ^ 3 + r = 0 := by simpa [p] using (mem_rootSet.mp hr).2
    have hfac : r * (4 * r ^ 2 + 1) = 0 := by linear_combination hev
    rcases mul_eq_zero.mp hfac with rfl | hquad
    · rw [norm_zero]; norm_num
    · have hr2 : r ^ 2 = (-1 / 4 : ℂ) := by linear_combination (1 / 4 : ℂ) * hquad
      have hnorm2 : ‖r‖ ^ 2 = 1 / 4 := by
        have h := congrArg norm hr2
        rw [norm_pow] at h
        norm_num at h
        exact h
      nlinarith [norm_nonneg r]
  have hp_inf : circleInfNorm (3 / 4) p = 15 / 16 := by
    refine le_antisymm ?_ ((le_circleInfNorm_iff (by norm_num)).mpr fun z hz ↦ ?_)
    · let z₀ : ℂ := (3 / 4 : ℂ) * Complex.I
      have hz₀ : ‖z₀‖ = 3 / 4 := by
        dsimp [z₀]
        rw [norm_mul, Complex.norm_I, mul_one]
        norm_num
      have hev₀ : p.eval z₀ = (-15 / 16 : ℂ) * Complex.I := by
        simp only [p, z₀, eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, mul_pow,
          Complex.I_pow_three]
        ring
      have hn₀ : ‖p.eval z₀‖ = 15 / 16 := by
        rw [hev₀, norm_mul, Complex.norm_I, mul_one]
        norm_num
      exact hn₀ ▸ circleInfNorm_le_norm_eval hz₀
    · have hfac : p.eval z = z * (4 * z ^ 2 + 1) := by
        simp only [p, eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]
        ring
      have h4z2 : ‖(4 : ℂ) * z ^ 2‖ = 9 / 4 := by
        rw [norm_mul, norm_pow, hz]
        norm_num
      have htri := norm_add_le (4 * z ^ 2 + 1) (-1)
      have hquad_lb : (5 / 4 : ℝ) ≤ ‖4 * z ^ 2 + 1‖ := by
        rw [add_neg_cancel_right, h4z2, norm_neg, norm_one] at htri
        linarith
      rw [hfac, norm_mul, hz]
      linarith
  have hp_sup : p.circleSupNorm = 5 := by
    refine le_antisymm (circleSupNorm_le_iff.mpr fun z hz ↦ ?_) ?_
    · have hev : p.eval z = 4 * z ^ 3 + z := by simp [p]
      rw [hev]
      have h1 : ‖(4 : ℂ) * z ^ 3‖ = 4 := by
        rw [norm_mul, norm_pow, hz, one_pow, mul_one]
        norm_num
      linarith [norm_add_le (4 * z ^ 3) z, hz]
    · have hev1 : ‖p.eval 1‖ = 5 := by
        simp only [p, eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, one_pow, mul_one]
        norm_num
      exact hev1 ▸ norm_eval_le_circleSupNorm_of_norm_eq_one norm_one
  have hp_ratio : polarRefinementRatio 3 2 (3 / 4) p = 17 / 32 := by
    rw [polarRefinementRatio_eq, hp_c3, show 3 - 2 = 1 by rfl, hp_c1, hp_inf, norm_one]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
    norm_num
  refine ⟨hp_deg, hp_lac, by rw [show 3 - 2 = 1 by rfl, hp_c1]; exact one_ne_zero, hp_nmon,
    by norm_num, by norm_num, hp_roots, by rw [norm_one]; norm_num, hp_inf, hp_sup, ?_, ?_⟩
  · change polarRefinementRatio 3 2 (3 / 4) p < (3 / 4 : ℝ) ^ 2
    rw [hp_ratio]
    norm_num
  · change 0 < (3 : ℝ) * (((3 / 4 : ℝ) ^ 2 - polarRefinementRatio 3 2 (3 / 4) p) /
        (1 + (3 / 4 : ℝ) ^ 2)) * p.circleSupNorm +
      (3 : ℝ) * (polarRefinementRatio 3 2 (3 / 4) p - (3 / 4 : ℝ) ^ 2) /
        ((3 / 4 : ℝ) ^ 3 * (1 + (3 / 4 : ℝ) ^ 2)) * circleInfNorm (3 / 4) p
    rw [hp_ratio, hp_sup, hp_inf]
    norm_num

end StrictRefinementWitness

end Papers.arxiv_1404_6600

