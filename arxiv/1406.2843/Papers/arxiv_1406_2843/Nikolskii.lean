module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Inequalities for Lorentz
   Polynomials", arXiv:1406.2843 (v1), https://arxiv.org/abs/1406.2843. Original paper copyright
   (c) 2014 Tamás Erdélyi, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1406_2843.LorentzCone
public import Papers.arxiv_1406_2843.Norms

import Mathlib.Topology.Algebra.Polynomial

/-!
# Nikolskii-Type Inequalities for Lorentz and Unit-Disk Zero-Free Polynomials

This module formalizes the sharp Nikolskii-type $L^q$-to-$L^p$ and $L^q$-to-$L^\infty$ inequalities
on $[-1, 1]$ for polynomials in the Lorentz cone $\mathcal{B}_d(-1, 1)$ and for real polynomials
in $\mathcal{P}_{n, 0}$ having no zeros in the open complex unit disk, following Tamás Erdélyi,
*Inequalities for Lorentz Polynomials* (`arXiv:1406.2843v1`, Sections 2–3), together with complete
equality characterizations across all exponent pairs $0 < q < p \le \infty$.

## Main declarations

* **Uniform-to-$L^q$ estimates on $\mathcal{B}_d(-1, 1)$**:
  * `Papers.«arxiv-1406.2843».rpow_iccLpNorm_top_le_of_mem_lorentzCone`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_le_of_mem_lorentzCone`: sharp $L^\infty$-to-$L^q$
    bounds on $\mathcal{B}_d(-1, 1)$ for $q > 0$.
  * `Papers.«arxiv-1406.2843».iccLpNorm_top_eq_iff_of_mem_lorentzCone`: equality characterization
    at $p = \infty$ in terms of $c (X + 1)^d$ and $c (1 - X)^d$ with $c \ge 0$.
  * `Papers.«arxiv-1406.2843».iccLpNorm_top_le_integral_of_mem_lorentzCone`: $q = 1$
    specialization bounding $\|f\|_\infty$ by $\frac{d + 1}{2} \int_{-1}^1 f(x) \, dx$.
* **Nikolskii-type inequalities and equality characterizations on $\mathcal{B}_d(-1, 1)$**:
  * `Papers.«arxiv-1406.2843».iccLpNorm_le_of_mem_lorentzCone`,
    `Papers.«arxiv-1406.2843».integral_rpow_le_of_mem_lorentzCone`: unified $0 < q < p \le \infty$
    Nikolskii inequality on $\mathcal{B}_d(-1, 1)$ and its finite-exponent interval-integral form.
  * `Papers.«arxiv-1406.2843».iccLpNorm_lt_of_mem_lorentzCone_of_ne_top`,
    `Papers.«arxiv-1406.2843».iccLpNorm_eq_iff_of_mem_lorentzCone`: strict inequality for
    $d \ge 1$, $p < \infty$, $f \ne 0$, and complete equality characterization across all
    $0 < q < p \le \infty$.
  * `Papers.«arxiv-1406.2843».one_sub_X_nikolskii_top_eq_and_not_pow_X_pm_one`,
    `Papers.«arxiv-1406.2843».X_add_one_nikolskii_finite_strict`: concrete witnesses for the
    left-endpoint sign in $\mathcal{B}_1(-1, 1)$ and strict inequality at finite $p$.
* **Nikolskii-type inequalities and equality characterizations on $\mathcal{P}_{n, 0}$**:
  * `Papers.«arxiv-1406.2843».iccLpNorm_le_of_mem_unitDiskZeroFree`,
    `Papers.«arxiv-1406.2843».iccLpNorm_le_of_no_openUnitDisk_roots`,
    `Papers.«arxiv-1406.2843».integral_rpow_le_of_mem_unitDiskZeroFree`: sharp Nikolskii
    inequalities on $\mathcal{P}_{n, 0}$.
  * `Papers.«arxiv-1406.2843».iccLpNorm_top_eq_iff_of_mem_unitDiskZeroFree`,
    `Papers.«arxiv-1406.2843».iccLpNorm_lt_of_mem_unitDiskZeroFree_of_ne_top`,
    `Papers.«arxiv-1406.2843».iccLpNorm_eq_iff_of_mem_unitDiskZeroFree`,
    `Papers.«arxiv-1406.2843».exists_eq_C_mul_pow_of_iccLpNorm_eq_of_mem_unitDiskZeroFree`,
    `Papers.«arxiv-1406.2843».X_add_one_unitDiskZeroFree_finite_strict`: equality
    characterizations, necessary condition, and strict finite-$p$ witness on $\mathcal{P}_{n, 0}$.

## Source correspondence

* Lemma 3.4 (`main.tex` lines 305–320):
  `Papers.«arxiv-1406.2843».rpow_iccLpNorm_top_le_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_le_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_eq_iff_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_le_integral_of_mem_lorentzCone`.
* Theorem 2.1 (`main.tex` lines 206–210, 324–332):
  `Papers.«arxiv-1406.2843».iccLpNorm_le_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».integral_rpow_le_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».iccLpNorm_lt_of_mem_lorentzCone_of_ne_top`,
  `Papers.«arxiv-1406.2843».iccLpNorm_eq_iff_of_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».one_sub_X_nikolskii_top_eq_and_not_pow_X_pm_one`,
  `Papers.«arxiv-1406.2843».X_add_one_nikolskii_finite_strict`.
* Theorem 2.2 (`main.tex` lines 214–218, 334–336):
  `Papers.«arxiv-1406.2843».iccLpNorm_le_of_mem_unitDiskZeroFree`,
  `Papers.«arxiv-1406.2843».iccLpNorm_le_of_no_openUnitDisk_roots`,
  `Papers.«arxiv-1406.2843».integral_rpow_le_of_mem_unitDiskZeroFree`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_eq_iff_of_mem_unitDiskZeroFree`,
  `Papers.«arxiv-1406.2843».iccLpNorm_lt_of_mem_unitDiskZeroFree_of_ne_top`,
  `Papers.«arxiv-1406.2843».iccLpNorm_eq_iff_of_mem_unitDiskZeroFree`,
  `Papers.«arxiv-1406.2843».exists_eq_C_mul_pow_of_iccLpNorm_eq_of_mem_unitDiskZeroFree`,
  `Papers.«arxiv-1406.2843».X_add_one_unitDiskZeroFree_finite_strict`.

## Formalization notes

* In Theorem 2.1 (`arXiv:1406.2843v1`, `main.tex` lines 206–210), the equality sentence writes
  $f(x) := c(x \pm 1)^n$ with $c \ge 0$ for $f \in \mathcal{B}_d(-1, 1)$. Besides the exponent $n$
  in place of $d$, for odd $d$ and $c > 0$ the polynomial $c(x - 1)^d$ takes negative values on
  $(-1, 1)$ and lies outside $\mathcal{B}_d(-1, 1)$, whereas $c(1 - x)^d \in \mathcal{B}_d(-1, 1)$
  attains equality at $p = \infty$
  (`Papers.«arxiv-1406.2843».one_sub_X_nikolskii_top_eq_and_not_pow_X_pm_one`). Moreover, for
  $d \ge 1$, $0 < q < p < \infty$, and $f \ne 0$, the Nikolskii inequality is strict even on
  $c(x + 1)^d$ and $c(1 - x)^d$
  (`Papers.«arxiv-1406.2843».iccLpNorm_lt_of_mem_lorentzCone_of_ne_top`,
  `Papers.«arxiv-1406.2843».X_add_one_nikolskii_finite_strict`); the exact equality
  characterization across all $0 < q < p \le \infty$ is given by
  `Papers.«arxiv-1406.2843».iccLpNorm_eq_iff_of_mem_lorentzCone`.
* In Theorem 2.2 (`arXiv:1406.2843v1`, `main.tex` lines 214–218), the necessary condition
  $f(x) = c(x \pm 1)^n$ with $0 \ne c \in \mathbb{R}$ holds across all $0 < q < p \le \infty$
  (`Papers.«arxiv-1406.2843».exists_eq_C_mul_pow_of_iccLpNorm_eq_of_mem_unitDiskZeroFree`) and is
  both necessary and sufficient at $p = \infty$
  (`Papers.«arxiv-1406.2843».iccLpNorm_top_eq_iff_of_mem_unitDiskZeroFree`), while for $n \ge 1$
  and $0 < q < p < \infty$ the inequality is always strict on $\mathcal{P}_{n, 0}$
  (`Papers.«arxiv-1406.2843».iccLpNorm_lt_of_mem_unitDiskZeroFree_of_ne_top`,
  `Papers.«arxiv-1406.2843».X_add_one_unitDiskZeroFree_finite_strict`,
  `Papers.«arxiv-1406.2843».iccLpNorm_eq_iff_of_mem_unitDiskZeroFree`).
* In the proof of Theorem 2.1 (`main.tex` lines 325–326), the two citations to Lemma 3.3 refer to
  Lemma 3.4, and in Section 2 (`main.tex` line 197) the display for $\|f\|_p$ omits the closing
  absolute-value bar and exponent $p$ inside the integrand.
-/

public section

open Polynomial
open scoped ENNReal Polynomial

namespace Papers.arxiv_1406_2843

/-! ### Section 1: Uniform-to-$L^q$ inequalities on the Lorentz cone -/

private lemma integral_abs_eval_rpow_eq_of_mem_lorentzCone {d : ℕ} {f : ℝ[X]}
    (hf : f ∈ lorentzCone d (-1) 1) (q : ℝ) :
    (∫ x in (-1 : ℝ)..1, |f.eval x| ^ q) = ∫ x in (-1 : ℝ)..1, (f.eval x) ^ q := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rw [abs_of_nonneg (eval_nonneg_of_mem_lorentzCone hf hx)]

/-- For every polynomial $f \in \mathcal{B}_d(-1, 1)$ and every real exponent $q > 0$,
$\|f\|_\infty^q \le \frac{q d + 1}{2} \|f\|_q^q$ on $[-1, 1]$. -/
theorem rpow_iccLpNorm_top_le_of_mem_lorentzCone {d : ℕ} {q : ℝ} (hq : 0 < q) {f : ℝ[X]}
    (hf : f ∈ lorentzCone d (-1) 1) :
    (iccLpNorm ⊤ f) ^ q ≤ (q * (d : ℝ) + 1) / 2 * (iccLpNorm (ENNReal.ofReal q) f) ^ q := by
  rw [iccLpNorm_top_eq_sSup, rpow_iccLpNorm_ofReal hq,
    integral_abs_eval_rpow_eq_of_mem_lorentzCone hf q]
  exact rpow_sSup_abs_eval_le_integral_of_mem_lorentzCone hq hf

/-- For every polynomial $f \in \mathcal{B}_d(-1, 1)$ and every real exponent $q > 0$,
$\|f\|_\infty \le \left(\frac{q d + 1}{2}\right)^{1 / q} \|f\|_q$ on $[-1, 1]$. -/
theorem iccLpNorm_top_le_of_mem_lorentzCone {d : ℕ} {q : ℝ} (hq : 0 < q) {f : ℝ[X]}
    (hf : f ∈ lorentzCone d (-1) 1) :
    iccLpNorm ⊤ f ≤ ((q * (d : ℝ) + 1) / 2) ^ (1 / q) * iccLpNorm (ENNReal.ofReal q) f := by
  have htop_nn : 0 ≤ iccLpNorm ⊤ f := iccLpNorm_nonneg ⊤ f
  have hq_nn : 0 ≤ iccLpNorm (ENNReal.ofReal q) f := iccLpNorm_nonneg _ f
  have hk_nn : 0 ≤ (q * (d : ℝ) + 1) / 2 := by positivity
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg htop_nn q)
    (rpow_iccLpNorm_top_le_of_mem_lorentzCone hq hf) (by positivity : 0 ≤ 1 / q)
  rw [← Real.rpow_mul htop_nn, mul_one_div_cancel hq.ne', Real.rpow_one,
    Real.mul_rpow hk_nn (Real.rpow_nonneg hq_nn q), ← Real.rpow_mul hq_nn,
    mul_one_div_cancel hq.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- For $f \in \mathcal{B}_d(-1, 1)$ and $q > 0$, equality holds in
$\|f\|_\infty = \left(\frac{q d + 1}{2}\right)^{1 / q} \|f\|_q$ on $[-1, 1]$ if and only if
$f = c (X + 1)^d$ or $f = c (1 - X)^d$ for some constant $c \ge 0$. -/
theorem iccLpNorm_top_eq_iff_of_mem_lorentzCone {d : ℕ} {q : ℝ} (hq : 0 < q) {f : ℝ[X]}
    (hf : f ∈ lorentzCone d (-1) 1) :
    iccLpNorm ⊤ f = ((q * (d : ℝ) + 1) / 2) ^ (1 / q) * iccLpNorm (ENNReal.ofReal q) f ↔
      ∃ c ≥ 0, f = C c * (X + 1) ^ d ∨ f = C c * (1 - X) ^ d := by
  rw [← rpow_sSup_abs_eval_eq_integral_iff_of_mem_lorentzCone hq hf, ← iccLpNorm_top_eq_sSup,
    ← integral_abs_eval_rpow_eq_of_mem_lorentzCone hf q, ← rpow_iccLpNorm_ofReal hq]
  have htop_nn : 0 ≤ iccLpNorm ⊤ f := iccLpNorm_nonneg ⊤ f
  have hq_nn : 0 ≤ iccLpNorm (ENNReal.ofReal q) f := iccLpNorm_nonneg _ f
  have hk_nn : 0 ≤ (q * (d : ℝ) + 1) / 2 := by positivity
  constructor
  · intro heq
    rw [heq, Real.mul_rpow (Real.rpow_nonneg hk_nn _) hq_nn, ← Real.rpow_mul hk_nn,
      one_div_mul_cancel hq.ne', Real.rpow_one]
  · intro heq
    have hcongr := congr_arg (fun t : ℝ ↦ t ^ (1 / q)) heq
    rwa [← Real.rpow_mul htop_nn, mul_one_div_cancel hq.ne', Real.rpow_one,
      Real.mul_rpow hk_nn (Real.rpow_nonneg hq_nn q), ← Real.rpow_mul hq_nn,
      mul_one_div_cancel hq.ne', Real.rpow_one] at hcongr

/-- For every polynomial $f \in \mathcal{B}_d(-1, 1)$,
$\|f\|_\infty \le \frac{d + 1}{2} \int_{-1}^1 f(x) \, dx$. -/
theorem iccLpNorm_top_le_integral_of_mem_lorentzCone {d : ℕ} {f : ℝ[X]}
    (hf : f ∈ lorentzCone d (-1) 1) :
    iccLpNorm ⊤ f ≤ ((d : ℝ) + 1) / 2 * ∫ x in (-1 : ℝ)..1, f.eval x := by
  have h := rpow_iccLpNorm_top_le_of_mem_lorentzCone zero_lt_one hf
  rw [Real.rpow_one, one_mul, ENNReal.ofReal_one, Real.rpow_one, iccLpNorm_one_eq_integral] at h
  refine h.trans_eq (congr_arg (((d : ℝ) + 1) / 2 * ·) ?_)
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  exact abs_of_nonneg (eval_nonneg_of_mem_lorentzCone hf hx)

/-! ### Section 2: Nikolskii-type inequalities and equality cases on the Lorentz cone -/

private lemma rpow_iccLpNorm_le_mul_top_rpow {q p : ℝ≥0∞} (hq : 0 < q) (hqp : q < p) (hp : p ≠ ⊤)
    (f : ℝ[X]) :
    (iccLpNorm p f) ^ p.toReal ≤
      (iccLpNorm q f) ^ q.toReal * (iccLpNorm ⊤ f) ^ (p.toReal - q.toReal) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqt : q ≠ ⊤ := (hqp.trans_le le_top).ne
  have hp0 : p ≠ 0 := (hq.trans hqp).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hqp_real : q.toReal < p.toReal := (ENNReal.toReal_lt_toReal hqt hp).mpr hqp
  have hsub_pos : 0 < p.toReal - q.toReal := sub_pos.mpr hqp_real
  rw [rpow_iccLpNorm_toReal hp0 hp f, rpow_iccLpNorm_toReal hq0 hqt f,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (((Real.continuous_rpow_const hp_pos.le).comp f.continuous.abs).intervalIntegrable (-1) 1)
    ((((Real.continuous_rpow_const hq_pos.le).comp f.continuous.abs).mul
      continuous_const).intervalIntegrable (-1) 1)
    fun x hx ↦ ?_
  rcases eq_or_lt_of_le (abs_nonneg (f.eval x)) with hx0 | hx_pos
  · rw [← hx0, Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne', zero_mul]
  · have hsplit : p.toReal = q.toReal + (p.toReal - q.toReal) := by ring
    conv_lhs => rw [hsplit, Real.rpow_add hx_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx_pos.le (abs_eval_le_iccLpNorm_top hx) hsub_pos.le)
      (Real.rpow_nonneg hx_pos.le _)

/-- Unified Nikolskii-type inequality on $\mathcal{B}_d(-1, 1)$: for every $0 < q < p \le \infty$
and every $f \in \mathcal{B}_d(-1, 1)$,
$\|f\|_p \le \left(\frac{q d + 1}{2}\right)^{1 / q - 1 / p} \|f\|_q$. -/
theorem iccLpNorm_le_of_mem_lorentzCone {d : ℕ} {q p : ℝ≥0∞} (hq : 0 < q) (hqp : q < p)
    {f : ℝ[X]} (hf : f ∈ lorentzCone d (-1) 1) :
    iccLpNorm p f ≤
      ((q.toReal * (d : ℝ) + 1) / 2) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * iccLpNorm q f := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqt : q ≠ ⊤ := (hqp.trans_le le_top).ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hofReal_q : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hqt
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, ← one_div]
    simpa only [hofReal_q] using iccLpNorm_top_le_of_mem_lorentzCone hq_pos hf
  · rcases eq_or_ne f 0 with rfl | hf0
    · simp
    have hp0 : p ≠ 0 := (hq.trans hqp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hqp_real : q.toReal < p.toReal := (ENNReal.toReal_lt_toReal hqt hp).mpr hqp
    have hsub_pos : 0 < p.toReal - q.toReal := sub_pos.mpr hqp_real
    have hq_norm_pos : 0 < iccLpNorm q f := iccLpNorm_pos_of_ne_zero hq0 hf0
    have hk_pos : 0 < (q.toReal * (d : ℝ) + 1) / 2 := by positivity
    have hstep1 := rpow_iccLpNorm_le_mul_top_rpow hq hqp hp f
    have htop :
        iccLpNorm ⊤ f ≤ ((q.toReal * (d : ℝ) + 1) / 2) ^ (1 / q.toReal) * iccLpNorm q f := by
      simpa only [hofReal_q] using iccLpNorm_top_le_of_mem_lorentzCone hq_pos hf
    have hstep2 : (iccLpNorm p f) ^ p.toReal ≤
        ((q.toReal * (d : ℝ) + 1) / 2) ^ ((p.toReal - q.toReal) / q.toReal) *
          (iccLpNorm q f) ^ p.toReal := by
      calc
        (iccLpNorm p f) ^ p.toReal
          ≤ (iccLpNorm q f) ^ q.toReal * (iccLpNorm ⊤ f) ^ (p.toReal - q.toReal) := hstep1
        _ ≤ (iccLpNorm q f) ^ q.toReal *
              (((q.toReal * (d : ℝ) + 1) / 2) ^ (1 / q.toReal) * iccLpNorm q f) ^
                (p.toReal - q.toReal) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (iccLpNorm_nonneg ⊤ f) htop hsub_pos.le)
              (Real.rpow_nonneg hq_norm_pos.le _)
        _ = ((q.toReal * (d : ℝ) + 1) / 2) ^ ((p.toReal - q.toReal) / q.toReal) *
              (iccLpNorm q f) ^ p.toReal := by
            rw [Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) hq_norm_pos.le,
              ← Real.rpow_mul hk_pos.le, one_div_mul_eq_div, mul_left_comm,
              ← Real.rpow_add hq_norm_pos, add_sub_cancel]
    have hp_nn : 0 ≤ iccLpNorm p f := iccLpNorm_nonneg p f
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hp_nn _) hstep2
      (by positivity : 0 ≤ 1 / p.toReal)
    rw [← Real.rpow_mul hp_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hq_norm_pos.le _),
      ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hq_norm_pos.le, mul_one_div_cancel hp_pos.ne',
      Real.rpow_one] at hrpow
    have hexp : (p.toReal - q.toReal) / q.toReal * (1 / p.toReal) =
        (q⁻¹).toReal - (p⁻¹).toReal := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
      field_simp [hq_pos.ne', hp_pos.ne']
    rwa [hexp] at hrpow

/-- Finite-exponent interval-integral form of the Nikolskii inequality on $\mathcal{B}_d(-1, 1)$:
for $0 < q < p$ in $\mathbb{R}$ and $f \in \mathcal{B}_d(-1, 1)$,
$\left(\int_{-1}^1 |f(x)|^p \, dx\right)^{1 / p} \le
  \left(\frac{q d + 1}{2}\right)^{1 / q - 1 / p}
  \left(\int_{-1}^1 |f(x)|^q \, dx\right)^{1 / q}$. -/
theorem integral_rpow_le_of_mem_lorentzCone {d : ℕ} {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    {f : ℝ[X]} (hf : f ∈ lorentzCone d (-1) 1) :
    (∫ x in (-1 : ℝ)..1, |f.eval x| ^ p) ^ (1 / p) ≤
      ((q * (d : ℝ) + 1) / 2) ^ (1 / q - 1 / p) *
        (∫ x in (-1 : ℝ)..1, |f.eval x| ^ q) ^ (1 / q) := by
  have hp : 0 < p := hq.trans hqp
  have h := iccLpNorm_le_of_mem_lorentzCone (ENNReal.ofReal_pos.mpr hq)
    ((ENNReal.ofReal_lt_ofReal_iff hp).mpr hqp) hf
  rwa [iccLpNorm_ofReal_eq_integral hp f, iccLpNorm_ofReal_eq_integral hq f,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal hp.le, ← one_div, ← one_div] at h

private lemma endpoint_pow_iccLpNorm_lt {d : ℕ} (hd : 1 ≤ d) {q p : ℝ} (hq : 0 < q)
    (hqp : q < p) :
    (2 : ℝ) ^ d * (2 / (p * (d : ℝ) + 1)) ^ (1 / p) <
      ((q * (d : ℝ) + 1) / 2) ^ (1 / q - 1 / p) *
        ((2 : ℝ) ^ d * (2 / (q * (d : ℝ) + 1)) ^ (1 / q)) := by
  have hp : 0 < p := hq.trans hqp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hqd_pos : 0 < q * (d : ℝ) + 1 := by positivity
  have hpd_pos : 0 < p * (d : ℝ) + 1 := by positivity
  have hk_pos : 0 < (q * (d : ℝ) + 1) / 2 := by positivity
  have hkinv : 2 / (q * (d : ℝ) + 1) = ((q * (d : ℝ) + 1) / 2)⁻¹ := (inv_div _ _).symm
  have hrhs :
      ((q * (d : ℝ) + 1) / 2) ^ (1 / q - 1 / p) *
        ((2 : ℝ) ^ d * (2 / (q * (d : ℝ) + 1)) ^ (1 / q)) =
      (2 : ℝ) ^ d * (2 / (q * (d : ℝ) + 1)) ^ (1 / p) := by
    rw [mul_left_comm, hkinv, Real.inv_rpow hk_pos.le, Real.rpow_sub hk_pos, div_eq_mul_inv,
      mul_right_comm _ _ (((q * (d : ℝ) + 1) / 2) ^ (1 / q))⁻¹,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hk_pos _).ne', one_mul, ← Real.inv_rpow hk_pos.le]
  rw [hrhs]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
  exact div_lt_div_of_pos_left two_pos hqd_pos (by nlinarith)

/-- Strict Nikolskii inequality on $\mathcal{B}_d(-1, 1)$ for finite $p$: whenever $d \ge 1$,
$0 < q < p < \infty$, and $f \in \mathcal{B}_d(-1, 1)$ is nonzero,
$\|f\|_p < \left(\frac{q d + 1}{2}\right)^{1 / q - 1 / p} \|f\|_q$. -/
theorem iccLpNorm_lt_of_mem_lorentzCone_of_ne_top {d : ℕ} (hd : 1 ≤ d) {q p : ℝ≥0∞}
    (hq : 0 < q) (hqp : q < p) (hp : p ≠ ⊤) {f : ℝ[X]} (hf : f ∈ lorentzCone d (-1) 1)
    (hf0 : f ≠ 0) :
    iccLpNorm p f <
      ((q.toReal * (d : ℝ) + 1) / 2) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * iccLpNorm q f := by
  refine lt_of_le_of_ne (iccLpNorm_le_of_mem_lorentzCone hq hqp hf) fun heq ↦ ?_
  have hq0 : q ≠ 0 := hq.ne'
  have hqt : q ≠ ⊤ := (hqp.trans_le le_top).ne
  have hp0 : p ≠ 0 := (hq.trans hqp).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hqp_real : q.toReal < p.toReal := (ENNReal.toReal_lt_toReal hqt hp).mpr hqp
  have hsub_pos : 0 < p.toReal - q.toReal := sub_pos.mpr hqp_real
  have hofReal_q : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hqt
  have hofReal_p : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  have hq_norm_pos : 0 < iccLpNorm q f := iccLpNorm_pos_of_ne_zero hq0 hf0
  have hk_pos : 0 < (q.toReal * (d : ℝ) + 1) / 2 := by positivity
  have hexp_mul : ((q⁻¹).toReal - (p⁻¹).toReal) * p.toReal =
      (p.toReal - q.toReal) / q.toReal := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
    field_simp [hq_pos.ne', hp_pos.ne']
  have heq_p : (iccLpNorm p f) ^ p.toReal =
      ((q.toReal * (d : ℝ) + 1) / 2) ^ ((p.toReal - q.toReal) / q.toReal) *
        (iccLpNorm q f) ^ p.toReal := by
    rw [heq, Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) hq_norm_pos.le,
      ← Real.rpow_mul hk_pos.le, hexp_mul]
  have hstep1 := rpow_iccLpNorm_le_mul_top_rpow hq hqp hp f
  have htop_le :
      iccLpNorm ⊤ f ≤ ((q.toReal * (d : ℝ) + 1) / 2) ^ (1 / q.toReal) * iccLpNorm q f := by
    simpa only [hofReal_q] using iccLpNorm_top_le_of_mem_lorentzCone hq_pos hf
  have htop_eq :
      iccLpNorm ⊤ f = ((q.toReal * (d : ℝ) + 1) / 2) ^ (1 / q.toReal) *
        iccLpNorm (ENNReal.ofReal q.toReal) f := by
    rw [hofReal_q]
    refine le_antisymm htop_le ?_
    by_contra hlt
    push Not at hlt
    have hrpow_lt :
        (iccLpNorm ⊤ f) ^ (p.toReal - q.toReal) <
          (((q.toReal * (d : ℝ) + 1) / 2) ^ (1 / q.toReal) * iccLpNorm q f) ^
            (p.toReal - q.toReal) :=
      Real.rpow_lt_rpow (iccLpNorm_nonneg ⊤ f) hlt hsub_pos
    have hmul_lt :
        (iccLpNorm q f) ^ q.toReal * (iccLpNorm ⊤ f) ^ (p.toReal - q.toReal) <
          ((q.toReal * (d : ℝ) + 1) / 2) ^ ((p.toReal - q.toReal) / q.toReal) *
            (iccLpNorm q f) ^ p.toReal := by
      calc
        (iccLpNorm q f) ^ q.toReal * (iccLpNorm ⊤ f) ^ (p.toReal - q.toReal)
          < (iccLpNorm q f) ^ q.toReal *
              (((q.toReal * (d : ℝ) + 1) / 2) ^ (1 / q.toReal) * iccLpNorm q f) ^
                (p.toReal - q.toReal) :=
            mul_lt_mul_of_pos_left hrpow_lt (Real.rpow_pos_of_pos hq_norm_pos _)
        _ = ((q.toReal * (d : ℝ) + 1) / 2) ^ ((p.toReal - q.toReal) / q.toReal) *
              (iccLpNorm q f) ^ p.toReal := by
            rw [Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) hq_norm_pos.le,
              ← Real.rpow_mul hk_pos.le, one_div_mul_eq_div, mul_left_comm,
              ← Real.rpow_add hq_norm_pos, add_sub_cancel]
    linarith [hstep1.trans_lt hmul_lt]
  obtain ⟨c, hc, hfc⟩ := (iccLpNorm_top_eq_iff_of_mem_lorentzCone hq_pos hf).mp htop_eq
  have hc0 : c ≠ 0 := by
    rintro rfl
    rcases hfc with rfl | rfl <;> exact hf0 (by simp)
  have hc_pos : 0 < c := lt_of_le_of_ne hc hc0.symm
  have hexp_inv : (q⁻¹).toReal - (p⁻¹).toReal = 1 / q.toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
  rcases hfc with rfl | rfl
  · have hp_val : iccLpNorm p ((X + 1 : ℝ[X]) ^ d) =
        (2 : ℝ) ^ d * (2 / (p.toReal * (d : ℝ) + 1)) ^ (1 / p.toReal) := by
      simpa only [hofReal_p] using iccLpNorm_ofReal_pow_X_add_one hp_pos d
    have hq_val : iccLpNorm q ((X + 1 : ℝ[X]) ^ d) =
        (2 : ℝ) ^ d * (2 / (q.toReal * (d : ℝ) + 1)) ^ (1 / q.toReal) := by
      simpa only [hofReal_q] using iccLpNorm_ofReal_pow_X_add_one hq_pos d
    rw [iccLpNorm_C_mul, iccLpNorm_C_mul, abs_of_pos hc_pos, hp_val, hq_val, hexp_inv,
      mul_left_comm _ c] at heq
    exact (mul_lt_mul_of_pos_left (endpoint_pow_iccLpNorm_lt hd hq_pos hqp_real) hc_pos).ne heq
  · have hp_val : iccLpNorm p ((1 - X : ℝ[X]) ^ d) =
        (2 : ℝ) ^ d * (2 / (p.toReal * (d : ℝ) + 1)) ^ (1 / p.toReal) := by
      simpa only [hofReal_p] using iccLpNorm_ofReal_pow_one_sub_X hp_pos d
    have hq_val : iccLpNorm q ((1 - X : ℝ[X]) ^ d) =
        (2 : ℝ) ^ d * (2 / (q.toReal * (d : ℝ) + 1)) ^ (1 / q.toReal) := by
      simpa only [hofReal_q] using iccLpNorm_ofReal_pow_one_sub_X hq_pos d
    rw [iccLpNorm_C_mul, iccLpNorm_C_mul, abs_of_pos hc_pos, hp_val, hq_val, hexp_inv,
      mul_left_comm _ c] at heq
    exact (mul_lt_mul_of_pos_left (endpoint_pow_iccLpNorm_lt hd hq_pos hqp_real) hc_pos).ne heq

private lemma iccLpNorm_const_nikolskii_eq {q p : ℝ≥0∞} (hq : 0 < q) (hqp : q < p) (c : ℝ) :
    iccLpNorm p (C c : ℝ[X]) =
      (((q.toReal * (0 : ℝ) + 1) / 2) ^ ((q⁻¹).toReal - (p⁻¹).toReal)) *
        iccLpNorm q (C c : ℝ[X]) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hp0 : p ≠ 0 := (hq.trans hqp).ne'
  rw [iccLpNorm_const hp0 c, iccLpNorm_const hq0 c, mul_zero, zero_add, mul_left_comm]
  congr 1
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
  rw [hhalf, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
  congr 1
  ring

/-- Complete equality characterization in the Nikolskii inequality on $\mathcal{B}_d(-1, 1)$ across
all $0 < q < p \le \infty$: equality holds if and only if $f = 0$, or ($p = \infty$ or $d = 0$)
and $f = c (X + 1)^d$ or $f = c (1 - X)^d$ for some $c \ge 0$. -/
theorem iccLpNorm_eq_iff_of_mem_lorentzCone {d : ℕ} {q p : ℝ≥0∞} (hq : 0 < q) (hqp : q < p)
    {f : ℝ[X]} (hf : f ∈ lorentzCone d (-1) 1) :
    iccLpNorm p f =
      ((q.toReal * (d : ℝ) + 1) / 2) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * iccLpNorm q f ↔
      f = 0 ∨ ((p = ⊤ ∨ d = 0) ∧ ∃ c ≥ 0, f = C c * (X + 1) ^ d ∨ f = C c * (1 - X) ^ d) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqt : q ≠ ⊤ := (hqp.trans_le le_top).ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hofReal_q : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hqt
  constructor
  · intro heq
    rcases eq_or_ne f 0 with rfl | hf0
    · exact Or.inl rfl
    right
    have hpd : p = ⊤ ∨ d = 0 := by
      by_contra hnot
      push Not at hnot
      exact (iccLpNorm_lt_of_mem_lorentzCone_of_ne_top (Nat.one_le_iff_ne_zero.mpr hnot.2)
        hq hqp hnot.1 hf hf0).ne heq
    refine ⟨hpd, ?_⟩
    rcases hpd with rfl | rfl
    · rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, ← one_div] at heq
      exact (iccLpNorm_top_eq_iff_of_mem_lorentzCone hq_pos hf).mp
        (by simpa only [hofReal_q] using heq)
    · obtain ⟨c, hc, rfl⟩ := mem_lorentzCone_zero_iff.mp hf
      exact ⟨c, hc, Or.inl (by simp)⟩
  · rintro (rfl | ⟨rfl | rfl, c, hc, hfc⟩)
    · simp
    · rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, ← one_div]
      simpa only [hofReal_q] using
        (iccLpNorm_top_eq_iff_of_mem_lorentzCone hq_pos hf).mpr ⟨c, hc, hfc⟩
    · rcases hfc with rfl | rfl <;>
        simpa using iccLpNorm_const_nikolskii_eq hq hqp c

/-- Concrete degree-$1$ witness on $\mathcal{B}_1(-1, 1)$ showing that
$1 - X \in \mathcal{B}_1(-1, 1)$ attains equality in the $(q, p) = (1, \infty)$ Nikolskii bound,
whereas $c (X - 1) \notin \mathcal{B}_1(-1, 1)$ for every $c > 0$ and $1 - X$ is not of the form
$c (X \pm 1)$ for any $c \ge 0$. -/
theorem one_sub_X_nikolskii_top_eq_and_not_pow_X_pm_one :
    (1 - X : ℝ[X]) ∈ lorentzCone 1 (-1) 1 ∧
      iccLpNorm ⊤ (1 - X : ℝ[X]) =
        (((1 : ℝ≥0∞).toReal * (1 : ℝ) + 1) / 2) ^
            (((1 : ℝ≥0∞)⁻¹).toReal - (⊤⁻¹ : ℝ≥0∞).toReal) *
          iccLpNorm 1 (1 - X : ℝ[X]) ∧
      (∀ c : ℝ, 0 < c → C c * (X - 1) ^ 1 ∉ lorentzCone 1 (-1) 1) ∧
      ¬ ∃ c ≥ 0, (1 - X : ℝ[X]) = C c * (X + 1) ^ 1 ∨ (1 - X : ℝ[X]) = C c * (X - 1) ^ 1 := by
  have hmem : (1 - X : ℝ[X]) ∈ lorentzCone 1 (-1) 1 := by
    simpa using pow_C_sub_X_mem_lorentzCone (d := 1) (a := -1) (b := 1)
  refine ⟨hmem, ?_, ?_, ?_⟩
  · have heq := (iccLpNorm_eq_iff_of_mem_lorentzCone (d := 1) (q := 1) (p := ⊤)
      zero_lt_one ENNReal.one_lt_top hmem).mpr
      (Or.inr ⟨Or.inl rfl, 1, zero_le_one, Or.inr (by simp)⟩)
    simpa using heq
  · intro c hc hcone
    have h0 := eval_nonneg_of_mem_lorentzCone hcone (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
    simp only [pow_one, eval_mul, eval_C, eval_sub, eval_X, eval_one, zero_sub, mul_neg,
      mul_one] at h0
    linarith
  · rintro ⟨c, hc, h | h⟩
    · have h1 := congr_arg (eval 1) h
      have h0 := congr_arg (eval 0) h
      simp at h1 h0
      linarith
    · have h0 := congr_arg (eval 0) h
      simp at h0
      linarith

/-- Concrete degree-$1$ witness on $\mathcal{B}_1(-1, 1)$ showing that
$X + 1 \in \mathcal{B}_1(-1, 1)$ satisfies a strict Nikolskii inequality for finite exponents
$(q, p) = (1, 2)$. -/
theorem X_add_one_nikolskii_finite_strict :
    (X + 1 : ℝ[X]) ∈ lorentzCone 1 (-1) 1 ∧
      iccLpNorm 2 (X + 1 : ℝ[X]) <
        (((1 : ℝ≥0∞).toReal * (1 : ℝ) + 1) / 2) ^
            (((1 : ℝ≥0∞)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal) *
          iccLpNorm 1 (X + 1 : ℝ[X]) := by
  have hmem : (X + 1 : ℝ[X]) ∈ lorentzCone 1 (-1) 1 := by
    simpa [sub_neg_eq_add] using pow_X_sub_C_mem_lorentzCone (d := 1) (a := -1) (b := 1)
  have hne : (X + 1 : ℝ[X]) ≠ 0 := fun h ↦ by
    have h0 := congr_arg (eval 0) h
    simp at h0
  refine ⟨hmem, ?_⟩
  simpa using iccLpNorm_lt_of_mem_lorentzCone_of_ne_top (le_refl 1) zero_lt_one
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hmem hne

/-! ### Section 3: Nikolskii-type inequalities on unit-disk zero-free polynomials -/

/-- Unified Nikolskii-type inequality on $\mathcal{P}_{n, 0}$: for every $0 < q < p \le \infty$ and
every $f \in \mathcal{P}_{n, 0}$,
$\|f\|_p \le \left(\frac{q n + 1}{2}\right)^{1 / q - 1 / p} \|f\|_q$. -/
theorem iccLpNorm_le_of_mem_unitDiskZeroFree {n : ℕ} {q p : ℝ≥0∞} (hq : 0 < q) (hqp : q < p)
    {f : ℝ[X]} (hf : f ∈ unitDiskZeroFree n) :
    iccLpNorm p f ≤
      ((q.toReal * (n : ℝ) + 1) / 2) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * iccLpNorm q f := by
  rcases mem_lorentzCone_or_neg_mem_of_mem_unitDiskZeroFree hf with hf' | hf'
  · exact iccLpNorm_le_of_mem_lorentzCone hq hqp hf'
  · simpa only [iccLpNorm_neg] using iccLpNorm_le_of_mem_lorentzCone hq hqp hf'

/-- Explicit-hypothesis form of the Nikolskii inequality for real polynomials of degree at most $n$
having no complex zeros in the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$. -/
theorem iccLpNorm_le_of_no_openUnitDisk_roots {n : ℕ} {q p : ℝ≥0∞} (hq : 0 < q) (hqp : q < p)
    {f : ℝ[X]} (hf_deg : f.natDegree ≤ n) (hf_roots : ∀ z : ℂ, ‖z‖ < 1 → aeval z f ≠ 0) :
    iccLpNorm p f ≤
      ((q.toReal * (n : ℝ) + 1) / 2) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * iccLpNorm q f :=
  iccLpNorm_le_of_mem_unitDiskZeroFree hq hqp (mem_unitDiskZeroFree_iff.mpr ⟨hf_deg, hf_roots⟩)

/-- Finite-exponent interval-integral form of the Nikolskii inequality on $\mathcal{P}_{n, 0}$: for
$0 < q < p$ in $\mathbb{R}$ and $f \in \mathcal{P}_{n, 0}$,
$\left(\int_{-1}^1 |f(x)|^p \, dx\right)^{1 / p} \le
  \left(\frac{q n + 1}{2}\right)^{1 / q - 1 / p}
  \left(\int_{-1}^1 |f(x)|^q \, dx\right)^{1 / q}$. -/
theorem integral_rpow_le_of_mem_unitDiskZeroFree {n : ℕ} {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    {f : ℝ[X]} (hf : f ∈ unitDiskZeroFree n) :
    (∫ x in (-1 : ℝ)..1, |f.eval x| ^ p) ^ (1 / p) ≤
      ((q * (n : ℝ) + 1) / 2) ^ (1 / q - 1 / p) *
        (∫ x in (-1 : ℝ)..1, |f.eval x| ^ q) ^ (1 / q) := by
  have hp : 0 < p := hq.trans hqp
  have h := iccLpNorm_le_of_mem_unitDiskZeroFree (ENNReal.ofReal_pos.mpr hq)
    ((ENNReal.ofReal_lt_ofReal_iff hp).mpr hqp) hf
  rwa [iccLpNorm_ofReal_eq_integral hp f, iccLpNorm_ofReal_eq_integral hq f,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal hp.le, ← one_div, ← one_div] at h

private lemma pow_one_sub_X_eq_C_sign_mul_pow_X_sub_one (n : ℕ) :
    (1 - X : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) * (X - 1) ^ n := by
  rw [map_pow, map_neg, map_one, ← mul_pow]
  congr 1
  ring

/-- Sharp $p = \infty$ equality characterization on $\mathcal{P}_{n, 0}$: for $q > 0$ and
$f \in \mathcal{P}_{n, 0}$, equality holds in
$\|f\|_\infty = \left(\frac{q n + 1}{2}\right)^{1 / q} \|f\|_q$ if and only if
$f = c (X + 1)^n$ or $f = c (X - 1)^n$ for some nonzero real constant $c \ne 0$. -/
theorem iccLpNorm_top_eq_iff_of_mem_unitDiskZeroFree {n : ℕ} {q : ℝ} (hq : 0 < q) {f : ℝ[X]}
    (hf : f ∈ unitDiskZeroFree n) :
    iccLpNorm ⊤ f = ((q * (n : ℝ) + 1) / 2) ^ (1 / q) * iccLpNorm (ENNReal.ofReal q) f ↔
      ∃ c : ℝ, c ≠ 0 ∧ (f = C c * (X + 1) ^ n ∨ f = C c * (X - 1) ^ n) := by
  have hf0 : f ≠ 0 := ne_zero_of_mem_unitDiskZeroFree hf
  have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  constructor
  · intro heq
    rcases mem_lorentzCone_or_neg_mem_of_mem_unitDiskZeroFree hf with hf' | hf'
    · obtain ⟨c, -, hfc⟩ := (iccLpNorm_top_eq_iff_of_mem_lorentzCone hq hf').mp heq
      have hc0 : c ≠ 0 := by
        rintro rfl
        rcases hfc with rfl | rfl <;> exact hf0 (by simp)
      rcases hfc with rfl | rfl
      · exact ⟨c, hc0, Or.inl rfl⟩
      · refine ⟨c * (-1 : ℝ) ^ n, mul_ne_zero hc0 hsign_ne, Or.inr ?_⟩
        rw [pow_one_sub_X_eq_C_sign_mul_pow_X_sub_one, map_mul, mul_assoc]
    · have heq_neg : iccLpNorm ⊤ (-f) =
          ((q * (n : ℝ) + 1) / 2) ^ (1 / q) * iccLpNorm (ENNReal.ofReal q) (-f) := by
        simpa only [iccLpNorm_neg] using heq
      obtain ⟨c, -, hfc⟩ := (iccLpNorm_top_eq_iff_of_mem_lorentzCone hq hf').mp heq_neg
      have hc0 : c ≠ 0 := by
        rintro rfl
        rcases hfc with h0 | h0 <;> exact hf0 (neg_eq_zero.mp (by simpa using h0))
      have hf_eq : f = -(-f) := (neg_neg f).symm
      rcases hfc with h | h
      · refine ⟨-c, neg_ne_zero.mpr hc0, Or.inl ?_⟩
        rw [hf_eq, h, map_neg, neg_mul]
      · refine ⟨-(c * (-1 : ℝ) ^ n), neg_ne_zero.mpr (mul_ne_zero hc0 hsign_ne), Or.inr ?_⟩
        rw [hf_eq, h, pow_one_sub_X_eq_C_sign_mul_pow_X_sub_one, map_neg, map_mul]
        ring
  · rintro ⟨c, -, rfl | rfl⟩
    · rw [iccLpNorm_C_mul, iccLpNorm_C_mul, iccLpNorm_top_pow_X_add_one,
        iccLpNorm_ofReal_pow_X_add_one hq n]
      have hqd_pos : 0 < q * (n : ℝ) + 1 := by positivity
      have hprod :
          ((q * (n : ℝ) + 1) / 2) ^ (1 / q) * (2 / (q * (n : ℝ) + 1)) ^ (1 / q) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have h1 : (q * (n : ℝ) + 1) / 2 * (2 / (q * (n : ℝ) + 1)) = 1 := by
          field_simp [hqd_pos.ne']
        rw [h1, Real.one_rpow]
      calc
        |c| * (2 : ℝ) ^ n = |c| * (2 : ℝ) ^ n * 1 := (mul_one _).symm
        _ = |c| * (2 : ℝ) ^ n *
              (((q * (n : ℝ) + 1) / 2) ^ (1 / q) * (2 / (q * (n : ℝ) + 1)) ^ (1 / q)) := by
            rw [hprod]
        _ = ((q * (n : ℝ) + 1) / 2) ^ (1 / q) *
              (|c| * ((2 : ℝ) ^ n * (2 / (q * (n : ℝ) + 1)) ^ (1 / q))) := by ring
    · rw [iccLpNorm_C_mul, iccLpNorm_C_mul, iccLpNorm_top_pow_X_sub_one,
        iccLpNorm_ofReal_pow_X_sub_one hq n]
      have hqd_pos : 0 < q * (n : ℝ) + 1 := by positivity
      have hprod :
          ((q * (n : ℝ) + 1) / 2) ^ (1 / q) * (2 / (q * (n : ℝ) + 1)) ^ (1 / q) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have h1 : (q * (n : ℝ) + 1) / 2 * (2 / (q * (n : ℝ) + 1)) = 1 := by
          field_simp [hqd_pos.ne']
        rw [h1, Real.one_rpow]
      calc
        |c| * (2 : ℝ) ^ n = |c| * (2 : ℝ) ^ n * 1 := (mul_one _).symm
        _ = |c| * (2 : ℝ) ^ n *
              (((q * (n : ℝ) + 1) / 2) ^ (1 / q) * (2 / (q * (n : ℝ) + 1)) ^ (1 / q)) := by
            rw [hprod]
        _ = ((q * (n : ℝ) + 1) / 2) ^ (1 / q) *
              (|c| * ((2 : ℝ) ^ n * (2 / (q * (n : ℝ) + 1)) ^ (1 / q))) := by ring

/-- Strict Nikolskii inequality on $\mathcal{P}_{n, 0}$ for finite $p$: whenever $n \ge 1$ and
$0 < q < p < \infty$, every $f \in \mathcal{P}_{n, 0}$ satisfies
$\|f\|_p < \left(\frac{q n + 1}{2}\right)^{1 / q - 1 / p} \|f\|_q$. -/
theorem iccLpNorm_lt_of_mem_unitDiskZeroFree_of_ne_top {n : ℕ} (hn : 1 ≤ n) {q p : ℝ≥0∞}
    (hq : 0 < q) (hqp : q < p) (hp : p ≠ ⊤) {f : ℝ[X]} (hf : f ∈ unitDiskZeroFree n) :
    iccLpNorm p f <
      ((q.toReal * (n : ℝ) + 1) / 2) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * iccLpNorm q f := by
  have hf0 : f ≠ 0 := ne_zero_of_mem_unitDiskZeroFree hf
  rcases mem_lorentzCone_or_neg_mem_of_mem_unitDiskZeroFree hf with hf' | hf'
  · exact iccLpNorm_lt_of_mem_lorentzCone_of_ne_top hn hq hqp hp hf' hf0
  · simpa only [iccLpNorm_neg] using
      iccLpNorm_lt_of_mem_lorentzCone_of_ne_top hn hq hqp hp hf' (neg_ne_zero.mpr hf0)

/-- Complete equality characterization in the Nikolskii inequality on $\mathcal{P}_{n, 0}$ across
all $0 < q < p \le \infty$: equality holds if and only if ($p = \infty$ or $n = 0$) and
$f = c (X + 1)^n$ or $f = c (X - 1)^n$ for some nonzero real constant $c \ne 0$. -/
theorem iccLpNorm_eq_iff_of_mem_unitDiskZeroFree {n : ℕ} {q p : ℝ≥0∞} (hq : 0 < q) (hqp : q < p)
    {f : ℝ[X]} (hf : f ∈ unitDiskZeroFree n) :
    iccLpNorm p f =
      ((q.toReal * (n : ℝ) + 1) / 2) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * iccLpNorm q f ↔
      (p = ⊤ ∨ n = 0) ∧ ∃ c : ℝ, c ≠ 0 ∧ (f = C c * (X + 1) ^ n ∨ f = C c * (X - 1) ^ n) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqt : q ≠ ⊤ := (hqp.trans_le le_top).ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hofReal_q : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hqt
  constructor
  · intro heq
    have hpn : p = ⊤ ∨ n = 0 := by
      by_contra hnot
      push Not at hnot
      exact (iccLpNorm_lt_of_mem_unitDiskZeroFree_of_ne_top (Nat.one_le_iff_ne_zero.mpr hnot.2)
        hq hqp hnot.1 hf).ne heq
    refine ⟨hpn, ?_⟩
    rcases hpn with rfl | rfl
    · rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, ← one_div] at heq
      exact (iccLpNorm_top_eq_iff_of_mem_unitDiskZeroFree hq_pos hf).mp
        (by simpa only [hofReal_q] using heq)
    · have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero (mem_unitDiskZeroFree_iff.mp hf).1
      have hfc : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : f.coeff 0 ≠ 0 := fun h0 ↦
        ne_zero_of_mem_unitDiskZeroFree hf (hfc.trans (by simp [h0]))
      exact ⟨f.coeff 0, hc0, Or.inl (by rw [pow_zero, mul_one]; exact hfc)⟩
  · rintro ⟨rfl | rfl, hc_ex⟩
    · rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, ← one_div]
      simpa only [hofReal_q] using
        (iccLpNorm_top_eq_iff_of_mem_unitDiskZeroFree hq_pos hf).mpr hc_ex
    · obtain ⟨c, -, rfl | rfl⟩ := hc_ex <;>
        simpa using iccLpNorm_const_nikolskii_eq hq hqp c

/-- Necessary condition for equality in the Nikolskii inequality on $\mathcal{P}_{n, 0}$ across all
exponents $0 < q < p \le \infty$: if equality holds, then $f = c (X + 1)^n$ or $f = c (X - 1)^n$ for
some nonzero real constant $c \ne 0$. -/
theorem exists_eq_C_mul_pow_of_iccLpNorm_eq_of_mem_unitDiskZeroFree {n : ℕ} {q p : ℝ≥0∞}
    (hq : 0 < q) (hqp : q < p) {f : ℝ[X]} (hf : f ∈ unitDiskZeroFree n)
    (heq : iccLpNorm p f =
      ((q.toReal * (n : ℝ) + 1) / 2) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * iccLpNorm q f) :
    ∃ c : ℝ, c ≠ 0 ∧ (f = C c * (X + 1) ^ n ∨ f = C c * (X - 1) ^ n) :=
  ((iccLpNorm_eq_iff_of_mem_unitDiskZeroFree hq hqp hf).mp heq).2

/-- Concrete degree-$1$ witness in $\mathcal{P}_{1, 0}$ showing that $X + 1 \in \mathcal{P}_{1, 0}$
satisfies a strict Nikolskii inequality for finite exponents $(q, p) = (1, 2)$. -/
theorem X_add_one_unitDiskZeroFree_finite_strict :
    (X + 1 : ℝ[X]) ∈ unitDiskZeroFree 1 ∧
      iccLpNorm 2 (X + 1 : ℝ[X]) <
        (((1 : ℝ≥0∞).toReal * (1 : ℝ) + 1) / 2) ^
            (((1 : ℝ≥0∞)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal) *
          iccLpNorm 1 (X + 1 : ℝ[X]) :=
  ⟨by simpa using pow_X_add_one_mem_unitDiskZeroFree (le_refl 1),
    X_add_one_nikolskii_finite_strict.2⟩

end Papers.arxiv_1406_2843

end
