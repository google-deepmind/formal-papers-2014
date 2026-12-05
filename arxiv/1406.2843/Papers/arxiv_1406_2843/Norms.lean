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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Polynomial

/-!
# $L^p([-1, 1])$ and Uniform Norms of Real Polynomials

This module defines the $L^p([-1, 1])$ norm/quasinorm (`Papers.«arxiv-1406.2843».iccLpNorm`) of a
real polynomial $f \in \mathbb{R}[X]$ for $p \in [0, \infty]$ with respect to Lebesgue measure
restricted to $[-1, 1]$, establishes its basic algebraic, positivity, reflection, and definiteness
properties, bridges it to interval integrals for $0 < p < \infty$ and to the supremum / attained
maximum on $[-1, 1]$ for $p = \infty$, and evaluates it in closed form on the endpoint power
polynomials $(X + 1)^d$, $(1 - X)^d$, $(X - 1)^d$, and their shifted counterparts
$(X + 1)^d - 2^{d - 1}$ and $\pm((1 - X)^d - 2^{d - 1})$.

## Main declarations

- **Canonical $L^p([-1, 1])$ / $L^\infty([-1, 1])$ polynomial norm/quasinorm**:
  - `Papers.«arxiv-1406.2843».iccLpNorm`, `Papers.«arxiv-1406.2843».iccLpNorm_def`,
    `Papers.«arxiv-1406.2843».memLp_eval_restrict_Icc`.
  - `Papers.«arxiv-1406.2843».iccLpNorm_zero`, `Papers.«arxiv-1406.2843».iccLpNorm_neg`,
    `Papers.«arxiv-1406.2843».iccLpNorm_C_mul`, `Papers.«arxiv-1406.2843».iccLpNorm_nonneg`,
    `Papers.«arxiv-1406.2843».iccLpNorm_const`, `Papers.«arxiv-1406.2843».iccLpNorm_comp_neg_X`,
    `Papers.«arxiv-1406.2843».iccLpNorm_eq_zero_iff`,
    `Papers.«arxiv-1406.2843».iccLpNorm_pos_of_ne_zero`.
- **Interval-integral and uniform-norm bridges**:
  - `Papers.«arxiv-1406.2843».iccLpNorm_eq_integral_rpow`,
    `Papers.«arxiv-1406.2843».rpow_iccLpNorm_toReal`,
    `Papers.«arxiv-1406.2843».iccLpNorm_ofReal_eq_integral`,
    `Papers.«arxiv-1406.2843».rpow_iccLpNorm_ofReal`,
    `Papers.«arxiv-1406.2843».iccLpNorm_one_eq_integral`.
  - `Papers.«arxiv-1406.2843».abs_eval_le_iccLpNorm_top`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_le_iff`,
    `Papers.«arxiv-1406.2843».exists_mem_Icc_abs_eval_eq_iccLpNorm_top`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_eq_sSup`.
- **Closed-form evaluations on extremal polynomials**:
  - `Papers.«arxiv-1406.2843».integral_rpow_add_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_pow_X_add_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_ofReal_pow_X_add_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_ofReal_pow_one_sub_X`,
    `Papers.«arxiv-1406.2843».iccLpNorm_ofReal_pow_X_sub_one`.
  - `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_X_add_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_one_sub_X`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_X_sub_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_X_add_one_sub_two_pow`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_one_sub_X_sub_two_pow`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_two_pow_sub_pow_one_sub_X`.

## Source correspondence

- `main.tex` (`arXiv:1406.2843v1`):
  - Section 1 (lines 66–67, uniform norm $\|f\|_{[-1, 1]}$) and Section 2 (line 197,
    $\|f\|_p = (\int_{-1}^1 |f(x)|^p \, dx)^{1/p}$ for $p > 0$ and
    $\|f\|_\infty = \max_{x \in [-1, 1]} |f(x)|$): `Papers.«arxiv-1406.2843».iccLpNorm`,
    `Papers.«arxiv-1406.2843».iccLpNorm_def`, `Papers.«arxiv-1406.2843».memLp_eval_restrict_Icc`,
    `Papers.«arxiv-1406.2843».iccLpNorm_zero`, `Papers.«arxiv-1406.2843».iccLpNorm_neg`,
    `Papers.«arxiv-1406.2843».iccLpNorm_C_mul`, `Papers.«arxiv-1406.2843».iccLpNorm_nonneg`,
    `Papers.«arxiv-1406.2843».iccLpNorm_const`, `Papers.«arxiv-1406.2843».iccLpNorm_comp_neg_X`,
    `Papers.«arxiv-1406.2843».iccLpNorm_eq_zero_iff`,
    `Papers.«arxiv-1406.2843».iccLpNorm_pos_of_ne_zero`,
    `Papers.«arxiv-1406.2843».iccLpNorm_eq_integral_rpow`,
    `Papers.«arxiv-1406.2843».rpow_iccLpNorm_toReal`,
    `Papers.«arxiv-1406.2843».iccLpNorm_ofReal_eq_integral`,
    `Papers.«arxiv-1406.2843».rpow_iccLpNorm_ofReal`,
    `Papers.«arxiv-1406.2843».iccLpNorm_one_eq_integral`,
    `Papers.«arxiv-1406.2843».abs_eval_le_iccLpNorm_top`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_le_iff`,
    `Papers.«arxiv-1406.2843».exists_mem_Icc_abs_eval_eq_iccLpNorm_top`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_eq_sSup`.
  - Section 2 extremal polynomial norms for Theorems 2.1–2.5 (lines 209, 217, 227, 236, 248):
    `Papers.«arxiv-1406.2843».integral_rpow_add_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_pow_X_add_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_ofReal_pow_X_add_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_ofReal_pow_one_sub_X`,
    `Papers.«arxiv-1406.2843».iccLpNorm_ofReal_pow_X_sub_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_X_add_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_one_sub_X`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_X_sub_one`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_X_add_one_sub_two_pow`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_pow_one_sub_X_sub_two_pow`,
    `Papers.«arxiv-1406.2843».iccLpNorm_top_two_pow_sub_pow_one_sub_X`.
-/

public section

open Polynomial
open scoped ENNReal Polynomial

namespace Papers.arxiv_1406_2843

/-- The $L^p([-1, 1])$ norm (or quasinorm for $0 < p < 1$) of a real polynomial
$f \in \mathbb{R}[X]$ with respect to Lebesgue measure restricted to $[-1, 1]$, covering both
finite exponents $p$ and the uniform norm at $p = \infty$. -/
noncomputable def iccLpNorm (p : ℝ≥0∞) (f : ℝ[X]) : ℝ :=
  MeasureTheory.lpNorm (fun x : ℝ ↦ f.eval x) p (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- Explicit unfolding equation for `Papers.«arxiv-1406.2843».iccLpNorm`. -/
theorem iccLpNorm_def (p : ℝ≥0∞) (f : ℝ[X]) :
    iccLpNorm p f =
      MeasureTheory.lpNorm (fun x : ℝ ↦ f.eval x) p
        (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  rw [iccLpNorm]

/-- Every real polynomial belongs to $L^p([-1, 1])$ for every exponent $p \in [0, \infty]$. -/
theorem memLp_eval_restrict_Icc (p : ℝ≥0∞) (f : ℝ[X]) :
    MeasureTheory.MemLp (fun x : ℝ ↦ f.eval x) p
      (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn f.continuous.continuousOn
  exact MeasureTheory.MemLp.of_bound f.continuous.aestronglyMeasurable M
    ((MeasureTheory.ae_restrict_mem measurableSet_Icc).mono hM)

/-- The $L^p([-1, 1])$ norm of the zero polynomial is $0$. -/
@[scoped simp]
theorem iccLpNorm_zero (p : ℝ≥0∞) : iccLpNorm p (0 : ℝ[X]) = 0 := by
  simp [iccLpNorm_def]

/-- Negating a real polynomial preserves its $L^p([-1, 1])$ norm. -/
@[scoped simp]
theorem iccLpNorm_neg (p : ℝ≥0∞) (f : ℝ[X]) : iccLpNorm p (-f) = iccLpNorm p f := by
  simpa only [iccLpNorm_def, eval_neg] using
    MeasureTheory.lpNorm_fun_neg (fun x : ℝ ↦ f.eval x) p
      (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- Scaling a real polynomial by a constant $c \in \mathbb{R}$ multiplies its $L^p([-1, 1])$ norm
by $|c|$. -/
theorem iccLpNorm_C_mul (p : ℝ≥0∞) (c : ℝ) (f : ℝ[X]) :
    iccLpNorm p (C c * f) = |c| * iccLpNorm p f := by
  have hfun : (fun x : ℝ ↦ (C c * f).eval x) = c • (fun x : ℝ ↦ f.eval x) := by
    ext x
    simp [Pi.smul_apply]
  rw [iccLpNorm_def, hfun, MeasureTheory.lpNorm_const_smul]
  simp [iccLpNorm_def]

/-- The $L^p([-1, 1])$ norm of any real polynomial is nonnegative. -/
theorem iccLpNorm_nonneg (p : ℝ≥0∞) (f : ℝ[X]) : 0 ≤ iccLpNorm p f := by
  rw [iccLpNorm_def]
  exact MeasureTheory.lpNorm_nonneg

/-- For $p \ne 0$, the $L^p([-1, 1])$ norm of a constant polynomial $C(c)$ equals
$|c| \cdot 2^{(p^{-1}).\mathrm{toReal}}$. -/
theorem iccLpNorm_const {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) :
    iccLpNorm p (C c : ℝ[X]) = |c| * (2 : ℝ) ^ (p⁻¹).toReal := by
  let μ := MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hμ : μ ≠ 0 := by
    intro h0
    have huniv : μ Set.univ = 0 := by simp [h0]
    rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc] at huniv
    norm_num at huniv
  have heval : (fun x : ℝ ↦ (C c : ℝ[X]).eval x) = fun _ : ℝ ↦ c := by
    ext x
    simp
  rw [iccLpNorm_def, heval, MeasureTheory.lpNorm_const hp hμ c, Real.norm_eq_abs,
    MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_inv]
  norm_num

/-- Precomposing a real polynomial with $-X$ preserves its $L^p([-1, 1])$ norm. -/
theorem iccLpNorm_comp_neg_X (p : ℝ≥0∞) (f : ℝ[X]) : iccLpNorm p (f.comp (-X)) = iccLpNorm p f := by
  let μ := MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hpre : (Neg.neg ⁻¹' Set.Icc (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, neg_le, neg_neg, and_comm]
  have hmp : MeasureTheory.MeasurePreserving Neg.neg μ μ := by
    simpa only [μ, hpre] using
      (MeasureTheory.Measure.measurePreserving_neg MeasureTheory.volume).restrict_preimage_emb
        measurableEmbedding_neg (Set.Icc (-1 : ℝ) 1)
  have hfun : (fun x : ℝ ↦ (f.comp (-X)).eval x) = (fun x : ℝ ↦ f.eval x) ∘ Neg.neg := by
    ext x
    simp
  rw [iccLpNorm_def, iccLpNorm_def, hfun, ← MeasureTheory.toReal_eLpNorm,
    ← MeasureTheory.toReal_eLpNorm,
    MeasureTheory.eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable hmp]

/-- For $p \ne 0$, the $L^p([-1, 1])$ norm of a real polynomial vanishes if and only if the
polynomial is zero. -/
theorem iccLpNorm_eq_zero_iff {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℝ[X]} :
    iccLpNorm p f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [iccLpNorm_def, MeasureTheory.lpNorm_eq_zero (memLp_eval_restrict_Icc p f) hp] at h
    have heq := MeasureTheory.Measure.eqOn_Icc_of_ae_eq MeasureTheory.volume
      (by norm_num : (-1 : ℝ) ≠ 1) h f.continuous.continuousOn continuousOn_const
    exact f.eq_zero_of_infinite_isRoot
      ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ heq hx)
  · rintro rfl
    exact iccLpNorm_zero p

/-- For $p \ne 0$, any nonzero real polynomial has strictly positive $L^p([-1, 1])$ norm. -/
theorem iccLpNorm_pos_of_ne_zero {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℝ[X]} (hf : f ≠ 0) :
    0 < iccLpNorm p f :=
  (iccLpNorm_nonneg p f).lt_of_ne' ((iccLpNorm_eq_zero_iff hp).not.mpr hf)

/-- For $0 < p < \infty$, the $L^p([-1, 1])$ norm of a real polynomial $f$ equals
$\left(\int_{-1}^1 |f(x)|^{p.\mathrm{toReal}} \, dx\right)^{1 / p.\mathrm{toReal}}$. -/
theorem iccLpNorm_eq_integral_rpow {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (f : ℝ[X]) :
    iccLpNorm p f = (∫ x in (-1 : ℝ)..1, |f.eval x| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [iccLpNorm_def,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hp₀ hp f.continuous.aestronglyMeasurable,
    one_div, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp only [Real.norm_eq_abs]

/-- For $0 < p < \infty$, raising the $L^p([-1, 1])$ norm of $f$ to $p.\mathrm{toReal}$ recovers
the interval integral $\int_{-1}^1 |f(x)|^{p.\mathrm{toReal}} \, dx$. -/
theorem rpow_iccLpNorm_toReal {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (f : ℝ[X]) :
    (iccLpNorm p f) ^ p.toReal = ∫ x in (-1 : ℝ)..1, |f.eval x| ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hint_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, |f.eval x| ^ p.toReal :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [iccLpNorm_eq_integral_rpow hp₀ hp f, ← Real.rpow_mul hint_nonneg,
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- For a positive real exponent $q > 0$, the $L^q([-1, 1])$ norm of $f$ equals
$\left(\int_{-1}^1 |f(x)|^q \, dx\right)^{1 / q}$. -/
theorem iccLpNorm_ofReal_eq_integral {q : ℝ} (hq : 0 < q) (f : ℝ[X]) :
    iccLpNorm (ENNReal.ofReal q) f = (∫ x in (-1 : ℝ)..1, |f.eval x| ^ q) ^ (1 / q) := by
  rw [iccLpNorm_eq_integral_rpow (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top f,
    ENNReal.toReal_ofReal hq.le]

/-- For a positive real exponent $q > 0$, raising the $L^q([-1, 1])$ norm of $f$ to $q$ gives
$\int_{-1}^1 |f(x)|^q \, dx$. -/
theorem rpow_iccLpNorm_ofReal {q : ℝ} (hq : 0 < q) (f : ℝ[X]) :
    (iccLpNorm (ENNReal.ofReal q) f) ^ q = ∫ x in (-1 : ℝ)..1, |f.eval x| ^ q := by
  simpa [ENNReal.toReal_ofReal hq.le] using
    rpow_iccLpNorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top f

/-- The $L^1([-1, 1])$ norm of a real polynomial $f$ equals $\int_{-1}^1 |f(x)| \, dx$. -/
theorem iccLpNorm_one_eq_integral (f : ℝ[X]) :
    iccLpNorm 1 f = ∫ x in (-1 : ℝ)..1, |f.eval x| := by
  rw [iccLpNorm_def, MeasureTheory.lpNorm_one_eq_integral_norm f.continuous.aestronglyMeasurable,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp only [Real.norm_eq_abs]

/-- For every point $x \in [-1, 1]$, $|f(x)|$ is bounded above by the $L^\infty([-1, 1])$ norm of
$f$. -/
theorem abs_eval_le_iccLpNorm_top {f : ℝ[X]} {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |f.eval x| ≤ iccLpNorm ⊤ f := by
  have hae : ∀ᵐ y ∂MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1),
      |f.eval y| ≤ iccLpNorm ⊤ f := by
    simpa only [Real.norm_eq_abs, iccLpNorm_def] using
      MeasureTheory.ae_le_lpNorm_exponent_top (memLp_eval_restrict_Icc ⊤ f)
  have hsup : (fun y : ℝ ↦ |f.eval y| ⊔ iccLpNorm ⊤ f) =ᵐ[
      MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)] fun _ : ℝ ↦ iccLpNorm ⊤ f :=
    hae.mono fun _ hy ↦ sup_eq_right.2 hy
  have heq := MeasureTheory.Measure.eqOn_Icc_of_ae_eq MeasureTheory.volume
    (by norm_num : (-1 : ℝ) ≠ 1) hsup
    (f.continuous.abs.sup continuous_const).continuousOn continuousOn_const hx
  exact sup_eq_right.1 heq

/-- For $M \ge 0$, the $L^\infty([-1, 1])$ norm of $f$ is at most $M$ if and only if
$|f(x)| \le M$ for every $x \in [-1, 1]$. -/
theorem iccLpNorm_top_le_iff {f : ℝ[X]} {M : ℝ} (hM : 0 ≤ M) :
    iccLpNorm ⊤ f ≤ M ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| ≤ M := by
  let μ := MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)
  refine ⟨fun h x hx ↦ (abs_eval_le_iccLpNorm_top hx).trans h, fun h ↦ ?_⟩
  rw [iccLpNorm_def, ← MeasureTheory.toReal_eLpNorm]
  refine ENNReal.toReal_le_of_le_ofReal hM ?_
  rw [MeasureTheory.eLpNorm_exponent_top f.continuous.aestronglyMeasurable,
    MeasureTheory.eLpNormEssSup]
  refine essSup_le_of_ae_le (ENNReal.ofReal M) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h x hx)

/-- Every real polynomial $f$ attains its $L^\infty([-1, 1])$ norm in absolute value at some point
of $[-1, 1]$. -/
theorem exists_mem_Icc_abs_eval_eq_iccLpNorm_top (f : ℝ[X]) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| = iccLpNorm ⊤ f := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) f.continuous.abs.continuousOn
  refine ⟨x, hx, le_antisymm (abs_eval_le_iccLpNorm_top hx) ?_⟩
  exact (iccLpNorm_top_le_iff (abs_nonneg _)).2 fun y hy ↦ hmax hy

/-- The $L^\infty([-1, 1])$ norm of a real polynomial $f$ equals $\sup_{x \in [-1, 1]} |f(x)|$. -/
theorem iccLpNorm_top_eq_sSup (f : ℝ[X]) :
    iccLpNorm ⊤ f = sSup ((fun x : ℝ ↦ |f.eval x|) '' Set.Icc (-1) 1) := by
  obtain ⟨x₀, hx₀, heq⟩ := exists_mem_Icc_abs_eval_eq_iccLpNorm_top f
  refine le_antisymm ?_ ?_
  · rw [← heq]
    exact le_csSup (isCompact_Icc.image f.continuous.abs).bddAbove
      (Set.mem_image_of_mem _ hx₀)
  · refine csSup_le ((Set.nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact abs_eval_le_iccLpNorm_top hx

/-- For every real exponent $r \ge 0$, $\int_{-1}^1 (x + 1)^r \, dx = 2^{r + 1} / (r + 1)$. -/
theorem integral_rpow_add_one {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in (-1 : ℝ)..1, (x + 1) ^ r = (2 : ℝ) ^ (r + 1) / (r + 1) := by
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x ^ r) 1,
    integral_rpow (Or.inl (by linarith))]
  norm_num
  rw [Real.zero_rpow (by linarith), sub_zero]

/-- Closed-form $L^p([-1, 1])$ norm of $(X + 1)^d$ for $0 < p < \infty$:
$\|(X + 1)^d\|_p =
  2^d \left(\frac{2}{p.\mathrm{toReal} \cdot d + 1}\right)^{1 / p.\mathrm{toReal}}$. -/
theorem iccLpNorm_pow_X_add_one {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (d : ℕ) :
    iccLpNorm p ((X + 1 : ℝ[X]) ^ d) =
      (2 : ℝ) ^ d * (2 / (p.toReal * (d : ℝ) + 1)) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hpd_nonneg : 0 ≤ p.toReal * (d : ℝ) := by positivity
  rw [iccLpNorm_eq_integral_rpow hp₀ hp]
  have hcongr : (∫ x in (-1 : ℝ)..1, |((X + 1 : ℝ[X]) ^ d).eval x| ^ p.toReal) =
      ∫ x in (-1 : ℝ)..1, (x + 1) ^ (p.toReal * (d : ℝ)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx0 : 0 ≤ x + 1 := by linarith [hx.1]
    simp only [eval_pow, eval_add, eval_X, eval_one, abs_of_nonneg (pow_nonneg hx0 d)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, mul_comm]
  rw [hcongr, integral_rpow_add_one hpd_nonneg]
  have hsplit : (2 : ℝ) ^ (p.toReal * (d : ℝ) + 1) / (p.toReal * (d : ℝ) + 1) =
      (2 : ℝ) ^ (p.toReal * (d : ℝ)) * (2 / (p.toReal * (d : ℝ) + 1)) := by
    rw [Real.rpow_add two_pos, Real.rpow_one, mul_div_assoc]
  rw [hsplit, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le]
  have hexp : p.toReal * (d : ℝ) * (1 / p.toReal) = (d : ℝ) := by
    field_simp [hp_pos.ne']
  rw [hexp, Real.rpow_natCast]

/-- Closed-form $L^q([-1, 1])$ norm of $(X + 1)^d$ for a real exponent $q > 0$:
$\|(X + 1)^d\|_q = 2^d \left(\frac{2}{q d + 1}\right)^{1 / q}$. -/
theorem iccLpNorm_ofReal_pow_X_add_one {q : ℝ} (hq : 0 < q) (d : ℕ) :
    iccLpNorm (ENNReal.ofReal q) ((X + 1 : ℝ[X]) ^ d) =
      (2 : ℝ) ^ d * (2 / (q * (d : ℝ) + 1)) ^ (1 / q) := by
  simpa [ENNReal.toReal_ofReal hq.le] using
    iccLpNorm_pow_X_add_one (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top d

/-- Closed-form $L^q([-1, 1])$ norm of $(1 - X)^d$ for a real exponent $q > 0$:
$\|(1 - X)^d\|_q = 2^d \left(\frac{2}{q d + 1}\right)^{1 / q}$. -/
theorem iccLpNorm_ofReal_pow_one_sub_X {q : ℝ} (hq : 0 < q) (d : ℕ) :
    iccLpNorm (ENNReal.ofReal q) ((1 - X : ℝ[X]) ^ d) =
      (2 : ℝ) ^ d * (2 / (q * (d : ℝ) + 1)) ^ (1 / q) := by
  have hcomp : (((X + 1 : ℝ[X]) ^ d).comp (-X)) = (1 - X : ℝ[X]) ^ d := by
    simp [sub_eq_neg_add]
  rw [← hcomp, iccLpNorm_comp_neg_X, iccLpNorm_ofReal_pow_X_add_one hq d]

/-- Closed-form $L^q([-1, 1])$ norm of $(X - 1)^d$ for a real exponent $q > 0$:
$\|(X - 1)^d\|_q = 2^d \left(\frac{2}{q d + 1}\right)^{1 / q}$. -/
theorem iccLpNorm_ofReal_pow_X_sub_one {q : ℝ} (hq : 0 < q) (d : ℕ) :
    iccLpNorm (ENNReal.ofReal q) ((X - 1 : ℝ[X]) ^ d) =
      (2 : ℝ) ^ d * (2 / (q * (d : ℝ) + 1)) ^ (1 / q) := by
  have hsign : (X - 1 : ℝ[X]) ^ d = C ((-1 : ℝ) ^ d) * (1 - X : ℝ[X]) ^ d := by
    rw [map_pow, map_neg, map_one, ← mul_pow]
    congr 1
    ring
  rw [hsign, iccLpNorm_C_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    iccLpNorm_ofReal_pow_one_sub_X hq d]

/-- The uniform norm of $(X + 1)^d$ on $[-1, 1]$ equals $2^d$. -/
@[scoped simp]
theorem iccLpNorm_top_pow_X_add_one (d : ℕ) : iccLpNorm ⊤ ((X + 1 : ℝ[X]) ^ d) = (2 : ℝ) ^ d := by
  refine le_antisymm ?_ ?_
  · refine (iccLpNorm_top_le_iff (by positivity)).2 fun x hx ↦ ?_
    have hx0 : 0 ≤ x + 1 := by linarith [hx.1]
    have hx2 : x + 1 ≤ 2 := by linarith [hx.2]
    simp only [eval_pow, eval_add, eval_X, eval_one, abs_of_nonneg (pow_nonneg hx0 d)]
    exact pow_le_pow_left₀ hx0 hx2 d
  · have h1 := abs_eval_le_iccLpNorm_top (f := (X + 1 : ℝ[X]) ^ d)
      (x := 1) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
    norm_num at h1
    exact h1

/-- The uniform norm of $(1 - X)^d$ on $[-1, 1]$ equals $2^d$. -/
@[scoped simp]
theorem iccLpNorm_top_pow_one_sub_X (d : ℕ) : iccLpNorm ⊤ ((1 - X : ℝ[X]) ^ d) = (2 : ℝ) ^ d := by
  have hcomp : (((X + 1 : ℝ[X]) ^ d).comp (-X)) = (1 - X : ℝ[X]) ^ d := by
    simp [sub_eq_neg_add]
  rw [← hcomp, iccLpNorm_comp_neg_X, iccLpNorm_top_pow_X_add_one]

/-- The uniform norm of $(X - 1)^d$ on $[-1, 1]$ equals $2^d$. -/
@[scoped simp]
theorem iccLpNorm_top_pow_X_sub_one (d : ℕ) : iccLpNorm ⊤ ((X - 1 : ℝ[X]) ^ d) = (2 : ℝ) ^ d := by
  have hsign : (X - 1 : ℝ[X]) ^ d = C ((-1 : ℝ) ^ d) * (1 - X : ℝ[X]) ^ d := by
    rw [map_pow, map_neg, map_one, ← mul_pow]
    congr 1
    ring
  rw [hsign, iccLpNorm_C_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    iccLpNorm_top_pow_one_sub_X]

/-- For $d \ge 1$, the uniform norm of $(X + 1)^d - 2^{d - 1}$ on $[-1, 1]$ equals $2^{d - 1}$. -/
theorem iccLpNorm_top_pow_X_add_one_sub_two_pow {d : ℕ} (hd : 1 ≤ d) :
    iccLpNorm ⊤ ((X + 1 : ℝ[X]) ^ d - C ((2 : ℝ) ^ (d - 1))) = (2 : ℝ) ^ (d - 1) := by
  have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    ring
  refine le_antisymm ?_ ?_
  · refine (iccLpNorm_top_le_iff (by positivity)).2 fun x hx ↦ ?_
    have hx0 : 0 ≤ x + 1 := by linarith [hx.1]
    have hx2 : x + 1 ≤ 2 := by linarith [hx.2]
    have hlo : 0 ≤ (x + 1) ^ d := pow_nonneg hx0 d
    have hhi : (x + 1) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ hx0 hx2 d
    simp only [eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_C]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 := abs_eval_le_iccLpNorm_top (f := (X + 1 : ℝ[X]) ^ d - C ((2 : ℝ) ^ (d - 1)))
      (x := 1) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
    simp only [eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_C] at h1
    have hval : |(1 + 1 : ℝ) ^ d - (2 : ℝ) ^ (d - 1)| = (2 : ℝ) ^ (d - 1) := by
      have hsub : (1 + 1 : ℝ) ^ d - (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ (d - 1) := by
        norm_num
        linarith
      rw [hsub, abs_of_nonneg (by positivity)]
    rwa [hval] at h1

/-- For $d \ge 1$, the uniform norm of $(1 - X)^d - 2^{d - 1}$ on $[-1, 1]$ equals $2^{d - 1}$. -/
theorem iccLpNorm_top_pow_one_sub_X_sub_two_pow {d : ℕ} (hd : 1 ≤ d) :
    iccLpNorm ⊤ ((1 - X : ℝ[X]) ^ d - C ((2 : ℝ) ^ (d - 1))) = (2 : ℝ) ^ (d - 1) := by
  have hcomp : (((X + 1 : ℝ[X]) ^ d - C ((2 : ℝ) ^ (d - 1))).comp (-X)) =
      (1 - X : ℝ[X]) ^ d - C ((2 : ℝ) ^ (d - 1)) := by
    simp [sub_eq_neg_add]
  rw [← hcomp, iccLpNorm_comp_neg_X, iccLpNorm_top_pow_X_add_one_sub_two_pow hd]

/-- For $d \ge 1$, the uniform norm of $2^{d - 1} - (1 - X)^d$ on $[-1, 1]$ equals $2^{d - 1}$. -/
theorem iccLpNorm_top_two_pow_sub_pow_one_sub_X {d : ℕ} (hd : 1 ≤ d) :
    iccLpNorm ⊤ (C ((2 : ℝ) ^ (d - 1)) - (1 - X : ℝ[X]) ^ d) = (2 : ℝ) ^ (d - 1) := by
  rw [← neg_sub, iccLpNorm_neg, iccLpNorm_top_pow_one_sub_X_sub_two_pow hd]

end Papers.arxiv_1406_2843

end
