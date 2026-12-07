module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v2),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_1407_4994.Defs

import PaperLib.Analysis.Fourier.JordanTest.Basic
import PaperLib.Analysis.Fourier.JordanTest.Convergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Auxiliary Antiderivatives, Oscillation Lower Bounds, and Box Limits (`arXiv:1407.4994v2`)

Dirichlet–Jordan Fourier analysis of `auxQ` and `auxG` on `[0, a]`: regularity, uniform bounds
Eq. (3.8), Fourier coefficients Eq. (3.5) and Eq. (3.11), oscillation lower bound
Eq. (3.15) (`rhoOsc_lower_bound`), uniform convergence of shifted partial Fourier sums,
and bilinear box integral limits (`tendsto_boxSum_fourierCoeffOn_mul`,
`tendsto_shiftedBoxSum_fourierCoeffOn_mul`, `integral_auxQ_sub_sq_mul_q_eq_zero`).

## Source correspondence

- `main.tex` (`arXiv:1407.4994v2`): Section 3, equations
  Eq. (3.5), Eq. (3.6), Eq. (3.8), Eq. (3.11), and Eq. (3.15).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Interval Real Topology

namespace Papers.arxiv_1407_4994

/-! ### 1. Regularity, Bounds, Fourier Coefficients of `auxQ`/`auxG`, and Eq. (3.15) -/

section AntiderivativeRegularity

/-- Complex-cast potential `t ↦ (q t : ℂ)` is interval integrable on `[0, a]`. -/
theorem intervalIntegrable_ofReal_q {a : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    IntervalIntegrable (fun t ↦ (q t : ℂ)) volume 0 a :=
  ⟨Complex.ofRealCLM.integrable_comp hq.1, Complex.ofRealCLM.integrable_comp hq.2⟩

/-- Weighted mode `t ↦ (q t : ℂ) * fourier n (t : AddCircle a)` is interval integrable. -/
theorem intervalIntegrable_q_mul_fourier {a : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (n : ℤ) :
    IntervalIntegrable (fun t ↦ (q t : ℂ) * fourier n (t : AddCircle a)) volume 0 a :=
  (intervalIntegrable_ofReal_q hq).mul_continuousOn
    ((fourier n).continuous.comp (AddCircle.continuous_mk' a)).continuousOn

private lemma intervalIntegrable_q_mul_star_fourier {a : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (n : ℤ) :
    IntervalIntegrable (fun t ↦ (q t : ℂ) * star (fourier n (t : AddCircle a))) volume 0 a := by
  simpa only [Complex.star_def, ← fourier_neg] using intervalIntegrable_q_mul_fourier hq (-n)

/-- Signed-frequency bound for partial Fourier integrals of `q` by `rhoOsc a q n.natAbs`. -/
theorem norm_integral_fourier_int_le_rhoOsc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖∫ t in (0 : ℝ)..x, (q t : ℂ) * fourier n (t : AddCircle a)‖ ≤ rhoOsc a q n.natAbs := by
  by_cases hn : 0 ≤ n
  · rw [← Int.natAbs_of_nonneg hn]
    exact norm_integral_fourier_pos_le_rhoOsc ha hq n.natAbs hx
  · have hcast : -(n.natAbs : ℤ) = n := by omega
    rw [← hcast, Int.natAbs_neg, Int.natAbs_natCast,
      show (fun t : ℝ ↦ (q t : ℂ) * fourier (-(n.natAbs : ℤ)) (t : AddCircle a)) =
        fun t ↦ (q t : ℂ) * star (fourier (n.natAbs : ℤ) (t : AddCircle a)) from
          funext fun t ↦ by rw [Complex.star_def, ← fourier_neg] ]
    exact norm_integral_fourier_le_rhoOsc ha hq n.natAbs hx

/-- Fourier coefficient bound `‖fourierCoeffQ a q n‖ ≤ a⁻¹ * rhoOsc a q n.natAbs`. -/
theorem norm_fourierCoeffQ_int_le_rhoOsc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (n : ℤ) :
    ‖fourierCoeffQ a q n‖ ≤ a⁻¹ * rhoOsc a q n.natAbs := by
  rw [fourierCoeffQ_def, innerOn_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha.le)
  rw [show (fun t : ℝ ↦ (q t : ℂ) * star (fourier n (t : AddCircle a))) =
    fun t ↦ (q t : ℂ) * fourier (-n) (t : AddCircle a) from
      funext fun t ↦ by rw [Complex.star_def, ← fourier_neg], ← Int.natAbs_neg n]
  exact norm_integral_fourier_int_le_rhoOsc ha hq (-n) (right_mem_Icc.mpr ha.le)

private lemma norm_sub_mean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 < a) {f : ℝ → E} {M : ℝ}
    (hf : ∀ y ∈ Icc 0 a, ‖f y‖ ≤ M) {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖f x - a⁻¹ • ∫ y in (0 : ℝ)..a, f y‖ ≤ 2 * M := by
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a)
    fun y hy ↦ hf y (Ioc_subset_Icc_self (uIoc_of_le ha.le ▸ hy))
  rw [sub_zero, abs_of_pos ha] at hint
  have hmean : ‖a⁻¹ • ∫ y in (0 : ℝ)..a, f y‖ ≤ M := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr ha.le)).trans_eq
      (by field_simp [ha.ne'])
  exact (norm_sub_le _ _).trans ((add_le_add (hf x hx) hmean).trans_eq (by ring))

/-- Uniform bound `‖auxQ a q x‖ ≤ a⁻¹ * ∫₀ᵃ |q|` on `[0, a]`. -/
theorem norm_auxQ_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 a)
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖auxQ a q x‖ ≤ a⁻¹ * ∫ t in (0 : ℝ)..a, |q t| := by
  rw [auxQ_def, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ha)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha.le)
  calc |∫ t in (0 : ℝ)..x, q t| ≤ ∫ t in (0 : ℝ)..x, |q t| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ t in (0 : ℝ)..a, |q t| := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le ha.le]
        exact setIntegral_mono_set hq.abs.1 (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Ioc_subset_Ioc_right hx.2).eventuallySubset

/-- Uniform bound on `auxQ a q x - auxQZero a q` on `[0, a]`. -/
theorem norm_auxQ_sub_auxQZero_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖auxQ a q x - auxQZero a q‖ ≤ 2 * a⁻¹ * ∫ t in (0 : ℝ)..a, |q t| := by
  rw [auxQZero_def]
  exact (norm_sub_mean_le ha (fun _ hy ↦ norm_auxQ_le ha hq hy) hx).trans_eq (by ring)

/-- Uniform bound `‖auxG a q N x‖ ≤ 2 * a⁻¹ * rhoOsc a q N.natAbs` on `[0, a]`. -/
theorem norm_auxG_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 a)
    (N : ℤ) {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖auxG a q N x‖ ≤ 2 * a⁻¹ * rhoOsc a q N.natAbs := by
  rw [auxG_def]
  have h1 : ‖(a : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, (q t : ℂ) * star (fourier N (t : AddCircle a))‖ ≤
      a⁻¹ * rhoOsc a q N.natAbs := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha.le)
    rw [show (fun t : ℝ ↦ (q t : ℂ) * star (fourier N (t : AddCircle a))) =
      fun t ↦ (q t : ℂ) * fourier (-N) (t : AddCircle a) from
        funext fun t ↦ by rw [Complex.star_def, ← fourier_neg], ← Int.natAbs_neg N]
    exact norm_integral_fourier_int_le_rhoOsc ha hq (-N) hx
  have h2 : ‖(a : ℂ)⁻¹ * fourierCoeffQ a q N * (x : ℂ)‖ ≤ a⁻¹ * rhoOsc a q N.natAbs := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Complex.norm_real, Real.norm_of_nonneg hx.1]
    calc a⁻¹ * ‖fourierCoeffQ a q N‖ * x
        ≤ a⁻¹ * (a⁻¹ * rhoOsc a q N.natAbs) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (norm_fourierCoeffQ_int_le_rhoOsc ha hq N) (inv_nonneg.mpr ha.le)) hx.1
      _ ≤ a⁻¹ * (a⁻¹ * rhoOsc a q N.natAbs) * a := mul_le_mul_of_nonneg_left hx.2
          (mul_nonneg (inv_nonneg.mpr ha.le)
            (mul_nonneg (inv_nonneg.mpr ha.le) (rhoOsc_nonneg a q N.natAbs)))
      _ = a⁻¹ * rhoOsc a q N.natAbs := by field_simp [ha.ne']
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Uniform bound on `auxG a q N x - auxGZero a q N` on `[0, a]`. -/
theorem norm_auxG_sub_auxGZero_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) {x : ℝ} (hx : x ∈ Icc 0 a) :
    ‖auxG a q N x - auxGZero a q N‖ ≤ 4 * a⁻¹ * rhoOsc a q N.natAbs := by
  rw [auxGZero_def, show (a : ℂ)⁻¹ * ∫ y in (0 : ℝ)..a, auxG a q N y =
    a⁻¹ • ∫ y in (0 : ℝ)..a, auxG a q N y by rw [Complex.real_smul, Complex.ofReal_inv] ]
  exact (norm_sub_mean_le ha (fun _ hy ↦ norm_auxG_le ha hq N hy) hx).trans_eq (by ring)

/-- For mean-zero `q`, the `0`-th auxiliary antiderivative `auxG a q 0` equals `auxQ a q`. -/
theorem auxG_zero_eq_auxQ {a : ℝ} {q : ℝ → ℝ} (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (x : ℝ) : auxG a q 0 x = (auxQ a q x : ℂ) := by
  rw [auxG_def, auxQ_def, fourierCoeffQ_zero_of_integral_zero q hq0]
  simp only [fourier_zero, star_one, mul_one, mul_zero, zero_mul, sub_zero,
    intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]

/-- For mean-zero `q`, `auxG a q 0 - auxGZero a q 0` equals `auxQ a q - auxQZero a q`. -/
theorem auxG_zero_sub_eq_auxQ_sub {a : ℝ} {q : ℝ → ℝ}
    (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) (x : ℝ) :
    auxG a q 0 x - auxGZero a q 0 = ((auxQ a q x - auxQZero a q : ℝ) : ℂ) := by
  have hG0 : auxGZero a q 0 = (auxQZero a q : ℂ) := by
    rw [auxGZero_def, auxQZero_def, show ∫ y in (0 : ℝ)..a, auxG a q 0 y =
      ((∫ y in (0 : ℝ)..a, auxQ a q y : ℝ) : ℂ) from by
        rw [← intervalIntegral.integral_ofReal]
        exact intervalIntegral.integral_congr fun y _ ↦ auxG_zero_eq_auxQ hq0 y,
      Complex.ofReal_mul, Complex.ofReal_inv]
  rw [auxG_zero_eq_auxQ hq0 x, hG0, ← Complex.ofReal_sub]

/-- `auxQ a q` is absolutely continuous on `[0, a]`. -/
theorem absolutelyContinuousOnInterval_auxQ {a : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    AbsolutelyContinuousOnInterval (auxQ a q) 0 a :=
  ((hq.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_mul a⁻¹).congr
    fun x _ ↦ (auxQ_def a q x).symm

/-- `auxQ a q - auxQZero a q` (cast to `ℂ`) is absolutely continuous on `[0, a]`. -/
theorem absolutelyContinuousOnInterval_auxQ_sub {a : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    AbsolutelyContinuousOnInterval (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) 0 a :=
  Complex.isometry_ofReal.lipschitzWith.comp_absolutelyContinuousOnInterval
    ((absolutelyContinuousOnInterval_auxQ hq).sub
      (LipschitzWith.const (auxQZero a q)).lipschitzOnWith.absolutelyContinuousOnInterval)

/-- `auxQ a q - auxQZero a q` (cast to `ℂ`) is continuous on `[0, a]`. -/
theorem continuousOn_auxQ_sub {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    ContinuousOn (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) (Icc 0 a) :=
  ((absolutelyContinuousOnInterval_auxQ_sub hq).continuousOn_and_boundedVariationOn_Icc ha.le).1

/-- `auxQ a q - auxQZero a q` (cast to `ℂ`) has bounded variation on `[0, a]`. -/
theorem boundedVariationOn_auxQ_sub {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    BoundedVariationOn (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) (Icc 0 a) :=
  ((absolutelyContinuousOnInterval_auxQ_sub hq).continuousOn_and_boundedVariationOn_Icc ha.le).2

/-- `auxG a q N` is absolutely continuous on `[0, a]`. -/
theorem absolutelyContinuousOnInterval_auxG {a : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) :
    AbsolutelyContinuousOnInterval (auxG a q N) 0 a := by
  have h1 := ((intervalIntegrable_q_mul_star_fourier
    hq N).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_smul (a : ℂ)⁻¹
  have hlin : AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ (a : ℂ)⁻¹ * fourierCoeffQ a q N * (x : ℂ)) 0 a :=
    (ContDiff.mul contDiff_const
      Complex.ofRealCLM.contDiff).contDiffOn.absolutelyContinuousOnInterval
  exact (h1.sub hlin).congr fun x _ ↦ (auxG_def a q N x).symm

/-- `auxG a q N - auxGZero a q N` is absolutely continuous on `[0, a]`. -/
theorem absolutelyContinuousOnInterval_auxG_sub {a : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) :
    AbsolutelyContinuousOnInterval (fun x ↦ auxG a q N x - auxGZero a q N) 0 a :=
  (absolutelyContinuousOnInterval_auxG hq N).sub
    (LipschitzWith.const (auxGZero a q N)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- `auxG a q N - auxGZero a q N` is continuous on `[0, a]`. -/
theorem continuousOn_auxG_sub {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) :
    ContinuousOn (fun x ↦ auxG a q N x - auxGZero a q N) (Icc 0 a) :=
  ((absolutelyContinuousOnInterval_auxG_sub hq N).continuousOn_and_boundedVariationOn_Icc ha.le).1

/-- `auxG a q N - auxGZero a q N` has bounded variation on `[0, a]`. -/
theorem boundedVariationOn_auxG_sub {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) :
    BoundedVariationOn (fun x ↦ auxG a q N x - auxGZero a q N) (Icc 0 a) :=
  ((absolutelyContinuousOnInterval_auxG_sub hq N).continuousOn_and_boundedVariationOn_Icc ha.le).2

/-- A.e. on `(0, a]`, `(auxQ a q x - auxQZero a q : ℂ)` has derivative `a⁻¹ * q x`. -/
theorem ae_hasDerivAt_auxQ_sub {a : ℝ} {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 a) :
    ∀ᵐ x, x ∈ uIoc 0 a → HasDerivAt (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ))
      ((a : ℂ)⁻¹ * (q x : ℂ)) x := by
  filter_upwards [hq.ae_hasDerivAt_integral] with x hx hmem
  have hd := ((hx (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_mul a⁻¹).sub_const
    (auxQZero a q)
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv] at hcomp
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, auxQ_def])

private lemma ae_hasDerivAt_auxG_sub {a : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) :
    ∀ᵐ x, x ∈ uIoc 0 a → HasDerivAt (fun x ↦ auxG a q N x - auxGZero a q N)
      ((a : ℂ)⁻¹ * ((q x : ℂ) * star (fourier N (x : AddCircle a))) -
        (a : ℂ)⁻¹ * fourierCoeffQ a q N) x := by
  filter_upwards [(intervalIntegrable_q_mul_star_fourier hq N).ae_hasDerivAt_integral]
    with x hx hmem
  have hd1 := (hx (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_mul (a : ℂ)⁻¹
  have hd2 := ((hasDerivAt_id (x : ℂ)).comp_ofReal).const_mul ((a : ℂ)⁻¹ * fourierCoeffQ a q N)
  rw [mul_one] at hd2
  exact ((hd1.sub hd2).sub_const (auxGZero a q N)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [auxG_def])

/-- Fourier coefficients of `auxG a q N - auxGZero a q N` on `[0, a]`. -/
theorem fourierCoeffOn_auxG_sub {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N m₁ : ℤ) :
    fourierCoeffOn ha (fun x ↦ auxG a q N x - auxGZero a q N) m₁ =
      if m₁ = 0 then 0 else fourierCoeffQ a q (m₁ + N) / (2 * Real.pi * Complex.I * m₁) := by
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  split_ifs with hm
  · subst hm
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div]
    simp only [neg_zero, fourier_zero, one_smul, Complex.real_smul, Complex.ofReal_inv]
    rw [intervalIntegral.integral_sub
      (absolutelyContinuousOnInterval_auxG hq N).continuousOn.intervalIntegrable
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      auxGZero_def]
    field_simp [ha_c]; ring
  · have hfab : auxG a q N 0 - auxGZero a q N = auxG a q N a - auxGZero a q N := by
      rw [auxG_zero, auxG_eval_a ha.ne']
    have hibp := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints ha
      (absolutelyContinuousOnInterval_auxG_sub hq N) (ae_hasDerivAt_auxG_sub hq N) hfab m₁
    rw [Complex.ofReal_zero, sub_zero, smul_eq_mul] at hibp
    have hconst0 : fourierCoeffOn ha (fun _ : ℝ ↦ (a : ℂ)⁻¹ * fourierCoeffQ a q N) m₁ = 0 := by
      simpa only [zero_mul, add_zero, Pi.single_eq_of_ne hm, sub_zero] using
        TauCeti.fourierCoeffOn_const_add_mul_fourier ha ((a : ℂ)⁻¹ * fourierCoeffQ a q N) 0 0 m₁
    have hcoeff : fourierCoeffOn ha
        (fun x ↦ (a : ℂ)⁻¹ * ((q x : ℂ) * star (fourier N (x : AddCircle a))) -
          (a : ℂ)⁻¹ * fourierCoeffQ a q N) m₁ =
        (a : ℂ)⁻¹ * fourierCoeffQ a q (m₁ + N) := by
      rw [TauCeti.fourierCoeffOn_sub ha
        ((intervalIntegrable_q_mul_star_fourier hq N).const_mul _) intervalIntegrable_const,
        hconst0, sub_zero, fourierCoeffOn.const_mul, fourierCoeffOn_eq_integral,
        fourierCoeffQ_def, innerOn_def, sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv]
      congr 2
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [smul_eq_mul, Complex.star_def, ← fourier_neg, ← fourier_neg,
        mul_left_comm, ← fourier_add, show -m₁ + -N = -(m₁ + N) by ring]
    rw [hcoeff] at hibp
    have hm_c : (m₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac : (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) / (a : ℂ)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi_c)
        Complex.I_ne_zero) hm_c) ha_c
    apply mul_left_cancel₀ hfac
    rw [← hibp]; field_simp [ha_c, hm_c, Complex.I_ne_zero, hpi_c]

/-- Zero-th Fourier coefficient of `auxG a q N - auxGZero a q N` vanishes. -/
theorem fourierCoeffOn_auxG_sub_zero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) :
    fourierCoeffOn ha (fun x ↦ auxG a q N x - auxGZero a q N) 0 = 0 := by
  rw [fourierCoeffOn_auxG_sub ha hq N 0]; simp

/-- Nonzero-mode Fourier coefficient formula for `auxG a q N - auxGZero a q N`. -/
theorem fourierCoeffOn_auxG_sub_of_ne {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) {j : ℤ} (hj : j ≠ 0) :
    fourierCoeffOn ha (fun x ↦ auxG a q N x - auxGZero a q N) j =
      fourierCoeffQ a q (j + N) / (2 * Real.pi * Complex.I * j) :=
  (fourierCoeffOn_auxG_sub ha hq N j).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- `O(1/|j|)` decay bound on Fourier coefficients of `auxG a q N - auxGZero a q N`. -/
theorem norm_fourierCoeffOn_auxG_sub_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) {j : ℤ} (hj : j ≠ 0) :
    ‖fourierCoeffOn ha (fun x ↦ auxG a q N x - auxGZero a q N) j‖ ≤
      (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) / (2 * Real.pi) / (j.natAbs : ℝ) := by
  have hj_norm : ‖(j : ℂ)‖ = (j.natAbs : ℝ) := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  rw [fourierCoeffOn_auxG_sub_of_ne ha hq N hj, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one, hj_norm, div_div,
    div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * Real.pi * (j.natAbs : ℝ))]
  simpa only [mul_assoc] using norm_fourierCoeffQ_le ha q (j + N)

/-- Fourier coefficients of `auxQ a q - auxQZero a q` on `[0, a]` for mean-zero `q`. -/
theorem fourierCoeffOn_auxQ_sub {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) (m₁ : ℤ) :
    fourierCoeffOn ha (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) m₁ =
      if m₁ = 0 then 0 else fourierCoeffQ a q m₁ / (2 * Real.pi * Complex.I * m₁) := by
  simp_rw [← auxG_zero_sub_eq_auxQ_sub hq0]
  simpa only [add_zero] using fourierCoeffOn_auxG_sub ha hq 0 m₁

/-- Zero-th Fourier coefficient of `auxQ a q - auxQZero a q` vanishes for mean-zero `q`. -/
theorem fourierCoeffOn_auxQ_sub_zero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    fourierCoeffOn ha (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) 0 = 0 := by
  rw [fourierCoeffOn_auxQ_sub ha hq hq0 0]; simp

/-- Nonzero-mode Fourier coefficient formula for `auxQ a q - auxQZero a q`. -/
theorem fourierCoeffOn_auxQ_sub_of_ne {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {j : ℤ} (hj : j ≠ 0) :
    fourierCoeffOn ha (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) j =
      fourierCoeffQ a q j / (2 * Real.pi * Complex.I * j) :=
  (fourierCoeffOn_auxQ_sub ha hq hq0 j).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- `O(1/|j|)` decay bound on Fourier coefficients of `auxQ a q - auxQZero a q`. -/
theorem norm_fourierCoeffOn_auxQ_sub_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) {j : ℤ}
    (hj : j ≠ 0) :
    ‖fourierCoeffOn ha (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) j‖ ≤
      (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) / (2 * Real.pi) / (j.natAbs : ℝ) := by
  simp_rw [← auxG_zero_sub_eq_auxQ_sub hq0]
  exact norm_fourierCoeffOn_auxG_sub_le ha hq 0 hj

/-- Oscillation lower bound Eq. (3.15): if `∫₀^{x₀} q ≠ 0` for some `x₀ ∈ [0, a]`, then
`ρ(N) ≥ C / N` for all `N ≥ 1`. -/
theorem rhoOsc_lower_bound {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a)
    (hq_nz : ∃ x₀ ∈ Icc 0 a, ∫ t in (0 : ℝ)..x₀, q t ≠ 0) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → C / (N : ℝ) ≤ rhoOsc a q N := by
  obtain ⟨x₀, hx₀, hI0_ne⟩ := hq_nz
  set I₀ : ℝ := ∫ t in (0 : ℝ)..x₀, q t
  refine ⟨|I₀| / (1 + 2 * Real.pi), div_pos (abs_pos.mpr hI0_ne) (by positivity), fun N hN ↦ ?_⟩
  have hsub : uIcc 0 x₀ ⊆ uIcc 0 a := by
    rw [uIcc_of_le hx₀.1, uIcc_of_le ha.le]; exact Icc_subset_Icc_right hx₀.2
  set v : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t,
    (q s : ℂ) * star (fourier (N : ℤ) (s : AddCircle a))
  set e : ℝ → ℂ := fun t ↦ fourier (N : ℤ) (t : AddCircle a)
  have hg_int := (intervalIntegrable_q_mul_star_fourier hq N).mono_set hsub
  have hv_ac := hg_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hv_der : ∀ᵐ t, t ∈ uIoc 0 x₀ →
      HasDerivAt v ((q t : ℂ) * star (fourier (N : ℤ) (t : AddCircle a))) t := by
    filter_upwards [hg_int.ae_hasDerivAt_integral] with t ht hmem
    exact ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
  have he_ac : AbsolutelyContinuousOnInterval e 0 x₀ := by
    refine (ContDiff.contDiffOn (𝕜 := ℝ) (n := 1) ?_).absolutelyContinuousOnInterval
    dsimp only [e]; simp only [fourier_coe_apply]
    have hcoe : ContDiff ℝ 1 (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff; fun_prop
  have he_der : ∀ᵐ t, t ∈ uIoc 0 x₀ →
      HasDerivAt e ((2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (a : ℂ)) * e t) t :=
    Eventually.of_forall fun t _ ↦ by dsimp only [e]; exact hasDerivAt_fourier a (N : ℤ) t
  have hibp := he_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv_ac he_der hv_der
  have hLHS : ∫ t in (0 : ℝ)..x₀, e t * ((q t : ℂ) * star (fourier (N : ℤ) (t : AddCircle a))) =
      (I₀ : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hmul : e t * star (fourier (N : ℤ) (t : AddCircle a)) = 1 := by
      dsimp only [e]
      rw [Complex.star_def, ← fourier_neg, ← fourier_add, add_neg_cancel, fourier_zero]
    rw [mul_left_comm, hmul, mul_one]
  rw [hLHS, intervalIntegral.integral_same, mul_zero, sub_zero] at hibp
  have hbound1 : ‖e x₀ * v x₀‖ ≤ rhoOsc a q N := by
    rw [norm_mul, show ‖e x₀‖ = 1 from by dsimp only [e]; rw [fourier_apply, Circle.norm_coe],
      one_mul]
    exact norm_integral_fourier_le_rhoOsc ha hq N hx₀
  have hbound2 : ‖∫ t in (0 : ℝ)..x₀,
      (2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (a : ℂ)) * e t * v t‖ ≤
      (2 * Real.pi * (N : ℝ) * x₀ / a) * rhoOsc a q N := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x₀)
      (f := fun t ↦ (2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (a : ℂ)) * e t * v t)
      (C := (2 * Real.pi * (N : ℝ) / a) * rhoOsc a q N) fun t ht ↦ ?_
    · rw [sub_zero, abs_of_nonneg hx₀.1] at hle; exact hle.trans_eq (by ring)
    · rw [uIoc_of_le hx₀.1] at ht
      have hvt := norm_integral_fourier_le_rhoOsc ha hq N ⟨ht.1.le, ht.2.trans hx₀.2⟩
      simp only [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast,
        Real.norm_of_nonneg ha.le, mul_one,
        show ‖e t‖ = 1 from by dsimp only [e]; rw [fourier_apply, Circle.norm_coe] ]
      exact mul_le_mul_of_nonneg_left hvt (by positivity)
  have hr_nn := rhoOsc_nonneg a q N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pi_x : 2 * Real.pi * (N : ℝ) * x₀ / a ≤ 2 * Real.pi * (N : ℝ) := by
    rw [mul_div_assoc]; exact mul_le_of_le_one_right (by positivity) ((div_le_one ha).mpr hx₀.2)
  have hI0_bd : |I₀| ≤ (1 + 2 * Real.pi) * (N : ℝ) * rhoOsc a q N := by
    calc |I₀| = ‖(I₀ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖e x₀ * v x₀ - ∫ t in (0 : ℝ)..x₀,
            (2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (a : ℂ)) * e t * v t‖ := by rw [hibp]
      _ ≤ ‖e x₀ * v x₀‖ + ‖∫ t in (0 : ℝ)..x₀, _‖ := norm_sub_le _ _
      _ ≤ rhoOsc a q N + (2 * Real.pi * (N : ℝ) * x₀ / a) * rhoOsc a q N :=
          add_le_add hbound1 hbound2
      _ ≤ 1 * (N : ℝ) * rhoOsc a q N + (2 * Real.pi * (N : ℝ)) * rhoOsc a q N := by
          gcongr; nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hN]
      _ = (1 + 2 * Real.pi) * (N : ℝ) * rhoOsc a q N := by ring
  rw [div_le_iff₀ hN_pos, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * Real.pi)]; linarith

/-- Positivity of `sup |c_k|` when `∫₀ᵃ q = 0` and `∫₀^{x₀} q ≠ 0` for some `x₀ ∈ [0, a]`. -/
theorem supFourierCoeffQ_pos_of_integral_ne_zero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hq_nz : ∃ x₀ ∈ Icc 0 a, ∫ t in (0 : ℝ)..x₀, q t ≠ 0) :
    0 < supFourierCoeffQ a q := by
  by_contra hle; push Not at hle
  have hzero : ∀ k : ℤ, fourierCoeffQ a q k = 0 := fun k ↦
    norm_eq_zero.mp (le_antisymm ((norm_fourierCoeffQ_le_sup ha q k).trans hle) (norm_nonneg _))
  have hcoeff0 : ∀ n : ℤ,
      fourierCoeffOn ha (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) n =
        fourierCoeffOn ha (fun _ : ℝ ↦ (0 : ℂ)) n := fun n ↦ by
    rw [fourierCoeffOn_auxQ_sub ha hq hq0 n, hzero n]; simp [fourierCoeffOn_eq_integral]
  have heq : EqOn (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) (fun _ : ℝ ↦ (0 : ℂ))
      (Icc 0 a) :=
    TauCeti.eqOn_Icc_of_fourierCoeffOn_eq ha
      (by simpa only [uIcc_of_le ha.le] using continuousOn_auxQ_sub ha hq)
      continuousOn_const hcoeff0
  have h0 : auxQZero a q = 0 := by
    simpa [auxQ_zero, Complex.ofReal_eq_zero] using heq (left_mem_Icc.mpr ha.le)
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hq_nz
  exact hx₀_ne <| by
    simpa [h0, auxQ_def, ha.ne', Complex.ofReal_eq_zero] using heq hx₀

end AntiderivativeRegularity

/-! ### 2. Dirichlet–Jordan Uniform Convergence and Bilinear Box Integral Limits -/

section BoxLimits

private lemma tendstoUniformlyOn_of_norm_sub_tendsto {α : Type*} {F G : ℕ → α → ℂ} {f : α → ℂ}
    {s : Set α} {b : ℕ → ℝ} (hF : TendstoUniformlyOn F f atTop s)
    (hdiff : ∀ᶠ K : ℕ in atTop, ∀ x ∈ s, ‖G K x - F K x‖ ≤ b K)
    (hb : Tendsto b atTop (𝓝 0)) :
    TendstoUniformlyOn G f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  filter_upwards [hF (ε / 2) (half_pos hε), hdiff, hb.eventually (gt_mem_nhds (half_pos hε))]
    with K hFK hdK hbK x hx
  simp only [dist_eq_norm] at hFK ⊢
  calc ‖f x - G K x‖ = ‖(f x - F K x) - (G K x - F K x)‖ := by ring_nf
    _ ≤ ‖f x - F K x‖ + ‖G K x - F K x‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hFK x hx) ((hdK x hx).trans_lt hbK)
    _ = ε := add_halves ε

private lemma tendstoUniformlyOn_mul_of_continuousOn {F G : ℕ → ℝ → ℂ} {u v : ℝ → ℂ}
    {a : ℝ} (ha : 0 ≤ a) (hu : ContinuousOn u (Icc 0 a)) (hv : ContinuousOn v (Icc 0 a))
    (hF : TendstoUniformlyOn F u atTop (Icc 0 a))
    (hG : TendstoUniformlyOn G v atTop (Icc 0 a)) :
    TendstoUniformlyOn (fun K x ↦ F K x * G K x) (fun x ↦ u x * v x) atTop (Icc 0 a) := by
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hMu_nn : 0 ≤ Mu := (norm_nonneg (u 0)).trans (hMu 0 (left_mem_Icc.mpr ha))
  have hMv_nn : 0 ≤ Mv := (norm_nonneg (v 0)).trans (hMv 0 (left_mem_Icc.mpr ha))
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  set δ₁ : ℝ := ε / (2 * (Mv + 1))
  set δ₂ : ℝ := ε / (2 * (Mu + 1))
  filter_upwards [hF δ₁ (by positivity), hG δ₂ (by positivity), hG 1 one_pos]
    with K hFK hGK hGK1 x hx
  simp only [dist_eq_norm] at hFK hGK hGK1 ⊢
  have hGx_bd : ‖G K x‖ ≤ Mv + 1 :=
    (norm_sub_le (v x) (v x - G K x)).trans' (by rw [sub_sub_cancel]) |>.trans
      (add_le_add (hMv x hx) (hGK1 x hx).le)
  have h1 : ‖(u x - F K x) * G K x‖ ≤ δ₁ * (Mv + 1) := by
    rw [norm_mul]; exact mul_le_mul (hFK x hx).le hGx_bd (norm_nonneg _) (by positivity)
  have h2 : ‖u x * (v x - G K x)‖ ≤ Mu * δ₂ := by
    rw [norm_mul]; exact mul_le_mul (hMu x hx) (hGK x hx).le (norm_nonneg _) hMu_nn
  have hA : δ₁ * (Mv + 1) = ε / 2 := by dsimp [δ₁]; field_simp
  have hB : Mu * δ₂ < ε / 2 := by
    dsimp [δ₂]; rw [show Mu * (ε / (2 * (Mu + 1))) = (Mu / (Mu + 1)) * (ε / 2) by field_simp]
    exact (mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith))
      (half_pos hε)).trans_eq (one_mul _)
  calc ‖u x * v x - F K x * G K x‖
      = ‖(u x - F K x) * G K x + u x * (v x - G K x)‖ := by ring_nf
    _ ≤ ‖(u x - F K x) * G K x‖ + ‖u x * (v x - G K x)‖ := norm_add_le _ _
    _ ≤ δ₁ * (Mv + 1) + Mu * δ₂ := add_le_add h1 h2
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Dirichlet–Jordan uniform convergence of symmetric partial Fourier sums on `[0, a]`. -/
theorem tendstoUniformlyOn_partialSum_of_continuousOn_boundedVariationOn {a : ℝ} (ha : 0 < a)
    {u : ℝ → ℂ} (hu_cont : ContinuousOn u (Icc 0 a))
    (hu_bv : BoundedVariationOn u (Icc 0 a)) (hu_eq : u 0 = u a) :
    TendstoUniformlyOn (fun K : ℕ ↦ fun x : ℝ ↦
        ∑ m₁ ∈ Finset.Icc (-(K : ℤ)) K, fourierCoeffOn ha u m₁ * fourier m₁ (x : AddCircle a))
      u atTop (Icc 0 a) := by
  have : Fact (0 < a) := ⟨ha⟩
  set F : AddCircle a → ℂ := AddCircle.liftIoc a 0 u
  have hF_cont : Continuous F := AddCircle.liftIoc_zero_continuous hu_eq hu_cont
  have hF_eval : ∀ x ∈ Icc 0 a, F (x : AddCircle a) = u x := fun x hx ↦ by
    dsimp only [F]
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [show ((0 : ℝ) : AddCircle a) = (a : AddCircle a) by
        simpa using (AddCircle.coe_add_period a 0).symm,
        AddCircle.liftIoc_zero_coe_apply (⟨ha, le_rfl⟩ : a ∈ Ioc 0 a), ← hu_eq]
    · exact AddCircle.liftIoc_zero_coe_apply ⟨hx_pos, hx.2⟩
  have hF_bv : BoundedVariationOn (fun t : ℝ ↦ F (t : AddCircle a)) (Icc 0 a) :=
    ne_top_of_le_ne_top hu_bv (eVariationOn.congr fun t ht ↦ hF_eval t ht).le
  have hunif := AddCircle.tendstoUniformly_circlePartialSum_of_boundedVariationOn 0 hF_cont
    (by simpa only [zero_add] using hF_bv)
  rw [Metric.tendstoUniformly_iff] at hunif
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hunif ε hε] with K hK x hx
  have hpart : AddCircle.circlePartialSum K F (x : AddCircle a) =
      ∑ m₁ ∈ Finset.Icc (-(K : ℤ)) K, fourierCoeffOn ha u m₁ * fourier m₁ (x : AddCircle a) := by
    rw [AddCircle.circlePartialSum_apply]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [smul_eq_mul, mul_comm, fourierCoeff_liftIoc_eq]; congr 1; simp only [zero_add]
  rw [← hF_eval x hx, ← hpart]; exact hK (x : AddCircle a)

private lemma tendstoUniformlyOn_erasedPartialSum {a : ℝ} (ha : 0 < a) {u : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc 0 a)) (hu_bv : BoundedVariationOn u (Icc 0 a))
    (hu_eq : u 0 = u a) (hu0 : fourierCoeffOn ha u 0 = 0) :
    TendstoUniformlyOn (fun K : ℕ ↦ fun x : ℝ ↦
        ∑ j ∈ (Finset.Icc (-(K : ℤ)) K).erase 0,
          fourierCoeffOn ha u j * fourier j (x : AddCircle a))
      u atTop (Icc 0 a) := by
  refine (tendstoUniformlyOn_partialSum_of_continuousOn_boundedVariationOn ha hu_cont hu_bv
    hu_eq).congr (Eventually.of_forall fun K x _ ↦ ?_)
  dsimp only
  rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : (0 : ℤ) ∈ _),
    hu0, zero_mul, add_zero]

/-- Uniform convergence on `[0, a]` of shifted erased partial Fourier sums under `O(1/|j|)`
decay. -/
theorem tendstoUniformlyOn_shiftedPartialSum_of_decay {a : ℝ} (ha : 0 < a) {u : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc 0 a)) (hu_bv : BoundedVariationOn u (Icc 0 a))
    (hu_eq : u 0 = u a) (hu0 : fourierCoeffOn ha u 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ j : ℤ, j ≠ 0 → ‖fourierCoeffOn ha u j‖ ≤ C / (j.natAbs : ℝ)) (s : ℤ) :
    TendstoUniformlyOn (fun K : ℕ ↦ fun x : ℝ ↦
        ∑ j ∈ (Finset.Icc (s - (K : ℤ)) (s + (K : ℤ))).erase 0,
          fourierCoeffOn ha u j * fourier j (x : AddCircle a))
      u atTop (Icc 0 a) := by
  have hunif0 := tendstoUniformlyOn_erasedPartialSum ha hu_cont hu_bv hu_eq hu0
  set b : ℕ → ℝ := fun K ↦ 2 * (s.natAbs : ℝ) * C / ((K : ℝ) - (s.natAbs : ℝ))
  have hb : Tendsto b atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -(s.natAbs : ℝ)))).congr
      fun K ↦ (sub_eq_add_neg (K : ℝ) (s.natAbs : ℝ)).symm)
  refine tendstoUniformlyOn_of_norm_sub_tendsto hunif0 ?_ hb
  refine eventually_atTop.mpr ⟨s.natAbs + 1, fun K hK x _ ↦ ?_⟩
  set A : Finset ℤ := (Finset.Icc (s - (K : ℤ)) (s + (K : ℤ))).erase 0
  set B : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  set g : ℤ → ℂ := fun j ↦ fourierCoeffOn ha u j * fourier j (x : AddCircle a)
  have hsum_diff : ∑ j ∈ A, g j - ∑ j ∈ B, g j = ∑ j ∈ A \ B, g j - ∑ j ∈ B \ A, g j := by
    have hA : ∑ j ∈ A \ B, g j + ∑ j ∈ A ∩ B, g j = ∑ j ∈ A, g j := by
      have heqA : A \ (A ∩ B) = A \ B := by ext; simp
      rw [← heqA]
      exact Finset.sum_sdiff Finset.inter_subset_left
    have hB : ∑ j ∈ B \ A, g j + ∑ j ∈ B ∩ A, g j = ∑ j ∈ B, g j := by
      have heqB : B \ (B ∩ A) = B \ A := by ext; simp
      rw [← heqB]
      exact Finset.sum_sdiff Finset.inter_subset_left
    rw [Finset.inter_comm] at hB; linear_combination -hA + hB
  have hterm : ∀ j ∈ (A \ B) ∪ (B \ A), ‖g j‖ ≤ C / ((K : ℝ) - (s.natAbs : ℝ)) := fun j hj ↦ by
    simp only [Finset.mem_union, Finset.mem_sdiff, A, B, Finset.mem_erase, Finset.mem_Icc] at hj
    have hj0 : j ≠ 0 := by rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1.1
    have hj_lb : (K : ℝ) - (s.natAbs : ℝ) ≤ (j.natAbs : ℝ) := by
      have hnat : ((K - s.natAbs : ℕ) : ℝ) ≤ (j.natAbs : ℝ) := Nat.cast_le.mpr (by omega)
      rwa [Nat.cast_sub (by omega)] at hnat
    have hK_pos : 0 < (K : ℝ) - (s.natAbs : ℝ) := by
      have : (s.natAbs : ℝ) < (K : ℝ) := Nat.cast_lt.mpr (by omega); linarith
    rw [show ‖g j‖ = ‖fourierCoeffOn ha u j‖ from by
      dsimp only [g]; rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one] ]
    exact (hdecay j hj0).trans (div_le_div_of_nonneg_left hC hK_pos hj_lb)
  have hcards : (A \ B).card ≤ s.natAbs ∧ (B \ A).card ≤ s.natAbs := by
    rcases le_or_gt 0 s with hs | hs
    · have h1 := Finset.card_le_card (s := A \ B) (t := Finset.Ioc (K : ℤ) (s + K))
        fun j hj ↦ by simp only [Finset.mem_sdiff, A, B, Finset.mem_erase,
          Finset.mem_Icc] at hj; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have h2 := Finset.card_le_card (s := B \ A) (t := Finset.Ico (-(K : ℤ)) (s - K))
        fun j hj ↦ by simp only [Finset.mem_sdiff, A, B, Finset.mem_erase,
          Finset.mem_Icc] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Int.card_Ioc] at h1; rw [Int.card_Ico] at h2; omega
    · have h1 := Finset.card_le_card (s := A \ B) (t := Finset.Ico (s - K) (-(K : ℤ)))
        fun j hj ↦ by simp only [Finset.mem_sdiff, A, B, Finset.mem_erase,
          Finset.mem_Icc] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have h2 := Finset.card_le_card (s := B \ A) (t := Finset.Ioc (s + K) K)
        fun j hj ↦ by simp only [Finset.mem_sdiff, A, B, Finset.mem_erase,
          Finset.mem_Icc] at hj; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      rw [Int.card_Ico] at h1; rw [Int.card_Ioc] at h2; omega
  have hK_nn : 0 ≤ C / ((K : ℝ) - (s.natAbs : ℝ)) :=
    div_nonneg hC (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
  have hbd_set (S : Finset ℤ) (hS : S ⊆ (A \ B) ∪ (B \ A)) (hcard : S.card ≤ s.natAbs) :
      ‖∑ j ∈ S, g j‖ ≤ (s.natAbs : ℝ) * (C / ((K : ℝ) - (s.natAbs : ℝ))) :=
    calc ‖∑ j ∈ S, g j‖ ≤ ∑ j ∈ S, ‖g j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ S, C / ((K : ℝ) - (s.natAbs : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ hterm j (hS hj)
      _ = (S.card : ℝ) * (C / ((K : ℝ) - (s.natAbs : ℝ))) := by simp
      _ ≤ (s.natAbs : ℝ) * (C / ((K : ℝ) - (s.natAbs : ℝ))) := by gcongr
  dsimp only [b]; rw [hsum_diff]
  calc ‖∑ j ∈ A \ B, g j - ∑ j ∈ B \ A, g j‖ ≤ ‖∑ j ∈ A \ B, g j‖ + ‖∑ j ∈ B \ A, g j‖ :=
        norm_sub_le _ _
    _ ≤ (s.natAbs : ℝ) * (C / ((K : ℝ) - (s.natAbs : ℝ))) +
          (s.natAbs : ℝ) * (C / ((K : ℝ) - (s.natAbs : ℝ))) :=
        add_le_add (hbd_set (A \ B) Finset.subset_union_left hcards.1)
          (hbd_set (B \ A) Finset.subset_union_right hcards.2)
    _ = 2 * (s.natAbs : ℝ) * C / ((K : ℝ) - (s.natAbs : ℝ)) := by ring

private lemma intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      rw [show (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j from
        funext fun x ↦ by simp only [Finset.sum_apply] ]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
        funext fun x ↦ Finset.sum_insert hi,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_integral_mul_q_fourier_of_tendstoUniformlyOn {a : ℝ} (ha : 0 < a)
    {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 a) {P : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 a)) (hP_cont : ∀ K, ContinuousOn (P K) (Icc 0 a))
    (hP : TendstoUniformlyOn P f atTop (Icc 0 a)) (r : ℤ) :
    Tendsto (fun K : ℕ ↦ (a : ℂ)⁻¹ *
        ∫ x in (0 : ℝ)..a, P K x * (q x : ℂ) * fourier r (x : AddCircle a)) atTop
      (𝓝 ((a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, f x * (q x : ℂ) * fourier r (x : AddCircle a))) := by
  have hqr := intervalIntegrable_q_mul_fourier hq r
  have hint_fn (g : ℝ → ℂ) (hg : ContinuousOn g (Icc 0 a)) :
      IntervalIntegrable (fun x ↦ g x * (q x : ℂ) * fourier r (x : AddCircle a)) volume 0 a :=
    (hqr.continuousOn_mul (by rwa [uIcc_of_le ha.le])).congr fun _ _ ↦ by ring
  have hf_int := hint_fn f hf
  rw [Metric.tendsto_atTop]; intro ε hε
  set Mq : ℝ := ∫ x in (0 : ℝ)..a, |q x|
  have hMq_nn : 0 ≤ Mq := intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
  set δ : ℝ := ε * a / (Mq + 1)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hP δ (by positivity))
  refine ⟨K₀, fun K hK ↦ ?_⟩
  rw [dist_eq_norm, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
    ← intervalIntegral.integral_sub (hint_fn (P K) (hP_cont K)) hf_int]
  have hle_int : ‖∫ x in (0 : ℝ)..a, (P K x * (q x : ℂ) * fourier r (x : AddCircle a) -
      f x * (q x : ℂ) * fourier r (x : AddCircle a))‖ ≤ δ * Mq :=
    (intervalIntegral.norm_integral_le_integral_norm ha.le).trans
      ((intervalIntegral.integral_mono_on ha.le ((hint_fn (P K) (hP_cont K)).sub hf_int).norm
        (hq.abs.const_mul δ) fun x hx ↦ by
          rw [show P K x * (q x : ℂ) * fourier r (x : AddCircle a) -
              f x * (q x : ℂ) * fourier r (x : AddCircle a) =
            (P K x - f x) * ((q x : ℂ) * fourier r (x : AddCircle a)) by ring,
            norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
            Circle.norm_coe, mul_one]
          have hdist : ‖P K x - f x‖ < δ := by
            rw [← dist_eq_norm, dist_comm]; exact hK₀ K hK x hx
          exact mul_le_mul_of_nonneg_right hdist.le (abs_nonneg _)).trans_eq
        (intervalIntegral.integral_const_mul _ _))
  calc a⁻¹ * ‖∫ x in (0 : ℝ)..a, (P K x * (q x : ℂ) * fourier r (x : AddCircle a) -
          f x * (q x : ℂ) * fourier r (x : AddCircle a))‖
      ≤ a⁻¹ * (δ * Mq) := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr ha.le)
    _ = ε * (Mq / (Mq + 1)) := by dsimp [δ]; field_simp [ha.ne']
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := mul_one ε

private lemma sum_fourierCoeffOn_mul_fourierCoeffQ_eq {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (u v : ℝ → ℂ) (S₁ S₂ : Finset ℤ) (r : ℤ) :
    ∑ j ∈ S₁, ∑ l ∈ S₂, fourierCoeffOn ha u j * fourierCoeffOn ha v l *
        fourierCoeffQ a q (-j - l - r) =
      (a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
        (∑ j ∈ S₁, fourierCoeffOn ha u j * fourier j (x : AddCircle a)) *
          (∑ l ∈ S₂, fourierCoeffOn ha v l * fourier l (x : AddCircle a)) *
          (q x : ℂ) * fourier r (x : AddCircle a) := by
  have hint : ∀ j ∈ S₁, ∀ l ∈ S₂, IntervalIntegrable
      (fun x ↦ fourierCoeffOn ha u j * fourierCoeffOn ha v l *
        ((q x : ℂ) * fourier (j + l + r) (x : AddCircle a))) volume 0 a := fun j _ l _ ↦
    (intervalIntegrable_q_mul_fourier hq (j + l + r)).const_mul _
  have hfun : (fun x : ℝ ↦
      (∑ j ∈ S₁, fourierCoeffOn ha u j * fourier j (x : AddCircle a)) *
        (∑ l ∈ S₂, fourierCoeffOn ha v l * fourier l (x : AddCircle a)) *
        (q x : ℂ) * fourier r (x : AddCircle a)) =
      fun x : ℝ ↦ ∑ j ∈ S₁, ∑ l ∈ S₂,
        fourierCoeffOn ha u j * fourierCoeffOn ha v l *
          ((q x : ℂ) * fourier (j + l + r) (x : AddCircle a)) := by
    ext x; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [fourier_add, fourier_add]; ring
  have hint_outer : ∀ j ∈ S₁, IntervalIntegrable (fun x ↦ ∑ l ∈ S₂,
      fourierCoeffOn ha u j * fourierCoeffOn ha v l *
        ((q x : ℂ) * fourier (j + l + r) (x : AddCircle a))) volume 0 a := fun j hj ↦ by
    rw [show (fun x ↦ ∑ l ∈ S₂, fourierCoeffOn ha u j * fourierCoeffOn ha v l *
        ((q x : ℂ) * fourier (j + l + r) (x : AddCircle a))) =
      ∑ l ∈ S₂, fun x ↦ fourierCoeffOn ha u j * fourierCoeffOn ha v l *
        ((q x : ℂ) * fourier (j + l + r) (x : AddCircle a)) from
      funext fun x ↦ by simp only [Finset.sum_apply] ]
    exact IntervalIntegrable.sum S₂ fun l hl ↦ hint j hj l hl
  rw [hfun, intervalIntegral_finset_sum hint_outer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [intervalIntegral_finset_sum fun l hl ↦ hint j hj l hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, fourierCoeffQ_def, innerOn_def,
    show (fun x : ℝ ↦ (q x : ℂ) * star (fourier (-j - l - r) (x : AddCircle a))) =
      fun x ↦ (q x : ℂ) * fourier (j + l + r) (x : AddCircle a) from funext fun x ↦ by
        rw [Complex.star_def, ← fourier_neg, show -(-j - l - r) = j + l + r by ring] ]
  ring

private lemma sum_fourierCoeffOn_single_mul_fourierCoeffQ_eq {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (u : ℝ → ℂ) (S : Finset ℤ) (r : ℤ) :
    ∑ j ∈ S, fourierCoeffOn ha u j * fourierCoeffQ a q (-j - r) =
      (a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
        (∑ j ∈ S, fourierCoeffOn ha u j * fourier j (x : AddCircle a)) *
          (q x : ℂ) * fourier r (x : AddCircle a) := by
  have hint : ∀ j ∈ S, IntervalIntegrable
      (fun x ↦ fourierCoeffOn ha u j * ((q x : ℂ) * fourier (j + r) (x : AddCircle a)))
      volume 0 a := fun j _ ↦ (intervalIntegrable_q_mul_fourier hq (j + r)).const_mul _
  have hfun : (fun x : ℝ ↦
      (∑ j ∈ S, fourierCoeffOn ha u j * fourier j (x : AddCircle a)) *
        (q x : ℂ) * fourier r (x : AddCircle a)) =
      fun x : ℝ ↦ ∑ j ∈ S,
        fourierCoeffOn ha u j * ((q x : ℂ) * fourier (j + r) (x : AddCircle a)) := by
    ext x; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [fourier_add]; ring
  rw [hfun, intervalIntegral_finset_sum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, fourierCoeffQ_def, innerOn_def,
    show (fun x : ℝ ↦ (q x : ℂ) * star (fourier (-j - r) (x : AddCircle a))) =
      fun x ↦ (q x : ℂ) * fourier (j + r) (x : AddCircle a) from funext fun x ↦ by
        rw [Complex.star_def, ← fourier_neg, show -(-j - r) = j + r by ring] ]
  ring

/-- Symmetric box bilinear Fourier sum converges to the weighted integral on `[0, a]`. -/
theorem tendsto_boxSum_fourierCoeffOn_mul {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {u v : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc 0 a)) (hu_bv : BoundedVariationOn u (Icc 0 a))
    (hu_eq : u 0 = u a) (hu0 : fourierCoeffOn ha u 0 = 0)
    (hv_cont : ContinuousOn v (Icc 0 a)) (hv_bv : BoundedVariationOn v (Icc 0 a))
    (hv_eq : v 0 = v a) (hv0 : fourierCoeffOn ha v 0 = 0) (r : ℤ) :
    Tendsto (fun K : ℕ ↦
        ∑ j ∈ (Finset.Icc (-(K : ℤ)) K).erase 0, ∑ l ∈ (Finset.Icc (-(K : ℤ)) K).erase 0,
          fourierCoeffOn ha u j * fourierCoeffOn ha v l * fourierCoeffQ a q (-j - l - r))
      atTop (𝓝 ((a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
        u x * v x * (q x : ℂ) * fourier r (x : AddCircle a))) :=
  (tendsto_integral_mul_q_fourier_of_tendstoUniformlyOn ha hq (hu_cont.mul hv_cont)
    (fun _ ↦ Continuous.continuousOn (by fun_prop))
    (tendstoUniformlyOn_mul_of_continuousOn ha.le hu_cont hv_cont
      (tendstoUniformlyOn_erasedPartialSum ha hu_cont hu_bv hu_eq hu0)
      (tendstoUniformlyOn_erasedPartialSum ha hv_cont hv_bv hv_eq hv0)) r).congr
    fun K ↦ (sum_fourierCoeffOn_mul_fourierCoeffQ_eq ha hq u v _ _ r).symm

/-- Shifted symmetric box bilinear Fourier sum converges to the weighted integral on `[0, a]`. -/
theorem tendsto_shiftedBoxSum_fourierCoeffOn_mul {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {u v : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc 0 a)) (hu_bv : BoundedVariationOn u (Icc 0 a))
    (hu_eq : u 0 = u a) (hu0 : fourierCoeffOn ha u 0 = 0) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hdu : ∀ j : ℤ, j ≠ 0 → ‖fourierCoeffOn ha u j‖ ≤ Cu / (j.natAbs : ℝ))
    (hv_cont : ContinuousOn v (Icc 0 a)) (hv_bv : BoundedVariationOn v (Icc 0 a))
    (hv_eq : v 0 = v a) (hv0 : fourierCoeffOn ha v 0 = 0) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hdv : ∀ l : ℤ, l ≠ 0 → ‖fourierCoeffOn ha v l‖ ≤ Cv / (l.natAbs : ℝ))
    (s₁ s₂ r : ℤ) :
    Tendsto (fun K : ℕ ↦
        ∑ j ∈ (Finset.Icc (s₁ - (K : ℤ)) (s₁ + (K : ℤ))).erase 0,
        ∑ l ∈ (Finset.Icc (s₂ - (K : ℤ)) (s₂ + (K : ℤ))).erase 0,
          fourierCoeffOn ha u j * fourierCoeffOn ha v l * fourierCoeffQ a q (-j - l - r))
      atTop (𝓝 ((a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
        u x * v x * (q x : ℂ) * fourier r (x : AddCircle a))) :=
  (tendsto_integral_mul_q_fourier_of_tendstoUniformlyOn ha hq (hu_cont.mul hv_cont)
    (fun _ ↦ Continuous.continuousOn (by fun_prop))
    (tendstoUniformlyOn_mul_of_continuousOn ha.le hu_cont hv_cont
      (tendstoUniformlyOn_shiftedPartialSum_of_decay ha hu_cont hu_bv hu_eq hu0 hCu hdu s₁)
      (tendstoUniformlyOn_shiftedPartialSum_of_decay ha hv_cont hv_bv hv_eq hv0 hCv hdv s₂))
    r).congr fun K ↦ (sum_fourierCoeffOn_mul_fourierCoeffQ_eq ha hq u v _ _ r).symm

/-- Shifted symmetric linear Fourier sum converges to the weighted integral on `[0, a]`. -/
theorem tendsto_shiftedSymmSum_fourierCoeffOn_mul {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {u : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc 0 a)) (hu_bv : BoundedVariationOn u (Icc 0 a))
    (hu_eq : u 0 = u a) (hu0 : fourierCoeffOn ha u 0 = 0) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hdu : ∀ j : ℤ, j ≠ 0 → ‖fourierCoeffOn ha u j‖ ≤ Cu / (j.natAbs : ℝ)) (s r : ℤ) :
    Tendsto (fun K : ℕ ↦
        ∑ j ∈ (Finset.Icc (s - (K : ℤ)) (s + (K : ℤ))).erase 0,
          fourierCoeffOn ha u j * fourierCoeffQ a q (-j - r))
      atTop (𝓝 ((a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
        u x * (q x : ℂ) * fourier r (x : AddCircle a))) :=
  (tendsto_integral_mul_q_fourier_of_tendstoUniformlyOn ha hq hu_cont
    (fun _ ↦ Continuous.continuousOn (by fun_prop))
    (tendstoUniformlyOn_shiftedPartialSum_of_decay ha hu_cont hu_bv hu_eq hu0 hCu hdu s)
    r).congr fun K ↦ (sum_fourierCoeffOn_single_mul_fourierCoeffQ_eq ha hq u _ r).symm

/-- For mean-zero `q`, `∫₀ᵃ (Q - Q₀)² q = 0` identically by differentiating `(Q - Q₀)³ / 3`. -/
theorem integral_auxQ_sub_sq_mul_q_eq_zero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∫ x in (0 : ℝ)..a, (auxQ a q x - auxQZero a q) ^ 2 * q x = 0 := by
  set f : ℝ → ℝ := fun x ↦ auxQ a q x - auxQZero a q
  have hf_ac : AbsolutelyContinuousOnInterval f 0 a :=
    (absolutelyContinuousOnInterval_auxQ hq).sub
      (LipschitzWith.const (auxQZero a q)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hf_der : ∀ᵐ x, x ∈ uIoc 0 a → HasDerivAt f (a⁻¹ * q x) x := by
    filter_upwards [hq.ae_hasDerivAt_integral] with x hx hmem
    exact (((hx (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_mul a⁻¹).sub_const
      (auxQZero a q)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only [f]; simp [auxQ_def])
  have hcube_ac : AbsolutelyContinuousOnInterval (fun x ↦ f x ^ 3 / 3) 0 a :=
    (((hf_ac.mul hf_ac).mul hf_ac).const_mul (3⁻¹ : ℝ)).congr fun x _ ↦ by
      simp only [Pi.mul_apply]; ring
  have hcube_der : ∀ᵐ x, x ∈ uIoc 0 a →
      HasDerivAt (fun x ↦ f x ^ 3 / 3) (a⁻¹ * (f x ^ 2 * q x)) x := by
    filter_upwards [hf_der] with x hx hmem
    exact (((hx hmem).pow 3).div_const 3).congr_deriv (by ring)
  have hftc := hcube_ac.integral_eq_sub_of_ae_hasDerivAt hcube_der
  have hfa : f a = f 0 := by dsimp only [f]; simp [auxQ_zero, auxQ_eval_a_of_integral_zero a hq0]
  rw [hfa, sub_self, intervalIntegral.integral_const_mul] at hftc
  exact mul_left_cancel₀ (inv_ne_zero ha.ne') (by simpa only [mul_zero] using hftc)

end BoxLimits

end Papers.arxiv_1407_4994
