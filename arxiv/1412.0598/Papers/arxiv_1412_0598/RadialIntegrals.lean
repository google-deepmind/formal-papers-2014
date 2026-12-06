module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saidakhmat N. Lakaev, Maslina Darus, Said
   T. Dustov, "Threshold phenomenon for a family of the Generalized Generalized Friedrichs
   models with the perturbation of rank one", arXiv:1412.0598 (v1),
   https://arxiv.org/abs/1412.0598v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_1412_0598.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Radial Integrals and Analytic Regular Part

This module proves Proposition 2.3 of the paper: for $\zeta < 0$, the radial
integrals $I_n(\zeta) = \int_0^\gamma \frac{r^{2n}}{r^2 - \zeta}\, dr$ decompose into a
singular square-root term $\frac{\pi}{2} \frac{\zeta^n}{\sqrt{-\zeta}}$ plus a remainder
$\tilde{I}_n(\zeta)$ real-analytic near $0$, together with its holomorphic continuation,
uniform disk bound, and threshold limit as $\zeta \to 0^-$.

## Main declarations

* `Papers.arxiv_1412_0598.radialIntegral`, `Papers.arxiv_1412_0598.radialRegularPartC`,
  `Papers.arxiv_1412_0598.radialRegularPart`, `Papers.arxiv_1412_0598.radialRemainder`:
  radial integral $I_n(\zeta)$, convergent power-series regular part, and remainder $\tilde{I}_n$.
* `Papers.arxiv_1412_0598.hasSum_arctan_of_abs_lt_one`,
  `Papers.arxiv_1412_0598.radialIntegral_zero_eq_of_neg`,
  `Papers.arxiv_1412_0598.radialIntegral_succ_recurrence`,
  `Papers.arxiv_1412_0598.proposition_radialIntegral_eq`: Maclaurin series for $\arctan t$,
  base evaluation, recurrence, and Proposition 2.3.
* `Papers.arxiv_1412_0598.differentiableOn_radialRegularPartC`,
  `Papers.arxiv_1412_0598.analyticOnNhd_radialRegularPart`,
  `Papers.arxiv_1412_0598.analyticAt_radialRemainder_zero`,
  `Papers.arxiv_1412_0598.norm_radialRegularPartC_le`,
  `Papers.arxiv_1412_0598.tendsto_radialIntegral_zero_left`: holomorphy, real-analyticity at
  $0$, uniform disk estimate, and threshold limit $\zeta \to 0^-$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 2, Proposition 2.3 (lines 610–618),
  supporting Lemma 2.4 and Lemma 2.8 (Eq. (2.19)).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology

/-! ### Radial integral and regular remainder definitions -/

/-- The radial integral $I_n(\zeta) = \int_0^\gamma \frac{r^{2n}}{r^2 - \zeta}\,dr$. -/
def radialIntegral (γ : ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..γ, r ^ (2 * n) / (r ^ 2 - ζ)

theorem radialIntegral_def (γ : ℝ) (n : ℕ) (ζ : ℝ) :
    radialIntegral γ n ζ = ∫ r in (0 : ℝ)..γ, r ^ (2 * n) / (r ^ 2 - ζ) := by
  rfl

/-- Set-integral representation of `radialIntegral` over $(0, \gamma]$ when $0 \le \gamma$. -/
theorem radialIntegral_eq_setIntegral_Ioc {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (ζ : ℝ) :
    radialIntegral γ n ζ = ∫ r in Set.Ioc 0 γ, r ^ (2 * n) / (r ^ 2 - ζ) := by
  rw [radialIntegral_def, intervalIntegral.integral_of_le hγ]

/-- Set-integral representation of `radialIntegral` over $(0, \gamma)$ when $0 \le \gamma$. -/
theorem radialIntegral_eq_setIntegral_Ioo {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (ζ : ℝ) :
    radialIntegral γ n ζ = ∫ r in Set.Ioo 0 γ, r ^ (2 * n) / (r ^ 2 - ζ) := by
  rw [radialIntegral_eq_setIntegral_Ioc hγ, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Complex power-series extension of the regular part $\tilde{I}_n(\zeta)$ on the disk
$|\zeta| < \gamma^2$. -/
def radialRegularPartC (γ : ℝ) (n : ℕ) (ζ : ℂ) : ℂ :=
  (∑ j ∈ Finset.range n,
      ((γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ζ ^ j) -
    ζ ^ n * ∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ)

theorem radialRegularPartC_def (γ : ℝ) (n : ℕ) (ζ : ℂ) :
    radialRegularPartC γ n ζ =
      (∑ j ∈ Finset.range n,
          ((γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ζ ^ j) -
        ζ ^ n * ∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ) := by
  rfl

/-- Real power-series representation of the regular part $\tilde{I}_n(\zeta)$ on
$|\zeta| < \gamma^2$. -/
def radialRegularPart (γ : ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n,
      γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) * ζ ^ j) -
    ζ ^ n * ∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1))

theorem radialRegularPart_def (γ : ℝ) (n : ℕ) (ζ : ℝ) :
    radialRegularPart γ n ζ =
      (∑ j ∈ Finset.range n,
          γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) * ζ ^ j) -
        ζ ^ n * ∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1)) := by
  rfl

private lemma norm_radialDenom {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    ‖(((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ)‖ =
      ((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hγ.le]

private lemma norm_radialSeriesTerm_le {γ r : ℝ} (hγ : 0 < γ) {w : ℂ} (hw : ‖w‖ ≤ r) (k : ℕ) :
    ‖w ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ)‖ ≤ r ^ k / γ ^ (2 * k + 1) := by
  rw [norm_div, norm_pow, norm_radialDenom hγ k]
  have hk1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (2 * k))
  have hden : γ ^ (2 * k + 1) ≤ ((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) := by
    simpa using mul_le_mul_of_nonneg_right hk1 (pow_nonneg hγ.le (2 * k + 1))
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw k)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ.le _))).trans
    (div_le_div_of_nonneg_left (pow_nonneg ((norm_nonneg w).trans hw) k) (pow_pos hγ _) hden)

private lemma summable_geom_div_sq {γ r : ℝ} (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r < γ ^ 2) :
    Summable fun k : ℕ ↦ r ^ k / γ ^ (2 * k + 1) := by
  have hgeom : Summable fun k : ℕ ↦ γ⁻¹ * (r / γ ^ 2) ^ k :=
    (summable_geometric_of_lt_one (div_nonneg hr0 (sq_nonneg γ))
      ((div_lt_one (sq_pos_of_pos hγ)).2 hr1)).mul_left γ⁻¹
  refine hgeom.congr fun k ↦ ?_
  rw [div_pow, ← pow_mul, pow_succ γ (2 * k)]
  field_simp [hγ.ne']

private lemma summable_radialRegularPartC_term {γ : ℝ} (hγ : 0 < γ) {ζ : ℂ} (hζ : ‖ζ‖ < γ ^ 2) :
    Summable fun k : ℕ ↦ ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ) :=
  Summable.of_norm_bounded (summable_geom_div_sq hγ (norm_nonneg ζ) hζ)
    fun k ↦ norm_radialSeriesTerm_le hγ le_rfl k

private lemma summable_radialRegularPart_term {γ : ℝ} (hγ : 0 < γ) {ζ : ℝ} (hζ : |ζ| < γ ^ 2) :
    Summable fun k : ℕ ↦ ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1)) := by
  have hC := summable_radialRegularPartC_term hγ (ζ := (ζ : ℂ))
    (by simpa [Real.norm_eq_abs] using hζ)
  refine (Complex.reCLM.summable hC).congr fun k ↦ ?_
  have hcast : ((ζ : ℂ) ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ)) =
      ((ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]

/-- Compatibility of `radialRegularPart` and `radialRegularPartC` on real points with
$|\zeta| < \gamma^2$. -/
theorem ofReal_radialRegularPart {γ : ℝ} (hγ : 0 < γ) (n : ℕ) {ζ : ℝ} (hζ : |ζ| < γ ^ 2) :
    (radialRegularPart γ n ζ : ℂ) = radialRegularPartC γ n (ζ : ℂ) := by
  have hs := summable_radialRegularPart_term hγ hζ
  have htsum : ((∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1)) : ℝ) : ℂ) =
      ∑' k : ℕ, (ζ : ℂ) ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.map_tsum hs
  rw [radialRegularPart_def, radialRegularPartC_def, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_sum, htsum]
  simp

/-- Value of `radialRegularPart` at $\zeta = 0$ for $n \ge 1$. -/
theorem radialRegularPart_zero (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    radialRegularPart γ n 0 = γ ^ (2 * n - 1) / ((2 * n - 1 : ℕ) : ℝ) := by
  rw [radialRegularPart_def, zero_pow (Nat.pos_iff_ne_zero.mp hn), zero_mul, sub_zero,
    Finset.sum_eq_single 0]
  · have hexp : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
    simp only [Nat.sub_zero, hexp, pow_zero, mul_one]
  · intro j _ hj0; simp [hj0]
  · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem

/-- The global remainder $\tilde{I}_n(\zeta)$, matching `radialRegularPart` on
$|\zeta| < \gamma^2$ and $I_n(\zeta) - \frac{\pi}{2}\frac{\zeta^n}{\sqrt{-\zeta}}$ outside. -/
def radialRemainder (γ : ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  if |ζ| < γ ^ 2 then radialRegularPart γ n ζ
  else radialIntegral γ n ζ - (Real.pi / 2) * (ζ ^ n / Real.sqrt (-ζ))

theorem radialRemainder_def (γ : ℝ) (n : ℕ) (ζ : ℝ) :
    radialRemainder γ n ζ =
      if |ζ| < γ ^ 2 then radialRegularPart γ n ζ
      else radialIntegral γ n ζ - (Real.pi / 2) * (ζ ^ n / Real.sqrt (-ζ)) := by
  rfl

/-- On $|\zeta| < \gamma^2$, `radialRemainder` coincides with `radialRegularPart`. -/
theorem radialRemainder_eq_radialRegularPart_of_abs_lt {γ : ℝ} (n : ℕ) {ζ : ℝ}
    (hζ : |ζ| < γ ^ 2) :
    radialRemainder γ n ζ = radialRegularPart γ n ζ := by
  rw [radialRemainder_def, ite_eq_left_iff.mpr fun h ↦ absurd hζ h]

/-! ### Arctan power series, base integral, and recurrence -/

private lemma hasSum_arctan_of_nonneg_of_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (Real.arctan t) := by
  let F : ℕ → ℝ → ℝ := fun k x ↦ (-x ^ 2) ^ k
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioc 0 t)) := fun k ↦
    ((continuous_pow 2).neg.pow k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm_eq : ∀ k : ℕ,
      (∫ x in Set.Ioc 0 t, ‖F k x‖) = t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := fun k ↦ by
    have hcongr : ∫ x in Set.Ioc 0 t, ‖F k x‖ = ∫ x in Set.Ioc 0 t, x ^ (2 * k) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        simp [F, Real.norm_eq_abs, abs_of_nonneg hx.1.le, pow_mul]
    rw [hcongr, ← intervalIntegral.integral_of_le ht0, integral_pow]
    simp [zero_pow (Nat.succ_ne_zero (2 * k))]
  have hsum_norm : Summable fun k : ℕ ↦ t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg t) (by nlinarith)).mul_left t)
    have hk1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (2 * k))
    exact (div_le_self (pow_nonneg ht0 _) hk1).trans_eq (by rw [pow_succ', pow_mul])
  have hF_sum : Summable fun k : ℕ ↦ ∫ x in Set.Ioc 0 t, ‖F k x‖ := by
    rw [show (fun k : ℕ ↦ ∫ x in Set.Ioc 0 t, ‖F k x‖) =
        fun k : ℕ ↦ t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) from funext hnorm_eq]
    exact hsum_norm
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm_eq : ∀ k : ℕ, ∫ x in Set.Ioc 0 t, F k x =
      (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := fun k ↦ by
    have hF_rw : F k = fun x ↦ (-1 : ℝ) ^ k * x ^ (2 * k) := by
      ext x; dsimp [F]; rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hF_rw, ← intervalIntegral.integral_of_le ht0, intervalIntegral.integral_const_mul,
      integral_pow]
    simp [zero_pow (Nat.succ_ne_zero (2 * k)), mul_div_assoc]
  have hinv_eq : ∫ x in Set.Ioc 0 t, ∑' k : ℕ, F k x = Real.arctan t := by
    have hcongr : ∫ x in Set.Ioc 0 t, ∑' k : ℕ, F k x =
        ∫ x in Set.Ioc 0 t, (1 + x ^ 2)⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hx_abs : |-x ^ 2| < 1 := by
        rw [abs_neg, abs_of_nonneg (sq_nonneg x)]
        nlinarith [hx.1, hx.2.trans_lt ht1]
      rw [show (∑' k : ℕ, F k x) = ∑' k : ℕ, (-x ^ 2) ^ k from rfl,
        tsum_geometric_of_abs_lt_one hx_abs]
      ring_nf
    rw [hcongr, ← intervalIntegral.integral_of_le ht0]; simp
  have hsummable :
      Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    refine Summable.of_norm_bounded hsum_norm fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_nonneg ht0, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [← (by simpa [hterm_eq] using hint_tsum.trans hinv_eq :
      ∑' k : ℕ, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) = Real.arctan t)]
  exact hsummable.hasSum

/-- Power series expansion of $\arctan t$ for $|t| < 1$. -/
theorem hasSum_arctan_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (Real.arctan t) := by
  rcases le_or_gt 0 t with ht0 | ht0
  · exact hasSum_arctan_of_nonneg_of_lt_one ht0 (abs_lt.mp ht).2
  · have hneg := (hasSum_arctan_of_nonneg_of_lt_one (neg_nonneg.mpr ht0.le)
      (neg_lt.mp (abs_lt.mp ht).1)).neg
    have hterm : (fun k : ℕ ↦ -((-1 : ℝ) ^ k * (-t) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) =
        fun k : ℕ ↦ (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
      ext k
      have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      rw [hodd.neg_pow]
      ring
    rwa [hterm, Real.arctan_neg, neg_neg] at hneg

/-- Explicit evaluation of $I_0(\zeta)$ for $\gamma > 0$ and $\zeta < 0$. -/
theorem radialIntegral_zero_eq_of_neg {γ : ℝ} (hγ : 0 < γ) {ζ : ℝ} (hζ : ζ < 0) :
    radialIntegral γ 0 ζ =
      Real.pi / 2 / Real.sqrt (-ζ) - Real.arctan (Real.sqrt (-ζ) / γ) / Real.sqrt (-ζ) := by
  let c : ℝ := Real.sqrt (-ζ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (neg_pos.mpr hζ)
  have hc_sq : c ^ 2 = -ζ := Real.sq_sqrt (neg_pos.mpr hζ).le
  have hfun : (fun r : ℝ ↦ r ^ (2 * 0) / (r ^ 2 - ζ)) = fun r : ℝ ↦ (c ^ 2 + r ^ 2)⁻¹ := by
    ext r; simp [hc_sq, sub_eq_add_neg, add_comm]
  rw [radialIntegral_def, hfun, _root_.integral_inv_sq_add_sq hc_pos.ne', zero_div,
    Real.arctan_zero, sub_zero, show γ / c = (c / γ)⁻¹ by field_simp [hγ.ne', hc_pos.ne'],
    Real.arctan_inv_of_pos (div_pos hc_pos hγ)]
  ring

/-- One-step recurrence $I_{n+1}(\zeta) = \zeta I_n(\zeta) + \frac{\gamma^{2n+1}}{2n+1}$
for $\zeta < 0$. -/
theorem radialIntegral_succ_recurrence {γ : ℝ} (n : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    radialIntegral γ (n + 1) ζ =
      ζ * radialIntegral γ n ζ + γ ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
  have hden : ∀ r : ℝ, r ^ 2 - ζ ≠ 0 := fun r ↦ by nlinarith [sq_nonneg r]
  have hsplit : (fun r : ℝ ↦ r ^ (2 * (n + 1)) / (r ^ 2 - ζ)) =
      fun r : ℝ ↦ ζ * (r ^ (2 * n) / (r ^ 2 - ζ)) + r ^ (2 * n) := by
    ext r
    have hr := hden r
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    field_simp [hr]; ring
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ ζ * (r ^ (2 * n) / (r ^ 2 - ζ))) volume 0 γ :=
    (continuous_const.mul ((continuous_pow (2 * n)).div
      ((continuous_pow 2).sub continuous_const) hden)).intervalIntegrable 0 γ
  have hint2 : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 * n)) volume 0 γ :=
    (continuous_pow (2 * n)).intervalIntegrable 0 γ
  rw [radialIntegral_def, hsplit, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, ← radialIntegral_def, integral_pow]
  simp [zero_pow (Nat.succ_ne_zero (2 * n))]

/-- Iterated recurrence expressing $I_n(\zeta)$ in terms of $I_0(\zeta)$ and a polynomial in
$\zeta$ for all $n \in \mathbb{N}$ and $\zeta < 0$. -/
theorem radialIntegral_eq_iterated {γ : ℝ} (n : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    radialIntegral γ n ζ = ζ ^ n * radialIntegral γ 0 ζ +
      ∑ j ∈ Finset.range n,
        γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) * ζ ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [radialIntegral_succ_recurrence (γ := γ) n hζ, ih, Finset.sum_range_succ']
    have hterm0 : γ ^ (2 * (n + 1 - 1 - 0) + 1) / ((2 * (n + 1 - 1 - 0) + 1 : ℕ) : ℝ) * ζ ^ 0 =
        γ ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by simp
    have hshift :
        ∑ j ∈ Finset.range n,
          γ ^ (2 * (n + 1 - 1 - (j + 1)) + 1) /
            ((2 * (n + 1 - 1 - (j + 1)) + 1 : ℕ) : ℝ) * ζ ^ (j + 1) =
        ζ * ∑ j ∈ Finset.range n,
          γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) * ζ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ']
      ring
    rw [hterm0, hshift, pow_succ']
    ring

/-! ### Proposition 2.3 -/

/-- Local decomposition of $I_n(\zeta)$ on $-\gamma^2 < \zeta < 0$ into the square-root pole
term and the convergent power series `radialRegularPart`. -/
theorem radialIntegral_eq_of_neg_of_abs_lt {γ : ℝ} (hγ : 0 < γ) (n : ℕ) {ζ : ℝ} (hζ : ζ < 0)
    (habs : |ζ| < γ ^ 2) :
    radialIntegral γ n ζ =
      (Real.pi / 2) * (ζ ^ n / Real.sqrt (-ζ)) + radialRegularPart γ n ζ := by
  let c : ℝ := Real.sqrt (-ζ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (neg_pos.mpr hζ)
  have hc_sq : c ^ 2 = -ζ := Real.sq_sqrt (neg_pos.mpr hζ).le
  have ht_sq_lt : (c / γ) ^ 2 < 1 := by
    rw [div_pow, hc_sq, div_lt_one (sq_pos_of_pos hγ)]
    simpa [abs_of_neg hζ] using habs
  have ht_abs : |c / γ| < 1 := by
    rw [abs_of_nonneg (div_nonneg hc_pos.le hγ.le)]
    nlinarith
  have harctan := (hasSum_arctan_of_abs_lt_one ht_abs).div_const c
  have hterm : (fun k : ℕ ↦
      (-1 : ℝ) ^ k * (c / γ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) / c) =
      fun k : ℕ ↦ ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1)) := by
    ext k
    have hc_pow : c ^ (2 * k + 1) / c = (-1 : ℝ) ^ k * ζ ^ k := by
      rw [pow_succ, mul_div_cancel_right₀ _ hc_pos.ne', pow_mul, hc_sq,
        show (-ζ) = (-1 : ℝ) * ζ by ring, mul_pow]
    rw [div_pow, pow_succ γ (2 * k)]
    calc
      (-1 : ℝ) ^ k * (c ^ (2 * k + 1) / (γ ^ (2 * k) * γ)) / ((2 * k + 1 : ℕ) : ℝ) / c
        = (-1 : ℝ) ^ k * (c ^ (2 * k + 1) / c) /
            (((2 * k + 1 : ℕ) : ℝ) * (γ ^ (2 * k) * γ)) := by ring
      _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ζ ^ k) /
            (((2 * k + 1 : ℕ) : ℝ) * (γ ^ (2 * k) * γ)) := by rw [hc_pow]
      _ = ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * (γ ^ (2 * k) * γ)) := by
          rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [hterm] at harctan
  have harctan_eq : Real.arctan (c / γ) / c =
      ∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1)) := harctan.tsum_eq.symm
  have h0 : radialIntegral γ 0 ζ =
      Real.pi / 2 / c - ∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1)) := by
    rw [radialIntegral_zero_eq_of_neg hγ hζ]; dsimp only [c]; rw [harctan_eq]
  rw [radialIntegral_eq_iterated (γ := γ) n hζ, h0, radialRegularPart_def]
  change ζ ^ n * (Real.pi / 2 / c - ∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1))) +
      ∑ j ∈ Finset.range n,
        γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) * ζ ^ j =
    Real.pi / 2 * (ζ ^ n / c) + ((∑ j ∈ Finset.range n,
        γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) * ζ ^ j) -
      ζ ^ n * ∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1)))
  ring

/-- **Proposition 2.3** (label: `proposition`): for all $\zeta < 0$ and $n \in \mathbb{N}$,
$$I_n(\zeta) = \frac{\pi}{2} \frac{\zeta^n}{\sqrt{-\zeta}} + \tilde{I}_n(\zeta).$$ -/
theorem proposition_radialIntegral_eq {γ : ℝ} (hγ : 0 < γ) (n : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    radialIntegral γ n ζ =
      (Real.pi / 2) * (ζ ^ n / Real.sqrt (-ζ)) + radialRemainder γ n ζ := by
  by_cases habs : |ζ| < γ ^ 2
  · rw [radialRemainder_eq_radialRegularPart_of_abs_lt n habs]
    exact radialIntegral_eq_of_neg_of_abs_lt hγ n hζ habs
  · rw [radialRemainder_def, ite_eq_right_iff.mpr fun h ↦ absurd h habs]; ring

/-! ### Holomorphy, analyticity, uniform disk bound, and threshold limit -/

/-- Complex differentiability of `radialRegularPartC γ n` on the open disk
$B(0, \gamma^2) \subset \mathbb{C}$. -/
theorem differentiableOn_radialRegularPartC {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    DifferentiableOn ℂ (radialRegularPartC γ n) (Metric.ball 0 (γ ^ 2)) := by
  intro ζ₀ hζ₀
  have hζ₀_norm : ‖ζ₀‖ < γ ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ₀
  let r : ℝ := (‖ζ₀‖ + γ ^ 2) / 2
  have hr_pos : 0 < r := by
    have h0 := norm_nonneg ζ₀; have h1 := sq_pos_of_pos hγ; dsimp [r]; linarith
  have hr_lt : r < γ ^ 2 := by dsimp [r]; linarith
  have hζ₀_ball : ζ₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  let F : ℕ → ℂ → ℂ := fun k w ↦ w ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ)
  have htsum_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, F k w) (Metric.ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_geom_div_sq hγ hr_pos.le hr_lt)
      (fun k ↦ (differentiable_pow k).differentiableOn.div_const _) Metric.isOpen_ball
      fun k w hw ↦ norm_radialSeriesTerm_le (r := r) hγ
        (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)) k
  have hpoly_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑ j ∈ Finset.range n,
        ((γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * w ^ j)
      (Metric.ball 0 r) :=
    DifferentiableOn.fun_sum fun j _ ↦
      (differentiableOn_const _).mul (differentiable_pow j).differentiableOn
  have hfull_diff : DifferentiableOn ℂ (radialRegularPartC γ n) (Metric.ball 0 r) := by
    have hrew : radialRegularPartC γ n = fun w : ℂ ↦
        (∑ j ∈ Finset.range n,
          ((γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * w ^ j) -
        w ^ n * ∑' k : ℕ, F k w := by ext w; rfl
    rw [hrew]
    exact hpoly_diff.sub ((differentiable_pow n).differentiableOn.mul htsum_diff)
  exact (hfull_diff.differentiableAt
    (Metric.isOpen_ball.mem_nhds hζ₀_ball)).differentiableWithinAt

/-- Real-analyticity of `radialRegularPart γ n` on $(-\gamma^2, \gamma^2)$. -/
theorem analyticOnNhd_radialRegularPart {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    AnalyticOnNhd ℝ (radialRegularPart γ n) (Metric.ball 0 (γ ^ 2)) := by
  have hC := (differentiableOn_radialRegularPartC hγ n).analyticOnNhd Metric.isOpen_ball
  intro x hx
  have hx_abs : |x| < γ ^ 2 := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
  have hxC : (x : ℂ) ∈ Metric.ball (0 : ℂ) (γ ^ 2) := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hx_abs
  have hAtR : AnalyticAt ℝ (fun y : ℝ ↦ (radialRegularPartC γ n (y : ℂ)).re) x :=
    (Complex.reCLM.analyticAt _).comp
      (((hC (x : ℂ) hxC).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x))
  refine hAtR.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  rw [← ofReal_radialRegularPart hγ n
    (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hy), Complex.ofReal_re]

/-- Real-analyticity of `radialRemainder γ n` at the origin $\zeta = 0$. -/
theorem analyticAt_radialRemainder_zero {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    AnalyticAt ℝ (radialRemainder γ n) 0 := by
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (γ ^ 2) :=
    Metric.mem_ball_self (sq_pos_of_pos hγ)
  refine (analyticOnNhd_radialRegularPart hγ n 0 h0_mem).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds h0_mem] with ζ hζ
  exact (radialRemainder_eq_radialRegularPart_of_abs_lt n
    (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hζ)).symm

/-- Uniform disk bound on `radialRegularPartC γ n` over $\|\zeta\| \le \gamma^2 / 2$ for
$n \ge 1$. -/
theorem norm_radialRegularPartC_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ γ ^ 2 / 2) :
    ‖radialRegularPartC γ n ζ‖ ≤ 4 * γ ^ (2 * n - 1) := by
  rw [radialRegularPartC_def]
  have hpow_ge : 0 ≤ γ ^ (2 * n - 1) := pow_nonneg hγ.le _
  have hsum1 :
      ‖∑ j ∈ Finset.range n,
          ((γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ζ ^ j‖ ≤
        2 * γ ^ (2 * n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ j ∈ Finset.range n,
        ‖((γ ^ (2 * (n - 1 - j) + 1) / ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ζ ^ j‖ ≤
          γ ^ (2 * n - 1) * ((2⁻¹ : ℝ) ^ j) := by
      intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hden1 : (1 : ℝ) ≤ ((2 * (n - 1 - j) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
      have hmul := mul_le_mul (div_le_self (pow_nonneg hγ.le (2 * (n - 1 - j) + 1)) hden1)
        (pow_le_pow_left₀ (norm_nonneg ζ) hζ j) (pow_nonneg (norm_nonneg ζ) j)
        (pow_nonneg hγ.le (2 * (n - 1 - j) + 1))
      refine hmul.trans_eq ?_
      have hexp : 2 * (n - 1 - j) + 1 + 2 * j = 2 * n - 1 := by omega
      rw [div_pow, ← pow_mul, mul_div_assoc', ← pow_add, hexp]
      simp only [div_eq_mul_inv, inv_pow]
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum]
    have hgeom2 := Summable.sum_le_tsum (Finset.range n) (fun _ _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)] at hgeom2
    nlinarith [show (1 - (2⁻¹ : ℝ))⁻¹ = 2 by norm_num]
  have hs := summable_radialRegularPartC_term hγ (hζ.trans_lt (half_lt_self (sq_pos_of_pos hγ)))
  have hsum2 :
      ‖ζ ^ n * ∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ)‖ ≤
        γ ^ (2 * n - 1) := by
    rw [norm_mul, norm_pow]
    have htsum_bound :
        ‖∑' k : ℕ, ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ)‖ ≤ γ⁻¹ * 2 := by
      refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
      have hterm_k : ∀ k : ℕ,
          ‖ζ ^ k / (((2 * k + 1 : ℕ) : ℝ) * γ ^ (2 * k + 1) : ℂ)‖ ≤ γ⁻¹ * (2⁻¹ : ℝ) ^ k :=
        fun k ↦ (norm_radialSeriesTerm_le hγ hζ k).trans_eq (by
          rw [div_pow, ← pow_mul, pow_succ γ (2 * k)]
          simp only [div_eq_mul_inv, inv_pow]
          field_simp [hγ.ne'])
      have hle := Summable.tsum_le_tsum hterm_k hs.norm
        ((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left γ⁻¹)
      rw [tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)] at hle
      simpa using hle.trans_eq (by norm_num)
    have hmul := mul_le_mul (pow_le_pow_left₀ (norm_nonneg ζ) hζ n) htsum_bound
      (norm_nonneg _) (pow_nonneg (by positivity) n)
    refine hmul.trans ?_
    have hhalf : (2⁻¹ : ℝ) ^ n * 2 ≤ 1 := by
      linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hn,
        show (2⁻¹ : ℝ) ^ 1 = 2⁻¹ from pow_one _]
    have hexp : γ ^ (2 * n) * γ⁻¹ = γ ^ (2 * n - 1) := by
      have h2n : 2 * n = (2 * n - 1) + 1 := by omega
      conv_lhs => rw [h2n, pow_succ, mul_assoc, mul_inv_cancel₀ hγ.ne', mul_one]
    have hrw : (γ ^ 2 / 2) ^ n * (γ⁻¹ * 2) = (γ ^ (2 * n) * γ⁻¹) * ((2⁻¹ : ℝ) ^ n * 2) := by
      rw [div_pow, ← pow_mul]; simp only [div_eq_mul_inv, inv_pow]; ring
    rw [hrw, hexp]
    exact mul_le_of_le_one_right hpow_ge hhalf
  exact (norm_sub_le _ _).trans (by linarith)

/-- Left-hand limit of $I_n(\zeta)$ as $\zeta \to 0^-$ for $n \ge 1$:
$$\lim_{\zeta \to 0^-} I_n(\zeta) = \frac{\gamma^{2n-1}}{2n-1}.$$ -/
theorem tendsto_radialIntegral_zero_left {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (radialIntegral γ n) (𝓝[<] 0)
      (𝓝 (γ ^ (2 * n - 1) / ((2 * n - 1 : ℕ) : ℝ))) := by
  have hev : radialIntegral γ n =ᶠ[𝓝[<] 0] fun ζ : ℝ ↦
      (Real.pi / 2) * (ζ ^ n / Real.sqrt (-ζ)) + radialRegularPart γ n ζ := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (sq_pos_of_pos hγ))] with ζ hζ
    exact radialIntegral_eq_of_neg_of_abs_lt hγ n hζ.2
      (by rw [abs_of_neg hζ.2]; linarith [hζ.1])
  have hsqrt_lim : Tendsto (fun ζ : ℝ ↦ ζ ^ n / Real.sqrt (-ζ)) (𝓝[<] 0) (𝓝 0) := by
    have hev_sqrt : (fun ζ : ℝ ↦ ζ ^ n / Real.sqrt (-ζ)) =ᶠ[𝓝[<] 0]
        fun ζ : ℝ ↦ -(ζ ^ (n - 1) * Real.sqrt (-ζ)) := by
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have hs_pos : 0 < Real.sqrt (-ζ) := Real.sqrt_pos.mpr (neg_pos.mpr hζ)
      have hdiv : ζ / Real.sqrt (-ζ) = -Real.sqrt (-ζ) := by
        rw [eq_neg_iff_add_eq_zero]; field_simp [hs_pos.ne']
        rw [Real.sq_sqrt (neg_pos.mpr hζ).le]; ring
      conv_lhs => rw [(Nat.sub_add_cancel hn).symm, pow_succ]
      rw [mul_div_assoc, hdiv]; ring
    have hcont : ContinuousAt (fun ζ : ℝ ↦ -(ζ ^ (n - 1) * Real.sqrt (-ζ))) 0 :=
      (((continuous_pow (n - 1)).mul (Real.continuous_sqrt.comp continuous_neg)).neg).continuousAt
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
    simp only [neg_zero, Real.sqrt_zero, mul_zero] at hlim
    exact hlim.congr' hev_sqrt.symm
  have hpart1 : Tendsto (fun ζ : ℝ ↦ (Real.pi / 2) * (ζ ^ n / Real.sqrt (-ζ))) (𝓝[<] 0)
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.pi / 2)).mul hsqrt_lim
  have hpart2 : Tendsto (radialRegularPart γ n) (𝓝[<] 0)
      (𝓝 (γ ^ (2 * n - 1) / ((2 * n - 1 : ℕ) : ℝ))) := by
    have hcont := (analyticOnNhd_radialRegularPart hγ n 0
      (Metric.mem_ball_self (sq_pos_of_pos hγ))).continuousAt
    rw [← radialRegularPart_zero γ hn]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa using (hpart1.add hpart2).congr' hev.symm

end Papers.arxiv_1412_0598

end
