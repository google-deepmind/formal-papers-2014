module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, "Random Attractors of Stochastic
   Lattice Dynamical Systems Driven by Fractional Brownian Motions and its Erratum",
   arXiv:1408.6128 (v1), https://arxiv.org/abs/1408.6128, DOI:
   https://doi.org/10.1142/S0218127413500417. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1408_6128.FbmErgodicity

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional Ornstein–Uhlenbeck Process and Tempered Growth (Eqs. (13)–(16))

This module formalizes the fractional Ornstein–Uhlenbeck (fOU) auxiliary process and
Lemma 1 from Section 3 of Gu (2013/2014) (`arXiv:1408.6128v1`, lines 489–533,
Eqs. (13)–(16)):

1. Integration-by-parts representation of the finite-time fOU solution Eq. (14)
   `u(t) = u₀ e^{-λ t} + W(t) - λ e^{-λ t} ∫₀ᵗ e^{λ s} W(s) ds` (`fracOUFinite`), its initial
   condition `fracOUFinite_zero`, pathwise ODE verification `(d/dt)(u(t) - W(t)) = -λ u(t)`
   (`hasDerivAt_fracOUFinite_sub`, Eq. (13)), and pullback convergence
   `fracOUFinite lam u₀ t (wienerShift (-t) ω) → fracOU lam 0 ω` (`tendsto_fracOUFinite_pullback`).
2. Stationary pullback fOU process Eq. (15)
   `\bar{u}(t, ω) = W(t, ω) - λ e^{-λ t} ∫_{-∞}^t e^{λ s} W(s, ω) ds` (`fracOU`).
3. Strict stationary cocycle identity `\bar{u}(t, θ_r ω) = \bar{u}(t + r, ω)` on
   `subquadraticGrowthSet` (`\bar{\Omega}`) (`fracOU_stationarity`).
4. Pathwise differentiability of `\bar{u}(t, ω) - W(t, ω)` with derivative `-λ \bar{u}(t, ω)`
   (`hasDerivAt_fracOU_sub`).
5. Lemma 1 (`lemma_property`): existence of a tempered positive random variable
   `ρ : FbmPathSpace → ℝ` satisfying both `‖W(t, ω)‖ ≤ ρ(ω)(1 + |t|²)` (Eq. (16)) and
   `‖\bar{u}(t, ω)‖ ≤ 4 ρ(ω)(1 + |t|)²` for all `ω ∈ \bar{\Omega}` and `t ∈ ℝ`.

## Main declarations

* `Papers.«arxiv-1408.6128».fracOUFinite`,
  `Papers.«arxiv-1408.6128».hasDerivAt_fracOUFinite_sub`,
  `Papers.«arxiv-1408.6128».tendsto_fracOUFinite_pullback`: finite-time fOU solution (Eq. (14)),
  ODE verification (Eq. (13)), and pullback limit (Eq. (15)).
* `Papers.«arxiv-1408.6128».fracOU`: stationary pullback fOU process (Eq. (15)).
* `Papers.«arxiv-1408.6128».integrableOn_exp_smul_fbm`: Bochner integrability of
  `s ↦ e^{λ s} • W(s, ω)` on `(-∞, t]` for `ω ∈ \bar{\Omega}`.
* `Papers.«arxiv-1408.6128».fracOU_stationarity`: stationarity
  `\bar{u}(t, θ_r ω) = \bar{u}(t + r, ω)`.
* `Papers.«arxiv-1408.6128».hasDerivAt_fracOU_sub`: pathwise derivative identity
  `(d/dt)(\bar{u}(t, ω) - W(t, ω)) = -λ \bar{u}(t, ω)`.
* `Papers.«arxiv-1408.6128».lemma_property`: Lemma 1 polynomial growth bound
  `‖\bar{u}(t, ω)‖ ≤ 4 ρ(ω) (1 + |t|)²` with tempered `ρ`.

## Source correspondence

* Section 3 (`fBm_RA12.tex`, lines 489–533, Eqs. (13)–(16), Lemma 1):
  `fracOUFinite`, `hasDerivAt_fracOUFinite_sub`, `tendsto_fracOUFinite_pullback`, `fracOU`,
  `integrableOn_exp_smul_fbm`, `fracOU_stationarity`, `hasDerivAt_fracOU_sub`, `lemma_property`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero RealInnerProductSpace Papers.arxiv_1408_6128

/-! ### Exponential-polynomial integrals on `(0, ∞)` and `(-∞, t]` -/

section ExpPolyIntegrals

lemma integrableOn_exp_neg_mul_Ioi_of_pos {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-lam * u)) (Ioi 0) volume := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) (Real.exp (-lam * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (Real.exp (-lam * u) * (-lam)) u := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (-lam * u)).comp u ((hasDerivAt_id' u).const_mul (-lam))
    convert (h1.neg.div_const lam) using 1
    field_simp [hlam.ne']
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-lam * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using (h0.neg.div_const lam)
  have hcont : Continuous fun x : ℝ ↦ -Real.exp (-lam * x) / lam :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg).div_const lam
  exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt hderiv
    (fun u _ ↦ (Real.exp_pos _).le) htend

lemma integral_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-lam * u)) = 1 / lam := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) (Real.exp (-lam * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (Real.exp (-lam * u) * (-lam)) u := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (-lam * u)).comp u ((hasDerivAt_id' u).const_mul (-lam))
    convert (h1.neg.div_const lam) using 1
    field_simp [hlam.ne']
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-lam * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using (h0.neg.div_const lam)
  have hcont : Continuous fun x : ℝ ↦ -Real.exp (-lam * x) / lam :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg).div_const lam
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv
    (integrableOn_exp_neg_mul_Ioi_of_pos hlam) htend
  rw [hval]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma tendsto_rpow_nat_mul_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ Real.exp (-lam * x) * x ^ k) atTop (𝓝 0) := by
  have hbase : Tendsto (fun y : ℝ ↦ y ^ k * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hcomp : Tendsto (fun x : ℝ ↦ (lam * x) ^ k * Real.exp (-(lam * x))) atTop (𝓝 0) :=
    hbase.comp (tendsto_id.const_mul_atTop hlam)
  have hscale : Tendsto (fun x : ℝ ↦ (1 / lam ^ k) * ((lam * x) ^ k * Real.exp (-(lam * x))))
      atTop (𝓝 ((1 / lam ^ k) * 0)) :=
    hcomp.const_mul _
  rw [mul_zero] at hscale
  refine hscale.congr fun x ↦ ?_
  rw [mul_pow, neg_mul]
  field_simp [pow_ne_zero k hlam.ne']

lemma integrableOn_exp_neg_mul_sq_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-lam * u) * u ^ 2) (Ioi 0) volume := by
  let g : ℝ → ℝ := fun x ↦ -Real.exp (-lam * x) * (x ^ 2 / lam + 2 * x / lam ^ 2 + 2 / lam ^ 3)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (Real.exp (-lam * u) * u ^ 2) u := by
    intro u _
    have he : HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x)) (lam * Real.exp (-lam * u)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (Real.exp (-lam * u) * (-lam)) u := by
        simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (-lam * u)).comp u
          ((hasDerivAt_id' u).const_mul (-lam))
      convert h1.neg using 1; ring
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / lam + 2 * x / lam ^ 2 + 2 / lam ^ 3)
        (2 * u / lam + 2 / lam ^ 2) u := by
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / lam) (2 * u / lam) u := by
        simpa using (hasDerivAt_pow 2 u).div_const lam
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x / lam ^ 2) (2 / lam ^ 2) u := by
        simpa using ((hasDerivAt_id' u).const_mul 2).div_const (lam ^ 2)
      exact (h2.add hlin).add_const (2 / lam ^ 3)
    convert he.mul hp using 1
    field_simp [hlam.ne']
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have ht2 := (tendsto_rpow_nat_mul_exp_neg_mul hlam 2).div_const lam
    have ht1 := ((tendsto_rpow_nat_mul_exp_neg_mul hlam 1).const_mul 2).div_const (lam ^ 2)
    have ht0 := ((tendsto_rpow_nat_mul_exp_neg_mul hlam 0).const_mul 2).div_const (lam ^ 3)
    have hsum : Tendsto (fun x : ℝ ↦
        -(Real.exp (-lam * x) * x ^ 2 / lam + 2 * (Real.exp (-lam * x) * x ^ 1) / lam ^ 2 +
          2 * (Real.exp (-lam * x) * x ^ 0) / lam ^ 3)) atTop (𝓝 0) := by
      simpa using ((ht2.add ht1).add ht0).neg
    refine hsum.congr fun x ↦ ?_
    dsimp [g]; ring
  exact integrableOn_Ioi_deriv_of_nonneg (by dsimp [g]; fun_prop) hderiv
    (fun u _ ↦ by positivity) htend

lemma integral_exp_neg_mul_sq_Ioi {lam : ℝ} (hlam : 0 < lam) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * u ^ 2) = 2 / lam ^ 3 := by
  let g : ℝ → ℝ := fun x ↦ -Real.exp (-lam * x) * (x ^ 2 / lam + 2 * x / lam ^ 2 + 2 / lam ^ 3)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (Real.exp (-lam * u) * u ^ 2) u := by
    intro u _
    have he : HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x)) (lam * Real.exp (-lam * u)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (Real.exp (-lam * u) * (-lam)) u := by
        simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (-lam * u)).comp u
          ((hasDerivAt_id' u).const_mul (-lam))
      convert h1.neg using 1; ring
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / lam + 2 * x / lam ^ 2 + 2 / lam ^ 3)
        (2 * u / lam + 2 / lam ^ 2) u := by
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / lam) (2 * u / lam) u := by
        simpa using (hasDerivAt_pow 2 u).div_const lam
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x / lam ^ 2) (2 / lam ^ 2) u := by
        simpa using ((hasDerivAt_id' u).const_mul 2).div_const (lam ^ 2)
      exact (h2.add hlin).add_const (2 / lam ^ 3)
    convert he.mul hp using 1
    field_simp [hlam.ne']
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have ht2 := (tendsto_rpow_nat_mul_exp_neg_mul hlam 2).div_const lam
    have ht1 := ((tendsto_rpow_nat_mul_exp_neg_mul hlam 1).const_mul 2).div_const (lam ^ 2)
    have ht0 := ((tendsto_rpow_nat_mul_exp_neg_mul hlam 0).const_mul 2).div_const (lam ^ 3)
    have hsum : Tendsto (fun x : ℝ ↦
        -(Real.exp (-lam * x) * x ^ 2 / lam + 2 * (Real.exp (-lam * x) * x ^ 1) / lam ^ 2 +
          2 * (Real.exp (-lam * x) * x ^ 0) / lam ^ 3)) atTop (𝓝 0) := by
      simpa using ((ht2.add ht1).add ht0).neg
    refine hsum.congr fun x ↦ ?_
    dsimp [g]; ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto (by dsimp [g]; fun_prop) hderiv
    (integrableOn_exp_neg_mul_sq_Ioi hlam) htend
  dsimp [g] at hval
  rw [hval]
  simp

lemma integrableOn_exp_mul_Iic_of_pos {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s)) (Iic t) volume := by
  have hmp := Measure.measurePreserving_sub_left volume t
  have hpre : (fun u : ℝ ↦ t - u) ⁻¹' Iic t = Ici 0 := by ext u; simp
  refine (hmp.integrableOn_comp_preimage (Homeomorph.subLeft t).measurableEmbedding).mp ?_
  rw [hpre, integrableOn_Ici_iff_integrableOn_Ioi]
  dsimp only [Function.comp_def]
  have heq : (fun u : ℝ ↦ Real.exp (lam * (t - u))) =
      fun u : ℝ ↦ Real.exp (lam * t) * Real.exp (-lam * u) := by
    ext u; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  exact (integrableOn_exp_neg_mul_Ioi_of_pos hlam).const_mul _

lemma integral_exp_mul_Iic {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (∫ s in Iic t, Real.exp (lam * s)) = Real.exp (lam * t) / lam := by
  have hmp := Measure.measurePreserving_sub_left volume t
  have hpre : (fun u : ℝ ↦ t - u) ⁻¹' Iic t = Ici 0 := by ext u; simp
  have hshift := hmp.setIntegral_preimage_emb (Homeomorph.subLeft t).measurableEmbedding
    (fun s : ℝ ↦ Real.exp (lam * s)) (Iic t)
  rw [hpre, integral_Ici_eq_integral_Ioi] at hshift
  rw [← hshift]
  have heq : (fun u : ℝ ↦ Real.exp (lam * (t - u))) =
      fun u : ℝ ↦ Real.exp (lam * t) * Real.exp (-lam * u) := by
    ext u; rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul, integral_exp_neg_mul_Ioi hlam]
  ring

lemma integrableOn_exp_mul_one_add_sq_Iic {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) * (1 + s ^ 2)) (Iic t) volume := by
  have hmp := Measure.measurePreserving_sub_left volume t
  have hpre : (fun u : ℝ ↦ t - u) ⁻¹' Iic t = Ici 0 := by ext u; simp
  refine (hmp.integrableOn_comp_preimage (Homeomorph.subLeft t).measurableEmbedding).mp ?_
  rw [hpre, integrableOn_Ici_iff_integrableOn_Ioi]
  have hdom : IntegrableOn (fun u : ℝ ↦
      Real.exp (lam * t) * (1 + 2 * t ^ 2) * Real.exp (-lam * u) +
        (2 * Real.exp (lam * t)) * (Real.exp (-lam * u) * u ^ 2)) (Ioi 0) volume :=
    ((integrableOn_exp_neg_mul_Ioi_of_pos hlam).const_mul _).add
      ((integrableOn_exp_neg_mul_sq_Ioi hlam).const_mul _)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  change ‖Real.exp (lam * (t - u)) * (1 + (t - u) ^ 2)‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (lam * (t - u)) = Real.exp (lam * t) * Real.exp (-lam * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq : 1 + (t - u) ^ 2 ≤ (1 + 2 * t ^ 2) + 2 * u ^ 2 := by nlinarith [sq_nonneg (t + u)]
  rw [hexp]
  calc
    Real.exp (lam * t) * Real.exp (-lam * u) * (1 + (t - u) ^ 2)
        ≤ Real.exp (lam * t) * Real.exp (-lam * u) * ((1 + 2 * t ^ 2) + 2 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Real.exp (lam * t) * (1 + 2 * t ^ 2) * Real.exp (-lam * u) +
          (2 * Real.exp (lam * t)) * (Real.exp (-lam * u) * u ^ 2) := by ring

lemma integral_exp_mul_one_add_sq_Iic_le {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (∫ s in Iic t, Real.exp (lam * s) * (1 + s ^ 2)) ≤
      Real.exp (lam * t) * (2 / lam + 4 / lam ^ 3) * (1 + t ^ 2) := by
  have hmp := Measure.measurePreserving_sub_left volume t
  have hpre : (fun u : ℝ ↦ t - u) ⁻¹' Iic t = Ici 0 := by ext u; simp
  have hshift := hmp.setIntegral_preimage_emb (Homeomorph.subLeft t).measurableEmbedding
    (fun s : ℝ ↦ Real.exp (lam * s) * (1 + s ^ 2)) (Iic t)
  rw [hpre, integral_Ici_eq_integral_Ioi] at hshift
  rw [← hshift]
  have hdom : IntegrableOn (fun u : ℝ ↦
      Real.exp (lam * t) * (1 + 2 * t ^ 2) * Real.exp (-lam * u) +
        (2 * Real.exp (lam * t)) * (Real.exp (-lam * u) * u ^ 2)) (Ioi 0) volume :=
    ((integrableOn_exp_neg_mul_Ioi_of_pos hlam).const_mul _).add
      ((integrableOn_exp_neg_mul_sq_Ioi hlam).const_mul _)
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ Real.exp (lam * (t - u)) * (1 + (t - u) ^ 2))
      (Ioi 0) volume := by
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (lam * (t - u)) = Real.exp (lam * t) * Real.exp (-lam * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : 1 + (t - u) ^ 2 ≤ (1 + 2 * t ^ 2) + 2 * u ^ 2 := by nlinarith [sq_nonneg (t + u)]
    rw [hexp]
    calc
      Real.exp (lam * t) * Real.exp (-lam * u) * (1 + (t - u) ^ 2)
          ≤ Real.exp (lam * t) * Real.exp (-lam * u) * ((1 + 2 * t ^ 2) + 2 * u ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Real.exp (lam * t) * (1 + 2 * t ^ 2) * Real.exp (-lam * u) +
            (2 * Real.exp (lam * t)) * (Real.exp (-lam * u) * u ^ 2) := by ring
  have hmono : (∫ u in Ioi (0 : ℝ), Real.exp (lam * (t - u)) * (1 + (t - u) ^ 2)) ≤
      ∫ u in Ioi (0 : ℝ),
        (Real.exp (lam * t) * (1 + 2 * t ^ 2) * Real.exp (-lam * u) +
          (2 * Real.exp (lam * t)) * (Real.exp (-lam * u) * u ^ 2)) := by
    refine setIntegral_mono_on hint_lhs hdom measurableSet_Ioi fun u _ ↦ ?_
    have hexp : Real.exp (lam * (t - u)) = Real.exp (lam * t) * Real.exp (-lam * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : 1 + (t - u) ^ 2 ≤ (1 + 2 * t ^ 2) + 2 * u ^ 2 := by nlinarith [sq_nonneg (t + u)]
    rw [hexp]
    calc
      Real.exp (lam * t) * Real.exp (-lam * u) * (1 + (t - u) ^ 2)
          ≤ Real.exp (lam * t) * Real.exp (-lam * u) * ((1 + 2 * t ^ 2) + 2 * u ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Real.exp (lam * t) * (1 + 2 * t ^ 2) * Real.exp (-lam * u) +
            (2 * Real.exp (lam * t)) * (Real.exp (-lam * u) * u ^ 2) := by ring
  rw [integral_add ((integrableOn_exp_neg_mul_Ioi_of_pos hlam).const_mul _)
      ((integrableOn_exp_neg_mul_sq_Ioi hlam).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_Ioi hlam, integral_exp_neg_mul_sq_Ioi hlam] at hmono
  have hexp_pos : 0 ≤ Real.exp (lam * t) := (Real.exp_pos _).le
  have h1 : 1 + 2 * t ^ 2 ≤ 2 * (1 + t ^ 2) := by linarith
  have h2 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hlam_pos : 0 < 1 / lam := one_div_pos.mpr hlam
  calc
    (∫ u in Ioi (0 : ℝ), Real.exp (lam * (t - u)) * (1 + (t - u) ^ 2))
        ≤ Real.exp (lam * t) * (1 + 2 * t ^ 2) * (1 / lam) +
            2 * Real.exp (lam * t) * (2 / lam ^ 3) := hmono
    _ ≤ Real.exp (lam * t) * (2 * (1 + t ^ 2)) * (1 / lam) +
          2 * Real.exp (lam * t) * (2 / lam ^ 3) * (1 + t ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hexp_pos) hlam_pos.le)
            (le_mul_of_one_le_right (by positivity) h2)
    _ = Real.exp (lam * t) * (2 / lam + 4 / lam ^ 3) * (1 + t ^ 2) := by ring

end ExpPolyIntegrals

/-! ### Fractional Ornstein–Uhlenbeck process and stationary growth bound -/

section FractionalOUProcess

/-- Finite-time fractional Ornstein–Uhlenbeck solution starting from `u₀` at `t = 0`, written via
Riemann–Stieltjes integration by parts since `W(0, ω) = 0`:
`u(t) = u₀ e^{-λ t} + W(t) - λ e^{-λ t} ∫₀ᵗ e^{λ s} W(s) ds`. -/
noncomputable def fracOUFinite (lam : ℝ) (u₀ : L2Z) (t : ℝ) (ω : FbmPathSpace) : L2Z :=
  Real.exp (-lam * t) • u₀ + ω t -
    (lam * Real.exp (-lam * t)) • ∫ s in (0 : ℝ)..t, Real.exp (lam * s) • ω s

/-- Definitional unfolding of `fracOUFinite`. -/
lemma fracOUFinite_def (lam : ℝ) (u₀ : L2Z) (t : ℝ) (ω : FbmPathSpace) :
    fracOUFinite lam u₀ t ω = Real.exp (-lam * t) • u₀ + ω t -
      (lam * Real.exp (-lam * t)) • ∫ s in (0 : ℝ)..t, Real.exp (lam * s) • ω s :=
  rfl

/-- Initial value identity `fracOUFinite lam u₀ 0 ω = u₀`. -/
@[simp]
lemma fracOUFinite_zero (lam : ℝ) (u₀ : L2Z) (ω : FbmPathSpace) :
    fracOUFinite lam u₀ 0 ω = u₀ := by
  simp [fracOUFinite_def]

/-- Pathwise linear ODE verification for `fracOUFinite`: for every `λ : ℝ`, `u₀ : L2Z`, and
sample path `ω : FbmPathSpace`, `(d/dt)(fracOUFinite lam u₀ t ω - ω t) = -λ fracOUFinite lam u₀ t ω`
for all `t ∈ ℝ`. -/
theorem hasDerivAt_fracOUFinite_sub (lam : ℝ) (u₀ : L2Z) (ω : FbmPathSpace) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fracOUFinite lam u₀ s ω - ω s)
      (-lam • fracOUFinite lam u₀ t ω) t := by
  have hcont : Continuous (fun r : ℝ ↦ Real.exp (lam * r) • ω r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (map_continuous ω)
  let G : ℝ → L2Z := fun s ↦ ∫ r in (0 : ℝ)..s, Real.exp (lam * r) • ω r
  have hG_deriv : HasDerivAt G (Real.exp (lam * t) • ω t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt
  have he1_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
      (Real.exp (-lam * t) * (-lam)) t := by
    simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (-lam * t)).comp t
      ((hasDerivAt_id' t).const_mul (-lam))
  have hu0_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s) • u₀)
      ((-lam * Real.exp (-lam * t)) • u₀) t := by
    convert he1_deriv.smul_const u₀ using 1
    ring_nf
  have he2_deriv : HasDerivAt (fun s : ℝ ↦ -(lam * Real.exp (-lam * s)))
      (lam ^ 2 * Real.exp (-lam * t)) t := by
    convert (he1_deriv.const_mul lam).neg using 1
    ring
  have hprod_deriv := he2_deriv.smul hG_deriv
  have hcongr : (fun s : ℝ ↦ fracOUFinite lam u₀ s ω - ω s) =
      fun s : ℝ ↦ Real.exp (-lam * s) • u₀ + -(lam * Real.exp (-lam * s)) • G s := by
    funext s
    rw [fracOUFinite_def, neg_smul]
    abel
  rw [hcongr]
  convert hu0_deriv.add hprod_deriv using 1
  dsimp only [G]
  rw [fracOUFinite_def, smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
  have hc1 : -(lam * Real.exp (-lam * t)) * Real.exp (lam * t) = -lam := by
    rw [neg_mul, mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hc2 : -lam * (lam * Real.exp (-lam * t)) = -(lam ^ 2 * Real.exp (-lam * t)) := by ring
  rw [hc1, hc2, neg_smul, neg_smul, sub_neg_eq_add]
  abel

/-- Stationary pullback fractional Ornstein–Uhlenbeck process on `(-∞, t]`, written via
Riemann–Stieltjes integration by parts:
`\bar{u}(t, ω) = W(t, ω) - λ e^{-λ t} ∫_{-∞}^t e^{λ s} W(s, ω) ds`. -/
noncomputable def fracOU (lam : ℝ) (t : ℝ) (ω : FbmPathSpace) : L2Z :=
  ω t - (lam * Real.exp (-lam * t)) • ∫ s in Iic t, Real.exp (lam * s) • ω s

lemma fracOU_def (lam : ℝ) (t : ℝ) (ω : FbmPathSpace) :
    fracOU lam t ω =
      ω t - (lam * Real.exp (-lam * t)) • ∫ s in Iic t, Real.exp (lam * s) • ω s := rfl

lemma integrableOn_exp_smul_fbm {lam : ℝ} (hlam : 0 < lam) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) • ω s) (Iic t) volume := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (lam * s) • ω s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (map_continuous ω)
  refine ((integrableOn_exp_mul_one_add_sq_Iic hlam t).const_mul (growthBoundRV ω)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    Real.exp (lam * s) * ‖ω s‖ ≤ Real.exp (lam * s) * (growthBoundRV ω * (1 + s ^ 2)) :=
      mul_le_mul_of_nonneg_left (norm_le_growthBoundRV hω s) (Real.exp_pos _).le
    _ = growthBoundRV ω * (Real.exp (lam * s) * (1 + s ^ 2)) := by ring

/-- Pullback convergence of the finite-time fractional Ornstein–Uhlenbeck process to the stationary
solution at `t = 0`: for every `λ > 0`, initial state `u₀ : L2Z`, and path
`ω ∈ subquadraticGrowthSet`, `fracOUFinite lam u₀ t (wienerShift (-t) ω) → fracOU lam 0 ω` as
`t → ∞`. -/
theorem tendsto_fracOUFinite_pullback {lam : ℝ} (hlam : 0 < lam) (u₀ : L2Z) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) :
    Tendsto (fun t : ℝ ↦ fracOUFinite lam u₀ t (wienerShift (-t) ω)) atTop
      (𝓝 (fracOU lam 0 ω)) := by
  have heq : ∀ t : ℝ,
      fracOUFinite lam u₀ t (wienerShift (-t) ω) =
        Real.exp (-lam * t) • (u₀ - ω (-t)) -
          lam • ∫ r in (-t)..(0 : ℝ), Real.exp (lam * r) • ω r := fun t ↦ by
    have hconst : (∫ s in (0 : ℝ)..t, Real.exp (lam * s) • ω (-t)) =
        ((Real.exp (lam * t) - 1) / lam) • ω (-t) := by
      rw [intervalIntegral.integral_smul_const]
      have hIntExp : (∫ s in (0 : ℝ)..t, Real.exp (lam * s)) =
          (Real.exp (lam * t) - 1) / lam := by
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun r : ℝ ↦ Real.exp (lam * r) / lam)
              (Real.exp (lam * x)) x := fun x _ ↦ by
          have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (lam * r))
              (Real.exp (lam * x) * lam) x := by
            simpa only [Function.comp_def, mul_one] using
              (Real.hasDerivAt_exp (lam * x)).comp x ((hasDerivAt_id' x).const_mul lam)
          convert h1.div_const lam using 1
          field_simp [hlam.ne']
        have hint : IntervalIntegrable (fun r : ℝ ↦ Real.exp (lam * r)) volume 0 t :=
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).intervalIntegrable 0 t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        simp [mul_zero, sub_div]
      rw [hIntExp]
    have hsplit : (fun s : ℝ ↦ Real.exp (lam * s) • (wienerShift (-t) ω s)) =
        fun s : ℝ ↦ Real.exp (lam * s) • ω (s - t) - Real.exp (lam * s) • ω (-t) := by
      funext s; rw [wienerShift_apply, ← sub_eq_add_neg, smul_sub]
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (lam * s) • ω (s - t)) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        ((map_continuous ω).comp (continuous_id.sub continuous_const))).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (lam * s) • ω (-t)) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        continuous_const).intervalIntegrable 0 t
    have hshift : (∫ s in (0 : ℝ)..t, Real.exp (lam * s) • ω (s - t)) =
        Real.exp (lam * t) • ∫ r in (-t)..(0 : ℝ), Real.exp (lam * r) • ω r := by
      have hc : (fun s : ℝ ↦ Real.exp (lam * s) • ω (s - t)) =
          fun s : ℝ ↦ Real.exp (lam * t) • (Real.exp (lam * (s - t)) • ω (s - t)) := by
        funext s; rw [smul_smul, ← Real.exp_add]; congr 2; ring
      rw [hc, intervalIntegral.integral_smul,
        intervalIntegral.integral_comp_sub_right (f := fun r ↦ Real.exp (lam * r) • ω r) t]
      simp [zero_sub, sub_self]
    rw [fracOUFinite_def, hsplit, intervalIntegral.integral_sub hint1 hint2, hshift, hconst,
      wienerShift_apply, add_neg_cancel, map_zero, zero_sub,
      smul_sub, smul_smul, smul_smul]
    have hcoef1 : (lam * Real.exp (-lam * t)) * Real.exp (lam * t) = lam := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hcoef2 : (lam * Real.exp (-lam * t)) * ((Real.exp (lam * t) - 1) / lam) =
        1 - Real.exp (-lam * t) := by
      have hexp : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc
        (lam * Real.exp (-lam * t)) * ((Real.exp (lam * t) - 1) / lam)
            = (lam / lam) * (Real.exp (-lam * t) * Real.exp (lam * t) - Real.exp (-lam * t)) := by
              ring
        _ = 1 - Real.exp (-lam * t) := by rw [div_self hlam.ne', hexp, one_mul]
    rw [hcoef1, hcoef2, sub_smul, one_smul, smul_sub]
    abel
  simp_rw [heq]
  have hzero1 : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) • (u₀ - ω (-t))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpoly : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * (‖u₀‖ + growthBoundRV ω * (1 + t ^ 2)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (‖u₀‖ + growthBoundRV ω) * Real.exp (-lam * t))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).const_mul _
      have h2 : Tendsto (fun t : ℝ ↦ growthBoundRV ω * (t ^ 2 * Real.exp (-lam * t)))
          atTop (𝓝 0) := by
        have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        have hcomp : Tendsto (fun t : ℝ ↦ (lam * t) ^ 2 * Real.exp (-(lam * t))) atTop (𝓝 0) :=
          hlim.comp (tendsto_id.const_mul_atTop hlam)
        have hscale : Tendsto (fun t : ℝ ↦ (growthBoundRV ω / lam ^ 2) *
            ((lam * t) ^ 2 * Real.exp (-(lam * t)))) atTop (𝓝 0) := by
          simpa using hcomp.const_mul (growthBoundRV ω / lam ^ 2)
        refine hscale.congr fun t ↦ ?_
        rw [show -(lam * t) = -lam * t from by ring]
        calc
          (growthBoundRV ω / lam ^ 2) * ((lam * t) ^ 2 * Real.exp (-lam * t))
              = growthBoundRV ω * ((lam ^ 2 / lam ^ 2) * (t ^ 2 * Real.exp (-lam * t))) := by
                ring
          _ = growthBoundRV ω * (t ^ 2 * Real.exp (-lam * t)) := by
                rw [div_self (pow_ne_zero 2 hlam.ne'), one_mul]
      have h12 : Tendsto (fun t : ℝ ↦
          (‖u₀‖ + growthBoundRV ω) * Real.exp (-lam * t) +
            growthBoundRV ω * (t ^ 2 * Real.exp (-lam * t))) atTop (𝓝 0) := by
        simpa [add_zero] using h1.add h2
      refine h12.congr fun t ↦ ?_
      ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hpoly
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hω_le := norm_le_growthBoundRV hω (-t)
    rw [neg_sq] at hω_le
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hω_le)
  have hint_Iic : IntegrableOn (fun r : ℝ ↦ Real.exp (lam * r) • ω r) (Iic 0) volume :=
    integrableOn_exp_smul_fbm hlam hω 0
  have hint_lim : Tendsto (fun t : ℝ ↦ ∫ r in (-t)..(0 : ℝ), Real.exp (lam * r) • ω r)
      atTop (𝓝 (∫ r in Iic (0 : ℝ), Real.exp (lam * r) • ω r)) :=
    intervalIntegral_tendsto_integral_Iic 0 hint_Iic tendsto_neg_atTop_atBot
  have hlim2 : Tendsto (fun t : ℝ ↦ lam • ∫ r in (-t)..(0 : ℝ), Real.exp (lam * r) • ω r)
      atTop (𝓝 (lam • ∫ r in Iic (0 : ℝ), Real.exp (lam * r) • ω r)) :=
    tendsto_const_nhds.smul hint_lim
  have hsub := hzero1.sub hlim2
  rw [fracOU_def, map_zero, mul_zero, Real.exp_zero, mul_one, zero_sub]
  simpa using hsub

/-- Stationarity / cocycle property of the fractional Ornstein–Uhlenbeck process:
`\bar{u}(t, θ_r ω) = \bar{u}(t + r, ω)` for all `t, r ∈ ℝ` and `ω ∈ subquadraticGrowthSet`. -/
theorem fracOU_stationarity {lam : ℝ} (hlam : 0 < lam) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) (t r : ℝ) :
    fracOU lam t (wienerShift r ω) = fracOU lam (t + r) ω := by
  have hint1 : IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) • ω (s + r)) (Iic t) volume := by
    have hmp := measurePreserving_add_right volume r
    have hpre : (fun s : ℝ ↦ s + r) ⁻¹' Iic (t + r) = Iic t := by ext s; simp
    have hshift := (hmp.integrableOn_comp_preimage (Homeomorph.addRight r).measurableEmbedding).mpr
      (integrableOn_exp_smul_fbm hlam hω (t + r))
    dsimp only [Function.comp_def] at hshift
    have heq : (fun s : ℝ ↦ Real.exp (lam * (s + r)) • ω (s + r)) =
        fun s : ℝ ↦ Real.exp (lam * r) • (Real.exp (lam * s) • ω (s + r)) := by
      funext s
      rw [smul_smul, ← Real.exp_add]
      congr 2; ring
    rw [hpre, heq] at hshift
    have hsmul := hshift.smul (Real.exp (lam * r))⁻¹
    have hfun : ((Real.exp (lam * r))⁻¹ •
        fun s : ℝ ↦ Real.exp (lam * r) • (Real.exp (lam * s) • ω (s + r))) =
        fun s : ℝ ↦ Real.exp (lam * s) • ω (s + r) := by
      funext s
      exact inv_smul_smul₀ (Real.exp_ne_zero _) _
    rwa [IntegrableOn, ← hfun]
  have hint2 : IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) • ω r) (Iic t) volume :=
    (integrableOn_exp_mul_Iic_of_pos hlam t).smul_const (ω r)
  have hsub_int : (∫ s in Iic t, Real.exp (lam * s) • wienerShift r ω s) =
      (∫ s in Iic t, Real.exp (lam * s) • ω (s + r)) -
        (∫ s in Iic t, Real.exp (lam * s) • ω r) := by
    have heq : (fun s : ℝ ↦ Real.exp (lam * s) • wienerShift r ω s) =
        fun s : ℝ ↦ Real.exp (lam * s) • ω (s + r) - Real.exp (lam * s) • ω r := by
      funext s; rw [wienerShift_apply, smul_sub]
    rw [heq, integral_sub hint1 hint2]
  have hshift_int : (∫ s in Iic t, Real.exp (lam * s) • ω (s + r)) =
      Real.exp (-lam * r) • ∫ τ in Iic (t + r), Real.exp (lam * τ) • ω τ := by
    have hmp := measurePreserving_add_right volume r
    have hpre : (fun s : ℝ ↦ s + r) ⁻¹' Iic (t + r) = Iic t := by ext s; simp
    have hs := hmp.setIntegral_preimage_emb (Homeomorph.addRight r).measurableEmbedding
      (fun τ : ℝ ↦ Real.exp (lam * τ) • ω τ) (Iic (t + r))
    rw [hpre] at hs
    rw [← hs]
    have heq : (fun s : ℝ ↦ Real.exp (lam * (s + r)) • ω (s + r)) =
        fun s : ℝ ↦ Real.exp (lam * r) • (Real.exp (lam * s) • ω (s + r)) := by
      funext s; rw [smul_smul, ← Real.exp_add]; congr 2; ring
    rw [heq, integral_smul, smul_smul, ← Real.exp_add]
    ring_nf; simp
  have hconst_int : (lam * Real.exp (-lam * t)) • ∫ s in Iic t, Real.exp (lam * s) • ω r = ω r := by
    rw [integral_smul_const, integral_exp_mul_Iic hlam t, smul_smul]
    have h1 : (lam * Real.exp (-lam * t)) * (Real.exp (lam * t) / lam) = 1 := by
      have hexp : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      calc
        (lam * Real.exp (-lam * t)) * (Real.exp (lam * t) / lam)
            = (lam / lam) * (Real.exp (-lam * t) * Real.exp (lam * t)) := by ring
        _ = 1 := by rw [div_self hlam.ne', hexp, mul_one]
    rw [h1, one_smul]
  rw [fracOU_def, fracOU_def, wienerShift_apply, hsub_int, smul_sub, hshift_int, hconst_int,
    smul_smul, mul_assoc lam, ← Real.exp_add]
  have hexp_add : -lam * t + -lam * r = -lam * (t + r) := by ring
  rw [hexp_add]
  abel

/-- Pathwise derivative of `\bar{u}(t, ω) - W(t, ω)`:
`(d/dt)(\bar{u}(t, ω) - W(t, ω)) = -λ \bar{u}(t, ω)` for all `t ∈ ℝ` and
`ω ∈ subquadraticGrowthSet`. -/
theorem hasDerivAt_fracOU_sub {lam : ℝ} (hlam : 0 < lam) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fracOU lam s ω - ω s) (-lam • fracOU lam t ω) t := by
  let a : ℝ := t - 1
  let F : ℝ → L2Z := fun s ↦ ∫ r in Iic s, Real.exp (lam * r) • ω r
  have hcont : Continuous (fun r : ℝ ↦ Real.exp (lam * r) • ω r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (map_continuous ω)
  have hF_split : ∀ s ∈ Ioi a, F s = F a + ∫ r in a..s, Real.exp (lam * r) • ω r := by
    intro s hs
    have has : a ≤ s := hs.le
    dsimp [F]
    rw [intervalIntegral.integral_of_le has, ← setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc (integrableOn_exp_smul_fbm hlam hω a) (hcont.intervalIntegrable a s).1,
      Iic_union_Ioc_eq_Iic has]
  have hF_deriv : HasDerivAt F (Real.exp (lam * t) • ω t) t := by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable a t) (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt
    refine (hftc.const_add (F a)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by dsimp [a]; linarith : a < t)] with s hs
    exact hF_split s hs
  have he_deriv : HasDerivAt (fun s : ℝ ↦ -(lam * Real.exp (-lam * s)))
      (lam ^ 2 * Real.exp (-lam * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (-lam * t)).comp t
        ((hasDerivAt_id' t).const_mul (-lam))
    convert (h1.const_mul lam).neg using 1
    ring
  have hprod := he_deriv.smul hF_deriv
  have hcongr : (fun s : ℝ ↦ fracOU lam s ω - ω s) =
      fun s : ℝ ↦ -(lam * Real.exp (-lam * s)) • F s := by
    funext s
    rw [fracOU_def, neg_smul]
    abel
  rw [hcongr]
  convert hprod using 1
  dsimp only [F]
  rw [fracOU_def, smul_sub, smul_smul, smul_smul]
  have hc1 : -(lam * Real.exp (-lam * t)) * Real.exp (lam * t) = -lam := by
    rw [neg_mul, mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  have hc2 : -lam * (lam * Real.exp (-lam * t)) = -(lam ^ 2 * Real.exp (-lam * t)) := by ring
  rw [hc1, hc2, neg_smul, neg_smul, sub_neg_eq_add, add_comm]

lemma continuous_fracOU {lam : ℝ} (hlam : 0 < lam) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) :
    Continuous (fun t : ℝ ↦ fracOU lam t ω) := by
  have heq : (fun t : ℝ ↦ fracOU lam t ω) =
      fun t : ℝ ↦ (fracOU lam t ω - ω t) + ω t :=
    funext fun t ↦ (sub_add_cancel _ _).symm
  rw [heq]
  exact (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_fracOU_sub hlam hω t).continuousAt).add
    (map_continuous ω)

/-- Subquadratic polynomial growth bound for both sample paths `W(t, ω)` and the stationary
fractional Ornstein–Uhlenbeck process `\bar{u}(t, ω)` on `subquadraticGrowthSet` with respect to
a tempered positive random variable `ρ` under `fbmPathLaw`. -/
theorem lemma_property {lam H : ℝ} (hlam : 0 < lam) (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) :
    ∃ ρ : FbmPathSpace → ℝ,
      IsTemperedPositiveRV wienerShift (fbmPathLaw hH_half hH1 σ) ρ ∧
      (∀ ω ∈ subquadraticGrowthSet, ∀ t : ℝ, ‖ω t‖ ≤ ρ ω * (1 + |t| ^ 2)) ∧
      (∀ ω ∈ subquadraticGrowthSet, ∀ t : ℝ, ‖fracOU lam t ω‖ ≤ 4 * ρ ω * (1 + |t|) ^ 2) := by
  let c : ℝ := max 1 ((3 + 4 / lam ^ 2) / 4)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_ge1 : 1 ≤ c := le_max_left _ _
  have hc_ge_bound : 3 + 4 / lam ^ 2 ≤ 4 * c := by
    have := le_max_right (1 : ℝ) ((3 + 4 / lam ^ 2) / 4)
    linarith
  let ρ : FbmPathSpace → ℝ := fun ω ↦ c * growthBoundRV ω
  have hbase := isTemperedPositiveRV_growthBoundRV hH_half hH1 σ
  have hρ_temp : IsTemperedPositiveRV wienerShift (fbmPathLaw hH_half hH1 σ) ρ :=
    { measurable := hbase.measurable.const_mul c
      pos := fun ω ↦ mul_pos hc_pos (hbase.pos ω)
      tendsto_top := by
        filter_upwards [hbase.tendsto_top] with ω htop
        have hsum : Tendsto
            (fun t : ℝ ↦ Real.log c / |t| + Real.log (growthBoundRV (wienerShift t ω)) / |t|)
            atTop (𝓝 (0 + 0)) :=
          (tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop).add htop
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp [ρ]
        rw [Real.log_mul hc_pos.ne' (hbase.pos _).ne', add_div]
      tendsto_bot := by
        filter_upwards [hbase.tendsto_bot] with ω hbot
        have hsum : Tendsto
            (fun t : ℝ ↦ Real.log c / |t| + Real.log (growthBoundRV (wienerShift t ω)) / |t|)
            atBot (𝓝 (0 + 0)) :=
          (tendsto_const_nhds.div_atTop tendsto_abs_atBot_atTop).add hbot
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
        dsimp [ρ]
        rw [Real.log_mul hc_pos.ne' (hbase.pos _).ne', add_div] }
  refine ⟨ρ, hρ_temp, ?_, ?_⟩
  · intro ω hω t
    have h1 := norm_le_growthBoundRV hω t
    rw [← sq_abs t] at h1
    have hpos : 0 ≤ 1 + |t| ^ 2 := by positivity
    have hr_pos := hbase.pos ω
    dsimp [ρ]
    calc
      ‖ω t‖ ≤ growthBoundRV ω * (1 + |t| ^ 2) := h1
      _ ≤ (c * growthBoundRV ω) * (1 + |t| ^ 2) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr_pos.le hc_ge1) hpos
  · intro ω hω t
    have h1 := norm_le_growthBoundRV hω t
    have h2 : ‖∫ s in Iic t, Real.exp (lam * s) • ω s‖ ≤
        growthBoundRV ω * (Real.exp (lam * t) * (2 / lam + 4 / lam ^ 3) * (1 + t ^ 2)) := by
      have hint_dom : IntegrableOn
          (fun s : ℝ ↦ growthBoundRV ω * (Real.exp (lam * s) * (1 + s ^ 2)))
          (Iic t) volume :=
        (integrableOn_exp_mul_one_add_sq_Iic hlam t).const_mul _
      calc
        ‖∫ s in Iic t, Real.exp (lam * s) • ω s‖
            ≤ ∫ s in Iic t, ‖Real.exp (lam * s) • ω s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Iic t, growthBoundRV ω * (Real.exp (lam * s) * (1 + s ^ 2)) := by
              refine setIntegral_mono_on (integrableOn_exp_smul_fbm hlam hω t).norm hint_dom
                measurableSet_Iic fun s _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              calc
                Real.exp (lam * s) * ‖ω s‖ ≤ Real.exp (lam * s) * (growthBoundRV ω * (1 + s ^ 2)) :=
                  mul_le_mul_of_nonneg_left (norm_le_growthBoundRV hω s) (Real.exp_pos _).le
                _ = growthBoundRV ω * (Real.exp (lam * s) * (1 + s ^ 2)) := by ring
        _ = growthBoundRV ω * ∫ s in Iic t, Real.exp (lam * s) * (1 + s ^ 2) :=
              integral_const_mul _ _
        _ ≤ growthBoundRV ω * (Real.exp (lam * t) * (2 / lam + 4 / lam ^ 3) * (1 + t ^ 2)) :=
              mul_le_mul_of_nonneg_left (integral_exp_mul_one_add_sq_Iic_le hlam t)
                (hbase.pos ω).le
    have h3 : ‖(lam * Real.exp (-lam * t)) • ∫ s in Iic t, Real.exp (lam * s) • ω s‖ ≤
        (2 + 4 / lam ^ 2) * growthBoundRV ω * (1 + t ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hexp : (lam * Real.exp (-lam * t)) * (Real.exp (lam * t) * (2 / lam + 4 / lam ^ 3)) =
          2 + 4 / lam ^ 2 := by
        have h0 : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
          rw [← Real.exp_add]; ring_nf; simp
        calc
          (lam * Real.exp (-lam * t)) * (Real.exp (lam * t) * (2 / lam + 4 / lam ^ 3))
              = (Real.exp (-lam * t) * Real.exp (lam * t)) * (lam * (2 / lam + 4 / lam ^ 3)) := by
                  ring
          _ = 1 * (2 + 4 / lam ^ 2) := by rw [h0]; field_simp [hlam.ne']
          _ = 2 + 4 / lam ^ 2 := one_mul _
      calc
        (lam * Real.exp (-lam * t)) * ‖∫ s in Iic t, Real.exp (lam * s) • ω s‖
            ≤ (lam * Real.exp (-lam * t)) *
                (growthBoundRV ω * (Real.exp (lam * t) * (2 / lam + 4 / lam ^ 3) * (1 + t ^ 2))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((lam * Real.exp (-lam * t)) * (Real.exp (lam * t) * (2 / lam + 4 / lam ^ 3))) *
              growthBoundRV ω * (1 + t ^ 2) := by ring
        _ = (2 + 4 / lam ^ 2) * growthBoundRV ω * (1 + t ^ 2) := by rw [hexp]
    have hsq_le : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      rw [← sq_abs t]
      nlinarith [abs_nonneg t]
    have hr_pos := hbase.pos ω
    have hpos_t : 0 ≤ 1 + t ^ 2 := by positivity
    rw [fracOU_def]
    dsimp [ρ]
    calc
      ‖ω t - (lam * Real.exp (-lam * t)) • ∫ s in Iic t, Real.exp (lam * s) • ω s‖
          ≤ ‖ω t‖ + ‖(lam * Real.exp (-lam * t)) • ∫ s in Iic t, Real.exp (lam * s) • ω s‖ :=
            norm_sub_le _ _
      _ ≤ growthBoundRV ω * (1 + t ^ 2) + (2 + 4 / lam ^ 2) * growthBoundRV ω * (1 + t ^ 2) :=
            add_le_add h1 h3
      _ = (3 + 4 / lam ^ 2) * growthBoundRV ω * (1 + t ^ 2) := by ring
      _ ≤ (4 * c) * growthBoundRV ω * (1 + |t|) ^ 2 := by
            have hstep1 : (3 + 4 / lam ^ 2) * growthBoundRV ω * (1 + t ^ 2) ≤
                (4 * c) * growthBoundRV ω * (1 + t ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc_ge_bound hr_pos.le) hpos_t
            exact hstep1.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
      _ = 4 * (c * growthBoundRV ω) * (1 + |t|) ^ 2 := by ring

end FractionalOUProcess

end Papers.arxiv_1408_6128
