module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Richard I. Avery,
   "Fractional-order boundary value problem with Sturm-Liouville boundary conditions",
   arXiv:1411.5622v1, https://arxiv.org/abs/1411.5622v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conformable Fractional Derivative with Right-Limit at Zero and `β`-Fractional Integral

Formalizes the foundational conformable differential and integral operators of Anderson and Avery,
"Fractional-order boundary value problem with Sturm-Liouville boundary conditions"
(`arXiv:1411.5622v1`), Sections 1 and 2, under standard Lean axioms.

## Main declarations

* `paperConformableDeriv`, `paperConformableDeriv_of_pos`, `paperConformableDeriv_zero`,
  `paperConformableDeriv_eq_mul_deriv`, `paperConformableDeriv_zero_of_tendsto`:
  the order-`α` conformable derivative extended to `t ≤ 0` via the right-hand limit
  $\lim_{t \to 0^+} D^\alpha f(t)$, together with its positive-ray formula
  $D^\alpha f(t) = t^{1-\alpha} f'(t)$ and limit evaluation criterion at $0$.
* `tendsto_expConformableDiffQuot_iff_hasDerivAt`,
  `tendsto_expConformableDiffQuot_iff_hasConformableDerivAt`:
  equivalence for $t > 0$ between the exponential conformable difference quotient
  $(f(t e^{\varepsilon t^{-\alpha}}) - f(t)) / \varepsilon$ as $\varepsilon \to 0$, ordinary
  differentiability `HasDerivAt f f' t`, and conformable differentiability
  `HasConformableDerivAt α f (t ^ (1 - α) * f') t`.
* `BetaIntegrable`, `betaIntegral`:
  the `β`-fractional integrability predicate and integral
  $\int_a^b f(s)\,d_\beta s = \int_a^b f(s) s^{\beta-1}\,ds$, with algebraic properties,
  positivity and monotonicity on `[a, b]` (`0 ≤ a ≤ b`), integrability for continuous functions,
  and explicit evaluation on power functions `s ^ p`.
* `continuousOn_betaIntegral_left`, `continuousOn_betaIntegral_right`,
  `hasDerivAt_betaIntegral_left`, `hasDerivAt_betaIntegral_right`,
  `paperConformableDeriv_betaIntegral_left`, `paperConformableDeriv_betaIntegral_right`,
  `paperConformableDeriv_betaIntegral_left_zero`, `paperConformableDeriv_betaIntegral_right_zero`:
  continuity on `[0, 1]`, ordinary differentiability on `(0, 1)`, and conformable fundamental
  theorem of calculus identities on `(0, 1)` and at `t = 0` for `β`-fractional antiderivatives.

## Source correspondence

* `main.tex` (`arXiv:1411.5622v1`):
  * Eq. (1.1) (`\label{derivdef}`): `paperConformableDeriv`, `paperConformableDeriv_of_pos`,
    `paperConformableDeriv_zero`, `tendsto_expConformableDiffQuot_iff_hasDerivAt`,
    `tendsto_expConformableDiffQuot_iff_hasConformableDerivAt`.
  * Eq. (1.2) (`\label{fracshort}`): `paperConformableDeriv_eq_mul_deriv`.
  * Definition 2.1: `BetaIntegrable`, `betaIntegral`, `betaIntegrable_of_continuousOn_Icc`,
    `betaIntegral_rpow_Icc`.
  * Proof of Theorem 2.1 (differentiation of `β`-fractional integrals on `[0, 1]`):
    `continuousOn_betaIntegral_left`, `continuousOn_betaIntegral_right`,
    `hasDerivAt_betaIntegral_left`, `hasDerivAt_betaIntegral_right`,
    `paperConformableDeriv_betaIntegral_left`, `paperConformableDeriv_betaIntegral_right`,
    `paperConformableDeriv_betaIntegral_left_zero`,
    `paperConformableDeriv_betaIntegral_right_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1411_5622

/-! ### 1. Conformable Derivative Extended by Right-Limit at Zero -/

/-- Order-`α` conformable derivative of `f : ℝ → ℝ` at `t`, agreeing with `conformableDeriv α f t`
for `0 < t` and defined for `t ≤ 0` as the right-hand limit `lim_{s → 0⁺} conformableDeriv α f s`.
-/
noncomputable def paperConformableDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then conformableDeriv α f t else limUnder (𝓝[>] (0 : ℝ)) (conformableDeriv α f)

/-- Definitional unfolding formula for `paperConformableDeriv`. -/
theorem paperConformableDeriv_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    paperConformableDeriv α f t =
      if 0 < t then conformableDeriv α f t else limUnder (𝓝[>] (0 : ℝ)) (conformableDeriv α f) :=
  rfl

/-- For `0 < t`, `paperConformableDeriv α f t` equals `conformableDeriv α f t`. -/
@[simp]
theorem paperConformableDeriv_of_pos {α : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    paperConformableDeriv α f t = conformableDeriv α f t :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

/-- At `t = 0`, `paperConformableDeriv α f 0` equals the right-hand limit
`limUnder (𝓝[>] (0 : ℝ)) (conformableDeriv α f)`. -/
@[simp]
theorem paperConformableDeriv_zero (α : ℝ) (f : ℝ → ℝ) :
    paperConformableDeriv α f 0 = limUnder (𝓝[>] (0 : ℝ)) (conformableDeriv α f) := by
  simp [paperConformableDeriv_def]

/-- Positive-ray derivative formula: for `0 < t`,
`paperConformableDeriv α f t = t ^ (1 - α) * deriv f t`. -/
theorem paperConformableDeriv_eq_mul_deriv {α : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    paperConformableDeriv α f t = t ^ (1 - α) * deriv f t := by
  rw [paperConformableDeriv_of_pos ht, conformableDeriv_eq_mul_deriv α f ht]

/-- If `conformableDeriv α f s` tends to `L` as `s → 0⁺`, then `paperConformableDeriv α f 0 = L`. -/
theorem paperConformableDeriv_zero_of_tendsto {α : ℝ} {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (conformableDeriv α f) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    paperConformableDeriv α f 0 = L := by
  rw [paperConformableDeriv_zero]
  exact h.limUnder_eq

private lemma hasDerivAt_expStep {α t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ε : ℝ ↦ t * Real.exp (ε * t ^ (-α))) (t ^ (1 - α)) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε * t ^ (-α)) (t ^ (-α)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (t ^ (-α))
  have h2 : HasDerivAt (fun ε : ℝ ↦ Real.exp (ε * t ^ (-α))) (t ^ (-α)) 0 := by
    simpa using h1.exp
  have h3 : HasDerivAt (fun ε : ℝ ↦ t * Real.exp (ε * t ^ (-α))) (t * t ^ (-α)) 0 :=
    h2.const_mul t
  have hexp : t * t ^ (-α) = t ^ (1 - α) := by
    calc
      t * t ^ (-α) = t ^ (1 : ℝ) * t ^ (-α) := by rw [Real.rpow_one]
      _ = t ^ (1 - α) := by rw [← Real.rpow_add ht, sub_eq_add_neg]
  rwa [hexp] at h3

private lemma tendsto_expStep_nhdsNE {α t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ t * Real.exp (ε * t ^ (-α))) (𝓝[≠] 0) (𝓝[≠] t) := by
  have hd := hasDerivAt_expStep (α := α) ht
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : t * Real.exp ((0 : ℝ) * t ^ (-α)) = t := by simp
    simpa [h0] using hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [mem_compl_iff, mem_singleton_iff] at hε ⊢
    intro heq
    have hmul : ε * t ^ (-α) ≠ 0 := mul_ne_zero hε (Real.rpow_pos_of_pos ht (-α)).ne'
    have hexp : Real.exp (ε * t ^ (-α)) = Real.exp 0 := by
      rw [Real.exp_zero]
      exact mul_left_cancel₀ ht.ne' (by simpa using heq)
    exact hmul (Real.exp_injective hexp)

/-- Equivalence for `0 < t` between the exponential conformable difference quotient
`(f (t * Real.exp (ε * t ^ (-α))) - f t) / ε` tending to `t ^ (1 - α) * f'` as `ε → 0` (`ε ≠ 0`)
and ordinary differentiability `HasDerivAt f f' t`. -/
theorem tendsto_expConformableDiffQuot_iff_hasDerivAt
    {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ (f (t * Real.exp (ε * t ^ (-α))) - f t) / ε) (𝓝[≠] 0)
      (𝓝 (t ^ (1 - α) * f')) ↔ HasDerivAt f f' t := by
  let g : ℝ → ℝ := fun ε ↦ t * Real.exp (ε * t ^ (-α))
  have hg0 : g 0 = t := by simp [g]
  have hgd : HasDerivAt g (t ^ (1 - α)) 0 := hasDerivAt_expStep ht
  have hg_slope : Tendsto (fun ε : ℝ ↦ (g ε - t) / ε) (𝓝[≠] 0) (𝓝 (t ^ (1 - α))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hgd).congr fun ε ↦ ?_
    simp [g, slope_def_field]
  constructor
  · intro h_exp
    rw [hasDerivAt_iff_tendsto_slope]
    let k : ℝ → ℝ := fun y ↦ t ^ α * Real.log (y / t)
    have hk_t : k t = 0 := by simp [k, div_self ht.ne']
    have hk_deriv : HasDerivAt k (t ^ (α - 1)) t := by
      have hd1 : HasDerivAt (fun y : ℝ ↦ y / t) t⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const t⁻¹
      have hd2 : HasDerivAt (Real.log ∘ fun y : ℝ ↦ y / t) ((t / t)⁻¹ * t⁻¹) t :=
        HasDerivAt.comp t (Real.hasDerivAt_log (div_ne_zero ht.ne' ht.ne')) hd1
      have hd3 : HasDerivAt k (t ^ α * ((t / t)⁻¹ * t⁻¹)) t := hd2.const_mul (t ^ α)
      have hval : t ^ α * ((t / t)⁻¹ * t⁻¹) = t ^ (α - 1) := by
        rw [div_self ht.ne', inv_one, one_mul, ← Real.rpow_neg_one, ← Real.rpow_add ht,
          sub_eq_add_neg]
      rwa [hval] at hd3
    have hk_tendsto : Tendsto k (𝓝[≠] t) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [hk_t] using hk_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with y hy hyt
        simp only [mem_compl_iff, mem_singleton_iff] at hyt ⊢
        intro hky
        have hlog0 : Real.log (y / t) = 0 :=
          mul_left_cancel₀ (Real.rpow_pos_of_pos ht α).ne' (by simpa [k] using hky)
        have hydiv : y / t = 1 :=
          (Real.log_eq_zero.mp hlog0).resolve_left (div_pos hy ht).ne' |>.resolve_right
            (by linarith [div_pos hy ht])
        exact hyt ((div_eq_one_iff_eq ht.ne').mp hydiv)
    have hk_slope : Tendsto (fun y : ℝ ↦ k y / (y - t)) (𝓝[≠] t) (𝓝 (t ^ (α - 1))) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hk_deriv).congr fun y ↦ ?_
      simp [hk_t, slope_def_field]
    have hprod : Tendsto (fun y : ℝ ↦ ((f (g (k y)) - f t) / k y) * (k y / (y - t)))
        (𝓝[≠] t) (𝓝 ((t ^ (1 - α) * f') * t ^ (α - 1))) :=
      (h_exp.comp hk_tendsto).mul hk_slope
    have hlim : (t ^ (1 - α) * f') * t ^ (α - 1) = f' := by
      rw [mul_comm (t ^ (1 - α)) f', mul_assoc, ← Real.rpow_add ht,
        show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero, mul_one]
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with y hy hyt
    simp only [mem_compl_iff, mem_singleton_iff] at hyt
    have hgk : g (k y) = y := by
      dsimp [g, k]
      rw [mul_comm (t ^ α), mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero,
        mul_one, Real.exp_log (div_pos hy ht), mul_div_cancel₀ y ht.ne']
    have hky_ne : k y ≠ 0 := by
      intro hky
      apply hyt
      rw [← hgk, hky, hg0]
    rw [hgk, slope_def_field, div_mul_div_cancel₀ hky_ne]
  · intro hf
    have hf_slope : Tendsto (fun ε : ℝ ↦ slope f t (g ε)) (𝓝[≠] 0) (𝓝 f') :=
      (hasDerivAt_iff_tendsto_slope.mp hf).comp (tendsto_expStep_nhdsNE ht)
    have hprod : Tendsto (fun ε : ℝ ↦ slope f t (g ε) * ((g ε - t) / ε))
        (𝓝[≠] 0) (𝓝 (f' * t ^ (1 - α))) :=
      hf_slope.mul hg_slope
    rw [mul_comm f'] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [mem_compl_iff, mem_singleton_iff] at hε
    have hge_ne : g ε - t ≠ 0 := by
      intro h0
      have hmul : ε * t ^ (-α) ≠ 0 := mul_ne_zero hε (Real.rpow_pos_of_pos ht (-α)).ne'
      have hexp : Real.exp (ε * t ^ (-α)) = Real.exp 0 := by
        rw [Real.exp_zero]
        exact mul_left_cancel₀ ht.ne' (by dsimp [g] at h0; linarith)
      exact hmul (Real.exp_injective hexp)
    dsimp [g]
    rw [slope_def_field, div_mul_div_cancel₀ hge_ne]

/-- Equivalence for `0 < t` between the exponential conformable difference quotient
`(f (t * Real.exp (ε * t ^ (-α))) - f t) / ε` tending to `t ^ (1 - α) * f'` as `ε → 0` (`ε ≠ 0`)
and conformable differentiability `HasConformableDerivAt α f (t ^ (1 - α) * f') t`. -/
theorem tendsto_expConformableDiffQuot_iff_hasConformableDerivAt
    {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ (f (t * Real.exp (ε * t ^ (-α))) - f t) / ε) (𝓝[≠] 0)
      (𝓝 (t ^ (1 - α) * f')) ↔ HasConformableDerivAt α f (t ^ (1 - α) * f') t := by
  rw [tendsto_expConformableDiffQuot_iff_hasDerivAt ht, hasConformableDerivAt_iff_hasDerivAt ht,
    smul_eq_mul, ← mul_assoc, ← Real.rpow_add ht, show α - 1 + (1 - α) = 0 by ring,
    Real.rpow_zero, one_mul]

/-! ### 2. The `β`-Fractional Integral -/

/-- `f : ℝ → ℝ` is `β`-fractional integrable on `[a, b]` if `s ↦ f s * s ^ (β - 1)` is
interval-integrable with respect to Lebesgue measure on `a..b`. -/
def BetaIntegrable (β : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  IntervalIntegrable (fun s ↦ f s * s ^ (β - 1)) volume a b

/-- Definitional characterization of `BetaIntegrable`. -/
theorem betaIntegrable_def (β : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    BetaIntegrable β f a b ↔ IntervalIntegrable (fun s ↦ f s * s ^ (β - 1)) volume a b :=
  Iff.rfl

/-- Simp and grind characterization of `BetaIntegrable`. -/
@[simp, grind =]
theorem betaIntegrable_iff (β : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    BetaIntegrable β f a b ↔ IntervalIntegrable (fun s ↦ f s * s ^ (β - 1)) volume a b :=
  Iff.rfl

/-- The `β`-fractional integral $\int_a^b f(s)\,d_\beta s := \int_a^b f(s) s^{\beta-1}\,ds$. -/
noncomputable def betaIntegral (β : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, f s * s ^ (β - 1)

/-- Definitional formula for `betaIntegral`. -/
theorem betaIntegral_def (β : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    betaIntegral β f a b = ∫ s in a..b, f s * s ^ (β - 1) :=
  rfl

/-- Pointwise evaluation formula for `betaIntegral`. -/
@[simp, grind =]
theorem betaIntegral_apply (β : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    betaIntegral β f a b = ∫ s in a..b, f s * s ^ (β - 1) :=
  rfl

/-- Scalar multiples preserve `BetaIntegrable`. -/
theorem BetaIntegrable.const_mul {β : ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : BetaIntegrable β f a b) (c : ℝ) :
    BetaIntegrable β (fun s ↦ c * f s) a b := by
  simpa only [betaIntegrable_iff, mul_assoc] using IntervalIntegrable.const_mul hf c

/-- Sums preserve `BetaIntegrable`. -/
theorem BetaIntegrable.add {β : ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : BetaIntegrable β f a b) (hg : BetaIntegrable β g a b) :
    BetaIntegrable β (fun s ↦ f s + g s) a b := by
  simpa only [betaIntegrable_iff, add_mul] using IntervalIntegrable.add hf hg

/-- Differences preserve `BetaIntegrable`. -/
theorem BetaIntegrable.sub {β : ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : BetaIntegrable β f a b) (hg : BetaIntegrable β g a b) :
    BetaIntegrable β (fun s ↦ f s - g s) a b := by
  simpa only [betaIntegrable_iff, sub_mul] using IntervalIntegrable.sub hf hg

/-- Restriction of `BetaIntegrable` to a subinterval `uIcc u v ⊆ uIcc a b`. -/
theorem BetaIntegrable.mono_set {β : ℝ} {f : ℝ → ℝ} {a b u v : ℝ}
    (hf : BetaIntegrable β f a b) (hsub : uIcc u v ⊆ uIcc a b) :
    BetaIntegrable β f u v :=
  IntervalIntegrable.mono_set hf hsub

/-- The `β`-fractional integral over a degenerate interval `[a, a]` is `0`. -/
theorem betaIntegral_self (β : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    betaIntegral β f a a = 0 := by
  simp [intervalIntegral.integral_same]

/-- Reversing the endpoints negates `betaIntegral`. -/
theorem betaIntegral_symm (β : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    betaIntegral β f b a = -betaIntegral β f a b := by
  rw [betaIntegral_apply, betaIntegral_apply, intervalIntegral.integral_symm]

/-- Additivity of `betaIntegral` over adjacent intervals `a..b` and `b..c`. -/
theorem betaIntegral_add_adjacent_intervals {β : ℝ} {f : ℝ → ℝ} {a b c : ℝ}
    (hab : BetaIntegrable β f a b) (hbc : BetaIntegrable β f b c) :
    betaIntegral β f a b + betaIntegral β f b c = betaIntegral β f a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

/-- Pull a scalar constant out of `betaIntegral`. -/
theorem betaIntegral_const_mul (β c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    betaIntegral β (fun s ↦ c * f s) a b = c * betaIntegral β f a b := by
  simp only [betaIntegral_apply, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- Additivity of `betaIntegral` in the integrand. -/
theorem betaIntegral_add {β : ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : BetaIntegrable β f a b) (hg : BetaIntegrable β g a b) :
    betaIntegral β (fun s ↦ f s + g s) a b = betaIntegral β f a b + betaIntegral β g a b := by
  simp only [betaIntegral_apply, add_mul]
  exact intervalIntegral.integral_add hf hg

/-- Subtraction of integrands in `betaIntegral`. -/
theorem betaIntegral_sub {β : ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : BetaIntegrable β f a b) (hg : BetaIntegrable β g a b) :
    betaIntegral β (fun s ↦ f s - g s) a b = betaIntegral β f a b - betaIntegral β g a b := by
  simp only [betaIntegral_apply, sub_mul]
  exact intervalIntegral.integral_sub hf hg

/-- Nonnegativity of `betaIntegral` on `[a, b]` (`0 ≤ a ≤ b`) for functions nonnegative on
`Set.Icc a b`. -/
theorem betaIntegral_nonneg {β : ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hf : ∀ s ∈ Icc a b, 0 ≤ f s) :
    0 ≤ betaIntegral β f a b := by
  rw [betaIntegral_apply]
  refine intervalIntegral.integral_nonneg hab fun s hs ↦ ?_
  exact mul_nonneg (hf s hs) (Real.rpow_nonneg (ha.trans hs.1) _)

/-- Monotonicity of `betaIntegral` on `[a, b]` (`0 ≤ a ≤ b`). -/
theorem betaIntegral_mono_on {β : ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hf : BetaIntegrable β f a b) (hg : BetaIntegrable β g a b)
    (hfg : ∀ s ∈ Icc a b, f s ≤ g s) :
    betaIntegral β f a b ≤ betaIntegral β g a b := by
  rw [betaIntegral_apply, betaIntegral_apply]
  refine intervalIntegral.integral_mono_on hab hf hg fun s hs ↦ ?_
  exact mul_le_mul_of_nonneg_right (hfg s hs) (Real.rpow_nonneg (ha.trans hs.1) _)

/-- Every function continuous on `Set.Icc a b` (`0 ≤ a ≤ b`) is `β`-fractional integrable on
`[a, b]` for `0 < β`. -/
theorem betaIntegrable_of_continuousOn_Icc {β : ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hβ : 0 < β) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    BetaIntegrable β f a b := by
  rw [betaIntegrable_iff]
  have hr : -1 < β - 1 := by linarith
  have hpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (β - 1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hf' : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  exact hpow.continuousOn_mul hf'

/-- Explicit evaluation of `betaIntegral` on a power function `s ↦ s ^ p` over `[a, b]`
(`0 ≤ a ≤ b`, `0 < p + β`). -/
theorem betaIntegral_rpow_Icc {β p a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hpβ : 0 < p + β) :
    betaIntegral β (fun s ↦ s ^ p) a b = (b ^ (p + β) - a ^ (p + β)) / (p + β) := by
  have hcongr : betaIntegral β (fun s ↦ s ^ p) a b = ∫ s in a..b, s ^ (p + β - 1) := by
    rw [betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hab] at hs
    have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
    rw [← Real.rpow_add hs_pos, add_sub_assoc]
  rw [hcongr, integral_rpow (Or.inl (by linarith))]
  have hexp : p + β - 1 + 1 = p + β := by ring
  rw [hexp]

/-! ### 3. Continuity and Fundamental Theorem of Calculus on `[0, 1]` -/

/-- For `0 < β` and `ContinuousOn h (Set.Icc 0 1)`, `t ↦ betaIntegral β h 0 t` is continuous on
`Set.Icc 0 1`. -/
theorem continuousOn_betaIntegral_left {β : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) :
    ContinuousOn (fun t ↦ betaIntegral β h 0 t) (Icc 0 1) := by
  have hint : BetaIntegrable β h 0 1 := betaIntegrable_of_continuousOn_Icc hβ zero_le_one hh
  have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rwa [uIcc_of_le zero_le_one] at hc

/-- For `0 < β` and `ContinuousOn h (Set.Icc 0 1)`, `t ↦ betaIntegral β h t 1` is continuous on
`Set.Icc 0 1`. -/
theorem continuousOn_betaIntegral_right {β : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) :
    ContinuousOn (fun t ↦ betaIntegral β h t 1) (Icc 0 1) := by
  have hint : BetaIntegrable β h 0 1 := betaIntegrable_of_continuousOn_Icc hβ zero_le_one hh
  have heq : EqOn (fun t ↦ betaIntegral β h t 1)
      (fun t ↦ betaIntegral β h 0 1 - betaIntegral β h 0 t) (Icc 0 1) := by
    intro t ht
    have ht' : t ∈ uIcc 0 1 := by rwa [uIcc_of_le zero_le_one]
    have h0t : BetaIntegrable β h 0 t := hint.mono_set (uIcc_subset_uIcc_left ht')
    have ht1 : BetaIntegrable β h t 1 := hint.mono_set (uIcc_subset_uIcc_right ht')
    linarith [betaIntegral_add_adjacent_intervals h0t ht1]
  exact (continuousOn_const.sub (continuousOn_betaIntegral_left hβ hh)).congr heq

/-- As `t → 0⁺`, `betaIntegral β h 0 t` tends to `0` when `0 < β` and `ContinuousOn h (Icc 0 1)`. -/
theorem tendsto_betaIntegral_left_nhdsGT_zero {β : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) :
    Tendsto (fun t ↦ betaIntegral β h 0 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc := (continuousOn_betaIntegral_left hβ hh 0 ⟨le_rfl, zero_le_one⟩).tendsto
  rw [betaIntegral_self] at hc
  exact hc.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self |>.trans'
    (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT zero_lt_one)))

/-- As `t → 0⁺`, `betaIntegral β h t 1` tends to `betaIntegral β h 0 1` when `0 < β` and
`ContinuousOn h (Icc 0 1)`. -/
theorem tendsto_betaIntegral_right_nhdsGT_zero {β : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) :
    Tendsto (fun t ↦ betaIntegral β h t 1) (𝓝[>] (0 : ℝ)) (𝓝 (betaIntegral β h 0 1)) := by
  have hc := (continuousOn_betaIntegral_right hβ hh 0 ⟨le_rfl, zero_le_one⟩).tendsto
  exact hc.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self |>.trans'
    (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT zero_lt_one)))

/-- Ordinary derivative of `τ ↦ betaIntegral β h 0 τ` at `t ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_betaIntegral_left {β : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ betaIntegral β h 0 τ) (h t * t ^ (β - 1)) t := by
  have hint1 : BetaIntegrable β h 0 1 := betaIntegrable_of_continuousOn_Icc hβ zero_le_one hh
  have hint : IntervalIntegrable (fun s ↦ h s * s ^ (β - 1)) volume 0 t := by
    refine hint1.mono_set ?_
    rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1.le]
    exact Icc_subset_Icc_right ht.2.le
  have hcont_on : ∀ s ∈ Ioo (0 : ℝ) 1, ContinuousAt (fun u ↦ h u * u ^ (β - 1)) s :=
    fun s hs ↦ (hh.continuousAt (Icc_mem_nhds hs.1 hs.2)).mul
      (Real.continuousAt_rpow_const s (β - 1) (Or.inl hs.1.ne'))
  exact intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcont_on t ht) (hcont_on t ht)

/-- Ordinary derivative of `τ ↦ betaIntegral β h τ 1` at `t ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_betaIntegral_right {β : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ betaIntegral β h τ 1) (-(h t * t ^ (β - 1))) t := by
  have hint : BetaIntegrable β h 0 1 := betaIntegrable_of_continuousOn_Icc hβ zero_le_one hh
  have hd : HasDerivAt (fun τ : ℝ ↦ betaIntegral β h 0 1 - betaIntegral β h 0 τ)
      (-(h t * t ^ (β - 1))) t := by
    convert (hasDerivAt_const t (betaIntegral β h 0 1)).sub
      (hasDerivAt_betaIntegral_left hβ hh ht) using 1
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
  have hτ' : τ ∈ uIcc 0 1 := by rwa [uIcc_of_le zero_le_one]
  have h0τ : BetaIntegrable β h 0 τ := hint.mono_set (uIcc_subset_uIcc_left hτ')
  have hτ1 : BetaIntegrable β h τ 1 := hint.mono_set (uIcc_subset_uIcc_right hτ')
  linarith [betaIntegral_add_adjacent_intervals h0τ hτ1]

/-- Fundamental theorem of conformable calculus on `(0, 1)` for `τ ↦ betaIntegral β h 0 τ`. -/
theorem paperConformableDeriv_betaIntegral_left {β : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    paperConformableDeriv β (fun τ ↦ betaIntegral β h 0 τ) t = h t := by
  rw [paperConformableDeriv_eq_mul_deriv ht.1, (hasDerivAt_betaIntegral_left hβ hh ht).deriv]
  rw [mul_comm (h t), ← mul_assoc, ← Real.rpow_add ht.1,
    show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero, one_mul]

/-- Fundamental theorem of conformable calculus on `(0, 1)` for `τ ↦ betaIntegral β h τ 1`. -/
theorem paperConformableDeriv_betaIntegral_right {β : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    paperConformableDeriv β (fun τ ↦ betaIntegral β h τ 1) t = -h t := by
  rw [paperConformableDeriv_eq_mul_deriv ht.1, (hasDerivAt_betaIntegral_right hβ hh ht).deriv]
  rw [mul_neg, mul_comm (h t), ← mul_assoc, ← Real.rpow_add ht.1,
    show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero, one_mul]

/-- Boundary conformable derivative at `t = 0` for `τ ↦ betaIntegral β h 0 τ`. -/
theorem paperConformableDeriv_betaIntegral_left_zero {β : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) :
    paperConformableDeriv β (fun τ ↦ betaIntegral β h 0 τ) 0 = h 0 := by
  refine paperConformableDeriv_zero_of_tendsto ?_
  have hc := (hh 0 ⟨le_rfl, zero_le_one⟩).tendsto
  have hc' : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) :=
    hc.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self |>.trans'
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT zero_lt_one)))
  refine hc'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [← paperConformableDeriv_of_pos ht.1, paperConformableDeriv_betaIntegral_left hβ hh ht]

/-- Boundary conformable derivative at `t = 0` for `τ ↦ betaIntegral β h τ 1`. -/
theorem paperConformableDeriv_betaIntegral_right_zero {β : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hh : ContinuousOn h (Icc 0 1)) :
    paperConformableDeriv β (fun τ ↦ betaIntegral β h τ 1) 0 = -h 0 := by
  refine paperConformableDeriv_zero_of_tendsto ?_
  have hc := ((hh 0 ⟨le_rfl, zero_le_one⟩).neg).tendsto
  have hc' : Tendsto (fun t ↦ -h t) (𝓝[>] (0 : ℝ)) (𝓝 (-h 0)) :=
    hc.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self |>.trans'
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT zero_lt_one)))
  refine hc'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [← paperConformableDeriv_of_pos ht.1, paperConformableDeriv_betaIntegral_right hβ hh ht]

end Papers.arxiv_1411_5622
