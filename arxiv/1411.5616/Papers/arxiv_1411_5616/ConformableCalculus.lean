module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Positive Green's
   functions for some fractional-order boundary value problems", arXiv:1411.5616v1,
   https://arxiv.org/abs/1411.5616. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Katugampola Conformable Calculus on Closed Intervals and Weighted Integral Toolkit

Formalizes Katugampola's exponential conformable fractional difference quotient
$\varepsilon^{-1}(f(t e^{\varepsilon t^{-\alpha}}) - f(t))$, its positive-ray equivalence with
ordinary differentiation ($D^\alpha f(t) = t^{1 - \alpha} f'(t)$) and Khalil's conformable
fractional derivative, the closed-interval $[0, 1]$ conformable derivative incorporating the
right-hand endpoint limit $D^\alpha f(0) = \lim_{t \to 0^+} D^\alpha f(t)$, and a reusable toolkit
of power-weighted interval integrals, conformable differential equation uniqueness lemmas, and
integral-kernel uniqueness results under standard Lean axioms.

## Main declarations

* `katugampolaDiffQuot`, `HasKatugampolaDerivAt`, `KatugampolaDifferentiableAt`, `katugampolaDeriv`:
  Katugampola's exponential conformable difference quotient and punctured-limit derivative.
* `hasKatugampolaDerivAt_iff_hasDerivAt`, `HasDerivAt.hasKatugampolaDerivAt`,
  `katugampolaDifferentiableAt_iff_differentiableAt`, `katugampolaDeriv_eq_mul_deriv`,
  `hasKatugampolaDerivAt_iff_hasConformableDerivAt`, `katugampolaDeriv_eq_conformableDeriv`:
  positive-ray equivalence ($0 < t$) with ordinary and `PaperLib` conformable derivatives.
* `HasConformableDerivWithinAt`, `ConformableDiffWithinAt`, `conformableDerivWithin`,
  `hasConformableDerivWithinAt_Icc_iff_hasDerivWithinAt`, `HasConformableDerivWithinAt.unique_Icc`,
  `conformableDerivWithin_Icc_eq_mul_derivWithin`:
  within-set Katugampola conformable differentiation and reduction on $(0, 1]$ within $[0, 1]$.
* `HasConformableDerivIccAt`, `ConformableDiffIccAt`, `conformableDerivIcc`,
  `hasConformableDerivIccAt_zero_iff_katugampola`, `HasConformableDerivIccAt.unique`,
  `HasConformableDerivIccAt.congr_of_eqOn`, `hasConformableDerivIccAt_of_Ioc_continuousOn`:
  closed-interval $[0, 1]$ conformable calculus, locality, algebra/power rules, and $0^+$ extension.
* `intervalIntegrable_mul_rpow_sub_one`, `continuousOn_integral_mul_rpow_left`,
  `continuousOn_integral_mul_rpow_right`, `hasDerivWithinAt_integral_mul_rpow_left`,
  `hasDerivWithinAt_integral_mul_rpow_right`, `hasConformableDerivIccAt_integral_mul_rpow_left`,
  `hasConformableDerivIccAt_integral_mul_rpow_right`, `eq_on_Ioc_of_hasConformableDerivIccAt_zero`,
  `eq_add_rpow_div_of_hasConformableDerivIccAt_const`, `eqOn_zero_of_integral_mul_rpow_eq_zero`,
  `eqOn_of_integral_kernel_eq`:
  weighted $[0, 1]$ integral calculus, conformable ODE uniqueness, and Green's kernel uniqueness.

## Source correspondence

* `main.tex` (`arXiv:1411.5616v1`), Section 1:
  * Eq. (1.1): `katugampolaDiffQuot`, `HasKatugampolaDerivAt`, `katugampolaDeriv`,
    `HasConformableDerivWithinAt`, `conformableDerivWithin`, `HasConformableDerivIccAt`,
    `ConformableDiffIccAt`, `conformableDerivIcc`, `hasConformableDerivIccAt_zero_iff`,
    `hasConformableDerivIccAt_zero_iff_katugampola`, `hasConformableDerivIccAt_of_Ioc_continuousOn`.
  * Eq. (1.2): `hasKatugampolaDerivAt_iff_hasDerivAt`,
    `HasDerivAt.hasKatugampolaDerivAt`, `katugampolaDeriv_eq_mul_deriv`,
    `hasKatugampolaDerivAt_iff_hasConformableDerivAt`, `katugampolaDeriv_eq_conformableDeriv`,
    `hasConformableDerivWithinAt_Icc_iff_hasDerivWithinAt`,
    `conformableDerivWithin_Icc_eq_mul_derivWithin`,
    `hasConformableDerivIccAt_iff_hasDerivWithinAt`, `conformableDerivIcc_eq_mul_derivWithin`.
-/

@[expose] public section

namespace Papers.arxiv_1411_5616

open Filter Set
open scoped Topology

/-! ### 1. Katugampola's Exponential Conformable Difference Quotient and Positive-Ray Derivative -/

/-- Katugampola's exponential conformable difference quotient
`(f (t * Real.exp (ε * t ^ (-α))) - f t) / ε` (`0` at `ε = 0`). -/
noncomputable def katugampolaDiffQuot (α : ℝ) (f : ℝ → ℝ) (t ε : ℝ) : ℝ :=
  (f (t * Real.exp (ε * t ^ (-α))) - f t) / ε

/-- Definitional unfolding formula for `katugampolaDiffQuot`. -/
theorem katugampolaDiffQuot_def (α : ℝ) (f : ℝ → ℝ) (t ε : ℝ) :
    katugampolaDiffQuot α f t ε = (f (t * Real.exp (ε * t ^ (-α))) - f t) / ε := rfl

/-- Pointwise evaluation formula for `katugampolaDiffQuot`. -/
@[simp, grind =] theorem katugampolaDiffQuot_apply (α : ℝ) (f : ℝ → ℝ) (t ε : ℝ) :
    katugampolaDiffQuot α f t ε = (f (t * Real.exp (ε * t ^ (-α))) - f t) / ε := rfl

/-- At step `ε = 0`, Katugampola's difference quotient vanishes. -/
@[simp high] theorem katugampolaDiffQuot_zero (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    katugampolaDiffQuot α f t 0 = 0 := by simp [katugampolaDiffQuot_apply]

/-- `f : ℝ → ℝ` has Katugampola conformable derivative `f'` of order `α` at `t`. -/
def HasKatugampolaDerivAt (α : ℝ) (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  Filter.Tendsto (katugampolaDiffQuot α f t) (nhdsWithin 0 {0}ᶜ) (nhds f')

/-- Definitional characterization of `HasKatugampolaDerivAt`. -/
theorem hasKatugampolaDerivAt_def {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} :
    HasKatugampolaDerivAt α f f' t ↔
      Filter.Tendsto (katugampolaDiffQuot α f t) (nhdsWithin 0 {0}ᶜ) (nhds f') := Iff.rfl

/-- Simp characterization of `HasKatugampolaDerivAt`. -/
@[simp, grind =] theorem hasKatugampolaDerivAt_iff {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} :
    HasKatugampolaDerivAt α f f' t ↔
      Filter.Tendsto (katugampolaDiffQuot α f t) (nhdsWithin 0 {0}ᶜ) (nhds f') := Iff.rfl

/-- Uniqueness of Katugampola's conformable derivative at `t`. -/
theorem HasKatugampolaDerivAt.unique {α : ℝ} {f : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : HasKatugampolaDerivAt α f f₁' t) (h₂ : HasKatugampolaDerivAt α f f₂' t) : f₁' = f₂' :=
  tendsto_nhds_unique h₁ h₂

/-- `f : ℝ → ℝ` is `α`-Katugampola differentiable at `t` if it admits a Katugampola derivative. -/
def KatugampolaDifferentiableAt (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ f' : ℝ, HasKatugampolaDerivAt α f f' t

/-- Definitional characterization of `KatugampolaDifferentiableAt`. -/
theorem katugampolaDifferentiableAt_def {α : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    KatugampolaDifferentiableAt α f t ↔ ∃ f' : ℝ, HasKatugampolaDerivAt α f f' t := Iff.rfl

/-- Equational characterization of `KatugampolaDifferentiableAt` for `grind`. -/
@[grind =] theorem katugampolaDifferentiableAt_iff {α : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    KatugampolaDifferentiableAt α f t ↔ ∃ f' : ℝ, HasKatugampolaDerivAt α f f' t := Iff.rfl

/-- Katugampola differentiability witness from `HasKatugampolaDerivAt`. -/
theorem HasKatugampolaDerivAt.katugampolaDifferentiableAt {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasKatugampolaDerivAt α f f' t) : KatugampolaDifferentiableAt α f t := ⟨f', h⟩

/-- Katugampola's order-`α` conformable derivative of `f : ℝ → ℝ` at `t` (`0` fallback). -/
noncomputable def katugampolaDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if h : KatugampolaDifferentiableAt α f t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `katugampolaDeriv`. -/
theorem katugampolaDeriv_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ)
    [Decidable (KatugampolaDifferentiableAt α f t)] :
    katugampolaDeriv α f t = if h : KatugampolaDifferentiableAt α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `katugampolaDeriv α f t` witnesses `HasKatugampolaDerivAt` when differentiable. -/
theorem KatugampolaDifferentiableAt.hasKatugampolaDerivAt {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : KatugampolaDifferentiableAt α f t) :
    HasKatugampolaDerivAt α f (katugampolaDeriv α f t) t := by
  classical rw [katugampolaDeriv_def, dite_eq_left h]; exact h.choose_spec

/-- Any order-`α` Katugampola derivative `f'` of `f` at `t` equals `katugampolaDeriv α f t`. -/
theorem HasKatugampolaDerivAt.katugampolaDeriv {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasKatugampolaDerivAt α f f' t) : katugampolaDeriv α f t = f' :=
  h.katugampolaDifferentiableAt.hasKatugampolaDerivAt.unique h

/-- Totalized fallback: `katugampolaDeriv α f t = 0` when not `KatugampolaDifferentiableAt`. -/
theorem katugampolaDeriv_zero_of_not_katugampolaDifferentiableAt {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ KatugampolaDifferentiableAt α f t) : katugampolaDeriv α f t = 0 := by
  classical rw [katugampolaDeriv_def, dite_eq_right h]

/-! ### 2. Exponential Step Diffeomorphism and Positive-Ray Bridge -/

private noncomputable def expStep (α t ε : ℝ) : ℝ := t * Real.exp (ε * t ^ (-α))
private noncomputable def logStep (α t y : ℝ) : ℝ := t ^ α * Real.log (y / t)

private theorem logStep_expStep (α : ℝ) {t : ℝ} (ht : 0 < t) (ε : ℝ) :
    logStep α t (expStep α t ε) = ε := by
  dsimp [logStep, expStep]
  rw [mul_div_cancel_left₀ _ ht.ne', Real.log_exp, ← mul_assoc, mul_comm (t ^ α) ε, mul_assoc,
    ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]

private theorem expStep_eq_self_iff (α : ℝ) {t ε : ℝ} (ht : 0 < t) :
    expStep α t ε = t ↔ ε = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [expStep, h]⟩
  have hlog := congrArg (logStep α t) h
  rw [logStep_expStep α ht] at hlog
  simpa [logStep, div_self ht.ne'] using hlog

private theorem expStep_logStep (α : ℝ) {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    expStep α t (logStep α t y) = y := by
  dsimp [expStep, logStep]
  have hmul : t ^ α * Real.log (y / t) * t ^ (-α) = Real.log (y / t) := by
    rw [mul_right_comm, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hmul, Real.exp_log (div_pos hy ht), mul_div_cancel₀ _ ht.ne']

private theorem hasDerivAt_expStep_zero (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (expStep α t) (t ^ (1 - α)) 0 := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ ε * t ^ (-α)) (t ^ (-α)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (t ^ (-α))
  have hexp : HasDerivAt (expStep α t) (t * (Real.exp (0 * t ^ (-α)) * t ^ (-α))) 0 :=
    hlin.exp.const_mul t
  have hval : t * (Real.exp (0 * t ^ (-α)) * t ^ (-α)) = t ^ (1 - α) := by
    rw [zero_mul, Real.exp_zero, one_mul, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
  rwa [hval] at hexp

private theorem tendsto_expStep_slope (α : ℝ) {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun ε : ℝ ↦ (expStep α t ε - t) / ε) (𝓝[≠] 0) (𝓝 (t ^ (1 - α))) :=
  (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_expStep_zero α ht)).congr fun ε ↦ by
    simp [expStep, smul_eq_mul, div_eq_inv_mul]

private theorem hasDerivAt_logStep_self (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logStep α t) (t ^ (α - 1)) t := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / t) t⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const t
  have hlog : HasDerivAt (logStep α t) (t ^ α * (t⁻¹ / (t / t))) t :=
    (hdiv.log (div_ne_zero ht.ne' ht.ne')).const_mul (t ^ α)
  have hval : t ^ α * (t⁻¹ / (t / t)) = t ^ (α - 1) := by
    rw [div_self ht.ne', div_one, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  rwa [hval] at hlog

private theorem tendsto_logStep_slope (α : ℝ) {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun y : ℝ ↦ logStep α t y / (y - t)) (𝓝[≠] t) (𝓝 (t ^ (α - 1))) :=
  (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_logStep_self α ht)).congr fun y ↦ by
    simp [slope_def_field, logStep, div_self ht.ne']

/-- Within-set Katugampola conformable derivative along steps `ε → 0` (`ε ≠ 0`) landing in `s`. -/
def HasConformableDerivWithinAt (α : ℝ) (f : ℝ → ℝ) (f' : ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  Filter.Tendsto (katugampolaDiffQuot α f t)
    (nhdsWithin 0 {ε : ℝ | ε ≠ 0 ∧ t * Real.exp (ε * t ^ (-α)) ∈ s}) (nhds f')

/-- Definitional characterization of `HasConformableDerivWithinAt`. -/
theorem hasConformableDerivWithinAt_def {α : ℝ} {f : ℝ → ℝ} {f' : ℝ} {s : Set ℝ} {t : ℝ} :
    HasConformableDerivWithinAt α f f' s t ↔
      Filter.Tendsto (katugampolaDiffQuot α f t)
        (nhdsWithin 0 {ε : ℝ | ε ≠ 0 ∧ t * Real.exp (ε * t ^ (-α)) ∈ s}) (nhds f') := Iff.rfl

/-- Simp characterization of `HasConformableDerivWithinAt`. -/
@[simp, grind =] theorem hasConformableDerivWithinAt_iff {α : ℝ} {f : ℝ → ℝ} {f' : ℝ} {s : Set ℝ}
    {t : ℝ} : HasConformableDerivWithinAt α f f' s t ↔ Filter.Tendsto (katugampolaDiffQuot α f t)
      (nhdsWithin 0 {ε : ℝ | ε ≠ 0 ∧ t * Real.exp (ε * t ^ (-α)) ∈ s}) (nhds f') := Iff.rfl

/-- Positive-ray equivalence between `HasConformableDerivWithinAt` and `HasDerivWithinAt`. -/
theorem hasConformableDerivWithinAt_iff_hasDerivWithinAt {α f' t : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (ht : 0 < t) :
    HasConformableDerivWithinAt α f f' s t ↔ HasDerivWithinAt f (t ^ (α - 1) * f') s t := by
  rw [hasConformableDerivWithinAt_iff, hasDerivWithinAt_iff_tendsto_slope]
  constructor
  · intro h
    have hψ_zero : logStep α t t = 0 := by simp [logStep, div_self ht.ne']
    have hmap : Filter.Tendsto (logStep α t) (𝓝[s \ {t}] t)
        (𝓝[{ε : ℝ | ε ≠ 0 ∧ expStep α t ε ∈ s}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hψ_zero] using
        (hasDerivAt_logStep_self α ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with y hy hy_pos
      refine ⟨fun h0 ↦ hy.2 (by rw [← expStep_logStep α ht hy_pos, h0]; simp [expStep]), ?_⟩
      rw [expStep_logStep α ht hy_pos]; exact hy.1
    have hslug : Filter.Tendsto (fun y : ℝ ↦ logStep α t y / (y - t)) (𝓝[s \ {t}] t)
        (𝓝 (t ^ (α - 1))) :=
      (tendsto_logStep_slope α ht).mono_left (nhdsWithin_mono t fun _ hy ↦ hy.2)
    refine (hslug.mul (h.comp hmap)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with y hy hy_pos
    have hψ_ne : logStep α t y ≠ 0 := fun h0 ↦
      hy.2 (by rw [← expStep_logStep α ht hy_pos, h0]; simp [expStep])
    simp only [Function.comp_def, katugampolaDiffQuot_apply, slope_def_field]
    change (logStep α t y / (y - t)) *
        ((f (expStep α t (logStep α t y)) - f t) / logStep α t y) = (f y - f t) / (y - t)
    rw [expStep_logStep α ht hy_pos]; field_simp [hψ_ne]
  · intro h
    have hφ_zero : expStep α t 0 = t := by simp [expStep]
    have hmap : Filter.Tendsto (expStep α t)
        (𝓝[{ε : ℝ | ε ≠ 0 ∧ expStep α t ε ∈ s}] 0) (𝓝[s \ {t}] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hφ_zero] using
        (hasDerivAt_expStep_zero α ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ⟨hε.2, mt (expStep_eq_self_iff α ht).mp hε.1⟩
    have hslug : Filter.Tendsto (fun ε : ℝ ↦ (expStep α t ε - t) / ε)
        (𝓝[{ε : ℝ | ε ≠ 0 ∧ expStep α t ε ∈ s}] 0) (𝓝 (t ^ (1 - α))) :=
      (tendsto_expStep_slope α ht).mono_left (nhdsWithin_mono 0 fun _ hε ↦ hε.1)
    have hprod := (h.comp hmap).mul hslug
    have hlim : t ^ (α - 1) * f' * t ^ (1 - α) = f' := by
      have hexp : (α - 1) + (1 - α) = 0 := by ring
      rw [mul_right_comm, ← Real.rpow_add ht, hexp, Real.rpow_zero, one_mul]
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hsub_ne : expStep α t ε - t ≠ 0 := sub_ne_zero.mpr (mt (expStep_eq_self_iff α ht).mp hε.1)
    simp only [Function.comp_def, slope_def_field, katugampolaDiffQuot_apply]
    change ((f (expStep α t ε) - f t) / (expStep α t ε - t)) * ((expStep α t ε - t) / ε) =
      (f (expStep α t ε) - f t) / ε
    field_simp [hsub_ne]

/-- **Positive-ray equivalence**: for `0 < t`, `f` has Katugampola conformable derivative `f'` of
order `α` at `t` if and only if `f` has ordinary derivative `t ^ (α - 1) * f'` at `t`. -/
theorem hasKatugampolaDerivAt_iff_hasDerivAt {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (ht : 0 < t) :
    HasKatugampolaDerivAt α f f' t ↔ HasDerivAt f (t ^ (α - 1) * f') t := by
  have hset : {ε : ℝ | ε ≠ 0 ∧ t * Real.exp (ε * t ^ (-α)) ∈ (Set.univ : Set ℝ)} = {0}ᶜ := by
    ext ε; simp
  have huniv : HasConformableDerivWithinAt α f f' Set.univ t ↔ HasKatugampolaDerivAt α f f' t := by
    rw [HasConformableDerivWithinAt, HasKatugampolaDerivAt, hset]
  rw [← huniv, hasConformableDerivWithinAt_iff_hasDerivWithinAt ht, hasDerivWithinAt_univ]

/-- If `f` has ordinary derivative `d` at `t > 0`, then `f` has Katugampola conformable derivative
`t ^ (1 - α) * d` of order `α` at `t`. -/
theorem HasDerivAt.hasKatugampolaDerivAt {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivAt f d t) (α : ℝ) (ht : 0 < t) :
    HasKatugampolaDerivAt α f (t ^ (1 - α) * d) t := by
  have hexp : α - 1 + (1 - α) = 0 := by ring
  refine (hasKatugampolaDerivAt_iff_hasDerivAt ht).mpr ?_
  rwa [← mul_assoc, ← Real.rpow_add ht, hexp, Real.rpow_zero, one_mul]

/-- On `(0, ∞)`, `α`-Katugampola differentiability coincides with ordinary differentiability. -/
theorem katugampolaDifferentiableAt_iff_differentiableAt {α : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    KatugampolaDifferentiableAt α f t ↔ DifferentiableAt ℝ f t :=
  ⟨fun ⟨_, hf'⟩ ↦ ((hasKatugampolaDerivAt_iff_hasDerivAt ht).mp hf').differentiableAt,
    fun hf ↦ (HasDerivAt.hasKatugampolaDerivAt hf.hasDerivAt α ht).katugampolaDifferentiableAt⟩

/-- Positive-ray identity `katugampolaDeriv α f t = t ^ (1 - α) * deriv f t` for every `t > 0`. -/
theorem katugampolaDeriv_eq_mul_deriv (α : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    katugampolaDeriv α f t = t ^ (1 - α) * deriv f t := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (HasDerivAt.hasKatugampolaDerivAt hf.hasDerivAt α ht).katugampolaDeriv
  · have hnk : ¬ KatugampolaDifferentiableAt α f t :=
      fun hk ↦ hf ((katugampolaDifferentiableAt_iff_differentiableAt ht).mp hk)
    rw [katugampolaDeriv_zero_of_not_katugampolaDifferentiableAt hnk,
      deriv_zero_of_not_differentiableAt hf, mul_zero]

/-- On `(0, ∞)`, `HasKatugampolaDerivAt` agrees with `HasConformableDerivAt`. -/
theorem hasKatugampolaDerivAt_iff_hasConformableDerivAt {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : 0 < t) : HasKatugampolaDerivAt α f f' t ↔ HasConformableDerivAt α f f' t := by
  rw [hasKatugampolaDerivAt_iff_hasDerivAt ht, hasConformableDerivAt_iff_hasDerivAt ht, smul_eq_mul]

/-- On `(0, ∞)`, `katugampolaDeriv α f t = conformableDeriv α f t`. -/
theorem katugampolaDeriv_eq_conformableDeriv (α : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    katugampolaDeriv α f t = conformableDeriv α f t := by
  rw [katugampolaDeriv_eq_mul_deriv α f ht, conformableDeriv_eq_mul_deriv α f ht]

/-! ### 3. Within-Set and Closed-Interval `[0, 1]` Conformable Calculus -/

/-- `f : ℝ → ℝ` is conformably differentiable of order `α` within `s` at `t`. -/
def ConformableDiffWithinAt (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  ∃ f' : ℝ, HasConformableDerivWithinAt α f f' s t

/-- Definitional characterization of `ConformableDiffWithinAt`. -/
theorem conformableDiffWithinAt_def {α : ℝ} {f : ℝ → ℝ} {s : Set ℝ} {t : ℝ} :
    ConformableDiffWithinAt α f s t ↔ ∃ f' : ℝ, HasConformableDerivWithinAt α f f' s t := Iff.rfl

/-- Equational characterization of `ConformableDiffWithinAt` for `grind`. -/
@[grind =] theorem conformableDiffWithinAt_iff {α : ℝ} {f : ℝ → ℝ} {s : Set ℝ} {t : ℝ} :
    ConformableDiffWithinAt α f s t ↔ ∃ f' : ℝ, HasConformableDerivWithinAt α f f' s t := Iff.rfl

/-- Within-set conformable differentiability witness from `HasConformableDerivWithinAt`. -/
theorem HasConformableDerivWithinAt.conformableDiffWithinAt {α : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    {s : Set ℝ} {t : ℝ} (h : HasConformableDerivWithinAt α f f' s t) :
    ConformableDiffWithinAt α f s t := ⟨f', h⟩

/-- Within-`s` conformable derivative of order `α` of `f : ℝ → ℝ` at `t` (`0` fallback). -/
noncomputable def conformableDerivWithin (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) (t : ℝ) : ℝ := by
  classical exact if h : ConformableDiffWithinAt α f s t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `conformableDerivWithin`. -/
theorem conformableDerivWithin_def (α : ℝ) (f : ℝ → ℝ) (s : Set ℝ) (t : ℝ)
    [Decidable (ConformableDiffWithinAt α f s t)] :
    conformableDerivWithin α f s t =
      if h : ConformableDiffWithinAt α f s t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `conformableDerivWithin α f s t` witnesses `HasConformableDerivWithinAt` when differentiable. -/
theorem ConformableDiffWithinAt.hasConformableDerivWithinAt {α : ℝ} {f : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (h : ConformableDiffWithinAt α f s t) :
    HasConformableDerivWithinAt α f (conformableDerivWithin α f s t) s t := by
  classical rw [conformableDerivWithin_def, dite_eq_left h]; exact h.choose_spec

/-- Totalized fallback for `conformableDerivWithin` when `¬ ConformableDiffWithinAt α f s t`. -/
theorem conformableDerivWithin_zero_of_not_conformableDiffWithinAt {α : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    {t : ℝ} (h : ¬ ConformableDiffWithinAt α f s t) : conformableDerivWithin α f s t = 0 := by
  classical rw [conformableDerivWithin_def, dite_eq_right h]

/-- Locality of `HasConformableDerivWithinAt` under equality on `s`. -/
theorem HasConformableDerivWithinAt.congr_of_eqOn {α : ℝ} {f₁ f₂ : ℝ → ℝ} {f' : ℝ} {s : Set ℝ}
    {t : ℝ} (hfg : Set.EqOn f₁ f₂ s) (ht : t ∈ s)
    (h : HasConformableDerivWithinAt α f₁ f' s t) : HasConformableDerivWithinAt α f₂ f' s t := by
  rw [hasConformableDerivWithinAt_iff] at h ⊢
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [katugampolaDiffQuot_apply, hfg hε.2, hfg ht]

/-- Equivalence on `t ∈ Set.Ioc 0 1` between `HasConformableDerivWithinAt` and `HasDerivWithinAt`.
-/
theorem hasConformableDerivWithinAt_Icc_iff_hasDerivWithinAt {α f' t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivWithinAt α f f' (Set.Icc 0 1) t ↔
      HasDerivWithinAt f (t ^ (α - 1) * f') (Set.Icc 0 1) t :=
  hasConformableDerivWithinAt_iff_hasDerivWithinAt ht.1

/-- Converting `HasDerivWithinAt` on `Set.Icc 0 1` at `t ∈ Set.Ioc 0 1` into
`HasConformableDerivWithinAt`. -/
theorem HasDerivWithinAt.hasConformableDerivWithinAt_Icc {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivWithinAt f d (Set.Icc 0 1) t) (α : ℝ) (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivWithinAt α f (t ^ (1 - α) * d) (Set.Icc 0 1) t := by
  have hexp : α - 1 + (1 - α) = 0 := by ring
  refine (hasConformableDerivWithinAt_Icc_iff_hasDerivWithinAt ht).mpr ?_
  rwa [← mul_assoc, ← Real.rpow_add ht.1, hexp, Real.rpow_zero, one_mul]

/-- Uniqueness of within-`[0, 1]` conformable derivatives at every `t ∈ Set.Ioc 0 1`. -/
theorem HasConformableDerivWithinAt.unique_Icc {α : ℝ} {f : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (ht : t ∈ Set.Ioc 0 1) (h₁ : HasConformableDerivWithinAt α f f₁' (Set.Icc 0 1) t)
    (h₂ : HasConformableDerivWithinAt α f f₂' (Set.Icc 0 1) t) : f₁' = f₂' := by
  have hd₁ := (hasConformableDerivWithinAt_Icc_iff_hasDerivWithinAt ht).mp h₁
  have hd₂ := (hasConformableDerivWithinAt_Icc_iff_hasDerivWithinAt ht).mp h₂
  have hud := uniqueDiffOn_Icc zero_lt_one t (Set.Ioc_subset_Icc_self ht)
  have heq : t ^ (α - 1) * f₁' = t ^ (α - 1) * f₂' := by
    rw [← hd₁.derivWithin hud, ← hd₂.derivWithin hud]
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos ht.1 (α - 1)).ne' heq

/-- Value extraction for `conformableDerivWithin` on `Set.Icc 0 1` at `t ∈ Set.Ioc 0 1`. -/
theorem HasConformableDerivWithinAt.conformableDerivWithin_Icc {α f' t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Set.Ioc 0 1) (h : HasConformableDerivWithinAt α f f' (Set.Icc 0 1) t) :
    conformableDerivWithin α f (Set.Icc 0 1) t = f' :=
  h.conformableDiffWithinAt.hasConformableDerivWithinAt.unique_Icc ht h

/-- Formula `conformableDerivWithin α f (Set.Icc 0 1) t = t ^ (1 - α) * derivWithin f ...`
for every `t ∈ Set.Ioc 0 1`. -/
theorem conformableDerivWithin_Icc_eq_mul_derivWithin (α : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 1) :
    conformableDerivWithin α f (Set.Icc 0 1) t = t ^ (1 - α) * derivWithin f (Set.Icc 0 1) t := by
  by_cases hf : DifferentiableWithinAt ℝ f (Set.Icc 0 1) t
  · exact (HasDerivWithinAt.hasConformableDerivWithinAt_Icc
      hf.hasDerivWithinAt α ht).conformableDerivWithin_Icc ht
  · have hnc : ¬ ConformableDiffWithinAt α f (Set.Icc 0 1) t := fun ⟨_, hf'⟩ ↦
      hf ((hasConformableDerivWithinAt_Icc_iff_hasDerivWithinAt ht).mp hf').differentiableWithinAt
    rw [conformableDerivWithin_zero_of_not_conformableDiffWithinAt hnc,
      derivWithin_zero_of_not_differentiableWithinAt hf, mul_zero]

private theorem conformableDerivWithin_congr_of_eqOn {α t : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hfg : Set.EqOn f₁ f₂ (Set.Icc 0 1)) (ht : t ∈ Set.Ioc 0 1) :
    conformableDerivWithin α f₁ (Set.Icc 0 1) t = conformableDerivWithin α f₂ (Set.Icc 0 1) t := by
  by_cases hf₁ : ConformableDiffWithinAt α f₁ (Set.Icc 0 1) t
  · exact ((hf₁.hasConformableDerivWithinAt.congr_of_eqOn hfg
      (Set.Ioc_subset_Icc_self ht)).conformableDerivWithin_Icc ht).symm
  · have hf₂ : ¬ ConformableDiffWithinAt α f₂ (Set.Icc 0 1) t :=
      fun h₂ ↦ hf₁ ⟨_, h₂.hasConformableDerivWithinAt.congr_of_eqOn hfg.symm
        (Set.Ioc_subset_Icc_self ht)⟩
    rw [conformableDerivWithin_zero_of_not_conformableDiffWithinAt hf₁,
      conformableDerivWithin_zero_of_not_conformableDiffWithinAt hf₂]

/-- On `t ∈ Set.Ioo 0 1`, within-`[0, 1]` conformable differentiation coincides with
`HasKatugampolaDerivAt`. -/
theorem hasConformableDerivWithinAt_Icc_iff_hasKatugampolaDerivAt {α f' t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Set.Ioo 0 1) :
    HasConformableDerivWithinAt α f f' (Set.Icc 0 1) t ↔ HasKatugampolaDerivAt α f f' t := by
  rw [hasConformableDerivWithinAt_Icc_iff_hasDerivWithinAt ⟨ht.1, ht.2.le⟩,
    hasKatugampolaDerivAt_iff_hasDerivAt ht.1]
  exact ⟨fun h ↦ h.hasDerivAt (Icc_mem_nhds ht.1 ht.2), fun h ↦ h.hasDerivWithinAt⟩

/-- On `t ∈ Set.Ioo 0 1`, within-`[0, 1]` conformable differentiation coincides with
`HasConformableDerivAt`. -/
theorem hasConformableDerivWithinAt_Icc_iff_hasConformableDerivAt {α f' t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Set.Ioo 0 1) :
    HasConformableDerivWithinAt α f f' (Set.Icc 0 1) t ↔ HasConformableDerivAt α f f' t := by
  rw [hasConformableDerivWithinAt_Icc_iff_hasKatugampolaDerivAt ht,
    hasKatugampolaDerivAt_iff_hasConformableDerivAt ht.1]

/-- On `t ∈ Set.Ioo 0 1`, `conformableDerivWithin α f (Set.Icc 0 1) t = katugampolaDeriv α f t`. -/
theorem conformableDerivWithin_Icc_eq_katugampolaDeriv (α : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) :
    conformableDerivWithin α f (Set.Icc 0 1) t = katugampolaDeriv α f t := by
  rw [conformableDerivWithin_Icc_eq_mul_derivWithin α f ⟨ht.1, ht.2.le⟩,
    katugampolaDeriv_eq_mul_deriv α f ht.1, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Full closed-interval `[0, 1]` conformable derivative predicate of order `α`: at `t = 0`, it
requires eventual conformable differentiability on `(0, 1)` near `0` together with the right-hand
limit `conformableDerivWithin α f (Set.Icc 0 1) s → f'` as `s → 0⁺`; at `t ≠ 0`, it requires
`HasConformableDerivWithinAt α f f' (Set.Icc 0 1) t`. -/
def HasConformableDerivIccAt (α : ℝ) (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  if t = 0 then
    (∀ᶠ s in nhdsWithin 0 (Set.Ioo 0 1), ConformableDiffWithinAt α f (Set.Icc 0 1) s) ∧
      Filter.Tendsto (conformableDerivWithin α f (Set.Icc 0 1))
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds f')
  else
    HasConformableDerivWithinAt α f f' (Set.Icc 0 1) t

/-- Definitional characterization of `HasConformableDerivIccAt`. -/
theorem hasConformableDerivIccAt_def {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} :
    HasConformableDerivIccAt α f f' t ↔
      if t = 0 then
        (∀ᶠ s in nhdsWithin 0 (Set.Ioo 0 1), ConformableDiffWithinAt α f (Set.Icc 0 1) s) ∧
          Filter.Tendsto (conformableDerivWithin α f (Set.Icc 0 1))
            (nhdsWithin 0 (Set.Ioo 0 1)) (nhds f')
      else
        HasConformableDerivWithinAt α f f' (Set.Icc 0 1) t := Iff.rfl

/-- Characterization of `HasConformableDerivIccAt` at the left endpoint `t = 0`. -/
@[simp] theorem hasConformableDerivIccAt_zero_iff {α : ℝ} {f : ℝ → ℝ} {f' : ℝ} :
    HasConformableDerivIccAt α f f' 0 ↔
      (∀ᶠ s in nhdsWithin 0 (Set.Ioo 0 1), ConformableDiffWithinAt α f (Set.Icc 0 1) s) ∧
        Filter.Tendsto (conformableDerivWithin α f (Set.Icc 0 1))
          (nhdsWithin 0 (Set.Ioo 0 1)) (nhds f') := by simp [HasConformableDerivIccAt]

/-- Characterization of `HasConformableDerivIccAt` away from `0`. -/
theorem hasConformableDerivIccAt_of_ne_zero {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (ht : t ≠ 0) :
    HasConformableDerivIccAt α f f' t ↔
      HasConformableDerivWithinAt α f f' (Set.Icc 0 1) t := by simp [HasConformableDerivIccAt, ht]

/-- `f : ℝ → ℝ` is `[0, 1]`-conformably differentiable of order `α` at `t`. -/
def ConformableDiffIccAt (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ f' : ℝ, HasConformableDerivIccAt α f f' t

/-- Definitional characterization of `ConformableDiffIccAt`. -/
theorem conformableDiffIccAt_def {α : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    ConformableDiffIccAt α f t ↔ ∃ f' : ℝ, HasConformableDerivIccAt α f f' t := Iff.rfl

/-- Equational characterization of `ConformableDiffIccAt` for `grind`. -/
@[grind =] theorem conformableDiffIccAt_iff {α : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    ConformableDiffIccAt α f t ↔ ∃ f' : ℝ, HasConformableDerivIccAt α f f' t := Iff.rfl

/-- `[0, 1]`-conformable differentiability witness from `HasConformableDerivIccAt`. -/
theorem HasConformableDerivIccAt.conformableDiffIccAt {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasConformableDerivIccAt α f f' t) : ConformableDiffIccAt α f t := ⟨f', h⟩

/-- The closed-interval `[0, 1]` conformable derivative of order `α` of `f : ℝ → ℝ` at `t`. -/
noncomputable def conformableDerivIcc (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if h : ConformableDiffIccAt α f t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `conformableDerivIcc`. -/
theorem conformableDerivIcc_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ)
    [Decidable (ConformableDiffIccAt α f t)] :
    conformableDerivIcc α f t = if h : ConformableDiffIccAt α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `conformableDerivIcc α f t` witnesses `HasConformableDerivIccAt` when `ConformableDiffIccAt`. -/
theorem ConformableDiffIccAt.hasConformableDerivIccAt {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ConformableDiffIccAt α f t) :
    HasConformableDerivIccAt α f (conformableDerivIcc α f t) t := by
  classical rw [conformableDerivIcc_def, dite_eq_left h]; exact h.choose_spec

/-- Totalized fallback: `conformableDerivIcc α f t = 0` when `¬ ConformableDiffIccAt α f t`. -/
theorem conformableDerivIcc_zero_of_not_conformableDiffIccAt {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ ConformableDiffIccAt α f t) : conformableDerivIcc α f t = 0 := by
  classical rw [conformableDerivIcc_def, dite_eq_right h]

private theorem nhdsWithin_zero_Ioo_eq_Ioi :
    nhdsWithin (0 : ℝ) (Set.Ioo 0 1) = nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
  have h_eq : Set.Ioo (0 : ℝ) 1 = Set.Iio 1 ∩ Set.Ioi 0 := by ext x; simp [and_comm]
  rw [h_eq, nhdsWithin_inter_of_mem]
  exact nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))

private theorem nhdsWithin_zero_Ioo_neBot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
  rw [nhdsWithin_zero_Ioo_eq_Ioi]; exact nhdsWithin_Ioi_neBot le_rfl

/-- Right-hand positive-ray characterization of `HasConformableDerivIccAt` at `0` in terms of
`KatugampolaDifferentiableAt` and `katugampolaDeriv` as `s → 0⁺`. -/
theorem hasConformableDerivIccAt_zero_iff_katugampola {α : ℝ} {f : ℝ → ℝ} {f' : ℝ} :
    HasConformableDerivIccAt α f f' 0 ↔
      (∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), KatugampolaDifferentiableAt α f s) ∧
        Filter.Tendsto (katugampolaDeriv α f) (nhdsWithin 0 (Set.Ioi 0)) (nhds f') := by
  rw [hasConformableDerivIccAt_zero_iff, ← nhdsWithin_zero_Ioo_eq_Ioi]
  refine and_congr (Filter.eventually_congr ?_) (Filter.tendsto_congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact exists_congr fun _ ↦ hasConformableDerivWithinAt_Icc_iff_hasKatugampolaDerivAt hs
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact conformableDerivWithin_Icc_eq_katugampolaDeriv α f hs

/-- Uniqueness of `[0, 1]`-conformable derivatives at every `t ∈ Set.Icc 0 1`. -/
theorem HasConformableDerivIccAt.unique {α : ℝ} {f : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (h₁ : HasConformableDerivIccAt α f f₁' t)
    (h₂ : HasConformableDerivIccAt α f f₂' t) : f₁' = f₂' := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasConformableDerivIccAt_zero_iff] at h₁ h₂
    have _ := nhdsWithin_zero_Ioo_neBot
    exact tendsto_nhds_unique h₁.2 h₂.2
  · rw [hasConformableDerivIccAt_of_ne_zero ht0] at h₁ h₂
    exact h₁.unique_Icc ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩ h₂

/-- Value extraction for `conformableDerivIcc` at any `t ∈ Set.Icc 0 1`. -/
theorem HasConformableDerivIccAt.conformableDerivIcc {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (h : HasConformableDerivIccAt α f f' t) :
    conformableDerivIcc α f t = f' :=
  h.conformableDiffIccAt.hasConformableDerivIccAt.unique ht h

/-- On `t ∈ Set.Ioc 0 1`, `HasConformableDerivIccAt` coincides with `HasConformableDerivWithinAt`.
-/
theorem hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc {α f' t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivIccAt α f f' t ↔ HasConformableDerivWithinAt α f f' (Set.Icc 0 1) t :=
  hasConformableDerivIccAt_of_ne_zero ht.1.ne'

/-- On `t ∈ Set.Ioc 0 1`, `HasConformableDerivIccAt` is equivalent to `HasDerivWithinAt` on
`Set.Icc 0 1` with derivative `t ^ (α - 1) * f'`. -/
theorem hasConformableDerivIccAt_iff_hasDerivWithinAt {α f' t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivIccAt α f f' t ↔ HasDerivWithinAt f (t ^ (α - 1) * f') (Set.Icc 0 1) t := by
  rw [hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc ht,
    hasConformableDerivWithinAt_Icc_iff_hasDerivWithinAt ht]

/-- Converting `HasDerivWithinAt` on `Set.Icc 0 1` at `t ∈ Set.Ioc 0 1` into
`HasConformableDerivIccAt`. -/
theorem HasDerivWithinAt.hasConformableDerivIccAt {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivWithinAt f d (Set.Icc 0 1) t) (α : ℝ) (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivIccAt α f (t ^ (1 - α) * d) t :=
  (hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc ht).mpr
    (HasDerivWithinAt.hasConformableDerivWithinAt_Icc hf α ht)

/-- On `t ∈ Set.Ioc 0 1`, `conformableDerivIcc` coincides with `conformableDerivWithin`. -/
theorem conformableDerivIcc_eq_conformableDerivWithin (α : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 1) :
    conformableDerivIcc α f t = conformableDerivWithin α f (Set.Icc 0 1) t := by
  by_cases hf : ConformableDiffWithinAt α f (Set.Icc 0 1) t
  · exact ((hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc ht).mpr
      hf.hasConformableDerivWithinAt).conformableDerivIcc (Set.Ioc_subset_Icc_self ht)
  · have hf' : ¬ ConformableDiffIccAt α f t := fun ⟨f', hf'⟩ ↦
      hf ⟨f', (hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc ht).mp hf'⟩
    rw [conformableDerivIcc_zero_of_not_conformableDiffIccAt hf',
      conformableDerivWithin_zero_of_not_conformableDiffWithinAt hf]

/-- On `t ∈ Set.Ioc 0 1`, `conformableDerivIcc α f t` equals
`t ^ (1 - α) * derivWithin f (Set.Icc 0 1) t`. -/
theorem conformableDerivIcc_eq_mul_derivWithin (α : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 1) :
    conformableDerivIcc α f t = t ^ (1 - α) * derivWithin f (Set.Icc 0 1) t := by
  rw [conformableDerivIcc_eq_conformableDerivWithin α f ht,
    conformableDerivWithin_Icc_eq_mul_derivWithin α f ht]

/-- On `t ∈ Set.Ioo 0 1`, `HasConformableDerivIccAt` agrees with `HasKatugampolaDerivAt`. -/
theorem hasConformableDerivIccAt_iff_hasKatugampolaDerivAt {α f' t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Set.Ioo 0 1) :
    HasConformableDerivIccAt α f f' t ↔ HasKatugampolaDerivAt α f f' t := by
  rw [hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc ⟨ht.1, ht.2.le⟩,
    hasConformableDerivWithinAt_Icc_iff_hasKatugampolaDerivAt ht]

/-- On `t ∈ Set.Ioo 0 1`, `HasConformableDerivIccAt` agrees with `HasConformableDerivAt`. -/
theorem hasConformableDerivIccAt_iff_hasConformableDerivAt {α f' t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Set.Ioo 0 1) :
    HasConformableDerivIccAt α f f' t ↔ HasConformableDerivAt α f f' t := by
  rw [hasConformableDerivIccAt_iff_hasKatugampolaDerivAt ht,
    hasKatugampolaDerivAt_iff_hasConformableDerivAt ht.1]

/-- On `t ∈ Set.Ioo 0 1`, `HasConformableDerivIccAt` is equivalent to `HasDerivAt`. -/
theorem hasConformableDerivIccAt_iff_hasDerivAt {α f' t : ℝ} {f : ℝ → ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasConformableDerivIccAt α f f' t ↔ HasDerivAt f (t ^ (α - 1) * f') t := by
  rw [hasConformableDerivIccAt_iff_hasKatugampolaDerivAt ht,
    hasKatugampolaDerivAt_iff_hasDerivAt ht.1]

/-- On `t ∈ Set.Ioo 0 1`, `conformableDerivIcc α f t = katugampolaDeriv α f t`. -/
theorem conformableDerivIcc_eq_katugampolaDeriv (α : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) : conformableDerivIcc α f t = katugampolaDeriv α f t := by
  rw [conformableDerivIcc_eq_conformableDerivWithin α f ⟨ht.1, ht.2.le⟩,
    conformableDerivWithin_Icc_eq_katugampolaDeriv α f ht]

/-- On `t ∈ Set.Ioo 0 1`, `conformableDerivIcc α f t = conformableDeriv α f t`. -/
theorem conformableDerivIcc_eq_conformableDeriv (α : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) : conformableDerivIcc α f t = conformableDeriv α f t := by
  rw [conformableDerivIcc_eq_katugampolaDeriv α f ht,
    katugampolaDeriv_eq_conformableDeriv α f ht.1]

/-- **Locality on `[0, 1]`**: `HasConformableDerivIccAt` depends only on `f` on `Set.Icc 0 1`. -/
theorem HasConformableDerivIccAt.congr_of_eqOn {α : ℝ} {f₁ f₂ : ℝ → ℝ} {f' t : ℝ}
    (hfg : Set.EqOn f₁ f₂ (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1)
    (h : HasConformableDerivIccAt α f₁ f' t) : HasConformableDerivIccAt α f₂ f' t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasConformableDerivIccAt_zero_iff] at h ⊢
    refine ⟨?_, h.2.congr' ?_⟩
    · filter_upwards [h.1, self_mem_nhdsWithin] with s hs hs_mem
      exact ⟨_, hs.hasConformableDerivWithinAt.congr_of_eqOn hfg (Set.Ioo_subset_Icc_self hs_mem)⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs_mem
      exact conformableDerivWithin_congr_of_eqOn hfg ⟨hs_mem.1, hs_mem.2.le⟩
  · rw [hasConformableDerivIccAt_of_ne_zero ht0] at h ⊢
    exact h.congr_of_eqOn hfg ht

/-- **Locality on `[0, 1]`** for `conformableDerivIcc`. -/
theorem conformableDerivIcc_congr_of_eqOn {α t : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hfg : Set.EqOn f₁ f₂ (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc α f₁ t = conformableDerivIcc α f₂ t := by
  by_cases hf₁ : ConformableDiffIccAt α f₁ t
  · exact ((hf₁.hasConformableDerivIccAt.congr_of_eqOn hfg ht).conformableDerivIcc ht).symm
  · have hf₂ : ¬ ConformableDiffIccAt α f₂ t :=
      fun h₂ ↦ hf₁ ⟨_, h₂.hasConformableDerivIccAt.congr_of_eqOn hfg.symm ht⟩
    rw [conformableDerivIcc_zero_of_not_conformableDiffIccAt hf₁,
      conformableDerivIcc_zero_of_not_conformableDiffIccAt hf₂]

/-- **Boundary-extension theorem**: if `g` is continuous on `Set.Icc 0 1` and `f` has `[0, 1]`
conformable derivative `g t` on `Set.Ioc 0 1`, then `f` has `[0, 1]` conformable derivative `g t`
on all of `Set.Icc 0 1` (including `t = 0`). -/
theorem hasConformableDerivIccAt_of_Ioc_continuousOn {α : ℝ} {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1))
    (hf : ∀ t ∈ Set.Ioc 0 1, HasConformableDerivIccAt α f (g t) t) :
    ∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt α f (g t) t := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasConformableDerivIccAt_zero_iff]
    refine ⟨?_, ((hg 0 (left_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)).congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ∈ Set.Ioc 0 1 := ⟨hs.1, hs.2.le⟩
      exact ((hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc hs').mp
        (hf s hs')).conformableDiffWithinAt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ∈ Set.Ioc 0 1 := ⟨hs.1, hs.2.le⟩
      exact (((hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc hs').mp
        (hf s hs')).conformableDerivWithin_Icc hs').symm
  · exact hf t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩

/-- Pointwise evaluation corollary of `hasConformableDerivIccAt_of_Ioc_continuousOn`. -/
theorem conformableDerivIcc_eq_of_Ioc_continuousOn {α : ℝ} {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1))
    (hf : ∀ t ∈ Set.Ioc 0 1, HasConformableDerivIccAt α f (g t) t) :
    ∀ t ∈ Set.Icc 0 1, conformableDerivIcc α f t = g t :=
  fun t ht ↦ (hasConformableDerivIccAt_of_Ioc_continuousOn hg hf t ht).conformableDerivIcc ht

/-! ### 4. Algebraic and Real-Power Rules on `[0, 1]` -/

private theorem hasConformableDerivWithinAt_const (α c : ℝ) (s : Set ℝ) (t : ℝ) :
    HasConformableDerivWithinAt α (fun _ ↦ c) 0 s t := by
  rw [hasConformableDerivWithinAt_iff]
  exact tendsto_const_nhds.congr fun ε ↦ by simp [katugampolaDiffQuot_apply]

private theorem hasConformableDerivWithinAt_add {α : ℝ} {f g : ℝ → ℝ} {f' g' : ℝ} {s : Set ℝ}
    {t : ℝ} (hf : HasConformableDerivWithinAt α f f' s t)
    (hg : HasConformableDerivWithinAt α g g' s t) :
    HasConformableDerivWithinAt α (fun u ↦ f u + g u) (f' + g') s t :=
  (hf.add hg).congr fun ε ↦ by simp only [katugampolaDiffQuot_apply, ← add_div]; congr 1; ring

private theorem hasConformableDerivWithinAt_neg {α : ℝ} {f : ℝ → ℝ} {f' : ℝ} {s : Set ℝ}
    {t : ℝ} (hf : HasConformableDerivWithinAt α f f' s t) :
    HasConformableDerivWithinAt α (fun u ↦ -f u) (-f') s t :=
  hf.neg.congr fun ε ↦ by simp only [katugampolaDiffQuot_apply, ← neg_div]; congr 1; ring

private theorem hasConformableDerivWithinAt_const_mul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} {f' : ℝ}
    {s : Set ℝ} {t : ℝ} (hf : HasConformableDerivWithinAt α f f' s t) :
    HasConformableDerivWithinAt α (fun u ↦ c * f u) (c * f') s t :=
  (hf.const_mul c).congr fun ε ↦ by simp only [katugampolaDiffQuot_apply]; ring

/-- Constant functions have `[0, 1]`-conformable derivative `0`. -/
theorem hasConformableDerivIccAt_const (α c t : ℝ) :
    HasConformableDerivIccAt α (fun _ ↦ c) 0 t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasConformableDerivIccAt_zero_iff]
    refine ⟨Filter.Eventually.of_forall fun s ↦
      (hasConformableDerivWithinAt_const α c (Set.Icc 0 1) s).conformableDiffWithinAt,
      tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((hasConformableDerivWithinAt_const α c (Set.Icc 0 1) s).conformableDerivWithin_Icc
      ⟨hs.1, hs.2.le⟩).symm
  · rw [hasConformableDerivIccAt_of_ne_zero ht0]
    exact hasConformableDerivWithinAt_const α c (Set.Icc 0 1) t

/-- The `[0, 1]`-conformable derivative of a constant function is `0` on `Set.Icc 0 1`. -/
@[simp] theorem conformableDerivIcc_const (α c : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc α (fun _ ↦ c) t = 0 :=
  (hasConformableDerivIccAt_const α c t).conformableDerivIcc ht

/-- Addition rule for `HasConformableDerivIccAt`. -/
theorem HasConformableDerivIccAt.add {α : ℝ} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasConformableDerivIccAt α f f' t) (hg : HasConformableDerivIccAt α g g' t) :
    HasConformableDerivIccAt α (fun u ↦ f u + g u) (f' + g') t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasConformableDerivIccAt_zero_iff] at hf hg ⊢
    refine ⟨?_, (hf.2.add hg.2).congr' ?_⟩
    · filter_upwards [hf.1, hg.1] with s hfs hgs
      exact (hasConformableDerivWithinAt_add hfs.hasConformableDerivWithinAt
        hgs.hasConformableDerivWithinAt).conformableDiffWithinAt
    · filter_upwards [hf.1, hg.1, self_mem_nhdsWithin] with s hfs hgs hs
      exact ((hasConformableDerivWithinAt_add hfs.hasConformableDerivWithinAt
        hgs.hasConformableDerivWithinAt).conformableDerivWithin_Icc ⟨hs.1, hs.2.le⟩).symm
  · rw [hasConformableDerivIccAt_of_ne_zero ht0] at hf hg ⊢
    exact hasConformableDerivWithinAt_add hf hg

/-- Negation rule for `HasConformableDerivIccAt`. -/
theorem HasConformableDerivIccAt.neg {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasConformableDerivIccAt α f f' t) :
    HasConformableDerivIccAt α (fun u ↦ -f u) (-f') t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasConformableDerivIccAt_zero_iff] at hf ⊢
    refine ⟨?_, hf.2.neg.congr' ?_⟩
    · filter_upwards [hf.1] with s hfs
      exact (hasConformableDerivWithinAt_neg
        hfs.hasConformableDerivWithinAt).conformableDiffWithinAt
    · filter_upwards [hf.1, self_mem_nhdsWithin] with s hfs hs
      exact ((hasConformableDerivWithinAt_neg
        hfs.hasConformableDerivWithinAt).conformableDerivWithin_Icc ⟨hs.1, hs.2.le⟩).symm
  · rw [hasConformableDerivIccAt_of_ne_zero ht0] at hf ⊢
    exact hasConformableDerivWithinAt_neg hf

/-- Subtraction rule for `HasConformableDerivIccAt`. -/
theorem HasConformableDerivIccAt.sub {α : ℝ} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasConformableDerivIccAt α f f' t) (hg : HasConformableDerivIccAt α g g' t) :
    HasConformableDerivIccAt α (fun u ↦ f u - g u) (f' - g') t := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Left constant multiplication rule for `HasConformableDerivIccAt`. -/
theorem HasConformableDerivIccAt.const_mul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasConformableDerivIccAt α f f' t) :
    HasConformableDerivIccAt α (fun u ↦ c * f u) (c * f') t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasConformableDerivIccAt_zero_iff] at hf ⊢
    refine ⟨?_, (hf.2.const_mul c).congr' ?_⟩
    · filter_upwards [hf.1] with s hfs
      exact (hasConformableDerivWithinAt_const_mul c
        hfs.hasConformableDerivWithinAt).conformableDiffWithinAt
    · filter_upwards [hf.1, self_mem_nhdsWithin] with s hfs hs
      exact ((hasConformableDerivWithinAt_const_mul c
        hfs.hasConformableDerivWithinAt).conformableDerivWithin_Icc ⟨hs.1, hs.2.le⟩).symm
  · rw [hasConformableDerivIccAt_of_ne_zero ht0] at hf ⊢
    exact hasConformableDerivWithinAt_const_mul c hf

/-- Right constant multiplication rule for `HasConformableDerivIccAt`. -/
theorem HasConformableDerivIccAt.mul_const {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasConformableDerivIccAt α f f' t) (c : ℝ) :
    HasConformableDerivIccAt α (fun u ↦ f u * c) (f' * c) t := by
  simpa [mul_comm] using hf.const_mul c

/-- Division by a constant for `HasConformableDerivIccAt`. -/
theorem HasConformableDerivIccAt.div_const {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasConformableDerivIccAt α f f' t) (c : ℝ) :
    HasConformableDerivIccAt α (fun u ↦ f u / c) (f' / c) t := by
  simpa [div_eq_mul_inv] using hf.mul_const c⁻¹

/-- Sum rule for `conformableDerivIcc` at `t ∈ Set.Icc 0 1`. -/
theorem conformableDerivIcc_add {α t : ℝ} {f g : ℝ → ℝ} (ht : t ∈ Set.Icc 0 1)
    (hf : ConformableDiffIccAt α f t) (hg : ConformableDiffIccAt α g t) :
    conformableDerivIcc α (fun u ↦ f u + g u) t =
      conformableDerivIcc α f t + conformableDerivIcc α g t :=
  (hf.hasConformableDerivIccAt.add hg.hasConformableDerivIccAt).conformableDerivIcc ht

/-- Difference rule for `conformableDerivIcc` at `t ∈ Set.Icc 0 1`. -/
theorem conformableDerivIcc_sub {α t : ℝ} {f g : ℝ → ℝ} (ht : t ∈ Set.Icc 0 1)
    (hf : ConformableDiffIccAt α f t) (hg : ConformableDiffIccAt α g t) :
    conformableDerivIcc α (fun u ↦ f u - g u) t =
      conformableDerivIcc α f t - conformableDerivIcc α g t :=
  (hf.hasConformableDerivIccAt.sub hg.hasConformableDerivIccAt).conformableDerivIcc ht

/-- Negation rule for `conformableDerivIcc` at `t ∈ Set.Icc 0 1`. -/
theorem conformableDerivIcc_neg {α t : ℝ} {f : ℝ → ℝ} (ht : t ∈ Set.Icc 0 1)
    (hf : ConformableDiffIccAt α f t) :
    conformableDerivIcc α (fun u ↦ -f u) t = -conformableDerivIcc α f t :=
  hf.hasConformableDerivIccAt.neg.conformableDerivIcc ht

/-- Constant multiplication rule for `conformableDerivIcc` at `t ∈ Set.Icc 0 1`. -/
theorem conformableDerivIcc_const_mul {α t : ℝ} (c : ℝ) {f : ℝ → ℝ} (ht : t ∈ Set.Icc 0 1)
    (hf : ConformableDiffIccAt α f t) :
    conformableDerivIcc α (fun u ↦ c * f u) t = c * conformableDerivIcc α f t :=
  (hf.hasConformableDerivIccAt.const_mul c).conformableDerivIcc ht

/-- **Real power rule on `(0, 1]`**: for every `p : ℝ` and `t ∈ Set.Ioc 0 1`, `u ↦ u ^ p` has
`[0, 1]`-conformable derivative `p * t ^ (p - α)` of order `α` at `t`. -/
theorem hasConformableDerivIccAt_rpow_of_mem_Ioc (α p : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivIccAt α (fun u : ℝ ↦ u ^ p) (p * t ^ (p - α)) t := by
  have hd := HasDerivWithinAt.hasConformableDerivIccAt
    ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')).hasDerivWithinAt
      (s := Set.Icc 0 1)) α ht
  have hval : t ^ (1 - α) * (p * t ^ (p - 1)) = p * t ^ (p - α) := by
    rw [← mul_assoc, mul_comm (t ^ (1 - α)) p, mul_assoc, ← Real.rpow_add ht.1]; congr 2; ring
  rwa [hval] at hd

/-- **Real power rule on `[0, 1]`**: whenever `α ≤ p`, `u ↦ u ^ p` has `[0, 1]`-conformable
derivative `p * t ^ (p - α)` of order `α` at every `t ∈ Set.Icc 0 1` (including `t = 0`). -/
theorem hasConformableDerivIccAt_rpow {α p t : ℝ} (hαp : α ≤ p) (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (fun u : ℝ ↦ u ^ p) (p * t ^ (p - α)) t :=
  hasConformableDerivIccAt_of_Ioc_continuousOn
    (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hαp))).continuousOn
    (fun _ hs ↦ hasConformableDerivIccAt_rpow_of_mem_Ioc α p hs) t ht

/-- Whenever `α ≤ p` and `t ∈ Set.Icc 0 1`, `conformableDerivIcc α (fun u ↦ u ^ p) t` equals
`p * t ^ (p - α)`. -/
theorem conformableDerivIcc_rpow {α p t : ℝ} (hαp : α ≤ p) (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc α (fun u : ℝ ↦ u ^ p) t = p * t ^ (p - α) :=
  (hasConformableDerivIccAt_rpow hαp ht).conformableDerivIcc ht

/-- Matching-order power rule: `u ↦ u ^ α` has `[0, 1]`-conformable derivative `α` of order `α`
at every `t ∈ Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_rpow_self (α : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (fun u : ℝ ↦ u ^ α) α t := by
  simpa [sub_self, Real.rpow_zero] using hasConformableDerivIccAt_rpow (le_refl α) ht

/-- Matching-order power evaluation on `Set.Icc 0 1`. -/
@[simp] theorem conformableDerivIcc_rpow_self (α : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc α (fun u : ℝ ↦ u ^ α) t = α :=
  (hasConformableDerivIccAt_rpow_self α ht).conformableDerivIcc ht

/-! ### 5. Weighted Integral Regularity, Conformable ODE Uniqueness, and Kernel Uniqueness -/

/-- For `0 < ν` and `q` continuous on `Set.Icc 0 1`, `s ↦ q s * s ^ (ν - 1)` is
interval-integrable on `a..b` for any `a, b ∈ Set.Icc 0 1`. -/
theorem intervalIntegrable_mul_rpow_sub_one {ν a b : ℝ} {q : ℝ → ℝ} (hν : 0 < ν)
    (hq : ContinuousOn q (Set.Icc 0 1)) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    IntervalIntegrable (fun s ↦ q s * s ^ (ν - 1)) MeasureTheory.volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).continuousOn_mul
    (hq.mono (Set.ordConnected_Icc.uIcc_subset ha hb))

/-- Continuity on `Set.Icc 0 1` of `t ↦ ∫ s in a..t, q s * s ^ (ν - 1)` (`0 < ν`, `a ∈ [0, 1]`). -/
theorem continuousOn_integral_mul_rpow_left {ν a : ℝ} {q : ℝ → ℝ} (hν : 0 < ν)
    (hq : ContinuousOn q (Set.Icc 0 1)) (ha : a ∈ Set.Icc 0 1) :
    ContinuousOn (fun t ↦ ∫ s in a..t, q s * s ^ (ν - 1)) (Set.Icc 0 1) := by
  have hint := intervalIntegrable_mul_rpow_sub_one hν hq (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := uIcc_of_le zero_le_one
  rw [← hu] at ha ⊢
  exact intervalIntegral.continuousOn_primitive_interval' hint ha

/-- Continuity on `Set.Icc 0 1` of `t ↦ ∫ s in t..b, q s * s ^ (ν - 1)` (`0 < ν`, `b ∈ [0, 1]`). -/
theorem continuousOn_integral_mul_rpow_right {ν b : ℝ} {q : ℝ → ℝ} (hν : 0 < ν)
    (hq : ContinuousOn q (Set.Icc 0 1)) (hb : b ∈ Set.Icc 0 1) :
    ContinuousOn (fun t ↦ ∫ s in t..b, q s * s ^ (ν - 1)) (Set.Icc 0 1) := by
  have hsymm : (fun t ↦ ∫ s in t..b, q s * s ^ (ν - 1)) =
      fun t ↦ -(∫ s in b..t, q s * s ^ (ν - 1)) := funext fun t ↦ intervalIntegral.integral_symm b t
  rw [hsymm]; exact (continuousOn_integral_mul_rpow_left hν hq hb).neg

private theorem nhdsWithin_Icc_eq_Ioc_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    nhdsWithin t (Set.Icc 0 1) = nhdsWithin t (Set.Ioc 0 1) := by
  have h_eq : Set.Ioc (0 : ℝ) 1 = Set.Ioi 0 ∩ Set.Icc 0 1 := by
    ext x; exact ⟨fun hx ↦ ⟨hx.1, hx.1.le, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
  rw [h_eq, nhdsWithin_inter_of_mem]
  exact nhdsWithin_le_nhds (Ioi_mem_nhds ht.1)

/-- Fundamental theorem of calculus on `Set.Icc 0 1` at `t ∈ Set.Ioc 0 1` for
`u ↦ ∫ s in a..u, q s * s ^ (ν - 1)`. -/
theorem hasDerivWithinAt_integral_mul_rpow_left {ν a t : ℝ} {q : ℝ → ℝ} (hν : 0 < ν)
    (hq : ContinuousOn q (Set.Icc 0 1)) (ha : a ∈ Set.Icc 0 1) (ht : t ∈ Set.Ioc 0 1) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, q s * s ^ (ν - 1)) (q t * t ^ (ν - 1))
      (Set.Icc 0 1) t := by
  let F : ℝ → ℝ := fun s ↦ q s * s ^ (ν - 1)
  have ht_Icc : t ∈ Set.Icc 0 1 := Set.Ioc_subset_Icc_self ht
  let _ : Fact (t ∈ Set.Icc 0 1) := ⟨ht_Icc⟩
  have hcont_Ioc : ContinuousOn F (Set.Ioc 0 1) :=
    (hq.mono Set.Ioc_subset_Icc_self).mul (continuousOn_id.rpow_const fun _ hs ↦ Or.inl hs.1.ne')
  have hmeas : StronglyMeasurableAtFilter F (𝓝[Set.Icc 0 1] t) := by
    rw [nhdsWithin_Icc_eq_Ioc_of_mem_Ioc ht]
    exact hcont_Ioc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc t
  have hcont_at : ContinuousWithinAt F (Set.Icc 0 1) t := by
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_Ioc_of_mem_Ioc ht]; exact hcont_Ioc t ht
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_mul_rpow_sub_one hν hq ha ht_Icc) hmeas hcont_at

/-- Fundamental theorem of calculus on `Set.Icc 0 1` at `t ∈ Set.Ioc 0 1` for
`u ↦ ∫ s in u..b, q s * s ^ (ν - 1)`. -/
theorem hasDerivWithinAt_integral_mul_rpow_right {ν b t : ℝ} {q : ℝ → ℝ} (hν : 0 < ν)
    (hq : ContinuousOn q (Set.Icc 0 1)) (hb : b ∈ Set.Icc 0 1) (ht : t ∈ Set.Ioc 0 1) :
    HasDerivWithinAt (fun u ↦ ∫ s in u..b, q s * s ^ (ν - 1)) (-(q t * t ^ (ν - 1)))
      (Set.Icc 0 1) t := by
  have hsymm : (fun u ↦ ∫ s in u..b, q s * s ^ (ν - 1)) =
      fun u ↦ -(∫ s in b..u, q s * s ^ (ν - 1)) := funext fun u ↦ intervalIntegral.integral_symm b u
  rw [hsymm]; exact (hasDerivWithinAt_integral_mul_rpow_left hν hq hb ht).neg

/-- Order-`α` conformable derivative of `u ↦ ∫ s in a..u, q s * s ^ (ν - 1)` at `t ∈ Set.Ioc 0 1`.
-/
theorem hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc {α ν a t : ℝ} {q : ℝ → ℝ}
    (hν : 0 < ν) (hq : ContinuousOn q (Set.Icc 0 1)) (ha : a ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivIccAt α (fun u ↦ ∫ s in a..u, q s * s ^ (ν - 1)) (q t * t ^ (ν - α)) t := by
  have hd := HasDerivWithinAt.hasConformableDerivIccAt
    (hasDerivWithinAt_integral_mul_rpow_left hν hq ha ht) α ht
  have hval : t ^ (1 - α) * (q t * t ^ (ν - 1)) = q t * t ^ (ν - α) := by
    rw [← mul_assoc, mul_comm (t ^ (1 - α)) (q t), mul_assoc, ← Real.rpow_add ht.1]; congr 2; ring
  rwa [hval] at hd

/-- Whenever `0 < ν` and `α ≤ ν`, `u ↦ ∫ s in a..u, q s * s ^ (ν - 1)` has `[0, 1]`-conformable
derivative `q t * t ^ (ν - α)` of order `α` at every `t ∈ Set.Icc 0 1` (including `t = 0`). -/
theorem hasConformableDerivIccAt_integral_mul_rpow_left {α ν a t : ℝ} {q : ℝ → ℝ} (hν : 0 < ν)
    (hαν : α ≤ ν) (hq : ContinuousOn q (Set.Icc 0 1)) (ha : a ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (fun u ↦ ∫ s in a..u, q s * s ^ (ν - 1)) (q t * t ^ (ν - α)) t :=
  hasConformableDerivIccAt_of_Ioc_continuousOn
    (hq.mul (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hαν)).continuousOn)
    (fun _ hs ↦ hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc hν hq ha hs) t ht

/-- Whenever `0 < ν` and `α ≤ ν`, `u ↦ ∫ s in u..b, q s * s ^ (ν - 1)` has `[0, 1]`-conformable
derivative `-(q t * t ^ (ν - α))` of order `α` at every `t ∈ Set.Icc 0 1` (including `t = 0`). -/
theorem hasConformableDerivIccAt_integral_mul_rpow_right {α ν b t : ℝ} {q : ℝ → ℝ} (hν : 0 < ν)
    (hαν : α ≤ ν) (hq : ContinuousOn q (Set.Icc 0 1)) (hb : b ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (fun u ↦ ∫ s in u..b, q s * s ^ (ν - 1))
      (-(q t * t ^ (ν - α))) t := by
  have hsymm : (fun u ↦ ∫ s in u..b, q s * s ^ (ν - 1)) =
      fun u ↦ -(∫ s in b..u, q s * s ^ (ν - 1)) := funext fun u ↦ intervalIntegral.integral_symm b u
  rw [hsymm]; exact (hasConformableDerivIccAt_integral_mul_rpow_left hν hαν hq hb ht).neg

/-- Matching-order conformable FTC (left-anchored) on `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_integral_mul_rpow_self_left {ν a t : ℝ} {q : ℝ → ℝ}
    (hν : 0 < ν) (hq : ContinuousOn q (Set.Icc 0 1)) (ha : a ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt ν (fun u ↦ ∫ s in a..u, q s * s ^ (ν - 1)) (q t) t := by
  simpa [sub_self, Real.rpow_zero] using
    hasConformableDerivIccAt_integral_mul_rpow_left hν (le_refl ν) hq ha ht

/-- Matching-order conformable FTC (right-anchored) on `Set.Icc 0 1`. -/
theorem hasConformableDerivIccAt_integral_mul_rpow_self_right {ν b t : ℝ} {q : ℝ → ℝ}
    (hν : 0 < ν) (hq : ContinuousOn q (Set.Icc 0 1)) (hb : b ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt ν (fun u ↦ ∫ s in u..b, q s * s ^ (ν - 1)) (-q t) t := by
  simpa [sub_self, Real.rpow_zero] using
    hasConformableDerivIccAt_integral_mul_rpow_right hν (le_refl ν) hq hb ht

/-- **Leibniz product rule** for `HasConformableDerivIccAt` on `Set.Ioc 0 1`. -/
theorem HasConformableDerivIccAt.mul_of_mem_Ioc {α : ℝ} {f g : ℝ → ℝ} {df dg t : ℝ}
    (ht : t ∈ Set.Ioc 0 1) (hf : HasConformableDerivIccAt α f df t)
    (hg : HasConformableDerivIccAt α g dg t) :
    HasConformableDerivIccAt α (fun u ↦ f u * g u) (f t * dg + g t * df) t := by
  have hf' := (hasConformableDerivIccAt_iff_hasDerivWithinAt ht).mp hf
  have hg' := (hasConformableDerivIccAt_iff_hasDerivWithinAt ht).mp hg
  refine (hasConformableDerivIccAt_iff_hasDerivWithinAt ht).mpr ?_
  convert hf'.mul hg' using 1; ring

/-- **Leibniz product rule** for `HasConformableDerivIccAt` on `Set.Icc 0 1` when `f` and `g` are
continuous at `t` within `Set.Icc 0 1`. -/
theorem HasConformableDerivIccAt.mul {α : ℝ} {f g : ℝ → ℝ} {df dg t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hf_cont : ContinuousWithinAt f (Set.Icc 0 1) t)
    (hg_cont : ContinuousWithinAt g (Set.Icc 0 1) t)
    (hf : HasConformableDerivIccAt α f df t) (hg : HasConformableDerivIccAt α g dg t) :
    HasConformableDerivIccAt α (fun u ↦ f u * g u) (f t * dg + g t * df) t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasConformableDerivIccAt_zero_iff] at hf hg ⊢
    have hstep : ∀ {s : ℝ} (hs : s ∈ Set.Ioc 0 1), ConformableDiffWithinAt α f (Set.Icc 0 1) s →
        ConformableDiffWithinAt α g (Set.Icc 0 1) s →
        HasConformableDerivWithinAt α (fun u ↦ f u * g u)
          (f s * conformableDerivWithin α g (Set.Icc 0 1) s +
            g s * conformableDerivWithin α f (Set.Icc 0 1) s) (Set.Icc 0 1) s := fun hs hfs hgs ↦
      (hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc hs).mp
        (((hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc hs).mpr
          hfs.hasConformableDerivWithinAt).mul_of_mem_Ioc hs
          ((hasConformableDerivIccAt_iff_hasConformableDerivWithinAt_Icc hs).mpr
            hgs.hasConformableDerivWithinAt))
    refine ⟨?_, ?_⟩
    · filter_upwards [hf.1, hg.1, self_mem_nhdsWithin] with s hfs hgs hs
      exact (hstep ⟨hs.1, hs.2.le⟩ hfs hgs).conformableDiffWithinAt
    · have hf0 := hf_cont.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      have hg0 := hg_cont.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      refine ((hf0.mul hg.2).add (hg0.mul hf.2)).congr' ?_
      filter_upwards [hf.1, hg.1, self_mem_nhdsWithin] with s hfs hgs hs
      exact ((hstep ⟨hs.1, hs.2.le⟩ hfs hgs).conformableDerivWithin_Icc ⟨hs.1, hs.2.le⟩).symm
  · exact hf.mul_of_mem_Ioc ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩ hg

/-- **Zero-derivative constancy on `(0, 1]`**: if `f` is continuous on `Set.Ioc 0 1` and has
`[0, 1]`-conformable derivative `0` of order `α` on `Set.Ioo 0 1`, then `f` is constant on
`Set.Ioc 0 1`. -/
theorem eq_on_Ioc_of_hasConformableDerivIccAt_zero {α : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioc 0 1))
    (hf_deriv : ∀ t ∈ Set.Ioo 0 1, HasConformableDerivIccAt α f 0 t) :
    ∀ t₁ ∈ Set.Ioc 0 1, ∀ t₂ ∈ Set.Ioc 0 1, f t₁ = f t₂ := by
  have hlt_case : ∀ a ∈ Set.Ioc 0 1, ∀ b ∈ Set.Ioc 0 1, a < b → f a = f b := fun a ha b hb hab ↦ by
    have hsub : Set.Icc a b ⊆ Set.Ioc 0 1 :=
      fun x hx ↦ ⟨lt_of_lt_of_le ha.1 hx.1, le_trans hx.2 hb.2⟩
    have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x := fun x hx ↦ by
      have hx_Ioo : x ∈ Set.Ioo 0 1 := ⟨lt_trans ha.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
      simpa using (hasConformableDerivIccAt_iff_hasDerivAt hx_Ioo).mp (hf_deriv x hx_Ioo)
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab (hf_cont.mono hsub) hd
    exact (sub_eq_zero.mp
      ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne'))).symm
  intro t₁ ht₁ t₂ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact hlt_case t₁ ht₁ t₂ ht₂ hlt
  · rfl
  · exact (hlt_case t₂ ht₂ t₁ ht₁ hgt).symm

/-- **Constant-derivative integration on `[0, 1]`**: if `0 < α`, `f` is continuous on `Set.Icc 0 1`,
and `f` has `[0, 1]`-conformable derivative `c` of order `α` on `Set.Ioo 0 1`, then
`f t = f 0 + c * (t ^ α / α)` for every `t ∈ Set.Icc 0 1`. -/
theorem eq_add_rpow_div_of_hasConformableDerivIccAt_const {α c : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf_deriv : ∀ t ∈ Set.Ioo 0 1, HasConformableDerivIccAt α f c t) :
    ∀ t ∈ Set.Icc 0 1, f t = f 0 + c * (t ^ α / α) := by
  let g : ℝ → ℝ := fun s ↦ f s - c * (s ^ α / α)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    hf_cont.sub (continuous_const.mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).div_const α)).continuousOn
  have hg_deriv : ∀ t ∈ Set.Ioo 0 1, HasConformableDerivIccAt α g 0 t := fun t ht ↦ by
    have h1 := ((hasConformableDerivIccAt_rpow_self α
      (Set.Ioo_subset_Icc_self ht)).div_const α).const_mul c
    rw [div_self hα.ne', mul_one] at h1
    simpa [g, sub_self] using (hf_deriv t ht).sub h1
  have hg_const : ∀ t ∈ Set.Ioc 0 1, g t = g 1 := fun t ht ↦
    eq_on_Ioc_of_hasConformableDerivIccAt_zero (hg_cont.mono Set.Ioc_subset_Icc_self) hg_deriv
      t ht 1 ⟨zero_lt_one, le_rfl⟩
  have hg1_eq_g0 : g 1 = g 0 := by
    have ht0 := (hg_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    have ht1 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (g 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (hg_const s ⟨hs.1, hs.2.le⟩).symm
    have _ := nhdsWithin_zero_Ioo_neBot
    exact tendsto_nhds_unique ht1 ht0
  have hg0 : g 0 = f 0 := by simp [g, Real.zero_rpow hα.ne']
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0; simp [Real.zero_rpow hα.ne']
  · have hgt : f t - c * (t ^ α / α) = f 0 :=
      (hg_const t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩).trans (hg1_eq_g0.trans hg0)
    linarith

/-- Under the hypotheses of `eq_add_rpow_div_of_hasConformableDerivIccAt_const`, `f` has `[0, 1]`
conformable derivative `c` of order `α` at every point of `Set.Icc 0 1` (including `0` and `1`). -/
theorem hasConformableDerivIccAt_const_of_Ioo {α c : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf_deriv : ∀ t ∈ Set.Ioo 0 1, HasConformableDerivIccAt α f c t) :
    ∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt α f c t := by
  have heq : Set.EqOn (fun s ↦ f 0 + c * (s ^ α / α)) f (Set.Icc 0 1) :=
    fun s hs ↦ (eq_add_rpow_div_of_hasConformableDerivIccAt_const hα hf_cont hf_deriv s hs).symm
  intro t ht
  have hrpow : HasConformableDerivIccAt α (fun s : ℝ ↦ c * (s ^ α / α)) c t := by
    have h1 := ((hasConformableDerivIccAt_rpow_self α ht).div_const α).const_mul c
    rwa [div_self hα.ne', mul_one] at h1
  exact ((by simpa using (hasConformableDerivIccAt_const α (f 0) t).add hrpow :
    HasConformableDerivIccAt α (fun s ↦ f 0 + c * (s ^ α / α)) c t)).congr_of_eqOn heq ht

/-- **Weighted fundamental lemma of the calculus of variations on `[0, 1]`**: if `0 < ν`, `f` is
continuous on `Set.Icc 0 1`, and `∫ s in 0..1, f s * h s * s ^ (ν - 1) = 0` for every continuous
test function `h : ℝ → ℝ`, then `f` vanishes identically on `Set.Icc 0 1`. -/
theorem eqOn_zero_of_integral_mul_rpow_eq_zero {ν : ℝ} {f : ℝ → ℝ} (hν : 0 < ν)
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hint : ∀ h : ℝ → ℝ, Continuous h → (∫ s in (0 : ℝ)..1, f s * h s * s ^ (ν - 1)) = 0) :
    ∀ s ∈ Set.Icc 0 1, f s = 0 := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc 0 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_id : ∀ s ∈ Set.Icc 0 1, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let h : ℝ → ℝ := fun x ↦ f (clamp x) * clamp x
  have hh_cont : Continuous h := (hf.comp_continuous hclamp_cont hclamp_mem).mul hclamp_cont
  let G : ℝ → ℝ := fun s ↦ (f s) ^ 2 * s ^ ν
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    (hf.pow 2).mul (continuous_id.rpow_const fun _ ↦ Or.inr hν.le).continuousOn
  have hG_eq : Set.EqOn (fun s ↦ f s * h s * s ^ (ν - 1)) G (Set.uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    simp only [h, G, hclamp_id s hs]
    by_cases hs0 : s = 0
    · subst hs0; simp [Real.zero_rpow hν.ne']
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      calc
        f s * (f s * s) * s ^ (ν - 1) = (f s) ^ 2 * (s ^ (1 : ℝ) * s ^ (ν - 1)) := by
          rw [Real.rpow_one]; ring
        _ = (f s) ^ 2 * s ^ ν := by rw [← Real.rpow_add hs_pos]; congr 2; ring
  have hG_int0 : (∫ s in (0 : ℝ)..1, G s) = 0 := by
    rw [← intervalIntegral.integral_congr hG_eq]; exact hint h hh_cont
  have h_Ioc : ∀ s ∈ Set.Ioc 0 1, f s = 0 := fun s hs ↦ by
    by_contra hfs
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hG_cont
      (fun x hx ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.1.le ν))
      ⟨s, Set.Ioc_subset_Icc_self hs, mul_pos (sq_pos_of_ne_zero hfs) (Real.rpow_pos_of_pos hs.1 ν)⟩
    simp only [intervalIntegral.integral_const, smul_zero, hG_int0, lt_self_iff_false] at hlt
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0
    have ht0 := (hf 0 (left_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    have ht_zero : Filter.Tendsto f (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (h_Ioc x ⟨hx.1, hx.2.le⟩).symm
    have _ := nhdsWithin_zero_Ioo_neBot
    exact tendsto_nhds_unique ht0 ht_zero
  · exact h_Ioc s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩

/-- **Weighted integral-kernel uniqueness on `[0, 1] × [0, 1]`**: if `0 < ν` and two kernels
`K₁, K₂` continuous in their second argument on `Set.Icc 0 1` induce identical weighted integral
operators on all `h : ℝ → ℝ` satisfying `ContinuousOn h (Set.Icc 0 1)`, then `K₁ t s = K₂ t s`
for all `t, s ∈ Set.Icc 0 1`. -/
theorem eqOn_of_integral_kernel_eq {ν : ℝ} {K₁ K₂ : ℝ → ℝ → ℝ} (hν : 0 < ν)
    (hK₁ : ∀ t ∈ Set.Icc 0 1, ContinuousOn (K₁ t) (Set.Icc 0 1))
    (hK₂ : ∀ t ∈ Set.Icc 0 1, ContinuousOn (K₂ t) (Set.Icc 0 1))
    (hint : ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) → ∀ t ∈ Set.Icc 0 1,
      (∫ s in (0 : ℝ)..1, K₁ t s * h s * s ^ (ν - 1)) =
        ∫ s in (0 : ℝ)..1, K₂ t s * h s * s ^ (ν - 1)) :
    ∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, K₁ t s = K₂ t s := by
  intro t ht
  have hdiff : ∀ s ∈ Set.Icc 0 1, K₁ t s - K₂ t s = 0 := by
    refine eqOn_zero_of_integral_mul_rpow_eq_zero hν ((hK₁ t ht).sub (hK₂ t ht)) fun h hh ↦ ?_
    have h01_l : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
    have h01_r : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
    have hi₁ : IntervalIntegrable (fun s ↦ K₁ t s * h s * s ^ (ν - 1))
        MeasureTheory.volume 0 1 := by
      simpa [mul_assoc] using
        intervalIntegrable_mul_rpow_sub_one hν ((hK₁ t ht).mul hh.continuousOn) h01_l h01_r
    have hi₂ : IntervalIntegrable (fun s ↦ K₂ t s * h s * s ^ (ν - 1))
        MeasureTheory.volume 0 1 := by
      simpa [mul_assoc] using
        intervalIntegrable_mul_rpow_sub_one hν ((hK₂ t ht).mul hh.continuousOn) h01_l h01_r
    have hsub_eq : (fun s ↦ (K₁ t s - K₂ t s) * h s * s ^ (ν - 1)) =
        fun s ↦ K₁ t s * h s * s ^ (ν - 1) - K₂ t s * h s * s ^ (ν - 1) := funext fun _ ↦ by ring
    rw [hsub_eq, intervalIntegral.integral_sub hi₁ hi₂, hint h hh.continuousOn t ht, sub_self]
  exact fun s hs ↦ sub_eq_zero.mp (hdiff s hs)

end Papers.arxiv_1411_5616
