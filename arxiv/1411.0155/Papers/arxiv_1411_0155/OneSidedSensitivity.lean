module

public import Papers.arxiv_1411_0155.EndpointContinuity
public import Papers.arxiv_1411_0155.ShiftedMeasureLimits

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided and Full Delay Sensitivity at `h = 0`

Formalizes Proposition `\ref{5.1}`(b)–(c) at `h = 0` from R. B. Vinter, *Multifunctions of
Bounded Variation* (`arXiv:1411.0155v3`, `CC0 1.0`), building on
`Papers.«arxiv-1411.0155».ShiftedMeasureLimits` and
`Papers.«arxiv-1411.0155».EndpointContinuity`:

1. Proposition `\ref{5.1}`(b) at `h = 0` (`\eqref{sensitivity_1}` and `\eqref{sensitivity_2}`):
   `tendsto_controlCost_right_deriv_zero`, `hasDerivWithinAt_controlCost_Ici_zero`,
   `tendsto_controlCost_left_deriv_zero`, `tendsto_controlCost_left_diff_quotient_zero`, and
   `hasDerivWithinAt_controlCost_Iic_zero`.
2. Proposition `\ref{5.1}`(c) at `h = 0` (`\eqref{sensitivity_3}`): `hasDerivAt_controlCost_zero`.

Repaired neighborhood-of-`0` theorems along `x^h` and the bang-bang non-degenerate witness live in
`Papers.«arxiv-1411.0155».NeighborhoodSensitivity`, while the two `h ≠ 0` counterexamples live
in `Papers.«arxiv-1411.0155».Prop51Counterexamples`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».tendsto_controlCost_right_deriv_zero`
- `Papers.«arxiv-1411.0155».hasDerivWithinAt_controlCost_Ici_zero`
- `Papers.«arxiv-1411.0155».tendsto_controlCost_left_deriv_zero`
- `Papers.«arxiv-1411.0155».tendsto_controlCost_left_diff_quotient_zero`
- `Papers.«arxiv-1411.0155».hasDerivWithinAt_controlCost_Iic_zero`
- `Papers.«arxiv-1411.0155».hasDerivAt_controlCost_zero`

## Source correspondence

- `main.tex` (Section 5, lines 1594–1828):
  - Proposition `\ref{5.1}`(b) (`\eqref{sensitivity_1}`–`\eqref{sensitivity_2}`) at `h = 0`:
    `tendsto_controlCost_right_deriv_zero`, `hasDerivWithinAt_controlCost_Ici_zero`,
    `tendsto_controlCost_left_deriv_zero`, `tendsto_controlCost_left_diff_quotient_zero`,
    `hasDerivWithinAt_controlCost_Iic_zero`.
  - Proposition `\ref{5.1}`(c) (`\eqref{sensitivity_3}`) at `h = 0`:
    `hasDerivAt_controlCost_zero`.

## Formalization notes

Proposition 5.1(b)–(c) holds verbatim at `h = 0`. See
`Papers.«arxiv-1411.0155».NeighborhoodSensitivity`
and `README.md#formalization-notes` for the two `h ≠ 0` discrepancies in Proposition 5.1(b)–(c).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1411_0155

/-! ### 1. One-sided and two-sided sensitivity formulas at `h = 0` -/

section SensitivityAtZero

variable {U : Type*} [NormedAddCommGroup U] {n : ℕ}

private lemma tendsto_controlCost_dir_zero
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) (dir : Bool) :
    let xBar := stateSol f uBar S T x₀
    let p₀ := costateSol f g uBar xBar S T
    let m₀ := delayedField f uBar S T 0
    let I_lim : Set ℝ := if dir then Ico S T else Ioc S T
    Tendsto (fun h ↦ h⁻¹ * (controlCost g f (delayedControl uBar S T h) S T x₀ -
        controlCost g f uBar S T x₀)) (if dir then 𝓝[>] 0 else 𝓝[<] 0)
      (𝓝 (- integralVecMeasure (partialVarMeasure m₀ xBar S T)
        ((Subtype.val ⁻¹' I_lim).indicator fun s ↦ p₀ s.1))) := by
  intro xBar p₀ m₀ I_lim
  have hxBar_cont : ContinuousOn xBar (Icc S T) := continuousOn_stateSol f uBar S T x₀
  have hp₀_cont : ContinuousOn p₀ (Icc S T) := continuousOn_costateSol f g uBar xBar S T
  have hm₀_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m₀ t) (Metric.ball (xBar t) δ) := fun t _ ↦
    (contDiff_delayedField hST hu_mem hf_c1 0 t).contDiffOn
  have hm₀_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m₀ t x}) xBar univ S T :=
    hasBoundedVariationAlong_delayedField_xBar hST hu_mem hu_bv hδ
      (fun t ht x hx v hv v' hv' ↦
        (le_add_of_nonneg_right (norm_nonneg _)).trans (hf_s3 t ht x hx v hv v' hv')) 0
  have hDm₀_bv : HasBoundedVariationAlong
      (fun t x (_ : Unit) ↦ {fderiv ℝ (m₀ t) x}) xBar univ S T :=
    hasBoundedVariationAlong_fderiv_delayedField_xBar hST hu_mem hu_bv hδ
      (fun t ht x hx v hv v' hv' ↦
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hf_s3 t ht x hx v hv v' hv')) 0
  have hlin := tendsto_adjoint_linearization hST hu_mem hu_bv hg hf_cont hf_c1 hf_growth hf_df_bdd
    hδ hθ hf_taylor hf_s3
  have hmono : (if dir then 𝓝[>] (0 : ℝ) else 𝓝[<] 0) ≤ 𝓝[≠] 0 := by
    cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact nhdsWithin_mono 0 fun _ hx ↦ hx.ne
    · exact nhdsWithin_mono 0 fun _ hx ↦ hx.ne'
  have hlin_side := hlin.mono_left hmono
  have hmeas : Tendsto (fun h ↦ h⁻¹ * ∫ t in Icc S T, inner ℝ (p₀ t)
      (m₀ (min (max (t - h) S) T) (xBar t) - m₀ t (xBar t)))
      (if dir then 𝓝[>] 0 else 𝓝[<] 0)
      (𝓝 (- integralVecMeasure (partialVarMeasure m₀ xBar S T)
        ((Subtype.val ⁻¹' I_lim).indicator fun s ↦ p₀ s.1))) := by
    cases dir <;> simp only [I_lim, Bool.false_eq_true, ↓reduceIte]
    · refine (tendsto_inv_mul_integral_sub_partialVarMeasure_left hST m₀ xBar p₀ hxBar_cont
        hp₀_cont hδ hm₀_c1 hm₀_bv hDm₀_bv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
      refine congrArg (fun x ↦ h⁻¹ * x) (setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_)
      rw [max_eq_left (by linarith [ht.1, hh])]
    · refine (tendsto_inv_mul_integral_sub_partialVarMeasure_right hST m₀ xBar p₀ hxBar_cont
        hp₀_cont hδ hm₀_c1 hm₀_bv hDm₀_bv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      refine congrArg (fun x ↦ h⁻¹ * x) (setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_)
      rw [min_eq_left (max_le (by linarith [ht.2, hh]) hST)]
  have hsum := (hlin_side.add hmeas).congr fun h ↦ show _ + _ = h⁻¹ *
      (controlCost g f (delayedControl uBar S T h) S T x₀ - controlCost g f uBar S T x₀) by
    dsimp only [xBar, p₀, m₀]; ring
  simpa only [zero_add] using hsum

/-- Right-hand sensitivity limit at `h = 0` for `h' ↓ 0`. -/
theorem tendsto_controlCost_right_deriv_zero
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    Tendsto (fun h ↦ h⁻¹ * (controlCost g f (delayedControl uBar S T h) S T x₀ -
        controlCost g f uBar S T x₀)) (𝓝[>] 0)
      (𝓝 (- integralVecMeasure
        (partialVarMeasure (delayedField f uBar S T 0) (stateSol f uBar S T x₀) S T)
        ((Subtype.val ⁻¹' Ico S T).indicator fun s ↦
          costateSol f g uBar (stateSol f uBar S T x₀) S T s.1))) := by
  simpa only [↓reduceIte] using tendsto_controlCost_dir_zero hST hu_mem hu_bv hg hf_cont hf_c1
    hf_growth hf_df_bdd hδ hθ hf_taylor hf_s3 true

/-- Right-hand `HasDerivWithinAt` sensitivity at `h = 0` on `Ici 0`. -/
theorem hasDerivWithinAt_controlCost_Ici_zero
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    HasDerivWithinAt (fun h ↦ controlCost g f (delayedControl uBar S T h) S T x₀)
      (- integralVecMeasure
        (partialVarMeasure (delayedField f uBar S T 0) (stateSol f uBar S T x₀) S T)
        ((Subtype.val ⁻¹' Ico S T).indicator fun s ↦
          costateSol f g uBar (stateSol f uBar S T x₀) S T s.1)) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  refine (tendsto_controlCost_right_deriv_zero hST hu_mem hu_bv hg hf_cont hf_c1 hf_growth
    hf_df_bdd hδ hθ hf_taylor hf_s3).congr fun h ↦ ?_
  rw [slope_def_field, sub_zero, controlCost_delayedControl_zero, div_eq_inv_mul]

/-- Left-hand sensitivity limit at `h = 0` for `h' ↑ 0`. -/
theorem tendsto_controlCost_left_deriv_zero
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    Tendsto (fun h ↦ h⁻¹ * (controlCost g f (delayedControl uBar S T h) S T x₀ -
        controlCost g f uBar S T x₀)) (𝓝[<] 0)
      (𝓝 (- integralVecMeasure
        (partialVarMeasure (delayedField f uBar S T 0) (stateSol f uBar S T x₀) S T)
        ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦
          costateSol f g uBar (stateSol f uBar S T x₀) S T s.1))) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using tendsto_controlCost_dir_zero hST hu_mem hu_bv hg
    hf_cont hf_c1 hf_growth hf_df_bdd hδ hθ hf_taylor hf_s3 false

/-- Left-hand difference quotient limit `(J(u⁰) - J(u^{h'})) / (0 - h')` at `h = 0` for
`h' ↑ 0`. -/
theorem tendsto_controlCost_left_diff_quotient_zero
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    Tendsto (fun h' ↦ (controlCost g f (delayedControl uBar S T 0) S T x₀ -
        controlCost g f (delayedControl uBar S T h') S T x₀) / (0 - h')) (𝓝[<] 0)
      (𝓝 (- integralVecMeasure
        (partialVarMeasure (delayedField f uBar S T 0) (stateSol f uBar S T x₀) S T)
        ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦
          costateSol f g uBar (stateSol f uBar S T x₀) S T s.1))) :=
  (tendsto_controlCost_left_deriv_zero hST hu_mem hu_bv hg hf_cont hf_c1 hf_growth hf_df_bdd
    hδ hθ hf_taylor hf_s3).congr fun h' ↦ by
    rw [controlCost_delayedControl_zero, div_eq_inv_mul, zero_sub, inv_neg]; ring

/-- Left-hand `HasDerivWithinAt` sensitivity at `h = 0` on `Iic 0`. -/
theorem hasDerivWithinAt_controlCost_Iic_zero
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    HasDerivWithinAt (fun h ↦ controlCost g f (delayedControl uBar S T h) S T x₀)
      (- integralVecMeasure
        (partialVarMeasure (delayedField f uBar S T 0) (stateSol f uBar S T x₀) S T)
        ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦
          costateSol f g uBar (stateSol f uBar S T x₀) S T s.1)) (Iic 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right]
  refine (tendsto_controlCost_left_deriv_zero hST hu_mem hu_bv hg hf_cont hf_c1 hf_growth
    hf_df_bdd hδ hθ hf_taylor hf_s3).congr fun h ↦ ?_
  rw [slope_def_field, sub_zero, controlCost_delayedControl_zero, div_eq_inv_mul]

private lemma integralVecMeasure_Ico_eq_of_singleton_right {S T : ℝ}
    (hST : S ≤ T) (μ : Fin n → RadonSignedMeasure (Icc S T))
    (p : ℝ → EuclideanSpace ℝ (Fin n)) (hp : ContinuousOn p (Icc S T))
    (hp_bdd : ∃ C, ∀ t : Icc S T, ‖p t.1‖ ≤ C)
    (hT : evalVecMeasure μ {⟨T, right_mem_Icc.mpr hST⟩} = 0) :
    integralVecMeasure μ ((Subtype.val ⁻¹' Ico S T).indicator fun s ↦ p s.1) =
      integralVecMeasure μ (fun s ↦ p s.1) := by
  let B₁ : Set (Icc S T) := Subtype.val ⁻¹' Ico S T
  let B₂ : Set (Icc S T) := {⟨T, right_mem_Icc.mpr hST⟩}
  let f₁ : Icc S T → EuclideanSpace ℝ (Fin n) := B₁.indicator fun s ↦ p s.1
  let f₂ : Icc S T → EuclideanSpace ℝ (Fin n) := B₂.indicator fun _ ↦ p T
  have hp_cont : Continuous fun s : Icc S T ↦ p s.1 := continuousOn_iff_continuous_domRestrict.mp hp
  have hp_meas : ∀ k, Measurable fun s : Icc S T ↦ p s.1 k := fun k ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).comp hp_cont).measurable
  have hB₁ : MeasurableSet B₁ := measurableSet_Ico.preimage continuous_subtype_val.measurable
  have hB₂ : MeasurableSet B₂ := measurableSet_singleton _
  obtain ⟨C, hC⟩ := hp_bdd
  have hf₁_meas : ∀ k, Measurable fun s ↦ f₁ s k := fun k ↦ by
    have heq : (fun s : Icc S T ↦ f₁ s k) = B₁.indicator fun s ↦ p s.1 k := by
      ext s; by_cases hs : s ∈ B₁ <;> simp [f₁, hs]
    exact heq ▸ (hp_meas k).indicator hB₁
  have hf₂_meas : ∀ k, Measurable fun s ↦ f₂ s k := fun k ↦ by
    have heq : (fun s : Icc S T ↦ f₂ s k) = B₂.indicator fun _ ↦ p T k := by
      ext s; by_cases hs : s ∈ B₂ <;> simp [f₂, hs]
    exact heq ▸ measurable_const.indicator hB₂
  have hf₁_bdd : ∃ C₁, ∀ s, ‖f₁ s‖ ≤ C₁ := ⟨max C 0, fun s ↦ by
    by_cases hs : s ∈ B₁
    · simp only [f₁, indicator_of_mem hs]; exact (hC s).trans (le_max_left _ _)
    · simp [f₁, hs]⟩
  have hf₂_bdd : ∃ C₂, ∀ s, ‖f₂ s‖ ≤ C₂ := ⟨‖p T‖, fun s ↦ by
    by_cases hs : s ∈ B₂ <;> simp [f₂, hs]⟩
  have hadd_fn : f₁ + f₂ = fun s ↦ p s.1 := by
    ext s k; dsimp only [Pi.add_apply, f₁, f₂]
    rcases s.2.2.eq_or_lt with hT_eq | hlt
    · have hs₁ : s ∉ B₁ := fun h ↦ hT_eq.not_lt h.2
      have hs₂ : s ∈ B₂ := Subtype.ext hT_eq
      simp [hs₁, hs₂, hT_eq]
    · have hs₁ : s ∈ B₁ := ⟨s.2.1, hlt⟩
      have hs₂ : s ∉ B₂ := fun h ↦ hlt.ne (congrArg Subtype.val h)
      simp [hs₁, hs₂]
  have hadd := integralVecMeasure_add μ hf₁_meas hf₁_bdd hf₂_meas hf₂_bdd
  rw [hadd_fn] at hadd
  have hf₂_int : integralVecMeasure μ f₂ = 0 := by
    rw [integralVecMeasure_indicator_const μ hB₂ (p T), hT, inner_zero_right]
  linarith

private lemma integralVecMeasure_Ioc_eq_of_singleton_left {S T : ℝ}
    (hST : S ≤ T) (μ : Fin n → RadonSignedMeasure (Icc S T))
    (p : ℝ → EuclideanSpace ℝ (Fin n)) (hp : ContinuousOn p (Icc S T))
    (hp_bdd : ∃ C, ∀ t : Icc S T, ‖p t.1‖ ≤ C)
    (hS : evalVecMeasure μ {⟨S, left_mem_Icc.mpr hST⟩} = 0) :
    integralVecMeasure μ ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦ p s.1) =
      integralVecMeasure μ (fun s ↦ p s.1) := by
  let B₁ : Set (Icc S T) := Subtype.val ⁻¹' Ioc S T
  let B₂ : Set (Icc S T) := {⟨S, left_mem_Icc.mpr hST⟩}
  let f₁ : Icc S T → EuclideanSpace ℝ (Fin n) := B₁.indicator fun s ↦ p s.1
  let f₂ : Icc S T → EuclideanSpace ℝ (Fin n) := B₂.indicator fun _ ↦ p S
  have hp_cont : Continuous fun s : Icc S T ↦ p s.1 := continuousOn_iff_continuous_domRestrict.mp hp
  have hp_meas : ∀ k, Measurable fun s : Icc S T ↦ p s.1 k := fun k ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).comp hp_cont).measurable
  have hB₁ : MeasurableSet B₁ := measurableSet_Ioc.preimage continuous_subtype_val.measurable
  have hB₂ : MeasurableSet B₂ := measurableSet_singleton _
  obtain ⟨C, hC⟩ := hp_bdd
  have hf₁_meas : ∀ k, Measurable fun s ↦ f₁ s k := fun k ↦ by
    have heq : (fun s : Icc S T ↦ f₁ s k) = B₁.indicator fun s ↦ p s.1 k := by
      ext s; by_cases hs : s ∈ B₁ <;> simp [f₁, hs]
    exact heq ▸ (hp_meas k).indicator hB₁
  have hf₂_meas : ∀ k, Measurable fun s ↦ f₂ s k := fun k ↦ by
    have heq : (fun s : Icc S T ↦ f₂ s k) = B₂.indicator fun _ ↦ p S k := by
      ext s; by_cases hs : s ∈ B₂ <;> simp [f₂, hs]
    exact heq ▸ measurable_const.indicator hB₂
  have hf₁_bdd : ∃ C₁, ∀ s, ‖f₁ s‖ ≤ C₁ := ⟨max C 0, fun s ↦ by
    by_cases hs : s ∈ B₁
    · simp only [f₁, indicator_of_mem hs]; exact (hC s).trans (le_max_left _ _)
    · simp [f₁, hs]⟩
  have hf₂_bdd : ∃ C₂, ∀ s, ‖f₂ s‖ ≤ C₂ := ⟨‖p S‖, fun s ↦ by
    by_cases hs : s ∈ B₂ <;> simp [f₂, hs]⟩
  have hadd_fn : f₁ + f₂ = fun s ↦ p s.1 := by
    ext s k; dsimp only [Pi.add_apply, f₁, f₂]
    rcases s.2.1.eq_or_lt with hS_eq | hlt
    · have hs₁ : s ∉ B₁ := fun h ↦ hS_eq.not_lt h.1
      have hs₂ : s ∈ B₂ := Subtype.ext hS_eq.symm
      simp [hs₁, hs₂, hS_eq]
    · have hs₁ : s ∈ B₁ := ⟨hlt, s.2.2⟩
      have hs₂ : s ∉ B₂ := fun h ↦ hlt.ne' (congrArg Subtype.val h)
      simp [hs₁, hs₂]
  have hadd := integralVecMeasure_add μ hf₁_meas hf₁_bdd hf₂_meas hf₂_bdd
  rw [hadd_fn] at hadd
  have hf₂_int : integralVecMeasure μ f₂ = 0 := by
    rw [integralVecMeasure_indicator_const μ hB₂ (p S), hS, inner_zero_right]
  linarith

/-- Proposition `\ref{5.1}`(c) at `h = 0` (`\eqref{sensitivity_3}`): if `uBar` is continuous
within `[S, T]` at both endpoints `S` and `T`, then `h ↦ J(u^h)` is differentiable at `0` with
derivative `- ∫_{[S, T]} ⟪p₀(s), d_s m⁰(s, x̄(s))⟫`. -/
theorem hasDerivAt_controlCost_zero
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hu_cont_S : ContinuousWithinAt uBar (Icc S T) S)
    (hu_cont_T : ContinuousWithinAt uBar (Icc S T) T)
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    HasDerivAt (fun h ↦ controlCost g f (delayedControl uBar S T h) S T x₀)
      (- integralVecMeasure
        (partialVarMeasure (delayedField f uBar S T 0) (stateSol f uBar S T x₀) S T)
        (fun s ↦ costateSol f g uBar (stateSol f uBar S T x₀) S T s.1)) 0 := by
  have hR := hasDerivWithinAt_controlCost_Ici_zero hST hu_mem hu_bv hg hf_cont hf_c1 hf_growth
    hf_df_bdd hδ hθ hf_taylor hf_s3
  have hL := hasDerivWithinAt_controlCost_Iic_zero hST hu_mem hu_bv hg hf_cont hf_c1 hf_growth
    hf_df_bdd hδ hθ hf_taylor hf_s3
  let xBar := stateSol f uBar S T x₀
  let p₀ := costateSol f g uBar xBar S T
  let m₀ := delayedField f uBar S T 0
  let μ := partialVarMeasure m₀ xBar S T
  rcases hST.eq_or_lt with rfl | hlt
  · have hμ0 : μ = 0 := partialVarMeasure_eq_zero_of_le m₀ xBar le_rfl
    have hzero : ∀ q : Icc S S → EuclideanSpace ℝ (Fin n),
        (∃ C, ∀ s, ‖q s‖ ≤ C) → integralVecMeasure μ q = 0 := fun q ⟨C, hC⟩ ↦
      abs_nonpos_iff.mp ((abs_integralVecMeasure_le μ q hC).trans (by simp [hμ0]))
    have hR0 : (- integralVecMeasure μ
        ((Subtype.val ⁻¹' Ico S S).indicator fun s ↦ p₀ s.1)) =
        (- integralVecMeasure μ fun s ↦ p₀ s.1) := by
      rw [hzero _ ⟨‖p₀ S‖, fun s ↦ by simp⟩,
        hzero _ ⟨‖p₀ S‖, fun s ↦ by rw [le_antisymm s.2.2 s.2.1]⟩]
    have hL0 : (- integralVecMeasure μ
        ((Subtype.val ⁻¹' Ioc S S).indicator fun s ↦ p₀ s.1)) =
        (- integralVecMeasure μ fun s ↦ p₀ s.1) := by
      rw [hzero _ ⟨‖p₀ S‖, fun s ↦ by simp⟩,
        hzero _ ⟨‖p₀ S‖, fun s ↦ by rw [le_antisymm s.2.2 s.2.1]⟩]
    rw [hR0] at hR; rw [hL0] at hL
    have hU := hR.union hL
    rwa [Set.Ici_union_Iic, hasDerivWithinAt_univ] at hU
  · have hxBar_cont : ContinuousOn xBar (Icc S T) := continuousOn_stateSol f uBar S T x₀
    have hp₀_cont : ContinuousOn p₀ (Icc S T) := continuousOn_costateSol f g uBar xBar S T
    obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp₀_cont
    have hm₀_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m₀ t) (Metric.ball (xBar t) δ) := fun t _ ↦
      (contDiff_delayedField hST hu_mem hf_c1 0 t).contDiffOn
    have hm₀_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m₀ t x}) xBar univ S T :=
      hasBoundedVariationAlong_delayedField_xBar hST hu_mem hu_bv hδ
        (fun t ht x hx v hv v' hv' ↦
          (le_add_of_nonneg_right (norm_nonneg _)).trans (hf_s3 t ht x hx v hv v' hv')) 0
    have hDm₀_bv : HasBoundedVariationAlong
        (fun t x (_ : Unit) ↦ {fderiv ℝ (m₀ t) x}) xBar univ S T :=
      hasBoundedVariationAlong_fderiv_delayedField_xBar hST hu_mem hu_bv hδ
        (fun t ht x hx v hv v' hv' ↦
          (le_add_of_nonneg_left (norm_nonneg _)).trans (hf_s3 t ht x hx v hv v' hv')) 0
    let F : ℝ → EuclideanSpace ℝ (Fin n) → Unit → Set (EuclideanSpace ℝ (Fin n)) :=
      fun t x _ ↦ {m₀ t x}
    have hfin_m : cumVarDelta F xBar univ S δ T < ⊤ :=
      cumVarDelta_delayedField_xBar_lt_top hST hu_mem hu_bv le_rfl
        (fun t ht x hx v hv v' hv' ↦
          (le_add_of_nonneg_right (norm_nonneg _)).trans (hf_s3 t ht x hx v hv v' hv')) 0
    let K' : ℝ := max K 0
    have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hf_df_bdd 0 (uBar S) (hu_mem S ⟨le_rfl, hST⟩))
    have hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δ,
        ∀ x' ∈ Metric.closedBall (xBar t) δ, ∀ a ∈ (univ : Set Unit), ∀ a' ∈ (univ : Set Unit),
        F t x a ⊆ F t x' a' +
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (K' * (dist x x' + dist a a')) := by
      intro t _ x _ x' _ a _ a' _ y hy
      rw [mem_singleton_iff.mp hy]
      refine ⟨m₀ t x', mem_singleton _, m₀ t x - m₀ t x', ?_, by abel_nf⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdiff := (hf_c1 _ (delayedControl_mem hST hu_mem 0 t)).differentiable one_ne_zero
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
        (fun z _ ↦ hf_df_bdd z _ (delayedControl_mem hST hu_mem 0 t))
        convex_univ (mem_univ x') (mem_univ x)
      simpa [m₀, delayedField_apply, K', max_eq_left hK_nn, dist_eq_norm] using hmv
    have hγ_lim : Tendsto (fun r : ℝ ↦ K' * r) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.mul continuousWithinAt_id :
        Tendsto (fun r : ℝ ↦ K' * r) (𝓝[>] 0) (𝓝 (K' * 0)))
    have hjump_S : ∀ a ∈ (univ : Set Unit),
        Metric.hausdorffEDist (F S (xBar S) a) (setLimRight F T S (xBar S) a) = 0 := fun _ _ ↦ by
      refine hausdorffEDist_setLimRight_eq_zero_of_tendsto hxBar_cont hfin_m ⟨le_rfl, hlt⟩
        (half_lt_self hδ) (Metric.mem_closedBall_self (half_pos hδ).le) (mem_univ ()) ?_
      have hu_tend : Tendsto uBar (𝓝[>] S) (𝓝 (uBar S)) := hu_cont_S.tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hlt) Ioo_subset_Icc_self))
      have hf_tend : Tendsto (fun s ↦ f (xBar S) (uBar s)) (𝓝[>] S) (𝓝 (f (xBar S) (uBar S))) :=
        ((hf_cont.comp (continuous_const.prodMk continuous_id)).continuousAt).tendsto.comp hu_tend
      have hfx : Tendsto (fun s ↦ edist (f (xBar S) (uBar s)) (f (xBar S) (uBar S)))
          (𝓝[>] S) (𝓝 0) := by
        simpa only [edist_self] using
          hf_tend.edist (tendsto_const_nhds (x := f (xBar S) (uBar S)))
      have hed : Tendsto (fun s ↦ edist (m₀ s (xBar S)) (m₀ S (xBar S))) (𝓝[>] S) (𝓝 0) := by
        refine hfx.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
        dsimp only [m₀]
        rw [delayedField_apply, delayedField_apply,
          delayedControl_zero_of_mem uBar ⟨le_rfl, hST⟩,
          delayedControl_zero_of_mem uBar (Ioo_subset_Icc_self hs)]
      simpa only [F, Metric.hausdorffEDist_singleton] using hed
    have hjump_T : ∀ a ∈ (univ : Set Unit),
        Metric.hausdorffEDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a) = 0 := fun _ _ ↦ by
      refine hausdorffEDist_setLimLeft_eq_zero_of_tendsto hxBar_cont hfin_m ⟨hlt, le_rfl⟩
        (half_lt_self hδ) (Metric.mem_closedBall_self (half_pos hδ).le) (mem_univ ()) ?_
      have hu_tend : Tendsto uBar (𝓝[<] T) (𝓝 (uBar T)) := hu_cont_T.tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hlt) Ioo_subset_Icc_self))
      have hf_tend : Tendsto (fun s ↦ f (xBar T) (uBar s)) (𝓝[<] T) (𝓝 (f (xBar T) (uBar T))) :=
        ((hf_cont.comp (continuous_const.prodMk continuous_id)).continuousAt).tendsto.comp hu_tend
      have hfx : Tendsto (fun s ↦ edist (f (xBar T) (uBar s)) (f (xBar T) (uBar T)))
          (𝓝[<] T) (𝓝 0) := by
        simpa only [edist_self] using
          hf_tend.edist (tendsto_const_nhds (x := f (xBar T) (uBar T)))
      have hed : Tendsto (fun s ↦ edist (m₀ s (xBar T)) (m₀ T (xBar T))) (𝓝[<] T) (𝓝 0) := by
        refine hfx.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
        dsimp only [m₀]
        rw [delayedField_apply, delayedField_apply,
          delayedControl_zero_of_mem uBar ⟨hST, le_rfl⟩,
          delayedControl_zero_of_mem uBar (Ioo_subset_Icc_self hs)]
      simpa only [F, Metric.hausdorffEDist_singleton] using hed
    have hS0 : evalVecMeasure μ {⟨S, left_mem_Icc.mpr hST⟩} = 0 :=
      partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsGT_left m₀ xBar hxBar_cont hδ hm₀_c1
        hm₀_bv hDm₀_bv hST
        (tendsto_cumVar_nhdsGT_left_of_jump_zero isCompact_univ hxBar_cont hlt hδ
          hfin_m hcont hγ_lim hjump_S)
    have hT0 : evalVecMeasure μ {⟨T, right_mem_Icc.mpr hST⟩} = 0 :=
      partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsLT_right m₀ xBar hxBar_cont hδ hm₀_c1
        hm₀_bv hDm₀_bv hST
        (tendsto_cumVar_nhdsLT_right_of_jump_zero isCompact_univ hxBar_cont hlt hδ
          hfin_m hcont hγ_lim hjump_T)
    have hRI := integralVecMeasure_Ico_eq_of_singleton_right hST μ p₀ hp₀_cont
      ⟨Cp, fun s ↦ hCp s.1 s.2⟩ hT0
    have hLI := integralVecMeasure_Ioc_eq_of_singleton_left hST μ p₀ hp₀_cont
      ⟨Cp, fun s ↦ hCp s.1 s.2⟩ hS0
    change HasDerivWithinAt (fun h ↦ controlCost g f (delayedControl uBar S T h) S T x₀)
      (- integralVecMeasure μ ((Subtype.val ⁻¹' Ico S T).indicator fun s ↦ p₀ s.1)) (Ici 0) 0
      at hR
    change HasDerivWithinAt (fun h ↦ controlCost g f (delayedControl uBar S T h) S T x₀)
      (- integralVecMeasure μ ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦ p₀ s.1)) (Iic 0) 0
      at hL
    rw [hRI] at hR; rw [hLI] at hL
    have hU := hR.union hL
    rwa [Set.Ici_union_Iic, hasDerivWithinAt_univ] at hU

end SensitivityAtZero

end Papers.arxiv_1411_0155

end
