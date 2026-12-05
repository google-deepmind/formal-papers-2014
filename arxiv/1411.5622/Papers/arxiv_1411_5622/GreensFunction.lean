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

public import Papers.arxiv_1411_5622.ConformableCalculus
public import Papers.arxiv_1411_5622.GreenBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm-Liouville Conformable Fractional Green's Function and Boundary Value Problem

This module formalizes the linear conformable fractional Sturm-Liouville boundary value problem,
its Green's integral operator, the smooth split integral representation on `[0, 1]`, and the
conjugate and right-focal specializations from Section 2 of Douglas R. Anderson and Richard I.
Avery, *Fractional-order boundary value problem with Sturm-Liouville boundary conditions*
(`arXiv:1411.5622v1`), under standard Lean axioms.

## Main declarations

* `IsSturmLiouvilleBVPSolution`, `IsConjugateBVPSolution`, `IsRightFocalBVPSolution`:
  solution predicates for `-D^β D^α x(t) = h(t)` on `[0, 1]` subject to Sturm-Liouville,
  conjugate (`x(0) = x(1) = 0`), and right-focal (`x(0) = D^α x(1) = 0`) boundary conditions,
  explicitly requiring continuity on `[0, 1]`, first- and second-order conformable
  differentiability on `(0, 1]`, and existence of the `0⁺` right-hand limits defining
  `D^α x(0)` and `D^β D^α x(0)`.
* `greensIntegralOp`, `greensIntegralOp_eq_split`, `continuousOn_greensIntegralOp`:
  the Green's integral operator $\int_0^1 G(t, s) h(s)\,d_\beta s$, its split representation
  on $[0, 1]$, and continuity on $[0, 1]$.
* `greensSplitAnsatz`, `greensSplitAnsatz_eq_greensIntegralOp`, `hasDerivAt_greensSplitAnsatz`,
  `conformableDifferentiableAt_greensSplitAnsatz`,
  `tendsto_conformableDeriv_greensSplitAnsatz_nhdsGT_zero`,
  `hasDerivAt_paperConformableDeriv_greensSplitAnsatz`,
  `conformableDifferentiableAt_paperConformableDeriv_greensSplitAnsatz`,
  `tendsto_conformableDeriv_second_greensSplitAnsatz_nhdsGT_zero`,
  `paperConformableDeriv_greensSplitAnsatz`, `paperConformableDeriv_second_greensSplitAnsatz`,
  `greensSplitAnsatz_solves_bvp`, `greensSplitAnsatz_zero_solves_hom_bvp`:
  the globally differentiated split integral ansatz agreeing with `greensIntegralOp` on $[0, 1]$,
  its ordinary and conformable differentiability and $0^+$ right-hand limits, its first and second
  conformable derivatives across $[0, 1]$, and verification that it solves the inhomogeneous and
  homogeneous Sturm-Liouville boundary value problems.
* `conjugateGreensSplitAnsatz`, `conjugateGreensSplitAnsatz_solves_bvp`,
  `conjugateGreensSplitAnsatz_zero_solves_hom_bvp`, `rightFocalGreensSplitAnsatz`,
  `rightFocalGreensSplitAnsatz_solves_bvp`, `rightFocalGreensSplitAnsatz_zero_solves_hom_bvp`:
  specializations to conjugate and right-focal boundary conditions.

## Source correspondence

* `main.tex` (`arXiv:1411.5622v1`, Section 2, lines 116--204):
  * Eqs. (2.1)--(2.2) (`\label{2eigeneqn}`, `\label{2eigenbc}`): `IsSturmLiouvilleBVPSolution`.
  * Theorem 2.1, Eq. (2.3) (`\label{gf2}`): `greensIntegralOp`, `greensIntegralOp_eq_split`,
    `greensSplitAnsatz`, `greensSplitAnsatz_eq_greensIntegralOp`, `greensSplitAnsatz_solves_bvp`,
    `greensSplitAnsatz_zero_solves_hom_bvp`.
  * Corollary 2.1, Eqs. (2.4)--(2.5) (`\label{gfconj}`, `\label{gfrtfoc}`):
    `IsConjugateBVPSolution`, `IsRightFocalBVPSolution`, `conjugateGreensSplitAnsatz`,
    `conjugateGreensSplitAnsatz_solves_bvp`, `conjugateGreensSplitAnsatz_zero_solves_hom_bvp`,
    `rightFocalGreensSplitAnsatz`, `rightFocalGreensSplitAnsatz_solves_bvp`,
    `rightFocalGreensSplitAnsatz_zero_solves_hom_bvp`.
-/

public section

namespace Papers.arxiv_1411_5622

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Boundary Value Problem Solution Predicates -/

/-- A function `x : ℝ → ℝ` is a solution to the conformable fractional Sturm-Liouville boundary
value problem `-D^β D^α x(t) = h(t)` on `[0, 1]` with boundary conditions
`γ x(0) - δ D^α x(0) = 0 = η x(1) + ζ D^α x(1)`. Requires continuity on `[0, 1]`, genuine
`α`- and `β`-conformable differentiability of `x` and `D^α x` on `(0, 1]`, and existence of the
`0⁺` right-hand limits defining `D^α x(0)` and `D^β D^α x(0)`. -/
def IsSturmLiouvilleBVPSolution (α β γ δ η ζ : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc (0 : ℝ) 1) ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt α x t) ∧
  (∃ L₁ : ℝ, Tendsto (conformableDeriv α x) (𝓝[>] (0 : ℝ)) (𝓝 L₁)) ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt β (paperConformableDeriv α x) t) ∧
  (∃ L₂ : ℝ, Tendsto (conformableDeriv β (paperConformableDeriv α x)) (𝓝[>] (0 : ℝ)) (𝓝 L₂)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, -paperConformableDeriv β (paperConformableDeriv α x) t = h t) ∧
  γ * x 0 - δ * paperConformableDeriv α x 0 = 0 ∧
  η * x 1 + ζ * paperConformableDeriv α x 1 = 0

/-- Definitional characterization of `IsSturmLiouvilleBVPSolution`. -/
theorem isSturmLiouvilleBVPSolution_def (α β γ δ η ζ : ℝ) (h x : ℝ → ℝ) :
    IsSturmLiouvilleBVPSolution α β γ δ η ζ h x ↔
      ContinuousOn x (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt α x t) ∧
      (∃ L₁ : ℝ, Tendsto (conformableDeriv α x) (𝓝[>] (0 : ℝ)) (𝓝 L₁)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt β (paperConformableDeriv α x) t) ∧
      (∃ L₂ : ℝ, Tendsto (conformableDeriv β (paperConformableDeriv α x)) (𝓝[>] (0 : ℝ)) (𝓝 L₂)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -paperConformableDeriv β (paperConformableDeriv α x) t = h t) ∧
      γ * x 0 - δ * paperConformableDeriv α x 0 = 0 ∧
      η * x 1 + ζ * paperConformableDeriv α x 1 = 0 :=
  Iff.rfl

/-- Simp and grind characterization of `IsSturmLiouvilleBVPSolution`. -/
@[simp, grind =]
theorem isSturmLiouvilleBVPSolution_iff {α β γ δ η ζ : ℝ} {h x : ℝ → ℝ} :
    IsSturmLiouvilleBVPSolution α β γ δ η ζ h x ↔
      ContinuousOn x (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt α x t) ∧
      (∃ L₁ : ℝ, Tendsto (conformableDeriv α x) (𝓝[>] (0 : ℝ)) (𝓝 L₁)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt β (paperConformableDeriv α x) t) ∧
      (∃ L₂ : ℝ, Tendsto (conformableDeriv β (paperConformableDeriv α x)) (𝓝[>] (0 : ℝ)) (𝓝 L₂)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -paperConformableDeriv β (paperConformableDeriv α x) t = h t) ∧
      γ * x 0 - δ * paperConformableDeriv α x 0 = 0 ∧
      η * x 1 + ζ * paperConformableDeriv α x 1 = 0 :=
  Iff.rfl

/-- A function `x : ℝ → ℝ` is a solution to `-D^β D^α x(t) = h(t)` on `[0, 1]` subject to the
conjugate boundary conditions `x(0) = x(1) = 0`, with genuine conformable differentiability on
`(0, 1]` and `0⁺` right-hand limits for `D^α x` and `D^β D^α x`. -/
def IsConjugateBVPSolution (α β : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc (0 : ℝ) 1) ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt α x t) ∧
  (∃ L₁ : ℝ, Tendsto (conformableDeriv α x) (𝓝[>] (0 : ℝ)) (𝓝 L₁)) ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt β (paperConformableDeriv α x) t) ∧
  (∃ L₂ : ℝ, Tendsto (conformableDeriv β (paperConformableDeriv α x)) (𝓝[>] (0 : ℝ)) (𝓝 L₂)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, -paperConformableDeriv β (paperConformableDeriv α x) t = h t) ∧
  x 0 = 0 ∧ x 1 = 0

/-- Definitional characterization of `IsConjugateBVPSolution`. -/
theorem isConjugateBVPSolution_def (α β : ℝ) (h x : ℝ → ℝ) :
    IsConjugateBVPSolution α β h x ↔
      ContinuousOn x (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt α x t) ∧
      (∃ L₁ : ℝ, Tendsto (conformableDeriv α x) (𝓝[>] (0 : ℝ)) (𝓝 L₁)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt β (paperConformableDeriv α x) t) ∧
      (∃ L₂ : ℝ, Tendsto (conformableDeriv β (paperConformableDeriv α x)) (𝓝[>] (0 : ℝ)) (𝓝 L₂)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -paperConformableDeriv β (paperConformableDeriv α x) t = h t) ∧
      x 0 = 0 ∧ x 1 = 0 :=
  Iff.rfl

/-- Simp and grind characterization of `IsConjugateBVPSolution`. -/
@[simp, grind =]
theorem isConjugateBVPSolution_iff {α β : ℝ} {h x : ℝ → ℝ} :
    IsConjugateBVPSolution α β h x ↔
      ContinuousOn x (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt α x t) ∧
      (∃ L₁ : ℝ, Tendsto (conformableDeriv α x) (𝓝[>] (0 : ℝ)) (𝓝 L₁)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt β (paperConformableDeriv α x) t) ∧
      (∃ L₂ : ℝ, Tendsto (conformableDeriv β (paperConformableDeriv α x)) (𝓝[>] (0 : ℝ)) (𝓝 L₂)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -paperConformableDeriv β (paperConformableDeriv α x) t = h t) ∧
      x 0 = 0 ∧ x 1 = 0 :=
  Iff.rfl

/-- Equivalence between `IsConjugateBVPSolution` and `IsSturmLiouvilleBVPSolution` with
parameters `γ = 1, δ = 0, η = 1, ζ = 0`. -/
theorem isConjugateBVPSolution_iff_sturmLiouville {α β : ℝ} {h x : ℝ → ℝ} :
    IsConjugateBVPSolution α β h x ↔ IsSturmLiouvilleBVPSolution α β 1 0 1 0 h x := by
  simp only [isConjugateBVPSolution_iff, isSturmLiouvilleBVPSolution_iff,
    one_mul, zero_mul, sub_zero, add_zero]

/-- A function `x : ℝ → ℝ` is a solution to `-D^β D^α x(t) = h(t)` on `[0, 1]` subject to the
right-focal boundary conditions `x(0) = D^α x(1) = 0`, with genuine conformable differentiability
on `(0, 1]` and `0⁺` right-hand limits for `D^α x` and `D^β D^α x`. -/
def IsRightFocalBVPSolution (α β : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc (0 : ℝ) 1) ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt α x t) ∧
  (∃ L₁ : ℝ, Tendsto (conformableDeriv α x) (𝓝[>] (0 : ℝ)) (𝓝 L₁)) ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt β (paperConformableDeriv α x) t) ∧
  (∃ L₂ : ℝ, Tendsto (conformableDeriv β (paperConformableDeriv α x)) (𝓝[>] (0 : ℝ)) (𝓝 L₂)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, -paperConformableDeriv β (paperConformableDeriv α x) t = h t) ∧
  x 0 = 0 ∧ paperConformableDeriv α x 1 = 0

/-- Definitional characterization of `IsRightFocalBVPSolution`. -/
theorem isRightFocalBVPSolution_def (α β : ℝ) (h x : ℝ → ℝ) :
    IsRightFocalBVPSolution α β h x ↔
      ContinuousOn x (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt α x t) ∧
      (∃ L₁ : ℝ, Tendsto (conformableDeriv α x) (𝓝[>] (0 : ℝ)) (𝓝 L₁)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt β (paperConformableDeriv α x) t) ∧
      (∃ L₂ : ℝ, Tendsto (conformableDeriv β (paperConformableDeriv α x)) (𝓝[>] (0 : ℝ)) (𝓝 L₂)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -paperConformableDeriv β (paperConformableDeriv α x) t = h t) ∧
      x 0 = 0 ∧ paperConformableDeriv α x 1 = 0 :=
  Iff.rfl

/-- Simp and grind characterization of `IsRightFocalBVPSolution`. -/
@[simp, grind =]
theorem isRightFocalBVPSolution_iff {α β : ℝ} {h x : ℝ → ℝ} :
    IsRightFocalBVPSolution α β h x ↔
      ContinuousOn x (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt α x t) ∧
      (∃ L₁ : ℝ, Tendsto (conformableDeriv α x) (𝓝[>] (0 : ℝ)) (𝓝 L₁)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ConformableDifferentiableAt β (paperConformableDeriv α x) t) ∧
      (∃ L₂ : ℝ, Tendsto (conformableDeriv β (paperConformableDeriv α x)) (𝓝[>] (0 : ℝ)) (𝓝 L₂)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -paperConformableDeriv β (paperConformableDeriv α x) t = h t) ∧
      x 0 = 0 ∧ paperConformableDeriv α x 1 = 0 :=
  Iff.rfl

/-- Equivalence between `IsRightFocalBVPSolution` and `IsSturmLiouvilleBVPSolution` with
parameters `γ = 1, δ = 0, η = 0, ζ = 1`. -/
theorem isRightFocalBVPSolution_iff_sturmLiouville {α β : ℝ} {h x : ℝ → ℝ} :
    IsRightFocalBVPSolution α β h x ↔ IsSturmLiouvilleBVPSolution α β 1 0 0 1 h x := by
  simp only [isRightFocalBVPSolution_iff, isSturmLiouvilleBVPSolution_iff,
    one_mul, zero_mul, sub_zero, zero_add]

/-! ### 2. Green's Integral Operator and Split Representation -/

/-- The Green's integral operator `t ↦ ∫_0^1 G(t, s) h(s) d_β s` associated with the
Sturm-Liouville Green's kernel `greensKernel`. -/
@[expose] noncomputable def greensIntegralOp (α β γ δ η ζ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  betaIntegral β (fun s ↦ greensKernel α γ δ η ζ t s * h s) 0 1

/-- Definitional formula for `greensIntegralOp`. -/
theorem greensIntegralOp_def :
    greensIntegralOp = fun α β γ δ η ζ h t ↦
      betaIntegral β (fun s ↦ greensKernel α γ δ η ζ t s * h s) 0 1 :=
  rfl

/-- Pointwise evaluation formula for `greensIntegralOp`. -/
@[simp, grind =]
theorem greensIntegralOp_apply (α β γ δ η ζ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    greensIntegralOp α β γ δ η ζ h t =
      betaIntegral β (fun s ↦ greensKernel α γ δ η ζ t s * h s) 0 1 :=
  rfl

private lemma continuousOn_leftWeightMul {α γ δ : ℝ} (hα : 0 < α)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s : ℝ ↦ (δ + (γ / α) * s ^ α) * h s) (Icc (0 : ℝ) 1) := by
  have hrpow : Continuous (fun s : ℝ ↦ s ^ α) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  exact (continuousOn_const.add (continuousOn_const.mul hrpow.continuousOn)).mul hh

private lemma continuousOn_rightWeightMul {α η ζ : ℝ} (hα : 0 < α)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s : ℝ ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) (Icc (0 : ℝ) 1) := by
  have hrpow : Continuous (fun s : ℝ ↦ s ^ α) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  exact (continuousOn_const.add
    (continuousOn_const.mul (continuousOn_const.sub hrpow.continuousOn))).mul hh

/-- Split integral representation of `greensIntegralOp` for `t ∈ [0, 1]`. -/
theorem greensIntegralOp_eq_split {α β γ δ η ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    greensIntegralOp α β γ δ η ζ h t =
      (1 / slDenom α γ δ η ζ) * (ζ + (η / α) * (1 - t ^ α)) *
        betaIntegral β (fun s ↦ (δ + (γ / α) * s ^ α) * h s) 0 t +
      (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
        betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) t 1 := by
  have ht' : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hker_cont : Continuous (fun s : ℝ ↦ greensKernel α γ δ η ζ t s) :=
    (continuous_greensKernel hα γ δ η ζ).comp (continuous_const.prodMk continuous_id)
  have hint_ker : BetaIntegrable β (fun s ↦ greensKernel α γ δ η ζ t s * h s) 0 1 :=
    betaIntegrable_of_continuousOn_Icc hβ zero_le_one (hker_cont.continuousOn.mul hh)
  have hsplit :
      greensIntegralOp α β γ δ η ζ h t =
        betaIntegral β (fun s ↦ greensKernel α γ δ η ζ t s * h s) 0 t +
        betaIntegral β (fun s ↦ greensKernel α γ δ η ζ t s * h s) t 1 := by
    rw [greensIntegralOp_apply]
    exact (betaIntegral_add_adjacent_intervals
      (hint_ker.mono_set (uIcc_subset_uIcc_left ht'))
      (hint_ker.mono_set (uIcc_subset_uIcc_right ht'))).symm
  have hleft :
      betaIntegral β (fun s ↦ greensKernel α γ δ η ζ t s * h s) 0 t =
        (1 / slDenom α γ δ η ζ) * (ζ + (η / α) * (1 - t ^ α)) *
          betaIntegral β (fun s ↦ (δ + (γ / α) * s ^ α) * h s) 0 t := by
    rw [← betaIntegral_const_mul, betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    rw [greensKernel_of_le hs.2]
    ring
  have hright :
      betaIntegral β (fun s ↦ greensKernel α γ δ η ζ t s * h s) t 1 =
        (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
          betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) t 1 := by
    rw [← betaIntegral_const_mul, betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2] at hs
    rw [greensKernel_of_ge hs.1.le]
    ring
  rw [hsplit, hleft, hright]

/-- Continuity of `greensIntegralOp α β γ δ η ζ h` on `[0, 1]`. -/
theorem continuousOn_greensIntegralOp {α β γ δ η ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ContinuousOn (greensIntegralOp α β γ δ η ζ h) (Icc (0 : ℝ) 1) := by
  have hrpow : Continuous (fun t : ℝ ↦ t ^ α) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  have hc1 : ContinuousOn (fun t : ℝ ↦
      (1 / slDenom α γ δ η ζ) * (ζ + (η / α) * (1 - t ^ α)) *
        betaIntegral β (fun s ↦ (δ + (γ / α) * s ^ α) * h s) 0 t) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.sub hrpow.continuousOn)))).mul
      (continuousOn_betaIntegral_left hβ (continuousOn_leftWeightMul hα hh))
  have hc2 : ContinuousOn (fun t : ℝ ↦
      (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
        betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) t 1) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul hrpow.continuousOn))).mul
      (continuousOn_betaIntegral_right hβ (continuousOn_rightWeightMul hα hh))
  exact (hc1.add hc2).congr fun _ ht ↦ greensIntegralOp_eq_split hα hβ hh ht

/-! ### 3. Globally Differentiated Split Integral Ansatz and Derivatives -/

private noncomputable def extendUnit (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  h (projIcc (0 : ℝ) 1 zero_le_one s)

private lemma continuous_extendUnit {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    Continuous (extendUnit h) :=
  hh.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
    (projIcc (0 : ℝ) 1 zero_le_one s).2

private lemma extendUnit_of_mem {h : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    extendUnit h s = h s := by
  simp [extendUnit, projIcc_of_mem zero_le_one hs]

private noncomputable def leftSplitIntegrand (α γ δ : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (δ + (γ / α) * s ^ α) * extendUnit h s

private noncomputable def rightSplitIntegrand (α η ζ : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (ζ + (η / α) * (1 - s ^ α)) * extendUnit h s

private lemma continuous_leftSplitIntegrand {α γ δ : ℝ} (hα : 0 < α)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    Continuous (leftSplitIntegrand α γ δ h) := by
  have hrpow : Continuous (fun s : ℝ ↦ s ^ α) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  exact (continuous_const.add (continuous_const.mul hrpow)).mul (continuous_extendUnit hh)

private lemma continuous_rightSplitIntegrand {α η ζ : ℝ} (hα : 0 < α)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    Continuous (rightSplitIntegrand α η ζ h) := by
  have hrpow : Continuous (fun s : ℝ ↦ s ^ α) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  exact (continuous_const.add
    (continuous_const.mul (continuous_const.sub hrpow))).mul (continuous_extendUnit hh)

private lemma hasDerivAt_betaIntegral_left_pos {β : ℝ} {F : ℝ → ℝ}
    (hβ : 0 < β) (hF : Continuous F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ betaIntegral β F 0 τ) (F t * t ^ (β - 1)) t := by
  have hintR : BetaIntegrable β F 0 (t + 1) :=
    betaIntegrable_of_continuousOn_Icc hβ (by linarith) hF.continuousOn
  have hint : IntervalIntegrable (fun s ↦ F s * s ^ (β - 1)) volume 0 t := by
    refine hintR.mono_set ?_
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1), uIcc_of_le ht.le]
    exact Icc_subset_Icc_right (by linarith)
  have hcont_on : ∀ s ∈ Ioo (0 : ℝ) (t + 1), ContinuousAt (fun u ↦ F u * u ^ (β - 1)) s :=
    fun s hs ↦ hF.continuousAt.mul
      (Real.continuousAt_rpow_const s (β - 1) (Or.inl hs.1.ne'))
  exact intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcont_on t ⟨ht, by linarith⟩)
    (hcont_on t ⟨ht, by linarith⟩)

private lemma hasDerivAt_betaIntegral_right_pos {β : ℝ} {F : ℝ → ℝ}
    (hβ : 0 < β) (hF : Continuous F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ betaIntegral β F τ 1) (-(F t * t ^ (β - 1))) t := by
  have hR : (0 : ℝ) ≤ t + 1 := by linarith
  have hintR : BetaIntegrable β F 0 (t + 1) :=
    betaIntegrable_of_continuousOn_Icc hβ hR hF.continuousOn
  have hd : HasDerivAt (fun τ : ℝ ↦ betaIntegral β F 0 1 - betaIntegral β F 0 τ)
      (-(F t * t ^ (β - 1))) t := by
    convert (hasDerivAt_const t (betaIntegral β F 0 1)).sub
      (hasDerivAt_betaIntegral_left_pos hβ hF ht) using 1
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht (by linarith : t < t + 1)] with τ hτ
  have hτ_u : τ ∈ uIcc (0 : ℝ) (t + 1) := by rwa [uIcc_of_le hR]
  have h1_u : (1 : ℝ) ∈ uIcc (0 : ℝ) (t + 1) := by
    rw [uIcc_of_le hR]
    exact ⟨zero_le_one, by linarith⟩
  have h0τ : BetaIntegrable β F 0 τ := hintR.mono_set (uIcc_subset_uIcc left_mem_uIcc hτ_u)
  have hτ1 : BetaIntegrable β F τ 1 := hintR.mono_set (uIcc_subset_uIcc hτ_u h1_u)
  linarith [betaIntegral_add_adjacent_intervals h0τ hτ1]

/-- The split integral ansatz obtained by extending `h` continuously outside `[0, 1]` via
`Set.projIcc 0 1 zero_le_one`. It agrees pointwise with `greensIntegralOp α β γ δ η ζ h` on
`[0, 1]` while remaining two-sided differentiable at every `t > 0`, including `t = 1`. -/
@[expose] noncomputable def greensSplitAnsatz (α β γ δ η ζ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / slDenom α γ δ η ζ) * (ζ + (η / α) * (1 - t ^ α)) *
    betaIntegral β (fun s ↦ (δ + (γ / α) * s ^ α) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 t +
  (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
    betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) t 1

/-- Definitional formula for `greensSplitAnsatz`. -/
theorem greensSplitAnsatz_def :
    greensSplitAnsatz = fun α β γ δ η ζ h t ↦
      (1 / slDenom α γ δ η ζ) * (ζ + (η / α) * (1 - t ^ α)) *
        betaIntegral β
          (fun s ↦ (δ + (γ / α) * s ^ α) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 t +
      (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
        betaIntegral β
          (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) t 1 :=
  rfl

/-- Pointwise evaluation formula for `greensSplitAnsatz`. -/
@[simp, grind =]
theorem greensSplitAnsatz_apply (α β γ δ η ζ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    greensSplitAnsatz α β γ δ η ζ h t =
      (1 / slDenom α γ δ η ζ) * (ζ + (η / α) * (1 - t ^ α)) *
        betaIntegral β
          (fun s ↦ (δ + (γ / α) * s ^ α) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 t +
      (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
        betaIntegral β
          (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) t 1 :=
  rfl

/-- Pointwise agreement between `greensSplitAnsatz` and `greensIntegralOp` on `[0, 1]`. -/
theorem greensSplitAnsatz_eq_greensIntegralOp {α β γ δ η ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    greensSplitAnsatz α β γ δ η ζ h t = greensIntegralOp α β γ δ η ζ h t := by
  rw [greensIntegralOp_eq_split hα hβ hh ht, greensSplitAnsatz_apply]
  have h1 :
      betaIntegral β
          (fun s ↦ (δ + (γ / α) * s ^ α) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 t =
        betaIntegral β (fun s ↦ (δ + (γ / α) * s ^ α) * h s) 0 t := by
    rw [betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    rw [projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.trans ht.2⟩]
  have h2 :
      betaIntegral β
          (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) t 1 =
        betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) t 1 := by
    rw [betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2] at hs
    rw [projIcc_of_mem zero_le_one ⟨ht.1.trans hs.1.le, hs.2⟩]
  rw [h1, h2]

/-- Continuity of `greensSplitAnsatz α β γ δ η ζ h` on `[0, 1]`. -/
theorem continuousOn_greensSplitAnsatz {α β γ δ η ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ContinuousOn (greensSplitAnsatz α β γ δ η ζ h) (Icc (0 : ℝ) 1) :=
  (continuousOn_greensIntegralOp hα hβ hh).congr fun _ ht ↦
    greensSplitAnsatz_eq_greensIntegralOp hα hβ hh ht

/-- Value of `greensSplitAnsatz` at `t = 0`. -/
theorem greensSplitAnsatz_zero {α β γ δ η ζ : ℝ} (hα : 0 < α) (h : ℝ → ℝ) :
    greensSplitAnsatz α β γ δ η ζ h 0 =
      (δ / slDenom α γ δ η ζ) *
        betaIntegral β
          (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 1 := by
  rw [greensSplitAnsatz_apply, betaIntegral_self, Real.zero_rpow hα.ne']
  ring

/-- Value of `greensSplitAnsatz` at `t = 1`. -/
theorem greensSplitAnsatz_one (α β γ δ η ζ : ℝ) (h : ℝ → ℝ) :
    greensSplitAnsatz α β γ δ η ζ h 1 =
      (ζ / slDenom α γ δ η ζ) *
        betaIntegral β
          (fun s ↦ (δ + (γ / α) * s ^ α) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 1 := by
  rw [greensSplitAnsatz_apply, betaIntegral_self, Real.one_rpow]
  ring

/-- Ordinary two-sided derivative of `greensSplitAnsatz α β γ δ η ζ h` for all `0 < t`. -/
theorem hasDerivAt_greensSplitAnsatz {α β γ δ η ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (greensSplitAnsatz α β γ δ η ζ h)
      ((-(η / slDenom α γ δ η ζ) *
          betaIntegral β
            (fun s ↦ (δ + (γ / α) * s ^ α) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 t +
        (γ / slDenom α γ δ η ζ) *
          betaIntegral β
            (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) t 1) *
        t ^ (α - 1)) t := by
  let d := slDenom α γ δ η ζ
  let A := leftSplitIntegrand α γ δ h
  let B := rightSplitIntegrand α η ζ h
  let IA : ℝ → ℝ := fun τ ↦ betaIntegral β A 0 τ
  let IB : ℝ → ℝ := fun τ ↦ betaIntegral β B τ 1
  let c1 : ℝ → ℝ := fun τ ↦ (1 / d) * (ζ + (η / α) * (1 - τ ^ α))
  let c2 : ℝ → ℝ := fun τ ↦ (1 / d) * (δ + (γ / α) * τ ^ α)
  have hrpow : HasDerivAt (fun τ : ℝ ↦ τ ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hc1 : HasDerivAt c1 (-(η / d) * t ^ (α - 1)) t := by
    have hd1 : HasDerivAt c1 ((1 / d) * ((η / α) * (0 - α * t ^ (α - 1)))) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub hrpow).const_mul (η / α)
        |>.const_add ζ |>.const_mul (1 / d))
    convert hd1 using 1
    field_simp [hα.ne']
    ring
  have hc2 : HasDerivAt c2 ((γ / d) * t ^ (α - 1)) t := by
    have hd2 : HasDerivAt c2 ((1 / d) * ((γ / α) * (α * t ^ (α - 1)))) t :=
      ((hrpow.const_mul (γ / α)).const_add δ |>.const_mul (1 / d))
    convert hd2 using 1
    field_simp [hα.ne']
  have hIA : HasDerivAt IA (A t * t ^ (β - 1)) t :=
    hasDerivAt_betaIntegral_left_pos hβ (continuous_leftSplitIntegrand hα hh) ht
  have hIB : HasDerivAt IB (-(B t * t ^ (β - 1))) t :=
    hasDerivAt_betaIntegral_right_pos hβ (continuous_rightSplitIntegrand hα hh) ht
  have hsum : HasDerivAt (fun τ ↦ c1 τ * IA τ + c2 τ * IB τ)
      ((-(η / d) * t ^ (α - 1)) * IA t + c1 t * (A t * t ^ (β - 1)) +
        (((γ / d) * t ^ (α - 1)) * IB t + c2 t * -(B t * t ^ (β - 1)))) t :=
    (hc1.mul hIA).add (hc2.mul hIB)
  have hcancel : c1 t * (A t * t ^ (β - 1)) + c2 t * -(B t * t ^ (β - 1)) = 0 := by
    dsimp [c1, c2, A, B, leftSplitIntegrand, rightSplitIntegrand]
    ring
  have hval :
      (-(η / d) * t ^ (α - 1)) * IA t + c1 t * (A t * t ^ (β - 1)) +
        (((γ / d) * t ^ (α - 1)) * IB t + c2 t * -(B t * t ^ (β - 1))) =
      (-(η / d) * IA t + (γ / d) * IB t) * t ^ (α - 1) := by
    linear_combination hcancel
  rw [hval] at hsum
  exact hsum

/-- For all `0 < t`, `greensSplitAnsatz α β γ δ η ζ h` is `α`-conformably differentiable at `t`. -/
theorem conformableDifferentiableAt_greensSplitAnsatz {α β γ δ η ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : 0 < t) :
    ConformableDifferentiableAt α (greensSplitAnsatz α β γ δ η ζ h) t :=
  ((hasDerivAt_greensSplitAnsatz hα hβ hh ht).hasConformableDerivAt_real
    α ht).conformableDifferentiableAt

/-- First conformable derivative of `greensSplitAnsatz α β γ δ η ζ h` for all `0 < t`. -/
theorem paperConformableDeriv_greensSplitAnsatz {α β γ δ η ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : 0 < t) :
    paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h) t =
      -(η / slDenom α γ δ η ζ) *
        betaIntegral β
          (fun s ↦ (δ + (γ / α) * s ^ α) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 t +
      (γ / slDenom α γ δ η ζ) *
        betaIntegral β
          (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) t 1 := by
  rw [paperConformableDeriv_eq_mul_deriv ht,
    (hasDerivAt_greensSplitAnsatz hα hβ hh ht).deriv]
  have hpow : t ^ (1 - α) * t ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ht, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
  calc
    t ^ (1 - α) *
        ((-(η / slDenom α γ δ η ζ) * betaIntegral β (leftSplitIntegrand α γ δ h) 0 t +
          (γ / slDenom α γ δ η ζ) * betaIntegral β (rightSplitIntegrand α η ζ h) t 1) *
          t ^ (α - 1))
      = (-(η / slDenom α γ δ η ζ) * betaIntegral β (leftSplitIntegrand α γ δ h) 0 t +
          (γ / slDenom α γ δ η ζ) * betaIntegral β (rightSplitIntegrand α η ζ h) t 1) *
          (t ^ (1 - α) * t ^ (α - 1)) := by ring
    _ = -(η / slDenom α γ δ η ζ) * betaIntegral β (leftSplitIntegrand α γ δ h) 0 t +
          (γ / slDenom α γ δ η ζ) * betaIntegral β (rightSplitIntegrand α η ζ h) t 1 := by
        rw [hpow, mul_one]

/-- Right-hand limit of `conformableDeriv α (greensSplitAnsatz α β γ δ η ζ h)` as `t → 0⁺`. -/
theorem tendsto_conformableDeriv_greensSplitAnsatz_nhdsGT_zero {α β γ δ η ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    Tendsto (conformableDeriv α (greensSplitAnsatz α β γ δ η ζ h)) (𝓝[>] (0 : ℝ))
      (𝓝 ((γ / slDenom α γ δ η ζ) *
        betaIntegral β
          (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 1)) := by
  have hc1 := (continuousOn_betaIntegral_left hβ
    (continuousOn_leftWeightMul (γ := γ) (δ := δ) hα hh) 0 ⟨le_rfl, zero_le_one⟩).tendsto
  rw [betaIntegral_self] at hc1
  have hc2 := (continuousOn_betaIntegral_right hβ
    (continuousOn_rightWeightMul (η := η) (ζ := ζ) hα hh) 0 ⟨le_rfl, zero_le_one⟩).tendsto
  have htend : Tendsto (fun t : ℝ ↦
      -(η / slDenom α γ δ η ζ) * betaIntegral β (fun s ↦ (δ + (γ / α) * s ^ α) * h s) 0 t +
      (γ / slDenom α γ δ η ζ) *
        betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) t 1)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((γ / slDenom α γ δ η ζ) *
        betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) 0 1)) := by
    have hlim :
        -(η / slDenom α γ δ η ζ) * (0 : ℝ) +
        (γ / slDenom α γ δ η ζ) *
          betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) 0 1 =
        (γ / slDenom α γ δ η ζ) *
          betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) 0 1 := by ring
    rw [← hlim]
    exact ((tendsto_const_nhds.mul hc1).add (tendsto_const_nhds.mul hc2)).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self |>.trans'
        (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT zero_lt_one)))
  have hcongr_val :
      betaIntegral β
        (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 1 =
      betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) 0 1 := by
    rw [betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hs
    rw [projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2⟩]
  rw [hcongr_val]
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [← paperConformableDeriv_of_pos ht.1, paperConformableDeriv_greensSplitAnsatz hα hβ hh ht.1]
  have h1 :
      betaIntegral β (fun s ↦ (δ + (γ / α) * s ^ α) * h s) 0 t =
      betaIntegral β
        (fun s ↦ (δ + (γ / α) * s ^ α) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 t := by
    rw [betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1.le] at hs
    rw [projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.trans ht.2.le⟩]
  have h2 :
      betaIntegral β (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h s) t 1 =
      betaIntegral β
        (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) t 1 := by
    rw [betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.2.le] at hs
    rw [projIcc_of_mem zero_le_one ⟨ht.1.le.trans hs.1.le, hs.2⟩]
  rw [h1, h2]

/-- First conformable derivative of `greensSplitAnsatz α β γ δ η ζ h` at `t = 0`. -/
theorem paperConformableDeriv_greensSplitAnsatz_zero {α β γ δ η ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h) 0 =
      (γ / slDenom α γ δ η ζ) *
        betaIntegral β
          (fun s ↦ (ζ + (η / α) * (1 - s ^ α)) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 1 :=
  paperConformableDeriv_zero_of_tendsto
    (tendsto_conformableDeriv_greensSplitAnsatz_nhdsGT_zero hα hβ hh)

/-- First conformable derivative of `greensSplitAnsatz α β γ δ η ζ h` at `t = 1`. -/
theorem paperConformableDeriv_greensSplitAnsatz_one {α β γ δ η ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h) 1 =
      -(η / slDenom α γ δ η ζ) *
        betaIntegral β
          (fun s ↦ (δ + (γ / α) * s ^ α) * h (projIcc (0 : ℝ) 1 zero_le_one s)) 0 1 := by
  rw [paperConformableDeriv_greensSplitAnsatz hα hβ hh zero_lt_one, betaIntegral_self]
  ring

/-- Ordinary two-sided derivative of `paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h)`
for all `0 < t`. -/
theorem hasDerivAt_paperConformableDeriv_greensSplitAnsatz {α β γ δ η ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : slDenom α γ δ η ζ ≠ 0)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h))
      (-h (projIcc (0 : ℝ) 1 zero_le_one t) * t ^ (β - 1)) t := by
  let d := slDenom α γ δ η ζ
  let A := leftSplitIntegrand α γ δ h
  let B := rightSplitIntegrand α η ζ h
  let y : ℝ → ℝ := fun τ ↦ -(η / d) * betaIntegral β A 0 τ + (γ / d) * betaIntegral β B τ 1
  have hA := continuous_leftSplitIntegrand (γ := γ) (δ := δ) hα hh
  have hB := continuous_rightSplitIntegrand (η := η) (ζ := ζ) hα hh
  have hdy : HasDerivAt y ((-(η / d) * A t + -(γ / d) * B t) * t ^ (β - 1)) t := by
    have h1 := (hasDerivAt_betaIntegral_left_pos hβ hA ht).const_mul (-(η / d))
    have h2 := (hasDerivAt_betaIntegral_right_pos hβ hB ht).const_mul (γ / d)
    convert h1.add h2 using 1
    ring
  have hcomb : -(η / d) * A t + -(γ / d) * B t = -extendUnit h t := by
    dsimp [A, B, leftSplitIntegrand, rightSplitIntegrand]
    have hden : η * δ + γ * ζ + γ * η / α = d := (slDenom_apply α γ δ η ζ).symm
    calc
      -(η / d) * ((δ + (γ / α) * t ^ α) * extendUnit h t) +
          -(γ / d) * ((ζ + (η / α) * (1 - t ^ α)) * extendUnit h t)
        = -((η * δ + γ * ζ + γ * η / α) / d) * extendUnit h t := by ring
      _ = -(d / d) * extendUnit h t := by rw [hden]
      _ = -extendUnit h t := by rw [div_self hd, neg_one_mul]
  rw [hcomb] at hdy
  refine hdy.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact paperConformableDeriv_greensSplitAnsatz hα hβ hh hτ

/-- For all `0 < t`, `paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h)` is `β`-conformably
differentiable at `t`. -/
theorem conformableDifferentiableAt_paperConformableDeriv_greensSplitAnsatz {α β γ δ η ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : slDenom α γ δ η ζ ≠ 0)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : 0 < t) :
    ConformableDifferentiableAt β
      (paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h)) t :=
  ((hasDerivAt_paperConformableDeriv_greensSplitAnsatz hα hβ hd hh ht).hasConformableDerivAt_real
    β ht).conformableDifferentiableAt

private lemma paperConformableDeriv_second_greensSplitAnsatz_pos {α β γ δ η ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : slDenom α γ δ η ζ ≠ 0)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : 0 < t) :
    paperConformableDeriv β (paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h)) t =
      -extendUnit h t := by
  rw [paperConformableDeriv_eq_mul_deriv ht,
    (hasDerivAt_paperConformableDeriv_greensSplitAnsatz hα hβ hd hh ht).deriv]
  have hpow : t ^ (1 - β) * t ^ (β - 1) = 1 := by
    rw [← Real.rpow_add ht, show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero]
  calc
    t ^ (1 - β) * (-extendUnit h t * t ^ (β - 1))
      = -extendUnit h t * (t ^ (1 - β) * t ^ (β - 1)) := by ring
    _ = -extendUnit h t := by rw [hpow, mul_one]

/-- Right-hand limit of `conformableDeriv β (paperConformableDeriv α (greensSplitAnsatz ...))` as
`t → 0⁺`. -/
theorem tendsto_conformableDeriv_second_greensSplitAnsatz_nhdsGT_zero {α β γ δ η ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : slDenom α γ δ η ζ ≠ 0)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    Tendsto (conformableDeriv β (paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-h 0)) := by
  have hext_cont : Continuous (fun s : ℝ ↦ -extendUnit h s) :=
    (continuous_extendUnit hh).neg
  have htend : Tendsto (fun s : ℝ ↦ -extendUnit h s) (𝓝[>] (0 : ℝ)) (𝓝 (-h 0)) := by
    have h0 : -extendUnit h 0 = -h 0 := by
      rw [extendUnit_of_mem ⟨le_rfl, zero_le_one⟩]
    rw [← h0]
    exact hext_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← paperConformableDeriv_of_pos hs,
    paperConformableDeriv_second_greensSplitAnsatz_pos hα hβ hd hh hs]

/-- Second conformable derivative identity `-D^β D^α (greensSplitAnsatz α β γ δ η ζ h) t = h t`
for all `t ∈ [0, 1]`. -/
theorem paperConformableDeriv_second_greensSplitAnsatz {α β γ δ η ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : slDenom α γ δ η ζ ≠ 0)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -paperConformableDeriv β (paperConformableDeriv α (greensSplitAnsatz α β γ δ η ζ h)) t =
      h t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [paperConformableDeriv_zero_of_tendsto
      (tendsto_conformableDeriv_second_greensSplitAnsatz_nhdsGT_zero hα hβ hd hh), neg_neg]
  · rw [paperConformableDeriv_second_greensSplitAnsatz_pos hα hβ hd hh ht_pos,
      extendUnit_of_mem ht, neg_neg]

/-! ### 4. Sturm-Liouville, Conjugate, and Right-Focal BVP Solution Theorems -/

/-- The Green's split integral ansatz `greensSplitAnsatz α β γ δ η ζ h` solves the inhomogeneous
conformable fractional Sturm-Liouville boundary value problem `-D^β D^α x(t) = h(t)` on
`[0, 1]`. -/
theorem greensSplitAnsatz_solves_bvp {α β γ δ η ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : slDenom α γ δ η ζ ≠ 0)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    IsSturmLiouvilleBVPSolution α β γ δ η ζ h (greensSplitAnsatz α β γ δ η ζ h) := by
  refine ⟨continuousOn_greensSplitAnsatz hα hβ hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact conformableDifferentiableAt_greensSplitAnsatz hα hβ hh ht.1
  · exact ⟨_, tendsto_conformableDeriv_greensSplitAnsatz_nhdsGT_zero hα hβ hh⟩
  · intro t ht
    exact conformableDifferentiableAt_paperConformableDeriv_greensSplitAnsatz hα hβ hd hh ht.1
  · exact ⟨-h 0, tendsto_conformableDeriv_second_greensSplitAnsatz_nhdsGT_zero hα hβ hd hh⟩
  · intro t ht
    exact paperConformableDeriv_second_greensSplitAnsatz hα hβ hd hh ht
  · rw [greensSplitAnsatz_zero hα h, paperConformableDeriv_greensSplitAnsatz_zero hα hβ hh]
    ring
  · rw [greensSplitAnsatz_one α β γ δ η ζ h, paperConformableDeriv_greensSplitAnsatz_one hα hβ hh]
    ring

/-- The zero-forcing Green's split ansatz `greensSplitAnsatz α β γ δ η ζ 0` solves the
homogeneous conformable fractional Sturm-Liouville boundary value problem `-D^β D^α x(t) = 0`. -/
theorem greensSplitAnsatz_zero_solves_hom_bvp {α β γ δ η ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : slDenom α γ δ η ζ ≠ 0) :
    IsSturmLiouvilleBVPSolution α β γ δ η ζ 0 (greensSplitAnsatz α β γ δ η ζ 0) :=
  greensSplitAnsatz_solves_bvp hα hβ hd continuousOn_const

/-- The Green's split ansatz for conjugate boundary conditions (`γ = 1, δ = 0, η = 1, ζ = 0`). -/
@[expose] noncomputable def conjugateGreensSplitAnsatz (α β : ℝ) (h : ℝ → ℝ) : ℝ → ℝ :=
  greensSplitAnsatz α β 1 0 1 0 h

/-- Definitional formula for `conjugateGreensSplitAnsatz`. -/
theorem conjugateGreensSplitAnsatz_def :
    conjugateGreensSplitAnsatz = fun α β h ↦ greensSplitAnsatz α β 1 0 1 0 h :=
  rfl

/-- Pointwise evaluation formula for `conjugateGreensSplitAnsatz`. -/
@[simp, grind =]
theorem conjugateGreensSplitAnsatz_apply (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    conjugateGreensSplitAnsatz α β h t = greensSplitAnsatz α β 1 0 1 0 h t :=
  rfl

/-- On `[0, 1]`, `conjugateGreensSplitAnsatz α β h` agrees with the `β`-fractional integral of
`conjugateGreensKernel α t s * h s`. -/
theorem conjugateGreensSplitAnsatz_eq_integralOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    conjugateGreensSplitAnsatz α β h t =
      betaIntegral β (fun s ↦ conjugateGreensKernel α t s * h s) 0 1 := by
  rw [conjugateGreensSplitAnsatz_apply, greensSplitAnsatz_eq_greensIntegralOp hα hβ hh ht,
    greensIntegralOp_apply]
  simp_rw [greensKernel_conjugate]

/-- `conjugateGreensSplitAnsatz α β h` solves the inhomogeneous conjugate conformable fractional
boundary value problem `-D^β D^α x(t) = h(t)`, `x(0) = x(1) = 0`. -/
theorem conjugateGreensSplitAnsatz_solves_bvp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    IsConjugateBVPSolution α β h (conjugateGreensSplitAnsatz α β h) := by
  have hd : slDenom α 1 0 1 0 ≠ 0 := by
    rw [slDenom_apply]
    have hpos : 0 < 1 * (0 : ℝ) + 1 * 0 + 1 * 1 / α := by positivity
    exact hpos.ne'
  exact isConjugateBVPSolution_iff_sturmLiouville.mpr
    (greensSplitAnsatz_solves_bvp hα hβ hd hh)

/-- `conjugateGreensSplitAnsatz α β 0` solves the homogeneous conjugate conformable fractional
boundary value problem `-D^β D^α x(t) = 0`, `x(0) = x(1) = 0`. -/
theorem conjugateGreensSplitAnsatz_zero_solves_hom_bvp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsConjugateBVPSolution α β 0 (conjugateGreensSplitAnsatz α β 0) :=
  conjugateGreensSplitAnsatz_solves_bvp hα hβ continuousOn_const

/-- The Green's split ansatz for right-focal boundary conditions
(`γ = 1, δ = 0, η = 0, ζ = 1`). -/
@[expose] noncomputable def rightFocalGreensSplitAnsatz (α β : ℝ) (h : ℝ → ℝ) : ℝ → ℝ :=
  greensSplitAnsatz α β 1 0 0 1 h

/-- Definitional formula for `rightFocalGreensSplitAnsatz`. -/
theorem rightFocalGreensSplitAnsatz_def :
    rightFocalGreensSplitAnsatz = fun α β h ↦ greensSplitAnsatz α β 1 0 0 1 h :=
  rfl

/-- Pointwise evaluation formula for `rightFocalGreensSplitAnsatz`. -/
@[simp, grind =]
theorem rightFocalGreensSplitAnsatz_apply (α β : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    rightFocalGreensSplitAnsatz α β h t = greensSplitAnsatz α β 1 0 0 1 h t :=
  rfl

/-- On `[0, 1]`, `rightFocalGreensSplitAnsatz α β h` agrees with the `β`-fractional integral of
`rightFocalGreensKernel α t s * h s`. -/
theorem rightFocalGreensSplitAnsatz_eq_integralOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rightFocalGreensSplitAnsatz α β h t =
      betaIntegral β (fun s ↦ rightFocalGreensKernel α t s * h s) 0 1 := by
  rw [rightFocalGreensSplitAnsatz_apply, greensSplitAnsatz_eq_greensIntegralOp hα hβ hh ht,
    greensIntegralOp_apply]
  simp_rw [greensKernel_rightFocal]

/-- `rightFocalGreensSplitAnsatz α β h` solves the inhomogeneous right-focal conformable
fractional boundary value problem `-D^β D^α x(t) = h(t)`, `x(0) = D^α x(1) = 0`. -/
theorem rightFocalGreensSplitAnsatz_solves_bvp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    IsRightFocalBVPSolution α β h (rightFocalGreensSplitAnsatz α β h) := by
  have hd : slDenom α 1 0 0 1 ≠ 0 := by
    rw [slDenom_apply]
    norm_num
  exact isRightFocalBVPSolution_iff_sturmLiouville.mpr
    (greensSplitAnsatz_solves_bvp hα hβ hd hh)

/-- `rightFocalGreensSplitAnsatz α β 0` solves the homogeneous right-focal conformable
fractional boundary value problem `-D^β D^α x(t) = 0`, `x(0) = D^α x(1) = 0`. -/
theorem rightFocalGreensSplitAnsatz_zero_solves_hom_bvp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsRightFocalBVPSolution α β 0 (rightFocalGreensSplitAnsatz α β 0) :=
  rightFocalGreensSplitAnsatz_solves_bvp hα hβ continuousOn_const

end Papers.arxiv_1411_5622
