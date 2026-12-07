module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Llibre, R. Ramírez, N. Sadovskaia, "A
   new approach to the vakonomic mechanics", arXiv:1402.5827 (v1),
   https://arxiv.org/abs/1402.5827. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Core Definitions for Modified Vakonomic Mechanics

Coordinate partial derivatives, Euler--Lagrange derivative `E_ν`, gauge equivalence and gauge
invariance `E_ν(df/dt) = 0`, jet variations `(δx, δv)` with transpositional defect
`δv - d(δx)/dt`, transpositional matrix relations, modified Euler--Lagrange operator
`D_ν L = E_ν L - ∑_j A_{j ν} ∂L/∂v_j`, velocity Jacobian `W`, Euler--Lagrange matrix `Ω`,
extended Lagrangian with multipliers, and Chetaev conditions on `EuclideanSpace ℝ (Fin N)`.

## Main declarations

- `partialDeriv`, `posPartial`, `velPartial`, `posGrad`, `velGrad`: coordinate position and
  velocity partial derivatives of time-dependent Lagrangians `L : ℝ → E × E → ℝ`.
- `eulerLagrange`, `eulerLagrangeVec`: Lagrangian derivative `E_ν L` and its linearity,
  product rule, and bridge to `TauCeti.isActionStationary_iff_eulerLagrange`.
- `totalTimeDeriv`, `eulerLagrange_totalTimeDeriv_eq_zero`, `LagrangianEquiv`: total time
  derivative `df/dt`, gauge invariance `E_ν(df/dt) = 0`, and Lagrangian equivalence `≃`.
- `transpositionalDefect`, `SatisfiesTranspositionalRel`, `lagrangianVariation`,
  `actionVariation`, `extendedLagrangianVariation`: jet first variations and transpositional
  relations.
- `modifiedEulerLagrange`, `modifiedEulerLagrangeVec`: modified operator `D_ν` with linearity
  and Leibniz rules.
- `velocityJacobian`, `eulerLagrangeMatrix`, `padMultipliers`, `extendedLagrangian`,
  `ChetaevCondition`: constraint Jacobian `W`, Euler--Lagrange matrix `Ω`, and extended
  Lagrangian.

## Source correspondence

- `main.tex` (`arXiv:1402.5827v1`):
  - Section 2 (Eqs. (4)--(8)): `extendedLagrangian`, `velocityJacobian`,
    `SatisfiesTranspositionalRel`, `extendedLagrangianVariation`, `modifiedEulerLagrange`.
  - Section 3.1 (Eq. (27)): `eulerLagrange`, `totalTimeDeriv`,
    `eulerLagrange_totalTimeDeriv_eq_zero`, `LagrangianEquiv`,
    `eulerLagrange_eq_of_lagrangianEquiv`.
  - Section 3.2 (Eq. (32)): `ChetaevCondition`.
  - Section 5 (Leibniz rule for `D_ν`, lines 1660--1665): `modifiedEulerLagrange_mul`.

## Formalization notes

- In `main.tex` (`arXiv:1402.5827v1`, Eq. (8), line 440), the sum in `D_ν L` is printed
  with matrix entry `A_{ν j}` rather than the transposed entry `A_{j ν}` required by Eqs. (7),
  (11), (12), (36), and (38). Here `modifiedEulerLagrange` uses the consistent column-sum
  `∑ j, A t j ν * velPartial L ... j`.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_1402_5827

variable {N M : ℕ}

/-! ### 1. Coordinate Partial Derivatives on `EuclideanSpace ℝ (Fin N)` -/

/-- Coordinate partial derivative `∂f/∂x_k` of `f : EuclideanSpace ℝ (Fin N) → ℝ` at `x`. -/
@[expose] noncomputable def partialDeriv
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (k : Fin N) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

/-- Evaluation of `partialDeriv`. -/
@[simp, grind =]
theorem partialDeriv_apply
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    partialDeriv f x k = fderiv ℝ f x (EuclideanSpace.single k 1) := by rfl

/-- Position coordinate partial derivative `∂L/∂x_k` of a time-dependent Lagrangian
`L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ` at `(t, x, v)`. -/
@[expose] noncomputable def posPartial
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) : ℝ :=
  partialDeriv (fun y ↦ L t (y, v)) x k

/-- Definitional formula for `posPartial`. -/
theorem posPartial_def
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) :
    posPartial L t x v = fun k ↦ partialDeriv (fun y ↦ L t (y, v)) x k := by rfl

/-- Evaluation of `posPartial`. -/
@[simp, grind =]
theorem posPartial_apply
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    posPartial L t x v k = fderiv ℝ (fun y ↦ L t (y, v)) x (EuclideanSpace.single k 1) := by rfl

/-- Velocity coordinate partial derivative `∂L/∂v_k` of a time-dependent Lagrangian
`L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ` at `(t, x, v)`. -/
@[expose] noncomputable def velPartial
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) : ℝ :=
  partialDeriv (fun u ↦ L t (x, u)) v k

/-- Definitional formula for `velPartial`. -/
theorem velPartial_def
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) :
    velPartial L t x v = fun k ↦ partialDeriv (fun u ↦ L t (x, u)) v k := by rfl

/-- Evaluation of `velPartial`. -/
@[simp, grind =]
theorem velPartial_apply
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    velPartial L t x v k = fderiv ℝ (fun u ↦ L t (x, u)) v (EuclideanSpace.single k 1) := by rfl

/-- Position gradient vector `∂L/∂x : Fin N → ℝ`. -/
noncomputable def posGrad
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  fun k ↦ posPartial L t x v k

/-- Definitional formula for `posGrad`. -/
theorem posGrad_def
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) :
    posGrad L t x v = fun k ↦ posPartial L t x v k := by rfl

/-- Componentwise evaluation of `posGrad`. -/
@[simp, grind =]
theorem posGrad_apply
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    posGrad L t x v k = posPartial L t x v k := by rfl

/-- Velocity gradient vector `∂L/∂v : Fin N → ℝ`. -/
@[expose] noncomputable def velGrad
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  fun k ↦ velPartial L t x v k

/-- Definitional formula for `velGrad`. -/
theorem velGrad_def
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) :
    velGrad L t x v = fun k ↦ velPartial L t x v k := by rfl

/-- Componentwise evaluation of `velGrad`. -/
@[simp, grind =]
theorem velGrad_apply
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    velGrad L t x v k = velPartial L t x v k := by rfl

/-- Expansion of a continuous linear functional on `EuclideanSpace ℝ (Fin N)` in the standard
coordinate basis. -/
theorem clm_apply_eq_sum_single (φ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    φ w = ∑ k : Fin N, φ (EuclideanSpace.single k 1) * w k := by
  have hw : w = ∑ k : Fin N, w k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul, mul_comm]

/-- Position Fréchet derivative expressed in terms of `posPartial`. -/
theorem fderiv_pos_eq_sum_posPartial
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v w : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun y ↦ L t (y, v)) x w = ∑ k : Fin N, posPartial L t x v k * w k := by
  simpa [posPartial_apply] using clm_apply_eq_sum_single (fderiv ℝ (fun y ↦ L t (y, v)) x) w

/-- Velocity Fréchet derivative expressed in terms of `velPartial`. -/
theorem fderiv_vel_eq_sum_velPartial
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v w : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun u ↦ L t (x, u)) v w = ∑ k : Fin N, velPartial L t x v k * w k := by
  simpa [velPartial_apply] using clm_apply_eq_sum_single (fderiv ℝ (fun u ↦ L t (x, u)) v) w

/-- Position slice differentiability from joint differentiability of `L`. -/
theorem differentiableAt_pos_of_uncurry
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (hL : DifferentiableAt ℝ (uncurry L) (t, (x, v))) :
    DifferentiableAt ℝ (fun y ↦ L t (y, v)) x := by
  have hin : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ (t, (y, v))) x :=
    (differentiableAt_const t).prodMk (differentiableAt_id.prodMk (differentiableAt_const v))
  change DifferentiableAt ℝ (uncurry L ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ (t, (y, v))) x
  exact hL.comp x hin

/-- Velocity slice differentiability from joint differentiability of `L`. -/
theorem differentiableAt_vel_of_uncurry
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (hL : DifferentiableAt ℝ (uncurry L) (t, (x, v))) :
    DifferentiableAt ℝ (fun u ↦ L t (x, u)) v := by
  have hin : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin N) ↦ (t, (x, u))) v :=
    (differentiableAt_const t).prodMk ((differentiableAt_const x).prodMk differentiableAt_id)
  change DifferentiableAt ℝ (uncurry L ∘ fun u : EuclideanSpace ℝ (Fin N) ↦ (t, (x, u))) v
  exact hL.comp v hin

/-- `posPartial` of the zero Lagrangian vanishes. -/
theorem posPartial_zero (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    posPartial (fun _ _ ↦ (0 : ℝ)) t x v k = 0 := by
  simp [posPartial_apply]

/-- `velPartial` of the zero Lagrangian vanishes. -/
theorem velPartial_zero (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    velPartial (fun _ _ ↦ (0 : ℝ)) t x v k = 0 := by
  simp [velPartial_apply]

/-- `posPartial` is additive. -/
theorem posPartial_add
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (h₁ : DifferentiableAt ℝ (fun y ↦ L₁ t (y, v)) x)
    (h₂ : DifferentiableAt ℝ (fun y ↦ L₂ t (y, v)) x) (k : Fin N) :
    posPartial (fun s xv ↦ L₁ s xv + L₂ s xv) t x v k =
      posPartial L₁ t x v k + posPartial L₂ t x v k := by
  simp only [posPartial_apply]
  change fderiv ℝ ((fun y ↦ L₁ t (y, v)) + (fun y ↦ L₂ t (y, v))) x _ = _
  rw [fderiv_add h₁ h₂, add_apply]

/-- `velPartial` is additive. -/
theorem velPartial_add
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (h₁ : DifferentiableAt ℝ (fun u ↦ L₁ t (x, u)) v)
    (h₂ : DifferentiableAt ℝ (fun u ↦ L₂ t (x, u)) v) (k : Fin N) :
    velPartial (fun s xv ↦ L₁ s xv + L₂ s xv) t x v k =
      velPartial L₁ t x v k + velPartial L₂ t x v k := by
  simp only [velPartial_apply]
  change fderiv ℝ ((fun u ↦ L₁ t (x, u)) + (fun u ↦ L₂ t (x, u))) v _ = _
  rw [fderiv_add h₁ h₂, add_apply]

/-- `posPartial` respects subtraction. -/
theorem posPartial_sub
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (h₁ : DifferentiableAt ℝ (fun y ↦ L₁ t (y, v)) x)
    (h₂ : DifferentiableAt ℝ (fun y ↦ L₂ t (y, v)) x) (k : Fin N) :
    posPartial (fun s xv ↦ L₁ s xv - L₂ s xv) t x v k =
      posPartial L₁ t x v k - posPartial L₂ t x v k := by
  simp only [posPartial_apply]
  change fderiv ℝ ((fun y ↦ L₁ t (y, v)) - (fun y ↦ L₂ t (y, v))) x _ = _
  rw [fderiv_sub h₁ h₂, sub_apply]

/-- `velPartial` respects subtraction. -/
theorem velPartial_sub
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (h₁ : DifferentiableAt ℝ (fun u ↦ L₁ t (x, u)) v)
    (h₂ : DifferentiableAt ℝ (fun u ↦ L₂ t (x, u)) v) (k : Fin N) :
    velPartial (fun s xv ↦ L₁ s xv - L₂ s xv) t x v k =
      velPartial L₁ t x v k - velPartial L₂ t x v k := by
  simp only [velPartial_apply]
  change fderiv ℝ ((fun u ↦ L₁ t (x, u)) - (fun u ↦ L₂ t (x, u))) v _ = _
  rw [fderiv_sub h₁ h₂, sub_apply]

/-- `posPartial` pulls out scalar functions of time. -/
theorem posPartial_mul_timeFn
    (c : ℝ → ℝ)
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (hL : DifferentiableAt ℝ (fun y ↦ L t (y, v)) x) (k : Fin N) :
    posPartial (fun s xv ↦ c s * L s xv) t x v k = c t * posPartial L t x v k := by
  simp only [posPartial_apply]
  have hf := (hL.hasFDerivAt.const_smul (c t)).fderiv
  change fderiv ℝ (c t • fun y ↦ L t (y, v)) x _ = _
  rw [hf, smul_apply, smul_eq_mul]

/-- `velPartial` pulls out scalar functions of time. -/
theorem velPartial_mul_timeFn
    (c : ℝ → ℝ)
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (hL : DifferentiableAt ℝ (fun u ↦ L t (x, u)) v) (k : Fin N) :
    velPartial (fun s xv ↦ c s * L s xv) t x v k = c t * velPartial L t x v k := by
  simp only [velPartial_apply]
  have hf := (hL.hasFDerivAt.const_smul (c t)).fderiv
  change fderiv ℝ (c t • fun u ↦ L t (x, u)) v _ = _
  rw [hf, smul_apply, smul_eq_mul]

/-- Product rule for `posPartial`. -/
theorem posPartial_mul
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (h₁ : DifferentiableAt ℝ (fun y ↦ L₁ t (y, v)) x)
    (h₂ : DifferentiableAt ℝ (fun y ↦ L₂ t (y, v)) x) (k : Fin N) :
    posPartial (fun s xv ↦ L₁ s xv * L₂ s xv) t x v k =
      posPartial L₁ t x v k * L₂ t (x, v) + L₁ t (x, v) * posPartial L₂ t x v k := by
  simp only [posPartial_apply]
  have h := (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv
  change fderiv ℝ ((fun y ↦ L₁ t (y, v)) * (fun y ↦ L₂ t (y, v))) x _ = _
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Product rule for `velPartial`. -/
theorem velPartial_mul
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (h₁ : DifferentiableAt ℝ (fun u ↦ L₁ t (x, u)) v)
    (h₂ : DifferentiableAt ℝ (fun u ↦ L₂ t (x, u)) v) (k : Fin N) :
    velPartial (fun s xv ↦ L₁ s xv * L₂ s xv) t x v k =
      velPartial L₁ t x v k * L₂ t (x, v) + L₁ t (x, v) * velPartial L₂ t x v k := by
  simp only [velPartial_apply]
  have h := (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv
  change fderiv ℝ ((fun u ↦ L₁ t (x, u)) * (fun u ↦ L₂ t (x, u))) v _ = _
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `posPartial` commutes with finite sums. -/
theorem posPartial_sum {ι : Type*} (s : Finset ι)
    {L : ι → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (hL : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ L i t (y, v)) x) (k : Fin N) :
    posPartial (fun r xv ↦ ∑ i ∈ s, L i r xv) t x v k =
      ∑ i ∈ s, posPartial (L i) t x v k := by
  simp only [posPartial_apply]
  rw [fderiv_fun_sum hL, sum_apply]

/-- `velPartial` commutes with finite sums. -/
theorem velPartial_sum {ι : Type*} (s : Finset ι)
    {L : ι → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin N)}
    (hL : ∀ i ∈ s, DifferentiableAt ℝ (fun u ↦ L i t (x, u)) v) (k : Fin N) :
    velPartial (fun r xv ↦ ∑ i ∈ s, L i r xv) t x v k =
      ∑ i ∈ s, velPartial (L i) t x v k := by
  simp only [velPartial_apply]
  rw [fderiv_fun_sum hL, sum_apply]

/-- Regularity of the coordinate momentum `s ↦ velPartial L s (γ s) (deriv γ s) ν` along a `C²`
curve where `L` is `C²`. -/
theorem contDiffAt_velPartial
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) (ν : Fin N) :
    ContDiffAt ℝ 1 (fun s ↦ velPartial L s (γ s) (deriv γ s) ν) t := by
  simpa only [velPartial_apply] using
    (TauCeti.contDiffAt_momentum hγ hL).clm_apply contDiffAt_const

/-- Continuity of the coordinate force `s ↦ posPartial L s (γ s) (deriv γ s) ν` along a `C¹`
curve where `L` is `C¹`. -/
theorem continuousAt_posPartial
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 1 γ t)
    (hL : ContDiffAt ℝ 1 (uncurry L) (t, (γ t, deriv γ t))) (ν : Fin N) :
    ContinuousAt (fun s ↦ posPartial L s (γ s) (deriv γ s) ν) t := by
  simpa only [posPartial_apply] using
    (TauCeti.continuousAt_force hγ hL).clm_apply continuousAt_const

/-! ### 2. Euler--Lagrange Operator `E_ν` -/

/-- The coordinate Euler--Lagrange (Lagrangian) derivative
`E_ν L = d/dt (∂L/∂v_ν) - ∂L/∂x_ν` evaluated along a curve `γ` at time `t`. -/
@[expose] noncomputable def eulerLagrange
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (ν : Fin N) : ℝ :=
  deriv (fun s ↦ velPartial L s (γ s) (deriv γ s) ν) t -
    posPartial L t (γ t) (deriv γ t) ν

/-- Definitional formula for `eulerLagrange`. -/
theorem eulerLagrange_def
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    eulerLagrange L γ t = fun ν ↦
      deriv (fun s ↦ velPartial L s (γ s) (deriv γ s) ν) t -
        posPartial L t (γ t) (deriv γ t) ν := by rfl

/-- Vector-valued Euler--Lagrange derivative `E L : Fin N → ℝ`. -/
@[expose] noncomputable def eulerLagrangeVec
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) : Fin N → ℝ :=
  fun ν ↦ eulerLagrange L γ t ν

/-- Definitional formula for `eulerLagrangeVec`. -/
theorem eulerLagrangeVec_def
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    eulerLagrangeVec L γ t = fun ν ↦ eulerLagrange L γ t ν := by rfl

/-- Componentwise evaluation of `eulerLagrangeVec`. -/
@[simp, grind =]
theorem eulerLagrangeVec_apply
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (ν : Fin N) :
    eulerLagrangeVec L γ t ν = eulerLagrange L γ t ν := by rfl

/-- `eulerLagrange` of the zero Lagrangian vanishes. -/
@[simp]
theorem eulerLagrange_zero (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (ν : Fin N) :
    eulerLagrange (fun _ _ ↦ (0 : ℝ)) γ t ν = 0 := by
  simp [eulerLagrange]

/-- Continuity of `s ↦ eulerLagrange L γ s ν` along a `C²` curve where `L` is `C²`. -/
theorem continuousAt_eulerLagrange
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) (ν : Fin N) :
    ContinuousAt (fun s ↦ eulerLagrange L γ s ν) t := by
  have h1 := ((contDiffAt_velPartial hγ hL ν).derivWithin (m := 0) (by norm_num)).continuousAt
  have h2 := continuousAt_posPartial (hγ.of_le one_le_two) (hL.of_le one_le_two) ν
  exact h1.sub h2

/-- Additivity of `eulerLagrange` along a `C²` curve. -/
theorem eulerLagrange_add
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₁ : ContDiffAt ℝ 2 (uncurry L₁) (t, (γ t, deriv γ t)))
    (hL₂ : ContDiffAt ℝ 2 (uncurry L₂) (t, (γ t, deriv γ t))) (ν : Fin N) :
    eulerLagrange (fun s xv ↦ L₁ s xv + L₂ s xv) γ t ν =
      eulerLagrange L₁ γ t ν + eulerLagrange L₂ γ t ν := by
  have hcurve : ContinuousAt (fun s ↦ (s, (γ s, deriv γ s))) t :=
    continuousAt_id.prodMk
      (hγ.continuousAt.prodMk ((hγ.derivWithin (m := 1) le_rfl).continuousAt))
  have hev : (fun s ↦ velPartial (fun r xv ↦ L₁ r xv + L₂ r xv) s (γ s) (deriv γ s) ν) =ᶠ[𝓝 t]
      fun s ↦ velPartial L₁ s (γ s) (deriv γ s) ν + velPartial L₂ s (γ s) (deriv γ s) ν := by
    have h1 := hcurve.eventually (hL₁.eventually (by simp))
    have h2 := hcurve.eventually (hL₂.eventually (by simp))
    filter_upwards [h1, h2] with s hs₁ hs₂
    exact velPartial_add (differentiableAt_vel_of_uncurry (hs₁.differentiableAt two_ne_zero))
      (differentiableAt_vel_of_uncurry (hs₂.differentiableAt two_ne_zero)) ν
  have hd₁ : DifferentiableAt ℝ (fun s ↦ velPartial L₁ s (γ s) (deriv γ s) ν) t :=
    (contDiffAt_velPartial hγ hL₁ ν).differentiableAt one_ne_zero
  have hd₂ : DifferentiableAt ℝ (fun s ↦ velPartial L₂ s (γ s) (deriv γ s) ν) t :=
    (contDiffAt_velPartial hγ hL₂ ν).differentiableAt one_ne_zero
  simp only [eulerLagrange]
  rw [hev.deriv_eq, deriv_fun_add hd₁ hd₂,
    posPartial_add (differentiableAt_pos_of_uncurry (hL₁.differentiableAt two_ne_zero))
      (differentiableAt_pos_of_uncurry (hL₂.differentiableAt two_ne_zero)) ν]
  ring

/-- Subtraction rule for `eulerLagrange` along a `C²` curve. -/
theorem eulerLagrange_sub
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₁ : ContDiffAt ℝ 2 (uncurry L₁) (t, (γ t, deriv γ t)))
    (hL₂ : ContDiffAt ℝ 2 (uncurry L₂) (t, (γ t, deriv γ t))) (ν : Fin N) :
    eulerLagrange (fun s xv ↦ L₁ s xv - L₂ s xv) γ t ν =
      eulerLagrange L₁ γ t ν - eulerLagrange L₂ γ t ν := by
  have hcurve : ContinuousAt (fun s ↦ (s, (γ s, deriv γ s))) t :=
    continuousAt_id.prodMk
      (hγ.continuousAt.prodMk ((hγ.derivWithin (m := 1) le_rfl).continuousAt))
  have hev : (fun s ↦ velPartial (fun r xv ↦ L₁ r xv - L₂ r xv) s (γ s) (deriv γ s) ν) =ᶠ[𝓝 t]
      fun s ↦ velPartial L₁ s (γ s) (deriv γ s) ν - velPartial L₂ s (γ s) (deriv γ s) ν := by
    have h1 := hcurve.eventually (hL₁.eventually (by simp))
    have h2 := hcurve.eventually (hL₂.eventually (by simp))
    filter_upwards [h1, h2] with s hs₁ hs₂
    exact velPartial_sub (differentiableAt_vel_of_uncurry (hs₁.differentiableAt two_ne_zero))
      (differentiableAt_vel_of_uncurry (hs₂.differentiableAt two_ne_zero)) ν
  have hd₁ : DifferentiableAt ℝ (fun s ↦ velPartial L₁ s (γ s) (deriv γ s) ν) t :=
    (contDiffAt_velPartial hγ hL₁ ν).differentiableAt one_ne_zero
  have hd₂ : DifferentiableAt ℝ (fun s ↦ velPartial L₂ s (γ s) (deriv γ s) ν) t :=
    (contDiffAt_velPartial hγ hL₂ ν).differentiableAt one_ne_zero
  simp only [eulerLagrange]
  rw [hev.deriv_eq, deriv_fun_sub hd₁ hd₂,
    posPartial_sub (differentiableAt_pos_of_uncurry (hL₁.differentiableAt two_ne_zero))
      (differentiableAt_pos_of_uncurry (hL₂.differentiableAt two_ne_zero)) ν]
  ring

/-- Product rule for `eulerLagrange` with a time-dependent multiplier `c(t)`:
`E_ν(c · L) = c · E_ν L + c' · ∂L/∂v_ν`. -/
theorem eulerLagrange_mul_timeFn
    {c : ℝ → ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hc : DifferentiableAt ℝ c t)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) (ν : Fin N) :
    eulerLagrange (fun s xv ↦ c s * L s xv) γ t ν =
      c t * eulerLagrange L γ t ν + deriv c t * velPartial L t (γ t) (deriv γ t) ν := by
  have hcurve : ContinuousAt (fun s ↦ (s, (γ s, deriv γ s))) t :=
    continuousAt_id.prodMk
      (hγ.continuousAt.prodMk ((hγ.derivWithin (m := 1) le_rfl).continuousAt))
  have hev : (fun s ↦ velPartial (fun r xv ↦ c r * L r xv) s (γ s) (deriv γ s) ν) =ᶠ[𝓝 t]
      fun s ↦ c s * velPartial L s (γ s) (deriv γ s) ν := by
    filter_upwards [hcurve.eventually (hL.eventually (by simp))] with s hs
    exact velPartial_mul_timeFn c
      (differentiableAt_vel_of_uncurry (hs.differentiableAt two_ne_zero)) ν
  have hd : DifferentiableAt ℝ (fun s ↦ velPartial L s (γ s) (deriv γ s) ν) t :=
    (contDiffAt_velPartial hγ hL ν).differentiableAt one_ne_zero
  simp only [eulerLagrange]
  rw [hev.deriv_eq, deriv_fun_mul hc hd,
    posPartial_mul_timeFn c (differentiableAt_pos_of_uncurry (hL.differentiableAt two_ne_zero)) ν]
  ring

/-- Constant-scalar linearity of `eulerLagrange`. -/
theorem eulerLagrange_const_mul (a : ℝ)
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) (ν : Fin N) :
    eulerLagrange (fun s xv ↦ a * L s xv) γ t ν = a * eulerLagrange L γ t ν := by
  simpa using eulerLagrange_mul_timeFn (c := fun _ ↦ a) (differentiableAt_const a) hγ hL ν

/-- Finite-sum linearity of `eulerLagrange`. -/
theorem eulerLagrange_sum {ι : Type*} (s : Finset ι)
    {L : ι → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ∀ i ∈ s, ContDiffAt ℝ 2 (uncurry (L i)) (t, (γ t, deriv γ t))) (ν : Fin N) :
    eulerLagrange (fun r xv ↦ ∑ i ∈ s, L i r xv) γ t ν =
      ∑ i ∈ s, eulerLagrange (L i) γ t ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hLa : ContDiffAt ℝ 2 (uncurry (L a)) (t, (γ t, deriv γ t)) :=
      hL a (Finset.mem_insert_self a s)
    have hLs : ∀ i ∈ s, ContDiffAt ℝ 2 (uncurry (L i)) (t, (γ t, deriv γ t)) :=
      fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)
    have hsum_cd : ContDiffAt ℝ 2 (uncurry fun r xv ↦ ∑ i ∈ s, L i r xv)
        (t, (γ t, deriv γ t)) :=
      ContDiffAt.sum fun i hi ↦ hLs i hi
    have heq : (fun r xv ↦ ∑ i ∈ insert a s, L i r xv) =
        fun r xv ↦ L a r xv + ∑ i ∈ s, L i r xv := by
      ext r xv
      exact Finset.sum_insert ha
    rw [heq, eulerLagrange_add hγ hLa hsum_cd ν, ih hLs, Finset.sum_insert ha]

/-- Full Leibniz rule for `eulerLagrange`:
`E_ν(f g) = (E_ν f) g + f (E_ν g) + (∂f/∂v_ν) (dg/dt) + (df/dt) (∂g/∂v_ν)`. -/
theorem eulerLagrange_mul
    {f g : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, (γ t, deriv γ t)))
    (hg : ContDiffAt ℝ 2 (uncurry g) (t, (γ t, deriv γ t))) (ν : Fin N) :
    eulerLagrange (fun s xv ↦ f s xv * g s xv) γ t ν =
      eulerLagrange f γ t ν * g t (γ t, deriv γ t) +
        f t (γ t, deriv γ t) * eulerLagrange g γ t ν +
        velPartial f t (γ t) (deriv γ t) ν * deriv (fun s ↦ g s (γ s, deriv γ s)) t +
        deriv (fun s ↦ f s (γ s, deriv γ s)) t * velPartial g t (γ t) (deriv γ t) ν := by
  have hcurve_cd : ContDiffAt ℝ 1 (fun s ↦ (s, (γ s, deriv γ s))) t :=
    contDiffAt_id.prodMk ((hγ.of_le one_le_two).prodMk (hγ.derivWithin (m := 1) le_rfl))
  have hev : (fun s ↦ velPartial (fun r xv ↦ f r xv * g r xv) s (γ s) (deriv γ s) ν) =ᶠ[𝓝 t]
      fun s ↦ velPartial f s (γ s) (deriv γ s) ν * g s (γ s, deriv γ s) +
        f s (γ s, deriv γ s) * velPartial g s (γ s) (deriv γ s) ν := by
    have h1 := hcurve_cd.continuousAt.eventually (hf.eventually (by simp))
    have h2 := hcurve_cd.continuousAt.eventually (hg.eventually (by simp))
    filter_upwards [h1, h2] with s hs₁ hs₂
    exact velPartial_mul (differentiableAt_vel_of_uncurry (hs₁.differentiableAt two_ne_zero))
      (differentiableAt_vel_of_uncurry (hs₂.differentiableAt two_ne_zero)) ν
  have hdfv : DifferentiableAt ℝ (fun s ↦ velPartial f s (γ s) (deriv γ s) ν) t :=
    (contDiffAt_velPartial hγ hf ν).differentiableAt one_ne_zero
  have hdgv : DifferentiableAt ℝ (fun s ↦ velPartial g s (γ s) (deriv γ s) ν) t :=
    (contDiffAt_velPartial hγ hg ν).differentiableAt one_ne_zero
  have hdf : DifferentiableAt ℝ (fun s ↦ f s (γ s, deriv γ s)) t :=
    ContDiffAt.differentiableAt ((hf.of_le one_le_two).comp t hcurve_cd) one_ne_zero
  have hdg : DifferentiableAt ℝ (fun s ↦ g s (γ s, deriv γ s)) t :=
    ContDiffAt.differentiableAt ((hg.of_le one_le_two).comp t hcurve_cd) one_ne_zero
  have hadd : deriv (fun s ↦ velPartial f s (γ s) (deriv γ s) ν * g s (γ s, deriv γ s) +
      f s (γ s, deriv γ s) * velPartial g s (γ s) (deriv γ s) ν) t =
      deriv (fun s ↦ velPartial f s (γ s) (deriv γ s) ν) t * g t (γ t, deriv γ t) +
      velPartial f t (γ t) (deriv γ t) ν * deriv (fun s ↦ g s (γ s, deriv γ s)) t +
      (deriv (fun s ↦ f s (γ s, deriv γ s)) t * velPartial g t (γ t) (deriv γ t) ν +
      f t (γ t, deriv γ t) * deriv (fun s ↦ velPartial g s (γ s) (deriv γ s) ν) t) := by
    have hd1 : HasDerivAt (fun s ↦ velPartial f s (γ s) (deriv γ s) ν * g s (γ s, deriv γ s))
        (deriv (fun s ↦ velPartial f s (γ s) (deriv γ s) ν) t * g t (γ t, deriv γ t) +
          velPartial f t (γ t) (deriv γ t) ν * deriv (fun s ↦ g s (γ s, deriv γ s)) t) t :=
      hdfv.hasDerivAt.mul hdg.hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ f s (γ s, deriv γ s) * velPartial g s (γ s) (deriv γ s) ν)
        (deriv (fun s ↦ f s (γ s, deriv γ s)) t * velPartial g t (γ t) (deriv γ t) ν +
          f t (γ t, deriv γ t) * deriv (fun s ↦ velPartial g s (γ s) (deriv γ s) ν) t) t :=
      hdf.hasDerivAt.mul hdgv.hasDerivAt
    exact (hd1.add hd2).deriv
  simp only [eulerLagrange]
  rw [hev.deriv_eq, hadd,
    posPartial_mul (differentiableAt_pos_of_uncurry (hf.differentiableAt two_ne_zero))
      (differentiableAt_pos_of_uncurry (hg.differentiableAt two_ne_zero)) ν]
  ring

/-- Equivalence between the Fréchet Euler--Lagrange equation of
`TauCeti.isActionStationary_iff_eulerLagrange` and the coordinate Euler--Lagrange equations
`∀ ν, eulerLagrange L γ t ν = 0`. -/
theorem hasDerivAt_fderiv_vel_iff_eulerLagrange_eq_zero
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (γ s, u)) (deriv γ s))
        (fderiv ℝ (fun y ↦ L t (y, deriv γ t)) (γ t)) t ↔
      ∀ ν : Fin N, eulerLagrange L γ t ν = 0 := by
  have hp : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fun u ↦ L s (γ s, u)) (deriv γ s)) t :=
    (TauCeti.contDiffAt_momentum hγ hL).differentiableAt one_ne_zero
  constructor
  · intro h ν
    have hcoord : HasDerivAt (fun s ↦ velPartial L s (γ s) (deriv γ s) ν)
        (posPartial L t (γ t) (deriv γ t) ν) t := by
      have h' : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (γ s, u)) (deriv γ s)
            (EuclideanSpace.single ν 1))
          (fderiv ℝ (fun y ↦ L t (y, deriv γ t)) (γ t) (EuclideanSpace.single ν 1) +
            fderiv ℝ (fun u ↦ L t (γ t, u)) (deriv γ t) 0) t :=
        h.clm_apply (hasDerivAt_const t (EuclideanSpace.single ν (1 : ℝ)))
      rw [map_zero, add_zero] at h'
      exact h'
    rw [eulerLagrange, hcoord.deriv, sub_self]
  · intro h
    refine hp.hasDerivAt.congr_deriv ?_
    ext w
    rw [clm_apply_eq_sum_single (deriv (fun s ↦ fderiv ℝ (fun u ↦ L s (γ s, u)) (deriv γ s)) t) w,
      fderiv_pos_eq_sum_posPartial]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hν := hp.hasDerivAt.clm_apply (hasDerivAt_const t (EuclideanSpace.single ν (1 : ℝ)))
    rw [map_zero, add_zero] at hν
    have hderiv_eq :
        deriv (fun s ↦ fderiv ℝ (fun u ↦ L s (γ s, u)) (deriv γ s)) t
          (EuclideanSpace.single ν 1) =
        deriv (fun s ↦ velPartial L s (γ s) (deriv γ s) ν) t := hν.deriv.symm
    have hsub := sub_eq_zero.mp (h ν)
    rw [hderiv_eq, hsub]

/-! ### 3. Total Time Derivative and Gauge Invariance -/

/-- The total time derivative `(df/dt)(t, x, v) = ∂f/∂t + ∑_j (∂f/∂x_j) v_j` of a function
`f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ`. -/
noncomputable def totalTimeDeriv (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (xv : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) : ℝ :=
  deriv (fun s ↦ f s xv.1) t +
    ∑ j : Fin N, partialDeriv (f t) xv.1 j * xv.2 j

/-- Definitional formula for `totalTimeDeriv`. -/
theorem totalTimeDeriv_def (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (xv : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    totalTimeDeriv f t xv =
      deriv (fun s ↦ f s xv.1) t +
        ∑ j : Fin N, partialDeriv (f t) xv.1 j * xv.2 j := by rfl

/-- Along a differentiable curve `γ`, `totalTimeDeriv f t (γ t, deriv γ t)` is the time
derivative of `s ↦ f s (γ s)`. -/
theorem hasDerivAt_comp_eq_totalTimeDeriv
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t)
    (hf : DifferentiableAt ℝ (uncurry f) (t, γ t)) :
    HasDerivAt (fun s ↦ f s (γ s)) (totalTimeDeriv f t (γ t, deriv γ t)) t := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ (s, γ s)) ((1 : ℝ), deriv γ t) t :=
    (hasDerivAt_id t).prodMk hγ.hasDerivAt
  have hcomp : HasDerivAt (fun s ↦ f s (γ s))
      (fderiv ℝ (uncurry f) (t, γ t) (1, deriv γ t)) t := by
    change HasDerivAt (uncurry f ∘ fun s : ℝ ↦ (s, γ s)) _ t
    exact hf.hasFDerivAt.comp_hasDerivAt t hcurve
  refine hcomp.congr_deriv ?_
  have hsplit : ((1 : ℝ), deriv γ t) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) +
      ((0 : ℝ), deriv γ t) := by ext <;> simp
  rw [hsplit, map_add]
  have htime : fderiv ℝ (uncurry f) (t, γ t) (1, 0) = deriv (fun s ↦ f s (γ t)) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ (s, γ t)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t))
    have ht : HasDerivAt (fun s ↦ f s (γ t))
        (fderiv ℝ (uncurry f) (t, γ t) (1, 0)) t := by
      change HasDerivAt (uncurry f ∘ fun s : ℝ ↦ (s, γ t)) _ t
      exact hf.hasFDerivAt.comp_hasDerivAt t hline
    exact ht.deriv.symm
  have hspace : fderiv ℝ (uncurry f) (t, γ t) (0, deriv γ t) =
      ∑ j : Fin N, partialDeriv (f t) (γ t) j * deriv γ t j := by
    have hfd : HasFDerivAt (fun y ↦ uncurry f (t, y))
        ((fderiv ℝ (uncurry f) (t, γ t)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))) (γ t) :=
      hf.hasFDerivAt.comp (γ t) ((hasFDerivAt_const t (γ t)).prodMk (hasFDerivAt_id (γ t)))
    have hslice : fderiv ℝ (f t) (γ t) (deriv γ t) =
        fderiv ℝ (uncurry f) (t, γ t) (0, deriv γ t) := by
      simpa using congrArg (fun L ↦ L (deriv γ t)) hfd.fderiv
    rw [← hslice, clm_apply_eq_sum_single]
    rfl
  rw [htime, hspace, totalTimeDeriv]

/-- Velocity partial derivative of `totalTimeDeriv f` equals `∂f/∂x_ν`. -/
theorem velPartial_totalTimeDeriv (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (ν : Fin N) :
    velPartial (totalTimeDeriv f) t x v ν = partialDeriv (f t) x ν := by
  let Llin : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    ∑ j : Fin N, partialDeriv (f t) x j • EuclideanSpace.proj j
  have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ f s x) t)
      (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) v :=
    hasFDerivAt_const _ v
  have hsum : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin N) ↦
        ∑ j : Fin N, partialDeriv (f t) x j * u j) Llin v := by
    have hterm : ∀ j : Fin N, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦
        partialDeriv (f t) x j * u j)
        (partialDeriv (f t) x j •
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) v := fun j ↦
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.const_mul
        (partialDeriv (f t) x j)
    simpa [Llin] using HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hlin : HasFDerivAt (fun u ↦ deriv (fun s ↦ f s x) t +
      ∑ j : Fin N, partialDeriv (f t) x j * u j) Llin v := by
    have hadd : HasFDerivAt ((fun _ ↦ deriv (fun s ↦ f s x) t) +
        fun u ↦ ∑ j : Fin N, partialDeriv (f t) x j * u j) Llin v := by
      simpa only [zero_add] using hconst.add hsum
    exact hadd
  have heval : Llin (EuclideanSpace.single ν 1) = partialDeriv (f t) x ν := by
    simp [Llin, PiLp.proj_apply, PiLp.single_apply]
  rw [velPartial_apply]
  change fderiv ℝ (fun u ↦ deriv (fun s ↦ f s x) t +
      ∑ j : Fin N, partialDeriv (f t) x j * u j) v
      (EuclideanSpace.single ν 1) = _
  rw [hlin.fderiv, heval]

/-- Near a point where `uncurry f` is differentiable, `totalTimeDeriv f s (y, v)` equals the
directional derivative `fderiv ℝ (uncurry f) (s, y) (1, v)`. -/
theorem totalTimeDeriv_eq_fderiv_uncurry
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {s : ℝ} {y v : EuclideanSpace ℝ (Fin N)}
    (hf : DifferentiableAt ℝ (uncurry f) (s, y)) :
    totalTimeDeriv f s (y, v) = fderiv ℝ (uncurry f) (s, y) (1, v) := by
  have hsplit : ((1 : ℝ), v) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) + ((0 : ℝ), v) := by
    ext <;> simp
  rw [hsplit, map_add]
  have htime : fderiv ℝ (uncurry f) (s, y) (1, 0) = deriv (fun r ↦ f r y) s := by
    have hline : HasDerivAt (fun r : ℝ ↦ (r, y)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have ht : HasDerivAt (fun r ↦ f r y)
        (fderiv ℝ (uncurry f) (s, y) (1, 0)) s := by
      change HasDerivAt (uncurry f ∘ fun r : ℝ ↦ (r, y)) _ s
      exact hf.hasFDerivAt.comp_hasDerivAt s hline
    exact ht.deriv.symm
  have hspace : fderiv ℝ (uncurry f) (s, y) (0, v) =
      ∑ j : Fin N, partialDeriv (f s) y j * v j := by
    have hfd : HasFDerivAt (fun z ↦ uncurry f (s, z))
        ((fderiv ℝ (uncurry f) (s, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))) y :=
      hf.hasFDerivAt.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
    have hslice : fderiv ℝ (f s) y v = fderiv ℝ (uncurry f) (s, y) (0, v) := by
      simpa using congrArg (fun L ↦ L v) hfd.fderiv
    rw [← hslice, clm_apply_eq_sum_single]
    rfl
  rw [htime, hspace, totalTimeDeriv]

/-- Gauge invariance of the Euler--Lagrange operator: for any `C²` function `f(t, x)` and
differentiable curve `γ`, the Euler--Lagrange derivative of the total time derivative `df/dt`
vanishes identically (`E_ν(df/dt) = 0`). -/
theorem eulerLagrange_totalTimeDeriv_eq_zero
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t)
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, γ t)) (ν : Fin N) :
    eulerLagrange (totalTimeDeriv f) γ t ν = 0 := by
  have hf_ev : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin N) in 𝓝 (t, γ t),
      DifferentiableAt ℝ (uncurry f) p := by
    filter_upwards [hf.eventually (by simp)] with p hp
    exact hp.differentiableAt two_ne_zero
  have hD : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) (t, γ t) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hvel_ev : (fun s ↦ velPartial (totalTimeDeriv f) s (γ s) (deriv γ s) ν) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (uncurry f) (s, γ s) (0, EuclideanSpace.single ν 1) := by
    have hcont : ContinuousAt (fun s ↦ (s, γ s)) t :=
      continuousAt_id.prodMk hγ.continuousAt
    filter_upwards [hcont.eventually hf_ev] with s hs
    rw [velPartial_totalTimeDeriv, partialDeriv_apply]
    have hfd : HasFDerivAt (fun y ↦ uncurry f (s, y))
        ((fderiv ℝ (uncurry f) (s, γ s)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))) (γ s) :=
      hs.hasFDerivAt.comp (γ s) ((hasFDerivAt_const s (γ s)).prodMk (hasFDerivAt_id (γ s)))
    simpa using congrArg (fun L ↦ L (EuclideanSpace.single ν 1)) hfd.fderiv
  have hd_vel : HasDerivAt (fun s ↦ fderiv ℝ (uncurry f) (s, γ s) (0, EuclideanSpace.single ν 1))
      (fderiv ℝ (fderiv ℝ (uncurry f)) (t, γ t) (1, deriv γ t) (0, EuclideanSpace.single ν 1))
      t := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, γ s)) ((1 : ℝ), deriv γ t) t :=
      (hasDerivAt_id t).prodMk hγ.hasDerivAt
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ (uncurry f) (s, γ s))
        (fderiv ℝ (fderiv ℝ (uncurry f)) (t, γ t) (1, deriv γ t)) t :=
      HasFDerivAt.comp_hasDerivAt t hD.hasFDerivAt hcurve
    have hclm := hcomp.clm_apply (hasDerivAt_const t ((0 : ℝ), EuclideanSpace.single ν (1 : ℝ)))
    simpa using hclm
  have hpos_ev : (fun y ↦ totalTimeDeriv f t (y, deriv γ t)) =ᶠ[𝓝 (γ t)]
      fun y ↦ fderiv ℝ (uncurry f) (t, y) (1, deriv γ t) := by
    have hcont : ContinuousAt (fun y ↦ (t, y)) (γ t) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually hf_ev] with y hy
    exact totalTimeDeriv_eq_fderiv_uncurry hy
  have hfd_pos : HasFDerivAt (fun y ↦ fderiv ℝ (uncurry f) (t, y) (1, deriv γ t))
      (((fderiv ℝ (fderiv ℝ (uncurry f)) (t, γ t)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))).flip (1, deriv γ t)) (γ t) := by
    have hin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N))) (γ t) :=
      (hasFDerivAt_const t (γ t)).prodMk (hasFDerivAt_id (γ t))
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ (uncurry f) (t, y))
        ((fderiv ℝ (fderiv ℝ (uncurry f)) (t, γ t)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N)))) (γ t) :=
      hD.hasFDerivAt.comp (γ t) hin
    have hclm := hcomp.clm_apply (hasFDerivAt_const ((1 : ℝ), deriv γ t) (γ t))
    simpa using hclm
  have hpos_val : posPartial (totalTimeDeriv f) t (γ t) (deriv γ t) ν =
      fderiv ℝ (fderiv ℝ (uncurry f)) (t, γ t) (0, EuclideanSpace.single ν 1) (1, deriv γ t) := by
    rw [posPartial_apply, hpos_ev.fderiv_eq, hfd_pos.fderiv]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ (uncurry f) (t, γ t) :=
    hf.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)
  rw [eulerLagrange, hvel_ev.deriv_eq, hd_vel.deriv, hpos_val,
    hsymm.eq (1, deriv γ t) (0, EuclideanSpace.single ν 1), sub_self]

/-- Two time-dependent Lagrangians `L₁` and `L₂` are gauge equivalent (`L₁ ≃ L₂`) if their
difference is the total time derivative `df/dt` of a `C²` function `f(t, x)`. -/
@[expose] def LagrangianEquiv
    (L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiff ℝ 2 (uncurry f) ∧
      ∀ t x v, L₁ t (x, v) - L₂ t (x, v) = totalTimeDeriv f t (x, v)

/-- Definitional formula for `LagrangianEquiv`. -/
theorem lagrangianEquiv_def
    (L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) :
    LagrangianEquiv L₁ L₂ =
      (∃ f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ 2 (uncurry f) ∧
          ∀ t x v, L₁ t (x, v) - L₂ t (x, v) = totalTimeDeriv f t (x, v)) := by rfl

/-- Characterization of `LagrangianEquiv`. -/
@[simp]
theorem lagrangianEquiv_iff
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} :
    LagrangianEquiv L₁ L₂ ↔
      ∃ f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ 2 (uncurry f) ∧
          ∀ t x v, L₁ t (x, v) - L₂ t (x, v) = totalTimeDeriv f t (x, v) := Iff.rfl

/-- Gauge-equivalent `C²` Lagrangians have identical Euler--Lagrange derivatives along any `C²`
curve. -/
theorem eulerLagrange_eq_of_lagrangianEquiv
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (heq : LagrangianEquiv L₁ L₂)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₁ : ContDiffAt ℝ 2 (uncurry L₁) (t, (γ t, deriv γ t)))
    (hL₂ : ContDiffAt ℝ 2 (uncurry L₂) (t, (γ t, deriv γ t))) (ν : Fin N) :
    eulerLagrange L₁ γ t ν = eulerLagrange L₂ γ t ν := by
  obtain ⟨f, hf, hdiff⟩ := heq
  have hfun : (fun s xv ↦ L₁ s xv - L₂ s xv) = totalTimeDeriv f := by
    ext s ⟨x, v⟩
    exact hdiff s x v
  have hsub : eulerLagrange L₁ γ t ν - eulerLagrange L₂ γ t ν = 0 := by
    rw [← eulerLagrange_sub hγ hL₁ hL₂ ν, hfun]
    exact eulerLagrange_totalTimeDeriv_eq_zero (hγ.differentiableAt two_ne_zero)
      (hf.contDiffAt) ν
  exact sub_eq_zero.mp hsub

/-! ### 4. Jet Variations, Transpositional Relations, and First Variation of Action -/

/-- The transpositional defect `δv(t) - d(δx)/dt` of a jet variation `(δx, δv)` at time `t`. -/
@[expose] noncomputable def transpositionalDefect
    (δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  δv t - deriv δx t

/-- Definitional formula for `transpositionalDefect`. -/
theorem transpositionalDefect_def
    (δx δv : ℝ → EuclideanSpace ℝ (Fin N)) :
    transpositionalDefect δx δv = fun t ↦ δv t - deriv δx t := by rfl

/-- Pointwise evaluation of `transpositionalDefect`. -/
@[simp, grind =]
theorem transpositionalDefect_apply
    (δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    transpositionalDefect δx δv t = δv t - deriv δx t := by rfl

/-- A jet variation `(δx, δv)` satisfies the linear transpositional relation
`δv(t) - d(δx)/dt = A(t) δx(t)` at time `t`. -/
@[expose] def SatisfiesTranspositionalRel
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) : Prop :=
  ∀ j : Fin N, transpositionalDefect δx δv t j = (A t *ᵥ (δx t).ofLp) j

/-- Definitional formula for `SatisfiesTranspositionalRel`. -/
theorem satisfiesTranspositionalRel_def
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    SatisfiesTranspositionalRel A δx δv t =
      (∀ j : Fin N, transpositionalDefect δx δv t j = (A t *ᵥ (δx t).ofLp) j) := by rfl

/-- Componentwise characterization of `SatisfiesTranspositionalRel`. -/
@[simp]
theorem satisfiesTranspositionalRel_iff
    {A : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} :
    SatisfiesTranspositionalRel A δx δv t ↔
      ∀ j : Fin N, δv t j - deriv δx t j = ∑ ν : Fin N, A t j ν * δx t ν := by
  simp [SatisfiesTranspositionalRel, transpositionalDefect_apply, Matrix.mulVec, dotProduct]

/-- Pointwise first variation `δL(t) = ∑_k (∂L/∂x_k δx_k + ∂L/∂v_k δv_k)` of a Lagrangian `L`
along a curve `γ` and jet variation `(δx, δv)`. -/
@[expose] noncomputable def lagrangianVariation
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  ∑ k : Fin N,
    (posPartial L t (γ t) (deriv γ t) k * δx t k +
      velPartial L t (γ t) (deriv γ t) k * δv t k)

/-- Definitional formula for `lagrangianVariation`. -/
theorem lagrangianVariation_def
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    lagrangianVariation L γ δx δv t =
      ∑ k : Fin N,
        (posPartial L t (γ t) (deriv γ t) k * δx t k +
          velPartial L t (γ t) (deriv γ t) k * δv t k) := by rfl

/-- First variation `δF = ∫_{t₀}^{t₁} δL(t) dt` of the action functional along a jet variation
`(δx, δv)`. -/
noncomputable def actionVariation
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, lagrangianVariation L γ δx δv t

/-- Definitional formula for `actionVariation`. -/
theorem actionVariation_def
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (t₀ t₁ : ℝ) :
    actionVariation L γ δx δv t₀ t₁ = ∫ t in t₀..t₁, lagrangianVariation L γ δx δv t := by rfl

/-! ### 5. Modified Euler--Lagrange Operator `D_ν` -/

/-- The modified Euler--Lagrange operator
`D_ν L = E_ν L - ∑_j A_{j ν} (∂L/∂v_j) = (E L - Aᵀ ∂L/∂v)_ν`
associated with a transpositional matrix `A(t)`. -/
noncomputable def modifiedEulerLagrange
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (ν : Fin N) : ℝ :=
  eulerLagrange L γ t ν - ∑ j : Fin N, A t j ν * velPartial L t (γ t) (deriv γ t) j

/-- Definitional formula for `modifiedEulerLagrange`. -/
theorem modifiedEulerLagrange_def
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    modifiedEulerLagrange A L γ t = fun ν ↦
      eulerLagrange L γ t ν - ∑ j : Fin N, A t j ν * velPartial L t (γ t) (deriv γ t) j := by rfl

/-- Vector-valued modified Euler--Lagrange operator `D L : Fin N → ℝ`. -/
noncomputable def modifiedEulerLagrangeVec
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) : Fin N → ℝ :=
  fun ν ↦ modifiedEulerLagrange A L γ t ν

/-- Definitional formula for `modifiedEulerLagrangeVec`. -/
theorem modifiedEulerLagrangeVec_def
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    modifiedEulerLagrangeVec A L γ t = fun ν ↦ modifiedEulerLagrange A L γ t ν := by rfl

/-- Componentwise evaluation of `modifiedEulerLagrangeVec`. -/
@[simp, grind =]
theorem modifiedEulerLagrangeVec_apply
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (ν : Fin N) :
    modifiedEulerLagrangeVec A L γ t ν = modifiedEulerLagrange A L γ t ν := by rfl

/-- Vector identity `D L = E L - Aᵀ (∂L/∂v)`. -/
theorem modifiedEulerLagrangeVec_eq_sub_transpose_mulVec
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    modifiedEulerLagrangeVec A L γ t =
      eulerLagrangeVec L γ t - (A t)ᵀ *ᵥ velGrad L t (γ t) (deriv γ t) := by
  ext ν
  simp [modifiedEulerLagrangeVec, modifiedEulerLagrange, Matrix.mulVec, dotProduct]

/-- When `A = 0`, the modified operator `D_ν` coincides with `E_ν`. -/
@[simp]
theorem modifiedEulerLagrange_zero_matrix
    (L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (ν : Fin N) :
    modifiedEulerLagrange (fun _ ↦ 0) L γ t ν = eulerLagrange L γ t ν := by
  simp [modifiedEulerLagrange]

/-- `modifiedEulerLagrange` of the zero Lagrangian vanishes. -/
@[simp]
theorem modifiedEulerLagrange_zero
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (ν : Fin N) :
    modifiedEulerLagrange A (fun _ _ ↦ (0 : ℝ)) γ t ν = 0 := by
  simp [modifiedEulerLagrange]

/-- Continuity of `s ↦ modifiedEulerLagrange A L γ s ν`. -/
theorem continuousAt_modifiedEulerLagrange
    {A : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} {ν : Fin N}
    (hA : ∀ j, ContinuousAt (fun s ↦ A s j ν) t)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) :
    ContinuousAt (fun s ↦ modifiedEulerLagrange A L γ s ν) t := by
  have h1 := continuousAt_eulerLagrange hγ hL ν
  have h2 : ContinuousAt (fun s ↦ ∑ j : Fin N, A s j ν * velPartial L s (γ s) (deriv γ s) j) t :=
    tendsto_finsetSum Finset.univ fun j _ ↦
      (hA j).mul (contDiffAt_velPartial hγ hL j).continuousAt
  exact h1.sub h2

/-- Additivity of `modifiedEulerLagrange`. -/
theorem modifiedEulerLagrange_add
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₁ : ContDiffAt ℝ 2 (uncurry L₁) (t, (γ t, deriv γ t)))
    (hL₂ : ContDiffAt ℝ 2 (uncurry L₂) (t, (γ t, deriv γ t))) (ν : Fin N) :
    modifiedEulerLagrange A (fun s xv ↦ L₁ s xv + L₂ s xv) γ t ν =
      modifiedEulerLagrange A L₁ γ t ν + modifiedEulerLagrange A L₂ γ t ν := by
  simp only [modifiedEulerLagrange]
  rw [eulerLagrange_add hγ hL₁ hL₂ ν]
  have hsum : ∑ j : Fin N, A t j ν *
      velPartial (fun s xv ↦ L₁ s xv + L₂ s xv) t (γ t) (deriv γ t) j =
      (∑ j : Fin N, A t j ν * velPartial L₁ t (γ t) (deriv γ t) j) +
        ∑ j : Fin N, A t j ν * velPartial L₂ t (γ t) (deriv γ t) j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [velPartial_add (differentiableAt_vel_of_uncurry (hL₁.differentiableAt two_ne_zero))
      (differentiableAt_vel_of_uncurry (hL₂.differentiableAt two_ne_zero)) j, mul_add]
  rw [hsum]
  ring

/-- Subtraction rule for `modifiedEulerLagrange`. -/
theorem modifiedEulerLagrange_sub
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL₁ : ContDiffAt ℝ 2 (uncurry L₁) (t, (γ t, deriv γ t)))
    (hL₂ : ContDiffAt ℝ 2 (uncurry L₂) (t, (γ t, deriv γ t))) (ν : Fin N) :
    modifiedEulerLagrange A (fun s xv ↦ L₁ s xv - L₂ s xv) γ t ν =
      modifiedEulerLagrange A L₁ γ t ν - modifiedEulerLagrange A L₂ γ t ν := by
  simp only [modifiedEulerLagrange]
  rw [eulerLagrange_sub hγ hL₁ hL₂ ν]
  have hsum : ∑ j : Fin N, A t j ν *
      velPartial (fun s xv ↦ L₁ s xv - L₂ s xv) t (γ t) (deriv γ t) j =
      (∑ j : Fin N, A t j ν * velPartial L₁ t (γ t) (deriv γ t) j) -
        ∑ j : Fin N, A t j ν * velPartial L₂ t (γ t) (deriv γ t) j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [velPartial_sub (differentiableAt_vel_of_uncurry (hL₁.differentiableAt two_ne_zero))
      (differentiableAt_vel_of_uncurry (hL₂.differentiableAt two_ne_zero)) j, mul_sub]
  rw [hsum]
  ring

/-- Product rule for `modifiedEulerLagrange` with a time-dependent multiplier `c(t)`:
`D_ν(c · L) = c · D_ν L + c' · ∂L/∂v_ν`. -/
theorem modifiedEulerLagrange_mul_timeFn
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ) {c : ℝ → ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hc : DifferentiableAt ℝ c t)
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) (ν : Fin N) :
    modifiedEulerLagrange A (fun s xv ↦ c s * L s xv) γ t ν =
      c t * modifiedEulerLagrange A L γ t ν + deriv c t * velPartial L t (γ t) (deriv γ t) ν := by
  simp only [modifiedEulerLagrange]
  rw [eulerLagrange_mul_timeFn hc hγ hL ν]
  have hsum : ∑ j : Fin N, A t j ν *
      velPartial (fun s xv ↦ c s * L s xv) t (γ t) (deriv γ t) j =
      c t * ∑ j : Fin N, A t j ν * velPartial L t (γ t) (deriv γ t) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [velPartial_mul_timeFn c
      (differentiableAt_vel_of_uncurry (hL.differentiableAt two_ne_zero)) j]
    ring
  rw [hsum]
  ring

/-- Constant-scalar linearity of `modifiedEulerLagrange`. -/
theorem modifiedEulerLagrange_const_mul
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) (ν : Fin N) :
    modifiedEulerLagrange A (fun s xv ↦ a * L s xv) γ t ν =
      a * modifiedEulerLagrange A L γ t ν := by
  simpa using modifiedEulerLagrange_mul_timeFn A (c := fun _ ↦ a) (differentiableAt_const a)
    hγ hL ν

/-- Finite-sum linearity of `modifiedEulerLagrange`. -/
theorem modifiedEulerLagrange_sum {ι : Type*} (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (s : Finset ι)
    {L : ι → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ∀ i ∈ s, ContDiffAt ℝ 2 (uncurry (L i)) (t, (γ t, deriv γ t))) (ν : Fin N) :
    modifiedEulerLagrange A (fun r xv ↦ ∑ i ∈ s, L i r xv) γ t ν =
      ∑ i ∈ s, modifiedEulerLagrange A (L i) γ t ν := by
  simp only [modifiedEulerLagrange]
  rw [eulerLagrange_sum s hγ hL ν]
  have hsum : ∑ j : Fin N, A t j ν *
      velPartial (fun r xv ↦ ∑ i ∈ s, L i r xv) t (γ t) (deriv γ t) j =
      ∑ i ∈ s, ∑ j : Fin N, A t j ν * velPartial (L i) t (γ t) (deriv γ t) j := by
    calc ∑ j : Fin N, A t j ν * velPartial (fun r xv ↦ ∑ i ∈ s, L i r xv) t (γ t) (deriv γ t) j
        = ∑ j : Fin N, ∑ i ∈ s, A t j ν * velPartial (L i) t (γ t) (deriv γ t) j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [velPartial_sum s (fun i hi ↦
            differentiableAt_vel_of_uncurry ((hL i hi).differentiableAt two_ne_zero)) j,
            Finset.mul_sum]
      _ = ∑ i ∈ s, ∑ j : Fin N, A t j ν * velPartial (L i) t (γ t) (deriv γ t) j :=
          Finset.sum_comm
  rw [hsum, Finset.sum_sub_distrib]

/-- Full Leibniz rule for `modifiedEulerLagrange`:
`D_ν(f g) = (D_ν f) g + f (D_ν g) + (∂f/∂v_ν) (dg/dt) + (df/dt) (∂g/∂v_ν)`. -/
theorem modifiedEulerLagrange_mul
    (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    {f g : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, (γ t, deriv γ t)))
    (hg : ContDiffAt ℝ 2 (uncurry g) (t, (γ t, deriv γ t))) (ν : Fin N) :
    modifiedEulerLagrange A (fun s xv ↦ f s xv * g s xv) γ t ν =
      modifiedEulerLagrange A f γ t ν * g t (γ t, deriv γ t) +
        f t (γ t, deriv γ t) * modifiedEulerLagrange A g γ t ν +
        velPartial f t (γ t) (deriv γ t) ν * deriv (fun s ↦ g s (γ s, deriv γ s)) t +
        deriv (fun s ↦ f s (γ s, deriv γ s)) t * velPartial g t (γ t) (deriv γ t) ν := by
  simp only [modifiedEulerLagrange]
  rw [eulerLagrange_mul hγ hf hg ν]
  have hsum : ∑ j : Fin N, A t j ν *
      velPartial (fun s xv ↦ f s xv * g s xv) t (γ t) (deriv γ t) j =
      (∑ j : Fin N, A t j ν * velPartial f t (γ t) (deriv γ t) j) * g t (γ t, deriv γ t) +
        f t (γ t, deriv γ t) * ∑ j : Fin N, A t j ν * velPartial g t (γ t) (deriv γ t) j := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [velPartial_mul (differentiableAt_vel_of_uncurry (hf.differentiableAt two_ne_zero))
      (differentiableAt_vel_of_uncurry (hg.differentiableAt two_ne_zero)) j]
    ring
  rw [hsum]
  ring

/-! ### 6. Constraint Jacobians, Extended Lagrangians, and Chetaev Conditions -/

/-- The `N × N` velocity Jacobian matrix `W_{i j} = ∂L_i/∂v_j` of a family `Lfam` of `N`
Lagrangian functions. -/
@[expose] noncomputable def velocityJacobian
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ velPartial (Lfam i) t x v j

/-- Definitional formula for `velocityJacobian`. -/
theorem velocityJacobian_def
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) :
    velocityJacobian Lfam t x v = Matrix.of fun i j ↦ velPartial (Lfam i) t x v j := by
  rfl

/-- Entrywise evaluation of `velocityJacobian`. -/
@[simp, grind =]
theorem velocityJacobian_apply
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    velocityJacobian Lfam t x v i j = velPartial (Lfam i) t x v j := by
  rfl

/-- The `N × N` Euler--Lagrange matrix `Ω_{i j} = E_j L_i` of a family `Lfam` along a curve
`γ` at time `t`. -/
@[expose] noncomputable def eulerLagrangeMatrix
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ eulerLagrange (Lfam i) γ t j

/-- Definitional formula for `eulerLagrangeMatrix`. -/
theorem eulerLagrangeMatrix_def
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    eulerLagrangeMatrix Lfam γ t = Matrix.of fun i j ↦ eulerLagrange (Lfam i) γ t j := by
  rfl

/-- Entrywise evaluation of `eulerLagrangeMatrix`. -/
@[simp, grind =]
theorem eulerLagrangeMatrix_apply
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) (i j : Fin N) :
    eulerLagrangeMatrix Lfam γ t i j = eulerLagrange (Lfam i) γ t j := by
  rfl

/-- Zero-padding an `M`-vector of multipliers to an `N`-vector `(μ_1, ..., μ_M, 0, ..., 0)` for
`M ≤ N`. -/
def padMultipliers (_hMN : M ≤ N) (μ : Fin M → ℝ) : Fin N → ℝ :=
  fun i ↦ if h : i.1 < M then μ ⟨i.1, h⟩ else 0

/-- Definitional formula for `padMultipliers`. -/
theorem padMultipliers_def (hMN : M ≤ N) (μ : Fin M → ℝ) :
    padMultipliers hMN μ = fun i ↦ if h : i.1 < M then μ ⟨i.1, h⟩ else 0 := by
  rfl

/-- Evaluation of `padMultipliers` on constraint indices `i < M`. -/
@[simp]
theorem padMultipliers_castLE (hMN : M ≤ N) (μ : Fin M → ℝ) (α : Fin M) :
    padMultipliers hMN μ (Fin.castLE hMN α) = μ α := by
  simp [padMultipliers, α.isLt]

/-- Evaluation of `padMultipliers` on auxiliary indices `M ≤ i`. -/
theorem padMultipliers_of_ge (hMN : M ≤ N) (μ : Fin M → ℝ) {i : Fin N} (hi : M ≤ i.1) :
    padMultipliers hMN μ i = 0 := by
  have hlt : ¬ i.1 < M := Nat.not_lt.mpr hi
  simp [padMultipliers, hlt]

/-- Multiplying the transpose of a velocity Jacobian `W` by a zero-padded multiplier vector
recovers the constraint-weighted gradient sum `∑ α : Fin M, μ α * ∂L_α/∂v_ν`. -/
theorem transpose_mulVec_padMultipliers (hMN : M ≤ N)
    (W : Matrix (Fin N) (Fin N) ℝ) (μ : Fin M → ℝ) (ν : Fin N) :
    (Wᵀ *ᵥ padMultipliers hMN μ) ν = ∑ α : Fin M, μ α * W (Fin.castLE hMN α) ν := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ i : Fin N, Wᵀ ν i * padMultipliers hMN μ i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < M), W i ν * padMultipliers hMN μ i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.1 < M
    · simp [h]
    · simp [h, padMultipliers]
  rw [hsplit]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro α _
    refine ⟨Fin.castLE hMN α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.isLt⟩, ?_⟩
    ext; rfl
  · intro i hi
    have hlt : i.1 < M := (Finset.mem_filter.mp hi).2
    have hcast : Fin.castLE hMN ⟨i.1, hlt⟩ = i := Fin.ext rfl
    have hpad : padMultipliers hMN μ i = μ ⟨i.1, hlt⟩ := by
      simpa only [hcast] using padMultipliers_castLE hMN μ ⟨i.1, hlt⟩
    rw [hpad]
    conv_rhs => rw [hcast]
    ring

/-- The extended Lagrangian
`L(t, x, v) = L₀(t, x, v) - ∑_{α < M} λ_α(t) L_α(t, x, v) - ∑_{M ≤ j < N} λ⁰_j L_j(t, x, v)`
with time-dependent Lagrange multipliers `λ_α(t)` and auxiliary constants `λ⁰_j`. -/
@[expose] noncomputable def extendedLagrangian (hMN : M ≤ N)
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (lam : Fin M → ℝ → ℝ) (lam0 : Fin N → ℝ)
    (t : ℝ) (xv : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) : ℝ :=
  L₀ t xv -
    (∑ α : Fin M, lam α t * Lfam (Fin.castLE hMN α) t xv) -
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1), lam0 j * Lfam j t xv)

/-- Definitional formula for `extendedLagrangian`. -/
theorem extendedLagrangian_def (hMN : M ≤ N)
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (lam : Fin M → ℝ → ℝ) (lam0 : Fin N → ℝ)
    (t : ℝ) (xv : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    extendedLagrangian hMN L₀ Lfam lam lam0 t xv =
      L₀ t xv -
        (∑ α : Fin M, lam α t * Lfam (Fin.castLE hMN α) t xv) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1), lam0 j * Lfam j t xv) := by
  rfl

/-- Total variation `δL` of the extended Lagrangian including multiplier variations `δλ_k`:
`δL = ∑_k (-L_k δλ_k) + ∑_j (∂L/∂x_j δx_j + ∂L/∂v_j δv_j)`. -/
noncomputable def extendedLagrangianVariation (hMN : M ≤ N)
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (lam : Fin M → ℝ → ℝ) (lam0 : Fin N → ℝ)
    (γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (δlam : Fin M → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ α : Fin M, -(Lfam (Fin.castLE hMN α) t (γ t, deriv γ t)) * δlam α t) +
    lagrangianVariation (extendedLagrangian hMN L₀ Lfam lam lam0) γ δx δv t

/-- Definitional formula for `extendedLagrangianVariation`. -/
theorem extendedLagrangianVariation_def (hMN : M ≤ N)
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (lam : Fin M → ℝ → ℝ) (lam0 : Fin N → ℝ)
    (γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)) (δlam : Fin M → ℝ → ℝ) (t : ℝ) :
    extendedLagrangianVariation hMN L₀ Lfam lam lam0 γ δx δv δlam t =
      (∑ α : Fin M, -(Lfam (Fin.castLE hMN α) t (γ t, deriv γ t)) * δlam α t) +
        lagrangianVariation (extendedLagrangian hMN L₀ Lfam lam lam0) γ δx δv t := by
  rfl

/-- The Chetaev condition for ideal (perfect) constraints:
`∑_k (∂L_α/∂v_k) δx_k = 0` for all `α : Fin M`. -/
@[expose] def ChetaevCondition
    (Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v w : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ α : Fin M, ∑ k : Fin N, velPartial (Lc α) t x v k * w k = 0

/-- Definitional formula for `ChetaevCondition`. -/
theorem chetaevCondition_def
    (Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v w : EuclideanSpace ℝ (Fin N)) :
    ChetaevCondition Lc t x v w =
      (∀ α : Fin M, ∑ k : Fin N, velPartial (Lc α) t x v k * w k = 0) := by
  rfl

/-- Characterization of `ChetaevCondition`. -/
@[simp]
theorem chetaevCondition_iff
    {Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {t : ℝ} {x v w : EuclideanSpace ℝ (Fin N)} :
    ChetaevCondition Lc t x v w ↔
      ∀ α : Fin M, ∑ k : Fin N, velPartial (Lc α) t x v k * w k = 0 := Iff.rfl

end Papers.arxiv_1402_5827
