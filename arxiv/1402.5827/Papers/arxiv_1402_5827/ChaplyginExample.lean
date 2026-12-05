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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1402_5827.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Example 4: Appell--Hamel Wheel--Drum Chaplygin System

Formalization of the five-dimensional wheel--drum mechanical system of Appell and Hamel studied as
a classical Chaplygin system, proved under standard Lean axioms.

## Source correspondence (`arXiv:1402.5827v1`, Section 8.1, Example 4, lines 3081--3220)

- Coordinates, original Lagrangian, nonlinear velocity identity, and coordinate Lagrangian `L̃`:
  `chaplyginVec`, `chaplyginOrigLagrangian`, `chaplyginLagrangian`,
  `chaplyginOrigLagrangian_sub_chaplyginLagrangian`, `chaplygin_nonlinear_constraint_sq`,
  `chaplygin_nonlinear_constraint_sqrt`.
- Constraints `l₁, l₂, l₃`, auxiliary frame `L₄, L₅`, Jacobian `W₁`, `det W₁ = 1`,
  Euler--Lagrange matrix `Ω₁`, transpositional matrix `A = W₁⁻¹ Ω₁`, and transpositional relations
  `\eqref{449}`: `chaplyginL1`--`chaplyginL5`, `chaplyginConstraintFam`, `chaplyginW1`,
  `velocityJacobian_chaplyginConstraintFam`, `det_chaplyginW1`, `chaplyginW1_inv_eq`,
  `chaplyginA`, `eulerLagrangeMatrix_chaplyginConstraintFam`, `chaplyginW1_inv_mul_omega1`,
  `chaplyginTranspositionalRel_iff`, `chaplyginTranspositionalRel_row1_printed_ne`.
- Reduced Lagrangian `L* = L̃|_{l=0}`, momenta `Ψ_α`, and exact generalized Chaplygin equations
  `\eqref{001}` for both literal (`σ = ρ`) and physical (`σ = -ρ`) constraints:
  `chaplyginConstraintVel`, `chaplyginReducedLagrangian`, `chaplyginReducedLagrangian_eq`,
  `chaplyginReducedLagrangian_literal`, `chaplyginReducedLagrangian_physical`,
  `velPartial_chaplyginLagrangian_on_constraints`, `chaplyginRHS`, `chaplyginEquations_iff`,
  `chaplyginEquations_literal_iff`, `chaplyginEquations_physical_iff`,
  `chaplyginODE_of_physical_chaplyginEquations`.
- Printed ODE system (lines 3170--3171), first integrals, counterexample to the printed sign in
  `C₂`, and quadratures: `ChaplyginODE`, `chaplyginMomentumIntegral`,
  `hasDerivAt_chaplyginMomentumIntegral_eq_zero`, `chaplyginMomentumIntegral_eq_const`,
  `chaplyginPrintedMomentumIntegral`, `deriv_chaplyginPrintedMomentumIntegral`,
  `chaplyginCounterexample_solves_ODE`, `chaplyginCounterexample_printed_not_const`,
  `chaplyginEnergyIntegral`, `hasDerivAt_chaplyginEnergyIntegral_eq_zero`,
  `chaplyginEnergyIntegral_eq_const`, `chaplygin_deriv_y1_eq`, `chaplygin_y1_integral`,
  `chaplygin_quadrature_y2_sq`, `chaplygin_quadrature_y2_div_sqrt`.
- Degenerate `ρ = 0` case and Hamel limit (`m₁ = J = C = 0`): `chaplyginODE_rho_zero_iff`,
  `chaplyginODE_rho_zero_solution`, `chaplyginODE_hamel_iff`,
  `chaplyginODE_hamel_rho_zero_degenerate`, `chaplyginODE_hamel_rho_ne_zero`,
  `chaplyginODE_hamel_rho_zero_unbounded_below`, `chaplyginODE_hamel_rho_pos_bounded`.

## Formalization notes (`arXiv:1402.5827v1`, Example 4)

- Line 3127 prints `x₃ = φ̇` instead of `x₃ = φ` (lines 3131 and 3142 use `ẋ₃ = φ̇`).
- Lines 3113--3122 vs. lines 3131--3142: rewriting in `(x₁, x₂, x₃, y₁, y₂)` changes the
  potential `-m g z` to `-(m g / b) y₂` and flips the sign of `ρ` in `l₁` and `l₂`. Under the
  literal constraints (`σ = ρ`), `L̃|_{l=0}` has `ẏ₁²/2` coefficient `(m + 3 m₁) ρ² + J` and
  Chaplygin coupling `(m + 2 m₁) ρ` (with `+ C` in the `ÿ₂` inertia). Under the physical
  constraints (`σ = -ρ`) with `J = A + m₁ ρ²`, `L̃|_{l=0}` has `ẏ₁²/2` coefficient `m ρ² + A` and
  matches lines 3170--3171 up to relabeling `A ↔ J` and restoring `+ C` in line 3171.
- Line 3148 prints a stray minus sign in `L* = -L̃|_{l=0}` and a stray factor `m` in
  `m(a² + b²)m + a² m₁ + C` on line 3149. Line 3172 writes `(m + 2 m₁) ρ² + J ≠ 0` while lines
  3170 and 3175 use `m ρ² + J`.
- Line 3175 prints `C₂ = ẏ₁ exp(- a ρ m y₂ / (b (m ρ² + J)))` with a minus sign; the conserved
  quantity of lines 3170--3171 has a plus sign `+ a ρ m y₂ / (b (m ρ² + J))`.
- Lines 3182--3184 swap the factor `2` between the two quadrature exponents, propagate the wrong
  sign from line 3175, and write `C₃` instead of `C₂²` inside the square root; line 3189 (`ρ = 0`)
  correspondingly writes `J C₃` instead of `b² J C₂²`.
- Line 3212 prints `+(a / b) cos y₁ (ẏ₁ δy₂ - ẏ₂ δy₁)` in the second transpositional relation,
  whereas `(A δq)₂` from line 3162 has the opposite sign `-(a / b) cos y₁ (ẏ₁ δy₂ - ẏ₂ δy₁)`.
-/

public section

open Filter Function Matrix MeasureTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_1402_5827

/-! ### 1. Five-Dimensional Coordinates, Lagrangians, and Kinematics -/

/-- Five-dimensional configuration or velocity vector `(x₁, x₂, x₃, y₁, y₂) = (x, y, φ, θ, z)` in
`EuclideanSpace ℝ (Fin 5)`. -/
def chaplyginVec (x₁ x₂ x₃ y₁ y₂ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![x₁, x₂, x₃, y₁, y₂]

/-- Definitional formula for `chaplyginVec`. -/
theorem chaplyginVec_def (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    chaplyginVec x₁ x₂ x₃ y₁ y₂ = WithLp.toLp 2 ![x₁, x₂, x₃, y₁, y₂] := by rfl

/-- Coordinate `0` (`x₁ = x`) of `chaplyginVec`. -/
@[simp, grind =] theorem chaplyginVec_zero (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    chaplyginVec x₁ x₂ x₃ y₁ y₂ 0 = x₁ := by rfl

/-- Coordinate `1` (`x₂ = y`) of `chaplyginVec`. -/
@[simp, grind =] theorem chaplyginVec_one (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    chaplyginVec x₁ x₂ x₃ y₁ y₂ 1 = x₂ := by rfl

/-- Coordinate `2` (`x₃ = φ`) of `chaplyginVec`. -/
@[simp, grind =] theorem chaplyginVec_two (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    chaplyginVec x₁ x₂ x₃ y₁ y₂ 2 = x₃ := by rfl

/-- Coordinate `3` (`y₁ = θ`) of `chaplyginVec`. -/
@[simp, grind =] theorem chaplyginVec_three (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    chaplyginVec x₁ x₂ x₃ y₁ y₂ 3 = y₁ := by rfl

/-- Coordinate `4` (`y₂ = z`) of `chaplyginVec`. -/
@[simp, grind =] theorem chaplyginVec_four (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    chaplyginVec x₁ x₂ x₃ y₁ y₂ 4 = y₂ := by rfl

private theorem hasFDerivAt_proj5 (k : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt

private theorem coord_hasDerivAt5 {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (k : Fin 5) :
    HasDerivAt (fun s ↦ γ s k) (deriv γ t k) t :=
  (hasFDerivAt_proj5 k (γ t)).comp_hasDerivAt t hγ.hasDerivAt

private theorem deriv_coord_hasDerivAt5 {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (k : Fin 5) :
    HasDerivAt (fun s ↦ deriv γ s k) (deriv (fun s ↦ deriv γ s k) t) t :=
  ((hasFDerivAt_proj5 k (deriv γ t)).comp_hasDerivAt t
    ((hγ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  ).differentiableAt.hasDerivAt

private theorem quadratic_of_second_deriv_const {y : ℝ → ℝ} {c : ℝ}
    (hy : ContDiff ℝ 2 y) (h2 : ∀ s, deriv (deriv y) s = c) :
    (∀ t, deriv y t = deriv y 0 + c * t) ∧
      (∀ t, y t = y 0 + deriv y 0 * t + (c / 2) * t ^ 2) := by
  have hy1_diff : Differentiable ℝ (deriv y) := fun r ↦
    (hy.contDiffAt.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hy' : ∀ s, deriv y s = deriv y 0 + c * s := fun s ↦ by
    have hdiff : Differentiable ℝ (fun r ↦ deriv y r - c * r) :=
      hy1_diff.sub (differentiable_id.const_mul c)
    have hd0 : ∀ r, deriv (fun u ↦ deriv y u - c * u) r = 0 := fun r ↦ by
      have hd : HasDerivAt (fun u ↦ deriv y u - c * u) (deriv (deriv y) r - c) r := by
        simpa using (hy1_diff r).hasDerivAt.fun_sub ((hasDerivAt_id r).const_mul c)
      rw [hd.deriv, h2 r, sub_self]
    have h0 := is_const_of_deriv_eq_zero hdiff hd0 s 0
    simp only [mul_zero, sub_zero] at h0
    linarith
  have hy_eq : ∀ t, y t = y 0 + deriv y 0 * t + (c / 2) * t ^ 2 := fun t ↦ by
    have hdiff : Differentiable ℝ (fun s ↦ y s - deriv y 0 * s - (c / 2) * s ^ 2) :=
      ((hy.differentiable two_ne_zero).sub (differentiable_id.const_mul _)).sub
        ((differentiable_id.pow 2).const_mul _)
    have hd0 : ∀ s, deriv (fun r ↦ y r - deriv y 0 * r - (c / 2) * r ^ 2) s = 0 := fun s ↦ by
      have hsq : HasDerivAt (fun r : ℝ ↦ (c / 2) * r ^ 2) (c * s) s := by
        refine (((hasDerivAt_id s).pow 2).const_mul (c / 2)).congr_deriv ?_
        simp only [id_eq]; ring
      have hlin : HasDerivAt (fun r : ℝ ↦ deriv y 0 * r) (deriv y 0) s := by
        simpa using (hasDerivAt_id s).const_mul (deriv y 0)
      have hd := ((hy.differentiable two_ne_zero s).hasDerivAt.fun_sub hlin).fun_sub hsq
      rw [hd.deriv, hy' s]; ring
    have h0 := is_const_of_deriv_eq_zero hdiff hd0 t 0
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    linarith
  exact ⟨hy', hy_eq⟩

/-- Original physical Lagrangian of the wheel--drum system in coordinates `(x, y, φ, θ, z)`. -/
noncomputable def chaplyginOrigLagrangian (m m₁ A C g ρ : ℝ)
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ((m + m₁) / 2) * (xv.2 0 ^ 2 + xv.2 1 ^ 2) + (m / 2) * xv.2 4 ^ 2 +
    m₁ * ρ * xv.2 3 * (sin (xv.1 3) * xv.2 0 - cos (xv.1 3) * xv.2 1) +
    ((A + m₁ * ρ ^ 2) / 2) * xv.2 3 ^ 2 + (C / 2) * xv.2 2 ^ 2 - m * g * xv.1 4

/-- Definitional formula for `chaplyginOrigLagrangian`. -/
theorem chaplyginOrigLagrangian_def (m m₁ A C g ρ : ℝ) :
    chaplyginOrigLagrangian m m₁ A C g ρ = fun _t xv ↦
      ((m + m₁) / 2) * (xv.2 0 ^ 2 + xv.2 1 ^ 2) + (m / 2) * xv.2 4 ^ 2 +
        m₁ * ρ * xv.2 3 * (sin (xv.1 3) * xv.2 0 - cos (xv.1 3) * xv.2 1) +
        ((A + m₁ * ρ ^ 2) / 2) * xv.2 3 ^ 2 + (C / 2) * xv.2 2 ^ 2 - m * g * xv.1 4 := by rfl

/-- Evaluation of `chaplyginOrigLagrangian`. -/
@[simp, grind =] theorem chaplyginOrigLagrangian_apply (m m₁ A C g ρ t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginOrigLagrangian m m₁ A C g ρ t (x, v) =
      ((m + m₁) / 2) * (v 0 ^ 2 + v 1 ^ 2) + (m / 2) * v 4 ^ 2 +
        m₁ * ρ * v 3 * (sin (x 3) * v 0 - cos (x 3) * v 1) +
        ((A + m₁ * ρ ^ 2) / 2) * v 3 ^ 2 + (C / 2) * v 2 ^ 2 - m * g * x 4 := by rfl

/-- Coordinate-form Lagrangian `L̃(y₁, y₂, ẋ₁, ẋ₂, ẋ₃, ẏ₁, ẏ₂)` of the wheel--drum system. -/
noncomputable def chaplyginLagrangian (m m₁ C J b ρ g : ℝ)
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ((m + m₁) / 2) * (xv.2 0 ^ 2 + xv.2 1 ^ 2) + (C / 2) * xv.2 2 ^ 2 + (J / 2) * xv.2 3 ^ 2 +
    (m / 2) * xv.2 4 ^ 2 + m₁ * ρ * xv.2 3 * (sin (xv.1 3) * xv.2 0 - cos (xv.1 3) * xv.2 1) -
    (m * g / b) * xv.1 4

/-- Definitional formula for `chaplyginLagrangian`. -/
theorem chaplyginLagrangian_def (m m₁ C J b ρ g : ℝ) :
    chaplyginLagrangian m m₁ C J b ρ g = fun _t xv ↦
      ((m + m₁) / 2) * (xv.2 0 ^ 2 + xv.2 1 ^ 2) + (C / 2) * xv.2 2 ^ 2 + (J / 2) * xv.2 3 ^ 2 +
        (m / 2) * xv.2 4 ^ 2 +
        m₁ * ρ * xv.2 3 * (sin (xv.1 3) * xv.2 0 - cos (xv.1 3) * xv.2 1) -
        (m * g / b) * xv.1 4 := by rfl

/-- Evaluation of `chaplyginLagrangian`. -/
@[simp, grind =] theorem chaplyginLagrangian_apply (m m₁ C J b ρ g t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginLagrangian m m₁ C J b ρ g t (x, v) =
      ((m + m₁) / 2) * (v 0 ^ 2 + v 1 ^ 2) + (C / 2) * v 2 ^ 2 + (J / 2) * v 3 ^ 2 +
        (m / 2) * v 4 ^ 2 + m₁ * ρ * v 3 * (sin (x 3) * v 0 - cos (x 3) * v 1) -
        (m * g / b) * x 4 := by rfl

/-- With `J = A + m₁ ρ²`, the original and coordinate Lagrangians have identical kinetic energy
and differ only by `m g (1 / b - 1) y₂` in the gravitational potential. -/
theorem chaplyginOrigLagrangian_sub_chaplyginLagrangian (m m₁ A C b ρ g t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginOrigLagrangian m m₁ A C g ρ t (x, v) -
        chaplyginLagrangian m m₁ C (A + m₁ * ρ ^ 2) b ρ g t (x, v) =
      m * g * (1 / b - 1) * x 4 := by
  rw [chaplyginOrigLagrangian_apply, chaplyginLagrangian_apply]; ring

/-- Quadratic Appell--Hamel velocity relation `ẋ² + ẏ² - σ² θ̇² = (a / b)² ż²` implied by the
linear rolling constraints for either sign choice of `σ` (`σ = ρ` or `σ = -ρ`). -/
theorem chaplygin_nonlinear_constraint_sq {a b σ θ vx vy vθ vz : ℝ}
    (hx : vx = (a / b) * vz * cos θ + σ * vθ * sin θ)
    (hy : vy = (a / b) * vz * sin θ - σ * vθ * cos θ) :
    vx ^ 2 + vy ^ 2 - σ ^ 2 * vθ ^ 2 = (a / b) ^ 2 * vz ^ 2 := by
  rw [hx, hy]
  linear_combination ((a / b) ^ 2 * vz ^ 2 + σ ^ 2 * vθ ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Square-root Appell--Hamel representation `ż = (b / a) √(ẋ² + ẏ² - σ² θ̇²)` for `a, b > 0`
and `ż ≥ 0`. -/
theorem chaplygin_nonlinear_constraint_sqrt {a b σ θ vx vy vθ vz : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hvz : 0 ≤ vz)
    (hx : vx = (a / b) * vz * cos θ + σ * vθ * sin θ)
    (hy : vy = (a / b) * vz * sin θ - σ * vθ * cos θ) :
    vz = (b / a) * Real.sqrt (vx ^ 2 + vy ^ 2 - σ ^ 2 * vθ ^ 2) := by
  rw [chaplygin_nonlinear_constraint_sq hx hy]
  have hnonneg : 0 ≤ (a / b) * vz := mul_nonneg (div_nonneg ha.le hb.le) hvz
  have hsq : (a / b) ^ 2 * vz ^ 2 = ((a / b) * vz) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hnonneg]
  field_simp [ha.ne', hb.ne']

/-! ### 2. Constraints `l₁, l₂, l₃`, Auxiliary Frame, `W₁`, `Ω₁`, `A`, and Transpositional Laws -/

/-- First rolling constraint `l₁ = ẋ₁ - (a / b) ẏ₂ cos y₁ - σ ẏ₁ sin y₁` (`σ = ρ` literal,
`σ = -ρ` physical). -/
noncomputable def chaplyginL1 (a b σ : ℝ)
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : ℝ :=
  xv.2 0 - (a / b) * xv.2 4 * cos (xv.1 3) - σ * xv.2 3 * sin (xv.1 3)

/-- Definitional formula for `chaplyginL1`. -/
theorem chaplyginL1_def (a b σ : ℝ) : chaplyginL1 a b σ = fun _t xv ↦
    xv.2 0 - (a / b) * xv.2 4 * cos (xv.1 3) - σ * xv.2 3 * sin (xv.1 3) := by rfl

/-- Evaluation of `chaplyginL1`. -/
@[simp, grind =] theorem chaplyginL1_apply (a b σ t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginL1 a b σ t (x, v) = v 0 - (a / b) * v 4 * cos (x 3) - σ * v 3 * sin (x 3) := by rfl

/-- Second rolling constraint `l₂ = ẋ₂ - (a / b) ẏ₂ sin y₁ + σ ẏ₁ cos y₁` (`σ = ρ` literal,
`σ = -ρ` physical). -/
noncomputable def chaplyginL2 (a b σ : ℝ)
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : ℝ :=
  xv.2 1 - (a / b) * xv.2 4 * sin (xv.1 3) + σ * xv.2 3 * cos (xv.1 3)

/-- Definitional formula for `chaplyginL2`. -/
theorem chaplyginL2_def (a b σ : ℝ) : chaplyginL2 a b σ = fun _t xv ↦
    xv.2 1 - (a / b) * xv.2 4 * sin (xv.1 3) + σ * xv.2 3 * cos (xv.1 3) := by rfl

/-- Evaluation of `chaplyginL2`. -/
@[simp, grind =] theorem chaplyginL2_apply (a b σ t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginL2 a b σ t (x, v) = v 1 - (a / b) * v 4 * sin (x 3) + σ * v 3 * cos (x 3) := by rfl

/-- Third (holonomic) thread-winding constraint `l₃ = ẋ₃ - (1 / b) ẏ₂`. -/
noncomputable def chaplyginL3 (b : ℝ)
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : ℝ :=
  xv.2 2 - (1 / b) * xv.2 4

/-- Definitional formula for `chaplyginL3`. -/
theorem chaplyginL3_def (b : ℝ) :
    chaplyginL3 b = fun _t xv ↦ xv.2 2 - (1 / b) * xv.2 4 := by rfl

/-- Evaluation of `chaplyginL3`. -/
@[simp, grind =] theorem chaplyginL3_apply (b t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginL3 b t (x, v) = v 2 - (1 / b) * v 4 := by rfl

/-- First auxiliary velocity function `L₄ = ẏ₁`. -/
noncomputable def chaplyginL4
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : ℝ := xv.2 3

/-- Evaluation of `chaplyginL4`. -/
@[simp, grind =] theorem chaplyginL4_apply (t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginL4 t (x, v) = v 3 := by rfl

/-- Second auxiliary velocity function `L₅ = ẏ₂`. -/
noncomputable def chaplyginL5
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : ℝ := xv.2 4

/-- Evaluation of `chaplyginL5`. -/
@[simp, grind =] theorem chaplyginL5_apply (t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginL5 t (x, v) = v 4 := by rfl

/-- Five-component velocity frame `(l₁, l₂, l₃, L₄, L₅)` completing the constraints to a regular
basis. -/
noncomputable def chaplyginConstraintFam (a b σ : ℝ) :
    Fin 5 → ℝ → EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) → ℝ :=
  ![chaplyginL1 a b σ, chaplyginL2 a b σ, chaplyginL3 b, chaplyginL4, chaplyginL5]

/-- Component `0` of `chaplyginConstraintFam`. -/
@[simp] theorem chaplyginConstraintFam_zero (a b σ : ℝ) :
    chaplyginConstraintFam a b σ 0 = chaplyginL1 a b σ := by rfl

/-- Component `1` of `chaplyginConstraintFam`. -/
@[simp] theorem chaplyginConstraintFam_one (a b σ : ℝ) :
    chaplyginConstraintFam a b σ 1 = chaplyginL2 a b σ := by rfl

/-- Component `2` of `chaplyginConstraintFam`. -/
@[simp] theorem chaplyginConstraintFam_two (a b σ : ℝ) :
    chaplyginConstraintFam a b σ 2 = chaplyginL3 b := by rfl

/-- Component `3` of `chaplyginConstraintFam`. -/
@[simp] theorem chaplyginConstraintFam_three (a b σ : ℝ) :
    chaplyginConstraintFam a b σ 3 = chaplyginL4 := by rfl

/-- Component `4` of `chaplyginConstraintFam`. -/
@[simp] theorem chaplyginConstraintFam_four (a b σ : ℝ) :
    chaplyginConstraintFam a b σ 4 = chaplyginL5 := by rfl

/-- Position partial derivatives of `chaplyginL1`. -/
theorem posPartial_chaplyginL1 (a b σ t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    posPartial (chaplyginL1 a b σ) t x v k =
      if k = 3 then (a / b) * v 4 * sin (x 3) - σ * v 3 * cos (x 3) else 0 := by
  have hfd := ((hasFDerivAt_const (v 0) x).fun_sub
    (((hasFDerivAt_proj5 3 x).cos).const_mul ((a / b) * v 4))).fun_sub
    (((hasFDerivAt_proj5 3 x).sin).const_mul (σ * v 3))
  rw [posPartial_apply]; simp_rw [chaplyginL1_apply]; rw [hfd.fderiv]
  fin_cases k <;> simp

/-- Velocity partial derivatives of `chaplyginL1`. -/
theorem velPartial_chaplyginL1 (a b σ t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    velPartial (chaplyginL1 a b σ) t x v k =
      ![1, 0, 0, -σ * sin (x 3), -(a / b) * cos (x 3)] k := by
  have hfd := ((hasFDerivAt_proj5 0 v).fun_sub
    (((hasFDerivAt_proj5 4 v).const_mul (a / b)).mul_const (cos (x 3)))).fun_sub
    (((hasFDerivAt_proj5 3 v).const_mul σ).mul_const (sin (x 3)))
  rw [velPartial_apply]; simp_rw [chaplyginL1_apply]; rw [hfd.fderiv]
  fin_cases k <;> simp <;> ring

/-- Position partial derivatives of `chaplyginL2`. -/
theorem posPartial_chaplyginL2 (a b σ t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    posPartial (chaplyginL2 a b σ) t x v k =
      if k = 3 then -((a / b) * v 4 * cos (x 3)) - σ * v 3 * sin (x 3) else 0 := by
  have hfd := ((hasFDerivAt_const (v 1) x).fun_sub
    (((hasFDerivAt_proj5 3 x).sin).const_mul ((a / b) * v 4))).fun_add
    (((hasFDerivAt_proj5 3 x).cos).const_mul (σ * v 3))
  rw [posPartial_apply]; simp_rw [chaplyginL2_apply]; rw [hfd.fderiv]
  fin_cases k <;> simp
  ring

/-- Velocity partial derivatives of `chaplyginL2`. -/
theorem velPartial_chaplyginL2 (a b σ t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    velPartial (chaplyginL2 a b σ) t x v k =
      ![0, 1, 0, σ * cos (x 3), -(a / b) * sin (x 3)] k := by
  have hfd := ((hasFDerivAt_proj5 1 v).fun_sub
    (((hasFDerivAt_proj5 4 v).const_mul (a / b)).mul_const (sin (x 3)))).fun_add
    (((hasFDerivAt_proj5 3 v).const_mul σ).mul_const (cos (x 3)))
  rw [velPartial_apply]; simp_rw [chaplyginL2_apply]; rw [hfd.fderiv]
  fin_cases k <;> simp <;> ring

private theorem velPartial_chaplyginL3 (b t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    velPartial (chaplyginL3 b) t x v k = ![0, 0, 1, 0, -(1 / b)] k := by
  have hfd := (hasFDerivAt_proj5 2 v).fun_sub ((hasFDerivAt_proj5 4 v).const_mul (1 / b))
  rw [velPartial_apply]; simp_rw [chaplyginL3_apply]; rw [hfd.fderiv]; fin_cases k <;> simp

private theorem velPartial_chaplyginL4 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    velPartial chaplyginL4 t x v k = ![(0 : ℝ), 0, 0, 1, 0] k := by
  rw [velPartial_apply]; simp_rw [chaplyginL4_apply]; rw [(hasFDerivAt_proj5 3 v).fderiv]
  fin_cases k <;> simp

private theorem velPartial_chaplyginL5 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    velPartial chaplyginL5 t x v k = ![(0 : ℝ), 0, 0, 0, 1] k := by
  rw [velPartial_apply]; simp_rw [chaplyginL5_apply]; rw [(hasFDerivAt_proj5 4 v).fderiv]
  fin_cases k <;> simp

/-- Unit upper-triangular `5 × 5` velocity Jacobian `W₁` of `(l₁, l₂, l₃, L₄, L₅)`. -/
noncomputable def chaplyginW1 (a b σ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, -σ * sin θ, -(a / b) * cos θ;
     0, 1, 0,  σ * cos θ, -(a / b) * sin θ;
     0, 0, 1,  0,         -(1 / b);
     0, 0, 0,  1,          0;
     0, 0, 0,  0,          1]

/-- Definitional formula for `chaplyginW1`. -/
theorem chaplyginW1_def (a b σ θ : ℝ) : chaplyginW1 a b σ θ =
    !![1, 0, 0, -σ * sin θ, -(a / b) * cos θ;
       0, 1, 0,  σ * cos θ, -(a / b) * sin θ;
       0, 0, 1,  0,         -(1 / b);
       0, 0, 0,  1,          0;
       0, 0, 0,  0,          1] := by rfl

/-- Explicit inverse `W₁⁻¹` of `chaplyginW1`. -/
noncomputable def chaplyginW1Inv (a b σ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0,  σ * sin θ, (a / b) * cos θ;
     0, 1, 0, -σ * cos θ, (a / b) * sin θ;
     0, 0, 1,  0,          1 / b;
     0, 0, 0,  1,          0;
     0, 0, 0,  0,          1]

/-- Definitional formula for `chaplyginW1Inv`. -/
theorem chaplyginW1Inv_def (a b σ θ : ℝ) : chaplyginW1Inv a b σ θ =
    !![1, 0, 0,  σ * sin θ, (a / b) * cos θ;
       0, 1, 0, -σ * cos θ, (a / b) * sin θ;
       0, 0, 1,  0,          1 / b;
       0, 0, 0,  1,          0;
       0, 0, 0,  0,          1] := by rfl

/-- The velocity Jacobian of `chaplyginConstraintFam a b σ` equals `chaplyginW1 a b σ (x 3)`. -/
theorem velocityJacobian_chaplyginConstraintFam (a b σ t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 5)) :
    velocityJacobian (chaplyginConstraintFam a b σ) t x v = chaplyginW1 a b σ (x 3) := by
  ext i j
  rw [velocityJacobian_apply, chaplyginW1_def]
  match i with
  | 0 => rw [chaplyginConstraintFam_zero, velPartial_chaplyginL1]; fin_cases j <;> simp
  | 1 => rw [chaplyginConstraintFam_one, velPartial_chaplyginL2]; fin_cases j <;> simp
  | 2 => rw [chaplyginConstraintFam_two, velPartial_chaplyginL3]; fin_cases j <;> simp
  | 3 => rw [chaplyginConstraintFam_three, velPartial_chaplyginL4]; fin_cases j <;> simp
  | 4 => rw [chaplyginConstraintFam_four, velPartial_chaplyginL5]; fin_cases j <;> simp

/-- `chaplyginW1` has unit determinant everywhere. -/
theorem det_chaplyginW1 (a b σ θ : ℝ) : (chaplyginW1 a b σ θ).det = 1 := by
  have htri : (chaplyginW1 a b σ θ).IsUpperTriangular := by
    intro i j hij; rw [chaplyginW1_def]; fin_cases i <;> fin_cases j <;> simp_all
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_five]
  simp [chaplyginW1_def]

/-- Left inverse identity `W₁⁻¹ W₁ = I`. -/
theorem chaplyginW1Inv_mul (a b σ θ : ℝ) :
    chaplyginW1Inv a b σ θ * chaplyginW1 a b σ θ = 1 := by
  ext i j; rw [chaplyginW1Inv_def, chaplyginW1_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]

/-- Right inverse identity `W₁ W₁⁻¹ = I`. -/
theorem chaplyginW1_mul_inv (a b σ θ : ℝ) :
    chaplyginW1 a b σ θ * chaplyginW1Inv a b σ θ = 1 := by
  ext i j; rw [chaplyginW1_def, chaplyginW1Inv_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]

/-- Matrix inverse of `chaplyginW1` equals `chaplyginW1Inv`. -/
theorem chaplyginW1_inv_eq (a b σ θ : ℝ) :
    (chaplyginW1 a b σ θ)⁻¹ = chaplyginW1Inv a b σ θ :=
  Matrix.inv_eq_left_inv (chaplyginW1Inv_mul a b σ θ)

/-- Exact transpositional matrix `A = Ω₁ = W₁⁻¹ Ω₁`, independent of `σ`, `ρ`, `A`, `C`, and
`m₁`. -/
noncomputable def chaplyginA (a b : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, -(a / b) * v 4 * sin (x 3),  (a / b) * v 3 * sin (x 3);
     0, 0, 0,  (a / b) * v 4 * cos (x 3), -(a / b) * v 3 * cos (x 3);
     0, 0, 0,  0,                           0;
     0, 0, 0,  0,                           0;
     0, 0, 0,  0,                           0]

/-- Definitional formula for `chaplyginA`. -/
theorem chaplyginA_def (a b : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) : chaplyginA a b x v =
    !![0, 0, 0, -(a / b) * v 4 * sin (x 3),  (a / b) * v 3 * sin (x 3);
       0, 0, 0,  (a / b) * v 4 * cos (x 3), -(a / b) * v 3 * cos (x 3);
       0, 0, 0,  0,                           0;
       0, 0, 0,  0,                           0;
       0, 0, 0,  0,                           0] := by rfl

/-- Exact Euler--Lagrange derivatives `E_j l₁`: the `σ` terms cancel identically. -/
theorem eulerLagrange_chaplyginL1 (a b σ : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (j : Fin 5) :
    eulerLagrange (chaplyginL1 a b σ) γ t j =
      ![0, 0, 0, -(a / b) * deriv γ t 4 * sin (γ t 3),
        (a / b) * deriv γ t 3 * sin (γ t 3)] j := by
  have hy1 := coord_hasDerivAt5 hγ 3
  have hd3 : deriv (fun s ↦ -σ * sin (γ s 3)) t = -σ * cos (γ t 3) * deriv γ t 3 := by
    rw [(hy1.sin.const_mul (-σ)).deriv]; ring
  have hd4 : deriv (fun s ↦ -(a / b) * cos (γ s 3)) t =
      (a / b) * sin (γ t 3) * deriv γ t 3 := by
    rw [(hy1.cos.const_mul (-(a / b))).deriv]; ring
  rw [eulerLagrange_def]; simp only [velPartial_chaplyginL1, posPartial_chaplyginL1]
  match j with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 =>
    change deriv (fun s ↦ -σ * sin (γ s 3)) t -
      ((a / b) * deriv γ t 4 * sin (γ t 3) - σ * deriv γ t 3 * cos (γ t 3)) = _
    rw [hd3]; simp; ring
  | 4 =>
    change deriv (fun s ↦ -(a / b) * cos (γ s 3)) t - 0 = _
    rw [hd4]; simp; ring

/-- Exact Euler--Lagrange derivatives `E_j l₂`: the `σ` terms cancel identically. -/
theorem eulerLagrange_chaplyginL2 (a b σ : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (j : Fin 5) :
    eulerLagrange (chaplyginL2 a b σ) γ t j =
      ![0, 0, 0, (a / b) * deriv γ t 4 * cos (γ t 3),
        -(a / b) * deriv γ t 3 * cos (γ t 3)] j := by
  have hy1 := coord_hasDerivAt5 hγ 3
  have hd3 : deriv (fun s ↦ σ * cos (γ s 3)) t = -σ * sin (γ t 3) * deriv γ t 3 := by
    rw [(hy1.cos.const_mul σ).deriv]; ring
  have hd4 : deriv (fun s ↦ -(a / b) * sin (γ s 3)) t =
      -(a / b) * cos (γ t 3) * deriv γ t 3 := by
    rw [(hy1.sin.const_mul (-(a / b))).deriv]; ring
  rw [eulerLagrange_def]; simp only [velPartial_chaplyginL2, posPartial_chaplyginL2]
  match j with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 =>
    change deriv (fun s ↦ σ * cos (γ s 3)) t -
      (-((a / b) * deriv γ t 4 * cos (γ t 3)) - σ * deriv γ t 3 * sin (γ t 3)) = _
    rw [hd3]; simp; ring
  | 4 =>
    change deriv (fun s ↦ -(a / b) * sin (γ s 3)) t - 0 = _
    rw [hd4]; simp; ring

/-- Euler--Lagrange derivatives of `l₃`, `L₄`, and `L₅` vanish identically. -/
theorem eulerLagrange_chaplyginL3 (b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ)
    (j : Fin 5) : eulerLagrange (chaplyginL3 b) γ t j = 0 := by
  have hp : posPartial (chaplyginL3 b) t (γ t) (deriv γ t) j = 0 := by
    rw [posPartial_apply]; simp_rw [chaplyginL3_apply]; simp
  rw [eulerLagrange_def]; dsimp only; rw [hp, sub_zero]
  simp only [velPartial_chaplyginL3]; fin_cases j <;> simp

private theorem eulerLagrange_chaplyginL4 (γ : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) (j : Fin 5) :
    eulerLagrange chaplyginL4 γ t j = 0 := by
  have hp : posPartial chaplyginL4 t (γ t) (deriv γ t) j = 0 := by
    rw [posPartial_apply]; simp_rw [chaplyginL4_apply]; simp
  rw [eulerLagrange_def]; dsimp only; rw [hp, sub_zero]
  simp only [velPartial_chaplyginL4]; fin_cases j <;> simp

private theorem eulerLagrange_chaplyginL5 (γ : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) (j : Fin 5) :
    eulerLagrange chaplyginL5 γ t j = 0 := by
  have hp : posPartial chaplyginL5 t (γ t) (deriv γ t) j = 0 := by
    rw [posPartial_apply]; simp_rw [chaplyginL5_apply]; simp
  rw [eulerLagrange_def]; dsimp only; rw [hp, sub_zero]
  simp only [velPartial_chaplyginL5]; fin_cases j <;> simp

/-- The Euler--Lagrange matrix `Ω₁` of `chaplyginConstraintFam a b σ` equals `chaplyginA`,
independently of `σ`. -/
theorem eulerLagrangeMatrix_chaplyginConstraintFam (a b σ : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    eulerLagrangeMatrix (chaplyginConstraintFam a b σ) γ t = chaplyginA a b (γ t) (deriv γ t) := by
  ext i j
  rw [eulerLagrangeMatrix_apply, chaplyginA_def]
  match i with
  | 0 => rw [chaplyginConstraintFam_zero, eulerLagrange_chaplyginL1 a b σ hγ]; fin_cases j <;> simp
  | 1 => rw [chaplyginConstraintFam_one, eulerLagrange_chaplyginL2 a b σ hγ]; fin_cases j <;> simp
  | 2 => rw [chaplyginConstraintFam_two, eulerLagrange_chaplyginL3]; fin_cases j <;> simp
  | 3 => rw [chaplyginConstraintFam_three, eulerLagrange_chaplyginL4]; fin_cases j <;> simp
  | 4 => rw [chaplyginConstraintFam_four, eulerLagrange_chaplyginL5]; fin_cases j <;> simp

/-- Matrix identity `A = W₁⁻¹ Ω₁ = Ω₁`, independent of `σ`, `ρ`, `A`, `C`, and `m₁`. -/
theorem chaplyginW1_inv_mul_omega1 (a b σ : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    (velocityJacobian (chaplyginConstraintFam a b σ) t (γ t) (deriv γ t))⁻¹ *
        eulerLagrangeMatrix (chaplyginConstraintFam a b σ) γ t =
      chaplyginA a b (γ t) (deriv γ t) := by
  rw [velocityJacobian_chaplyginConstraintFam, chaplyginW1_inv_eq,
    eulerLagrangeMatrix_chaplyginConstraintFam a b σ hγ]
  ext i j; rw [chaplyginW1Inv_def, chaplyginA_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]

/-- Componentwise characterization of the transpositional relations `δv - d(δq)/dt = A δq`.
Row `1` (`x₂`) carries a minus sign, correcting the printed `+` sign in the source paper. -/
theorem chaplyginTranspositionalRel_iff (a b : ℝ)
    (γ δx δv : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) :
    SatisfiesTranspositionalRel (fun s ↦ chaplyginA a b (γ s) (deriv γ s)) δx δv t ↔
      (δv t 0 - deriv δx t 0 =
        (a / b) * sin (γ t 3) * (deriv γ t 3 * δx t 4 - deriv γ t 4 * δx t 3)) ∧
      (δv t 1 - deriv δx t 1 =
        -(a / b) * cos (γ t 3) * (deriv γ t 3 * δx t 4 - deriv γ t 4 * δx t 3)) ∧
      (δv t 2 - deriv δx t 2 = 0) ∧
      (δv t 3 - deriv δx t 3 = 0) ∧
      (δv t 4 - deriv δx t 4 = 0) := by
  rw [satisfiesTranspositionalRel_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h0 := h 0; simp [chaplyginA_def, Fin.sum_univ_five] at h0; linarith
    · have h1 := h 1; simp [chaplyginA_def, Fin.sum_univ_five] at h1; linarith
    · simpa [chaplyginA_def, Fin.sum_univ_five] using h 2
    · simpa [chaplyginA_def, Fin.sum_univ_five] using h 3
    · simpa [chaplyginA_def, Fin.sum_univ_five] using h 4
  · rintro ⟨h0, h1, h2, h3, h4⟩ j
    match j with
    | 0 => rw [h0]; simp [chaplyginA_def, Fin.sum_univ_five]; ring
    | 1 => rw [h1]; simp [chaplyginA_def, Fin.sum_univ_five]; ring
    | 2 => simpa [chaplyginA_def, Fin.sum_univ_five] using h2
    | 3 => simpa [chaplyginA_def, Fin.sum_univ_five] using h3
    | 4 => simpa [chaplyginA_def, Fin.sum_univ_five] using h4

/-- The true row-`1` (`x₂`) transpositional RHS `-(a / b) cos y₁ (ẏ₁ δy₂ - ẏ₂ δy₁)` differs from
the printed positive-sign expression whenever `a / b ≠ 0`, `cos y₁ ≠ 0`, and
`ẏ₁ δy₂ - ẏ₂ δy₁ ≠ 0`. -/
theorem chaplyginTranspositionalRel_row1_printed_ne {a b y₁ dy₁ dy₂ δy₁ δy₂ : ℝ}
    (hab : a / b ≠ 0) (hcos : cos y₁ ≠ 0) (hw : dy₁ * δy₂ - dy₂ * δy₁ ≠ 0) :
    -(a / b) * cos y₁ * (dy₁ * δy₂ - dy₂ * δy₁) ≠
      (a / b) * cos y₁ * (dy₁ * δy₂ - dy₂ * δy₁) := by
  intro heq
  exact mul_ne_zero (mul_ne_zero hab hcos) hw (by linarith)

/-! ### 3. Reduced Lagrangian `L*`, Momenta `Ψ_α`, and Exact Chaplygin Equations -/

/-- Constraint-resolved velocity vector substituting `l₁ = l₂ = l₃ = 0` for `(ẋ₁, ẋ₂, ẋ₃)`. -/
noncomputable def chaplyginConstraintVel (a b σ : ℝ)
    (x v : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  chaplyginVec
    ((a / b) * v 4 * cos (x 3) + σ * v 3 * sin (x 3))
    ((a / b) * v 4 * sin (x 3) - σ * v 3 * cos (x 3))
    ((1 / b) * v 4) (v 3) (v 4)

/-- Definitional formula for `chaplyginConstraintVel`. -/
theorem chaplyginConstraintVel_def (a b σ : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginConstraintVel a b σ x v = chaplyginVec
      ((a / b) * v 4 * cos (x 3) + σ * v 3 * sin (x 3))
      ((a / b) * v 4 * sin (x 3) - σ * v 3 * cos (x 3))
      ((1 / b) * v 4) (v 3) (v 4) := by rfl

/-- `chaplyginConstraintVel` satisfies all three constraints `l₁ = l₂ = l₃ = 0` identically. -/
theorem chaplyginConstraintVel_satisfies_constraints (a b σ t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginL1 a b σ t (x, chaplyginConstraintVel a b σ x v) = 0 ∧
      chaplyginL2 a b σ t (x, chaplyginConstraintVel a b σ x v) = 0 ∧
      chaplyginL3 b t (x, chaplyginConstraintVel a b σ x v) = 0 := by
  simp [chaplyginConstraintVel_def, chaplyginL1_apply, chaplyginL2_apply, chaplyginL3_apply]

/-- Reduced Chaplygin Lagrangian `L* = L̃|_{l₁ = l₂ = l₃ = 0}` parameterized by `σ` (`σ = ρ`
literal, `σ = -ρ` physical). -/
noncomputable def chaplyginReducedLagrangian (m m₁ C J a b ρ σ g : ℝ)
    (t : ℝ) (xv : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)) : ℝ :=
  chaplyginLagrangian m m₁ C J b ρ g t (xv.1, chaplyginConstraintVel a b σ xv.1 xv.2)

/-- Definitional formula for `chaplyginReducedLagrangian`. -/
theorem chaplyginReducedLagrangian_def (m m₁ C J a b ρ σ g : ℝ) :
    chaplyginReducedLagrangian m m₁ C J a b ρ σ g = fun t xv ↦
      chaplyginLagrangian m m₁ C J b ρ g t (xv.1, chaplyginConstraintVel a b σ xv.1 xv.2) := by rfl

/-- Exact closed form of the reduced Lagrangian `L* = L̃|_{l₁ = l₂ = l₃ = 0}` for `b ≠ 0`. -/
theorem chaplyginReducedLagrangian_eq {b : ℝ} (hb : b ≠ 0)
    (m m₁ C J a ρ σ g t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginReducedLagrangian m m₁ C J a b ρ σ g t (x, v) =
      (((m + m₁) * a ^ 2 + m * b ^ 2 + C) / (2 * b ^ 2)) * v 4 ^ 2 +
        (((m + m₁) * σ ^ 2 + 2 * m₁ * ρ * σ + J) / 2) * v 3 ^ 2 - (m * g / b) * x 4 := by
  rw [chaplyginReducedLagrangian_def]; dsimp only
  rw [chaplyginLagrangian_apply, chaplyginConstraintVel_def]
  simp only [chaplyginVec_zero, chaplyginVec_one, chaplyginVec_two, chaplyginVec_three,
    chaplyginVec_four]
  field_simp [hb]
  linear_combination (((m + m₁) * a ^ 2 * v 4 ^ 2 +
    ((m + m₁) * σ ^ 2 + 2 * m₁ * ρ * σ) * b ^ 2 * v 3 ^ 2)) * Real.sin_sq_add_cos_sq (x 3)

/-- Literal specialization (`σ = ρ`): the coefficient of `ẏ₁²/2` in `L*` is `(m + 3 m₁) ρ² + J`. -/
theorem chaplyginReducedLagrangian_literal {b : ℝ} (hb : b ≠ 0)
    (m m₁ C J a ρ g t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginReducedLagrangian m m₁ C J a b ρ ρ g t (x, v) =
      (((m + m₁) * a ^ 2 + m * b ^ 2 + C) / (2 * b ^ 2)) * v 4 ^ 2 +
        (((m + 3 * m₁) * ρ ^ 2 + J) / 2) * v 3 ^ 2 - (m * g / b) * x 4 := by
  rw [chaplyginReducedLagrangian_eq hb]; ring

/-- Physical specialization (`σ = -ρ`, `J = A + m₁ ρ²`): the `m₁ ρ²` terms cancel, leaving
`(m ρ² + A) / 2 * ẏ₁²`. -/
theorem chaplyginReducedLagrangian_physical {b : ℝ} (hb : b ≠ 0)
    (m m₁ A C a ρ g t : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) :
    chaplyginReducedLagrangian m m₁ C (A + m₁ * ρ ^ 2) a b ρ (-ρ) g t (x, v) =
      (((m + m₁) * a ^ 2 + m * b ^ 2 + C) / (2 * b ^ 2)) * v 4 ^ 2 +
        ((m * ρ ^ 2 + A) / 2) * v 3 ^ 2 - (m * g / b) * x 4 := by
  rw [chaplyginReducedLagrangian_eq hb]; ring

/-- Velocity partial derivatives `∂L̃/∂ẋ_α` for `α ∈ {0, 1, 2}`. -/
theorem velPartial_chaplyginLagrangian_x (m m₁ C J b ρ g t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 5)) :
    velPartial (chaplyginLagrangian m m₁ C J b ρ g) t x v 0 =
        (m + m₁) * v 0 + m₁ * ρ * v 3 * sin (x 3) ∧
      velPartial (chaplyginLagrangian m m₁ C J b ρ g) t x v 1 =
        (m + m₁) * v 1 - m₁ * ρ * v 3 * cos (x 3) ∧
      velPartial (chaplyginLagrangian m m₁ C J b ρ g) t x v 2 = C * v 2 := by
  have hsq : ∀ j : Fin 5, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 5) ↦ u j ^ 2)
      ((2 * v j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)) v := fun j ↦ by
    refine ((hasFDerivAt_proj5 j v).pow 2).congr_fderiv ?_
    ext u; simp [PiLp.proj_apply]
  have hcross := ((hasFDerivAt_proj5 3 v).const_mul (m₁ * ρ)).fun_mul
    (((hasFDerivAt_proj5 0 v).const_mul (sin (x 3))).fun_sub
      ((hasFDerivAt_proj5 1 v).const_mul (cos (x 3))))
  have hfd := (((((((hsq 0).fun_add (hsq 1)).const_mul ((m + m₁) / 2)).fun_add
    ((hsq 2).const_mul (C / 2))).fun_add ((hsq 3).const_mul (J / 2))).fun_add
    ((hsq 4).const_mul (m / 2))).fun_add hcross).fun_sub (hasFDerivAt_const ((m * g / b) * x 4) v)
  refine ⟨?_, ?_, ?_⟩ <;> (
    rw [velPartial_apply]; simp_rw [chaplyginLagrangian_apply]; rw [hfd.fderiv]; simp; ring)

/-- Exact restricted momenta `Ψ_α = (∂L̃/∂ẋ_α)|_{l₁ = l₂ = l₃ = 0}` for `α ∈ {0, 1, 2}`. -/
theorem velPartial_chaplyginLagrangian_on_constraints (m m₁ C J a b ρ σ g t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 5)) :
    velPartial (chaplyginLagrangian m m₁ C J b ρ g) t x
        (chaplyginConstraintVel a b σ x v) 0 =
        (m + m₁) * (a / b) * v 4 * cos (x 3) + ((m + m₁) * σ + m₁ * ρ) * v 3 * sin (x 3) ∧
      velPartial (chaplyginLagrangian m m₁ C J b ρ g) t x
        (chaplyginConstraintVel a b σ x v) 1 =
        (m + m₁) * (a / b) * v 4 * sin (x 3) - ((m + m₁) * σ + m₁ * ρ) * v 3 * cos (x 3) ∧
      velPartial (chaplyginLagrangian m m₁ C J b ρ g) t x
        (chaplyginConstraintVel a b σ x v) 2 = (C / b) * v 4 := by
  obtain ⟨h0, h1, h2⟩ :=
    velPartial_chaplyginLagrangian_x m m₁ C J b ρ g t x (chaplyginConstraintVel a b σ x v)
  rw [h0, h1, h2, chaplyginConstraintVel_def]
  simp only [chaplyginVec_zero, chaplyginVec_one, chaplyginVec_two, chaplyginVec_three]
  exact ⟨by ring, by ring, by ring⟩

/-- Generalized Chaplygin right-hand side `-∑_{α=0}^2 E_k(l_α) Ψ_α` for coordinate `k`. -/
noncomputable def chaplyginRHS (m m₁ C J a b ρ σ g : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) (k : Fin 5) : ℝ :=
  -(∑ α : Fin 3,
    eulerLagrange (chaplyginConstraintFam a b σ (Fin.castLE (by decide) α)) γ t k *
      velPartial (chaplyginLagrangian m m₁ C J b ρ g) t (γ t)
        (chaplyginConstraintVel a b σ (γ t) (deriv γ t)) (Fin.castLE (by decide) α))

/-- Definitional formula for `chaplyginRHS`. -/
theorem chaplyginRHS_def (m m₁ C J a b ρ σ g : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) :
    chaplyginRHS m m₁ C J a b ρ σ g γ t = fun k ↦
      -(∑ α : Fin 3,
        eulerLagrange (chaplyginConstraintFam a b σ (Fin.castLE (by decide) α)) γ t k *
          velPartial (chaplyginLagrangian m m₁ C J b ρ g) t (γ t)
            (chaplyginConstraintVel a b σ (γ t) (deriv γ t)) (Fin.castLE (by decide) α)) := by rfl

/-- Pointwise evaluation of `chaplyginRHS`. -/
@[simp, grind =] theorem chaplyginRHS_apply (m m₁ C J a b ρ σ g : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) (k : Fin 5) :
    chaplyginRHS m m₁ C J a b ρ σ g γ t k =
      -(∑ α : Fin 3,
        eulerLagrange (chaplyginConstraintFam a b σ (Fin.castLE (by decide) α)) γ t k *
          velPartial (chaplyginLagrangian m m₁ C J b ρ g) t (γ t)
            (chaplyginConstraintVel a b σ (γ t) (deriv γ t)) (Fin.castLE (by decide) α)) := by rfl

/-- Exact Euler--Lagrange derivatives of `L*` with respect to `y₁` (index `3`) and `y₂` (index
`4`). -/
theorem eulerLagrange_chaplyginReducedLagrangian {b : ℝ} (hb : b ≠ 0)
    (m m₁ C J a ρ σ g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    eulerLagrange (chaplyginReducedLagrangian m m₁ C J a b ρ σ g) γ t 3 =
        ((m + m₁) * σ ^ 2 + 2 * m₁ * ρ * σ + J) * deriv (fun s ↦ deriv γ s 3) t ∧
      eulerLagrange (chaplyginReducedLagrangian m m₁ C J a b ρ σ g) γ t 4 =
        (((m + m₁) * a ^ 2 + m * b ^ 2 + C) / b ^ 2) * deriv (fun s ↦ deriv γ s 4) t +
          m * g / b := by
  set M1 : ℝ := (m + m₁) * σ ^ 2 + 2 * m₁ * ρ * σ + J
  set M2 : ℝ := ((m + m₁) * a ^ 2 + m * b ^ 2 + C) / b ^ 2
  have hpos : ∀ (s : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) (k : Fin 5),
      posPartial (chaplyginReducedLagrangian m m₁ C J a b ρ σ g) s x v k =
        if k = 4 then -(m * g / b) else 0 := fun s x v k ↦ by
    have hfd := (hasFDerivAt_const ((M2 / 2) * v 4 ^ 2 + (M1 / 2) * v 3 ^ 2) x).fun_sub
      ((hasFDerivAt_proj5 4 x).const_mul (m * g / b))
    have heq : (fun y ↦ chaplyginReducedLagrangian m m₁ C J a b ρ σ g s (y, v)) =
        fun y ↦ (M2 / 2) * v 4 ^ 2 + (M1 / 2) * v 3 ^ 2 - (m * g / b) * y 4 := by
      ext y; rw [chaplyginReducedLagrangian_eq hb]; simp only [M1, M2]; ring
    rw [posPartial_apply, heq, hfd.fderiv]; fin_cases k <;> simp
  have hvel : ∀ (s : ℝ) (x v : EuclideanSpace ℝ (Fin 5)) (k : Fin 5),
      velPartial (chaplyginReducedLagrangian m m₁ C J a b ρ σ g) s x v k =
        if k = 3 then M1 * v 3 else if k = 4 then M2 * v 4 else 0 := fun s x v k ↦ by
    have hsq : ∀ j : Fin 5, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 5) ↦ u j ^ 2)
        ((2 * v j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)) v := fun j ↦ by
      refine ((hasFDerivAt_proj5 j v).pow 2).congr_fderiv ?_
      ext u; simp [PiLp.proj_apply]
    have hfd := (((hsq 4).const_mul (M2 / 2)).fun_add ((hsq 3).const_mul (M1 / 2))).fun_sub
      (hasFDerivAt_const ((m * g / b) * x 4) v)
    have heq : (fun u ↦ chaplyginReducedLagrangian m m₁ C J a b ρ σ g s (x, u)) =
        fun u ↦ (M2 / 2) * u 4 ^ 2 + (M1 / 2) * u 3 ^ 2 - (m * g / b) * x 4 := by
      ext u; rw [chaplyginReducedLagrangian_eq hb]; simp only [M1, M2]; ring
    rw [velPartial_apply, heq, hfd.fderiv]; fin_cases k <;> simp <;> ring
  refine ⟨?_, ?_⟩
  · rw [eulerLagrange_def]; simp only [hvel, hpos, ↓reduceIte, Fin.reduceEq, sub_zero]
    rw [((deriv_coord_hasDerivAt5 hγ 3).const_mul M1).deriv]
  · rw [eulerLagrange_def]; simp only [hvel, hpos, ↓reduceIte, Fin.reduceEq]
    rw [((deriv_coord_hasDerivAt5 hγ 4).const_mul M2).deriv]; ring

/-- Exact equivalence between the generalized Chaplygin equations `E_k(L*) = -∑_α E_k(l_α) Ψ_α`
(`k ∈ {3, 4}`) and the reduced second-order ODE system in `(y₁, y₂)` for arbitrary `σ` and
`b ≠ 0`. -/
theorem chaplyginEquations_iff {b : ℝ} (hb : b ≠ 0)
    (m m₁ C J a ρ σ g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    (eulerLagrange (chaplyginReducedLagrangian m m₁ C J a b ρ σ g) γ t 3 =
        chaplyginRHS m m₁ C J a b ρ σ g γ t 3 ∧
      eulerLagrange (chaplyginReducedLagrangian m m₁ C J a b ρ σ g) γ t 4 =
        chaplyginRHS m m₁ C J a b ρ σ g γ t 4) ↔
      (((m + m₁) * σ ^ 2 + 2 * m₁ * ρ * σ + J) * deriv (fun s ↦ deriv γ s 3) t -
          (a * ((m + m₁) * σ + m₁ * ρ) / b) * deriv γ t 3 * deriv γ t 4 = 0 ∧
        ((m + m₁) * a ^ 2 + m * b ^ 2 + C) * deriv (fun s ↦ deriv γ s 4) t +
          a * b * ((m + m₁) * σ + m₁ * ρ) * deriv γ t 3 ^ 2 = -(m * g * b)) := by
  have hγd : DifferentiableAt ℝ γ t := hγ.differentiableAt two_ne_zero
  obtain ⟨hE3, hE4⟩ := eulerLagrange_chaplyginReducedLagrangian hb m m₁ C J a ρ σ g hγ
  obtain ⟨hP0, hP1, hP2⟩ :=
    velPartial_chaplyginLagrangian_on_constraints m m₁ C J a b ρ σ g t (γ t) (deriv γ t)
  have hsc := Real.sin_sq_add_cos_sq (γ t 3)
  have hrhs3 : chaplyginRHS m m₁ C J a b ρ σ g γ t 3 =
      (a * ((m + m₁) * σ + m₁ * ρ) / b) * deriv γ t 3 * deriv γ t 4 := by
    rw [chaplyginRHS_apply, Fin.sum_univ_three]
    change -(eulerLagrange (chaplyginL1 a b σ) γ t 3 *
        velPartial (chaplyginLagrangian m m₁ C J b ρ g) t (γ t)
          (chaplyginConstraintVel a b σ (γ t) (deriv γ t)) 0 +
      eulerLagrange (chaplyginL2 a b σ) γ t 3 *
        velPartial (chaplyginLagrangian m m₁ C J b ρ g) t (γ t)
          (chaplyginConstraintVel a b σ (γ t) (deriv γ t)) 1 +
      eulerLagrange (chaplyginL3 b) γ t 3 *
        velPartial (chaplyginLagrangian m m₁ C J b ρ g) t (γ t)
          (chaplyginConstraintVel a b σ (γ t) (deriv γ t)) 2) = _
    rw [eulerLagrange_chaplyginL1 a b σ hγd 3, eulerLagrange_chaplyginL2 a b σ hγd 3,
      eulerLagrange_chaplyginL3 b γ t 3, hP0, hP1, hP2]
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
    linear_combination ((a / b) * ((m + m₁) * σ + m₁ * ρ) * deriv γ t 3 * deriv γ t 4) * hsc
  have hrhs4 : chaplyginRHS m m₁ C J a b ρ σ g γ t 4 =
      -((a * ((m + m₁) * σ + m₁ * ρ) / b) * deriv γ t 3 ^ 2) := by
    rw [chaplyginRHS_apply, Fin.sum_univ_three]
    change -(eulerLagrange (chaplyginL1 a b σ) γ t 4 *
        velPartial (chaplyginLagrangian m m₁ C J b ρ g) t (γ t)
          (chaplyginConstraintVel a b σ (γ t) (deriv γ t)) 0 +
      eulerLagrange (chaplyginL2 a b σ) γ t 4 *
        velPartial (chaplyginLagrangian m m₁ C J b ρ g) t (γ t)
          (chaplyginConstraintVel a b σ (γ t) (deriv γ t)) 1 +
      eulerLagrange (chaplyginL3 b) γ t 4 *
        velPartial (chaplyginLagrangian m m₁ C J b ρ g) t (γ t)
          (chaplyginConstraintVel a b σ (γ t) (deriv γ t)) 2) = _
    rw [eulerLagrange_chaplyginL1 a b σ hγd 4, eulerLagrange_chaplyginL2 a b σ hγd 4,
      eulerLagrange_chaplyginL3 b γ t 4, hP0, hP1, hP2]
    simp only [Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
    linear_combination -((a / b) * ((m + m₁) * σ + m₁ * ρ) * deriv γ t 3 ^ 2) * hsc
  rw [hE3, hE4, hrhs3, hrhs4]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨sub_eq_zero.mpr h1, ?_⟩
    have hmul := congrArg (· * b ^ 2) h2; field_simp [hb] at hmul; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨sub_eq_zero.mp h1, ?_⟩
    field_simp [hb]; linarith

/-- Exact Chaplygin equations for the literal coordinate constraints (`σ = ρ`). -/
theorem chaplyginEquations_literal_iff {b : ℝ} (hb : b ≠ 0)
    (m m₁ C J a ρ g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    (eulerLagrange (chaplyginReducedLagrangian m m₁ C J a b ρ ρ g) γ t 3 =
        chaplyginRHS m m₁ C J a b ρ ρ g γ t 3 ∧
      eulerLagrange (chaplyginReducedLagrangian m m₁ C J a b ρ ρ g) γ t 4 =
        chaplyginRHS m m₁ C J a b ρ ρ g γ t 4) ↔
      (((m + 3 * m₁) * ρ ^ 2 + J) * deriv (fun s ↦ deriv γ s 3) t -
          (a * ρ * (m + 2 * m₁) / b) * deriv γ t 3 * deriv γ t 4 = 0 ∧
        ((m + m₁) * a ^ 2 + m * b ^ 2 + C) * deriv (fun s ↦ deriv γ s 4) t +
          a * b * ρ * (m + 2 * m₁) * deriv γ t 3 ^ 2 = -(m * g * b)) := by
  rw [chaplyginEquations_iff hb m m₁ C J a ρ ρ g hγ]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩)

/-- Exact Chaplygin equations for the physical rolling constraints (`σ = -ρ`) with
`J = A + m₁ ρ²`: the `m₁ ρ` coupling terms cancel identically, matching the printed ODEs up to
relabeling `A ↔ J` and retaining wheel axial inertia `+ C`. -/
theorem chaplyginEquations_physical_iff {b : ℝ} (hb : b ≠ 0)
    (m m₁ A C a ρ g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    (eulerLagrange (chaplyginReducedLagrangian m m₁ C (A + m₁ * ρ ^ 2) a b ρ (-ρ) g) γ t 3 =
        chaplyginRHS m m₁ C (A + m₁ * ρ ^ 2) a b ρ (-ρ) g γ t 3 ∧
      eulerLagrange (chaplyginReducedLagrangian m m₁ C (A + m₁ * ρ ^ 2) a b ρ (-ρ) g) γ t 4 =
        chaplyginRHS m m₁ C (A + m₁ * ρ ^ 2) a b ρ (-ρ) g γ t 4) ↔
      ((m * ρ ^ 2 + A) * deriv (fun s ↦ deriv γ s 3) t +
          (a * ρ * m / b) * deriv γ t 3 * deriv γ t 4 = 0 ∧
        ((m + m₁) * a ^ 2 + m * b ^ 2 + C) * deriv (fun s ↦ deriv γ s 4) t -
          m * a * b * ρ * deriv γ t 3 ^ 2 = -(m * g * b)) := by
  rw [chaplyginEquations_iff hb m m₁ C (A + m₁ * ρ ^ 2) a ρ (-ρ) g hγ]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩)

/-! ### 4. Printed Chaplygin ODE System, First Integrals, Counterexample, and Quadratures -/

/-- The reduced Chaplygin ODE system printed for the wheel--drum example:
`(m ρ² + J) ÿ₁ + (a ρ m / b) ẏ₁ ẏ₂ = 0` and
`((m + m₁) a² + m b²) ÿ₂ - m a b ρ ẏ₁² = -m g b`. -/
def ChaplyginODE (m m₁ J a b ρ g : ℝ) (y₁ y₂ : ℝ → ℝ) (t : ℝ) : Prop :=
  (m * ρ ^ 2 + J) * deriv (deriv y₁) t + (a * ρ * m / b) * deriv y₁ t * deriv y₂ t = 0 ∧
    ((m + m₁) * a ^ 2 + m * b ^ 2) * deriv (deriv y₂) t - m * a * b * ρ * deriv y₁ t ^ 2 =
      -(m * g * b)

/-- Definitional formula for `ChaplyginODE`. -/
theorem chaplyginODE_def (m m₁ J a b ρ g : ℝ) (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    ChaplyginODE m m₁ J a b ρ g y₁ y₂ t =
      ((m * ρ ^ 2 + J) * deriv (deriv y₁) t + (a * ρ * m / b) * deriv y₁ t * deriv y₂ t = 0 ∧
        ((m + m₁) * a ^ 2 + m * b ^ 2) * deriv (deriv y₂) t - m * a * b * ρ * deriv y₁ t ^ 2 =
          -(m * g * b)) := by rfl

/-- Componentwise characterization of `ChaplyginODE`. -/
@[simp] theorem chaplyginODE_iff {m m₁ J a b ρ g : ℝ} {y₁ y₂ : ℝ → ℝ} {t : ℝ} :
    ChaplyginODE m m₁ J a b ρ g y₁ y₂ t ↔
      (m * ρ ^ 2 + J) * deriv (deriv y₁) t + (a * ρ * m / b) * deriv y₁ t * deriv y₂ t = 0 ∧
        ((m + m₁) * a ^ 2 + m * b ^ 2) * deriv (deriv y₂) t - m * a * b * ρ * deriv y₁ t ^ 2 =
          -(m * g * b) := Iff.rfl

/-- Setting `C = 0` and `A = J` in the physical Chaplygin equations (`σ = -ρ`,
`J_orig = J + m₁ ρ²`) yields `ChaplyginODE` for `(γ · 3, γ · 4)`. -/
theorem chaplyginODE_of_physical_chaplyginEquations {b : ℝ} (hb : b ≠ 0)
    (m m₁ J a ρ g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (h1 : eulerLagrange (chaplyginReducedLagrangian m m₁ 0 (J + m₁ * ρ ^ 2) a b ρ (-ρ) g) γ t 3 =
      chaplyginRHS m m₁ 0 (J + m₁ * ρ ^ 2) a b ρ (-ρ) g γ t 3)
    (h2 : eulerLagrange (chaplyginReducedLagrangian m m₁ 0 (J + m₁ * ρ ^ 2) a b ρ (-ρ) g) γ t 4 =
      chaplyginRHS m m₁ 0 (J + m₁ * ρ ^ 2) a b ρ (-ρ) g γ t 4) :
    ChaplyginODE m m₁ J a b ρ g (fun s ↦ γ s 3) (fun s ↦ γ s 4) t := by
  obtain ⟨heq1, heq2⟩ := (chaplyginEquations_physical_iff hb m m₁ J 0 a ρ g hγ).mp ⟨h1, h2⟩
  have hγev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ γ s := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact hs.differentiableAt two_ne_zero
  have hy1d : (fun s ↦ deriv (fun r ↦ γ r 3) s) =ᶠ[𝓝 t] fun s ↦ deriv γ s 3 := by
    filter_upwards [hγev] with s hs; exact (coord_hasDerivAt5 hs 3).deriv
  have hy2d : (fun s ↦ deriv (fun r ↦ γ r 4) s) =ᶠ[𝓝 t] fun s ↦ deriv γ s 4 := by
    filter_upwards [hγev] with s hs; exact (coord_hasDerivAt5 hs 4).deriv
  rw [chaplyginODE_iff, hy1d.deriv_eq, hy2d.deriv_eq,
    (coord_hasDerivAt5 (hγ.differentiableAt two_ne_zero) 3).deriv,
    (coord_hasDerivAt5 (hγ.differentiableAt two_ne_zero) 4).deriv]
  exact ⟨heq1, by simpa only [add_zero] using heq2⟩

/-- Exact exponential first integral `C₂ = ẏ₁ exp(+ a ρ m y₂ / (b (m ρ² + J)))` of
`ChaplyginODE` (with the corrected `+` sign in the exponent). -/
noncomputable def chaplyginMomentumIntegral (m J a b ρ : ℝ) (y₁ y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv y₁ t * Real.exp (a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J)))

/-- Definitional formula for `chaplyginMomentumIntegral`. -/
theorem chaplyginMomentumIntegral_def (m J a b ρ : ℝ) (y₁ y₂ : ℝ → ℝ) :
    chaplyginMomentumIntegral m J a b ρ y₁ y₂ = fun t ↦
      deriv y₁ t * Real.exp (a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J))) := by rfl

/-- Evaluation of `chaplyginMomentumIntegral`. -/
@[simp, grind =] theorem chaplyginMomentumIntegral_apply (m J a b ρ : ℝ)
    (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    chaplyginMomentumIntegral m J a b ρ y₁ y₂ t =
      deriv y₁ t * Real.exp (a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J))) := by rfl

/-- The corrected momentum integral has zero derivative along any solution of the first Chaplygin
ODE whenever `b ≠ 0` and `m ρ² + J ≠ 0`. -/
theorem hasDerivAt_chaplyginMomentumIntegral_eq_zero {m J a b ρ t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hb : b ≠ 0) (hM1 : m * ρ ^ 2 + J ≠ 0)
    (hy1 : ContDiffAt ℝ 2 y₁ t) (hy2 : DifferentiableAt ℝ y₂ t)
    (hode1 : (m * ρ ^ 2 + J) * deriv (deriv y₁) t +
      (a * ρ * m / b) * deriv y₁ t * deriv y₂ t = 0) :
    HasDerivAt (chaplyginMomentumIntegral m J a b ρ y₁ y₂) 0 t := by
  have hd1 : HasDerivAt (deriv y₁) (deriv (deriv y₁) t) t :=
    ((hy1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hexpArg : HasDerivAt (fun s ↦ a * ρ * m * y₂ s / (b * (m * ρ ^ 2 + J)))
      (a * ρ * m * deriv y₂ t / (b * (m * ρ ^ 2 + J))) t :=
    (hy2.hasDerivAt.const_mul (a * ρ * m)).div_const (b * (m * ρ ^ 2 + J))
  refine (hd1.mul hexpArg.exp).congr_deriv ?_
  have hdd : deriv (deriv y₁) t =
      -(a * ρ * m / (b * (m * ρ ^ 2 + J))) * deriv y₁ t * deriv y₂ t := by
    field_simp [hb, hM1] at hode1 ⊢; linarith
  rw [hdd]; field_simp [hb, hM1]; ring

/-- Along any global `C²` solution of `ChaplyginODE`, `chaplyginMomentumIntegral` is constant. -/
theorem chaplyginMomentumIntegral_eq_const {m m₁ J a b ρ g : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hb : b ≠ 0) (hM1 : m * ρ ^ 2 + J ≠ 0)
    (hy1 : ContDiff ℝ 2 y₁) (hy2 : Differentiable ℝ y₂)
    (hode : ∀ t, ChaplyginODE m m₁ J a b ρ g y₁ y₂ t) (t t₀ : ℝ) :
    chaplyginMomentumIntegral m J a b ρ y₁ y₂ t =
      chaplyginMomentumIntegral m J a b ρ y₁ y₂ t₀ :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_chaplyginMomentumIntegral_eq_zero hb hM1 hy1.contDiffAt (hy2 s)
      (hode s).1).differentiableAt)
    (fun s ↦ (hasDerivAt_chaplyginMomentumIntegral_eq_zero hb hM1 hy1.contDiffAt (hy2 s)
      (hode s).1).deriv)
    t t₀

/-- Printed momentum expression `ẏ₁ exp(- a ρ m y₂ / (b (m ρ² + J)))` from the source paper. -/
noncomputable def chaplyginPrintedMomentumIntegral (m J a b ρ : ℝ) (y₁ y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv y₁ t * Real.exp (-(a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J))))

/-- Evaluation of `chaplyginPrintedMomentumIntegral`. -/
@[simp, grind =] theorem chaplyginPrintedMomentumIntegral_apply (m J a b ρ : ℝ)
    (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    chaplyginPrintedMomentumIntegral m J a b ρ y₁ y₂ t =
      deriv y₁ t * Real.exp (-(a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J)))) := by rfl

/-- Exact time derivative of the printed expression `chaplyginPrintedMomentumIntegral`: it is
nonzero whenever `a ρ m ẏ₁ ẏ₂ ≠ 0`. -/
theorem deriv_chaplyginPrintedMomentumIntegral {m J a b ρ t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hb : b ≠ 0) (hM1 : m * ρ ^ 2 + J ≠ 0)
    (hy1 : ContDiffAt ℝ 2 y₁ t) (hy2 : DifferentiableAt ℝ y₂ t)
    (hode1 : (m * ρ ^ 2 + J) * deriv (deriv y₁) t +
      (a * ρ * m / b) * deriv y₁ t * deriv y₂ t = 0) :
    deriv (chaplyginPrintedMomentumIntegral m J a b ρ y₁ y₂) t =
      -(2 * a * ρ * m / (b * (m * ρ ^ 2 + J))) * deriv y₁ t * deriv y₂ t *
        Real.exp (-(a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J)))) := by
  have hd1 : HasDerivAt (deriv y₁) (deriv (deriv y₁) t) t :=
    ((hy1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hexpArg : HasDerivAt (fun s ↦ -(a * ρ * m * y₂ s / (b * (m * ρ ^ 2 + J))))
      (-(a * ρ * m * deriv y₂ t / (b * (m * ρ ^ 2 + J)))) t :=
    ((hy2.hasDerivAt.const_mul (a * ρ * m)).div_const (b * (m * ρ ^ 2 + J))).neg
  have hdd : deriv (deriv y₁) t =
      -(a * ρ * m / (b * (m * ρ ^ 2 + J))) * deriv y₁ t * deriv y₂ t := by
    field_simp [hb, hM1] at hode1 ⊢; linarith
  have hmul : HasDerivAt (chaplyginPrintedMomentumIntegral m J a b ρ y₁ y₂)
      (deriv (deriv y₁) t * Real.exp (-(a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J)))) +
        deriv y₁ t * (Real.exp (-(a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J)))) *
          (-(a * ρ * m * deriv y₂ t / (b * (m * ρ ^ 2 + J)))))) t :=
    hd1.fun_mul hexpArg.exp
  rw [hmul.deriv, hdd]; field_simp [hb, hM1]; ring

/-- Explicit global smooth solution `y₁(t) = 4 arctan (sinh t)` for `m = 1, m₁ = 6, J = 1,
a = 1, b = 1, ρ = 1, g = 0`. -/
noncomputable def chaplyginCounterexampleY1 (t : ℝ) : ℝ := 4 * Real.arctan (Real.sinh t)

/-- Evaluation of `chaplyginCounterexampleY1`. -/
@[simp, grind =] theorem chaplyginCounterexampleY1_apply (t : ℝ) :
    chaplyginCounterexampleY1 t = 4 * Real.arctan (Real.sinh t) := by rfl

/-- Explicit global smooth solution `y₂(t) = 2 log (cosh t)` paired with
`chaplyginCounterexampleY1`. -/
noncomputable def chaplyginCounterexampleY2 (t : ℝ) : ℝ := 2 * Real.log (Real.cosh t)

/-- Evaluation of `chaplyginCounterexampleY2`. -/
@[simp, grind =] theorem chaplyginCounterexampleY2_apply (t : ℝ) :
    chaplyginCounterexampleY2 t = 2 * Real.log (Real.cosh t) := by rfl

private theorem hasDerivAt_chaplyginCounterexampleY1 (t : ℝ) :
    HasDerivAt chaplyginCounterexampleY1 (4 / Real.cosh t) t := by
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h1 := ((Real.hasDerivAt_arctan (Real.sinh t)).comp t (Real.hasDerivAt_sinh t)).const_mul 4
  refine h1.congr_deriv ?_
  have hsq : 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  rw [hsq]; field_simp [hcosh]

private theorem hasDerivAt_chaplyginCounterexampleY2 (t : ℝ) :
    HasDerivAt chaplyginCounterexampleY2 (2 * Real.sinh t / Real.cosh t) t := by
  refine (((Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne').const_mul 2).congr_deriv ?_; ring

/-- The explicit curve `(4 arctan (sinh t), 2 log (cosh t))` solves `ChaplyginODE` globally on `ℝ`
for `m = 1, m₁ = 6, J = 1, a = 1, b = 1, ρ = 1, g = 0`. -/
theorem chaplyginCounterexample_solves_ODE (t : ℝ) :
    ChaplyginODE 1 6 1 1 1 1 0 chaplyginCounterexampleY1 chaplyginCounterexampleY2 t := by
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hy1' : deriv chaplyginCounterexampleY1 = fun s ↦ 4 / Real.cosh s := by
    ext s; exact (hasDerivAt_chaplyginCounterexampleY1 s).deriv
  have hy2' : deriv chaplyginCounterexampleY2 = fun s ↦ 2 * Real.sinh s / Real.cosh s := by
    ext s; exact (hasDerivAt_chaplyginCounterexampleY2 s).deriv
  have hy1'' : HasDerivAt (fun s ↦ 4 / Real.cosh s) (-4 * Real.sinh t / Real.cosh t ^ 2) t := by
    refine ((hasDerivAt_const t (4 : ℝ)).div (Real.hasDerivAt_cosh t) hcosh).congr_deriv ?_; ring
  have hy2'' : HasDerivAt (fun s ↦ 2 * Real.sinh s / Real.cosh s) (2 / Real.cosh t ^ 2) t := by
    refine (((Real.hasDerivAt_sinh t).const_mul 2).div (Real.hasDerivAt_cosh t) hcosh).congr_deriv
      ?_
    have hsq := Real.cosh_sq_sub_sinh_sq t; field_simp [hcosh]; linarith
  rw [chaplyginODE_iff, hy1', hy2', hy1''.deriv, hy2''.deriv]
  constructor <;> (field_simp [hcosh]; ring)

/-- On `(4 arctan (sinh t), 2 log (cosh t))`, the corrected momentum integral is identically `4`,
whereas the printed minus-sign expression takes distinct values at `t = 0` and `t = 1`. -/
theorem chaplyginCounterexample_printed_not_const :
    (∀ t, chaplyginMomentumIntegral 1 1 1 1 1
        chaplyginCounterexampleY1 chaplyginCounterexampleY2 t = 4) ∧
      chaplyginPrintedMomentumIntegral 1 1 1 1 1
        chaplyginCounterexampleY1 chaplyginCounterexampleY2 0 ≠
      chaplyginPrintedMomentumIntegral 1 1 1 1 1
        chaplyginCounterexampleY1 chaplyginCounterexampleY2 1 := by
  have hy1' : ∀ t, deriv chaplyginCounterexampleY1 t = 4 / Real.cosh t := fun t ↦
    (hasDerivAt_chaplyginCounterexampleY1 t).deriv
  constructor
  · intro t
    have hcosh := Real.cosh_pos t
    rw [chaplyginMomentumIntegral_apply, hy1' t, chaplyginCounterexampleY2_apply]
    have harg : 1 * 1 * 1 * (2 * Real.log (Real.cosh t)) / (1 * (1 * 1 ^ 2 + 1)) =
        Real.log (Real.cosh t) := by ring
    rw [harg, Real.exp_log hcosh]; field_simp [hcosh.ne']
  · rw [chaplyginPrintedMomentumIntegral_apply, chaplyginPrintedMomentumIntegral_apply,
      hy1' 0, hy1' 1, chaplyginCounterexampleY2_apply, chaplyginCounterexampleY2_apply]
    have hcosh1 := Real.cosh_pos 1
    have harg0 : -(1 * 1 * 1 * (2 * Real.log (Real.cosh 0)) / (1 * (1 * 1 ^ 2 + 1))) = 0 := by
      simp
    have harg1 : -(1 * 1 * 1 * (2 * Real.log (Real.cosh 1)) / (1 * (1 * 1 ^ 2 + 1))) =
        -Real.log (Real.cosh 1) := by ring
    rw [harg0, harg1, Real.cosh_zero, Real.exp_zero, Real.exp_neg, Real.exp_log hcosh1]
    have hsinh_ne : Real.sinh 1 ≠ 0 := by
      rw [Real.sinh_eq]
      have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      have hem1 : Real.exp (-1) < 1 := by rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ he1
      linarith
    have hcosh1_gt : 1 < Real.cosh 1 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq 1, sq_pos_of_ne_zero hsinh_ne]
    intro heq
    have h2 : 4 * Real.cosh 1 ^ 2 = 4 := by
      have h1 : (4 : ℝ) / 1 * 1 = 4 := by norm_num
      rw [h1] at heq; field_simp [hcosh1.ne'] at heq; linarith
    nlinarith

/-- Energy first integral `h = ((m + m₁) a² + m b²) / 2 * ẏ₂² + b² (m ρ² + J) / 2 * ẏ₁² +
m g b y₂` of `ChaplyginODE`. -/
noncomputable def chaplyginEnergyIntegral (m m₁ J a b ρ g : ℝ)
    (y₁ y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (((m + m₁) * a ^ 2 + m * b ^ 2) / 2) * deriv y₂ t ^ 2 +
    (b ^ 2 * (m * ρ ^ 2 + J) / 2) * deriv y₁ t ^ 2 + m * g * b * y₂ t

/-- Definitional formula for `chaplyginEnergyIntegral`. -/
theorem chaplyginEnergyIntegral_def (m m₁ J a b ρ g : ℝ) (y₁ y₂ : ℝ → ℝ) :
    chaplyginEnergyIntegral m m₁ J a b ρ g y₁ y₂ = fun t ↦
      (((m + m₁) * a ^ 2 + m * b ^ 2) / 2) * deriv y₂ t ^ 2 +
        (b ^ 2 * (m * ρ ^ 2 + J) / 2) * deriv y₁ t ^ 2 + m * g * b * y₂ t := by rfl

/-- Evaluation of `chaplyginEnergyIntegral`. -/
@[simp, grind =] theorem chaplyginEnergyIntegral_apply (m m₁ J a b ρ g : ℝ)
    (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    chaplyginEnergyIntegral m m₁ J a b ρ g y₁ y₂ t =
      (((m + m₁) * a ^ 2 + m * b ^ 2) / 2) * deriv y₂ t ^ 2 +
        (b ^ 2 * (m * ρ ^ 2 + J) / 2) * deriv y₁ t ^ 2 + m * g * b * y₂ t := by rfl

/-- Energy conservation: `chaplyginEnergyIntegral` has zero derivative along any `C²` solution of
`ChaplyginODE` when `b ≠ 0`. -/
theorem hasDerivAt_chaplyginEnergyIntegral_eq_zero {m m₁ J a b ρ g t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hb : b ≠ 0) (hy1 : ContDiffAt ℝ 2 y₁ t) (hy2 : ContDiffAt ℝ 2 y₂ t)
    (hode : ChaplyginODE m m₁ J a b ρ g y₁ y₂ t) :
    HasDerivAt (chaplyginEnergyIntegral m m₁ J a b ρ g y₁ y₂) 0 t := by
  have hd1 := ((hy1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hd2 := ((hy2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hy2d := (hy2.differentiableAt two_ne_zero).hasDerivAt
  refine ((((hd2.pow 2).const_mul (((m + m₁) * a ^ 2 + m * b ^ 2) / 2)).add
    ((hd1.pow 2).const_mul (b ^ 2 * (m * ρ ^ 2 + J) / 2))).add
    (hy2d.const_mul (m * g * b))).congr_deriv ?_
  obtain ⟨hode1, hode2⟩ := hode
  have h1 : (m * ρ ^ 2 + J) * deriv (deriv y₁) t * b ^ 2 =
      -(m * a * b * ρ * deriv y₁ t * deriv y₂ t) := by
    field_simp [hb] at hode1 ⊢; linarith
  have h2 : ((m + m₁) * a ^ 2 + m * b ^ 2) * deriv (deriv y₂) t + m * g * b =
      m * a * b * ρ * deriv y₁ t ^ 2 := by linarith
  linear_combination deriv y₂ t * h2 + deriv y₁ t * h1

/-- Along any global `C²` solution of `ChaplyginODE`, `chaplyginEnergyIntegral` is constant. -/
theorem chaplyginEnergyIntegral_eq_const {m m₁ J a b ρ g : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hb : b ≠ 0) (hy1 : ContDiff ℝ 2 y₁) (hy2 : ContDiff ℝ 2 y₂)
    (hode : ∀ t, ChaplyginODE m m₁ J a b ρ g y₁ y₂ t) (t t₀ : ℝ) :
    chaplyginEnergyIntegral m m₁ J a b ρ g y₁ y₂ t =
      chaplyginEnergyIntegral m m₁ J a b ρ g y₁ y₂ t₀ :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_chaplyginEnergyIntegral_eq_zero hb hy1.contDiffAt hy2.contDiffAt
      (hode s)).differentiableAt)
    (fun s ↦ (hasDerivAt_chaplyginEnergyIntegral_eq_zero hb hy1.contDiffAt hy2.contDiffAt
      (hode s)).deriv)
    t t₀

/-- Energy conservation also holds for the exact general Chaplygin ODE system (including wheel
inertia `C` and arbitrary constraint offset `σ`). -/
theorem hasDerivAt_general_chaplygin_energy_eq_zero {m m₁ C J a b ρ σ g t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hb : b ≠ 0) (hy1 : ContDiffAt ℝ 2 y₁ t) (hy2 : ContDiffAt ℝ 2 y₂ t)
    (hode1 : ((m + m₁) * σ ^ 2 + 2 * m₁ * ρ * σ + J) * deriv (deriv y₁) t -
      (a * ((m + m₁) * σ + m₁ * ρ) / b) * deriv y₁ t * deriv y₂ t = 0)
    (hode2 : ((m + m₁) * a ^ 2 + m * b ^ 2 + C) * deriv (deriv y₂) t +
      a * b * ((m + m₁) * σ + m₁ * ρ) * deriv y₁ t ^ 2 = -(m * g * b)) :
    HasDerivAt (fun s ↦
      (((m + m₁) * a ^ 2 + m * b ^ 2 + C) / 2) * deriv y₂ s ^ 2 +
        (b ^ 2 * ((m + m₁) * σ ^ 2 + 2 * m₁ * ρ * σ + J) / 2) * deriv y₁ s ^ 2 +
        m * g * b * y₂ s) 0 t := by
  have hd1 := ((hy1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hd2 := ((hy2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hy2d := (hy2.differentiableAt two_ne_zero).hasDerivAt
  refine ((((hd2.pow 2).const_mul (((m + m₁) * a ^ 2 + m * b ^ 2 + C) / 2)).add
    ((hd1.pow 2).const_mul (b ^ 2 * ((m + m₁) * σ ^ 2 + 2 * m₁ * ρ * σ + J) / 2))).add
    (hy2d.const_mul (m * g * b))).congr_deriv ?_
  have h1 : ((m + m₁) * σ ^ 2 + 2 * m₁ * ρ * σ + J) * deriv (deriv y₁) t * b ^ 2 =
      a * b * ((m + m₁) * σ + m₁ * ρ) * deriv y₁ t * deriv y₂ t := by
    field_simp [hb] at hode1 ⊢; linarith
  have h2 : ((m + m₁) * a ^ 2 + m * b ^ 2 + C) * deriv (deriv y₂) t + m * g * b =
      -(a * b * ((m + m₁) * σ + m₁ * ρ) * deriv y₁ t ^ 2) := by linarith
  linear_combination deriv y₂ t * h2 + deriv y₁ t * h1

/-- Velocity quadrature for `y₁`: `ẏ₁ = C₂ exp(- a ρ m y₂ / (b (m ρ² + J)))` (with minus sign
and unit coefficient in the exponent). -/
theorem chaplygin_deriv_y1_eq {m J a b ρ C₂ t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hC2 : chaplyginMomentumIntegral m J a b ρ y₁ y₂ t = C₂) :
    deriv y₁ t = C₂ * Real.exp (-(a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J)))) := by
  rw [chaplyginMomentumIntegral_apply] at hC2
  rw [← hC2, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Integral quadrature for `y₁(t)` along a `C¹` curve satisfying `chaplyginMomentumIntegral = C₂`.
-/
theorem chaplygin_y1_integral {m J a b ρ C₂ t₀ t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy1 : ContDiff ℝ 1 y₁) (hy2 : Continuous y₂)
    (hC2 : ∀ s, chaplyginMomentumIntegral m J a b ρ y₁ y₂ s = C₂) :
    y₁ t = y₁ t₀ +
      C₂ * ∫ s in t₀..t, Real.exp (-(a * ρ * m * y₂ s / (b * (m * ρ ^ 2 + J)))) := by
  have hcont : Continuous (fun s ↦
      C₂ * Real.exp (-(a * ρ * m * y₂ s / (b * (m * ρ ^ 2 + J))))) :=
    continuous_const.mul (Real.continuous_exp.comp (((continuous_const.mul hy2).div_const _).neg))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := y₁) (f' := fun s ↦ C₂ * Real.exp (-(a * ρ * m * y₂ s / (b * (m * ρ ^ 2 + J)))))
    (a := t₀) (b := t)
    (fun s _ ↦ by
      have hd := (hy1.differentiable one_ne_zero s).hasDerivAt
      rwa [chaplygin_deriv_y1_eq (hC2 s)] at hd)
    (hcont.intervalIntegrable t₀ t)
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Exact quadrature relation for `ẏ₂²` combining `C₂` and `h`: note `C₂²`, the minus sign, and
the factor `2` in the exponential argument. -/
theorem chaplygin_quadrature_y2_sq {m m₁ J a b ρ g C₂ h t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hC2 : chaplyginMomentumIntegral m J a b ρ y₁ y₂ t = C₂)
    (hh : chaplyginEnergyIntegral m m₁ J a b ρ g y₁ y₂ t = h) :
    ((m + m₁) * a ^ 2 + m * b ^ 2) * deriv y₂ t ^ 2 =
      2 * h - 2 * m * g * b * y₂ t -
        b ^ 2 * (m * ρ ^ 2 + J) * C₂ ^ 2 *
          Real.exp (-(2 * a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J)))) := by
  rw [chaplyginEnergyIntegral_apply, chaplygin_deriv_y1_eq hC2] at hh
  have hexp2 : Real.exp (-(a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J)))) ^ 2 =
      Real.exp (-(2 * a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J)))) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  linear_combination 2 * hh - b ^ 2 * (m * ρ ^ 2 + J) * C₂ ^ 2 * hexp2

/-- Separated differential form of the `y₂` quadrature when `(m + m₁) a² + m b² > 0` and
`ẏ₂ > 0`. -/
theorem chaplygin_quadrature_y2_div_sqrt {m m₁ J a b ρ g C₂ h t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hM2 : 0 < (m + m₁) * a ^ 2 + m * b ^ 2) (hdy2 : 0 < deriv y₂ t)
    (hC2 : chaplyginMomentumIntegral m J a b ρ y₁ y₂ t = C₂)
    (hh : chaplyginEnergyIntegral m m₁ J a b ρ g y₁ y₂ t = h) :
    Real.sqrt ((m + m₁) * a ^ 2 + m * b ^ 2) * deriv y₂ t /
      Real.sqrt (2 * h - 2 * m * g * b * y₂ t -
        b ^ 2 * (m * ρ ^ 2 + J) * C₂ ^ 2 *
          Real.exp (-(2 * a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + J))))) = 1 := by
  rw [← chaplygin_quadrature_y2_sq hC2 hh, Real.sqrt_mul hM2.le, Real.sqrt_sq hdy2.le]
  exact div_self (mul_ne_zero (Real.sqrt_pos.mpr hM2).ne' hdy2.ne')

/-! ### 5. Degenerate `ρ = 0` Case and Hamel Limit (`m₁ = J = C = 0`) -/

/-- Specialization of `ChaplyginODE` at `ρ = 0`: `J ÿ₁ = 0` and
`((m + m₁) a² + m b²) ÿ₂ = -m g b`. -/
theorem chaplyginODE_rho_zero_iff (m m₁ J a b g : ℝ) (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    ChaplyginODE m m₁ J a b 0 g y₁ y₂ t ↔
      J * deriv (deriv y₁) t = 0 ∧
        ((m + m₁) * a ^ 2 + m * b ^ 2) * deriv (deriv y₂) t = -(m * g * b) := by
  simp [ChaplyginODE]

/-- Exact closed-form solution and energy relation at `ρ = 0` when `J ≠ 0` and
`(m + m₁) a² + m b² ≠ 0`: `y₁` is affine, `y₂` is quadratic, and
`((m + m₁) a² + m b²) ẏ₂² = 2 h - 2 m g b y₂ - b² J C₂²`. -/
theorem chaplyginODE_rho_zero_solution {m m₁ J a b g : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hJ : J ≠ 0) (hM2 : (m + m₁) * a ^ 2 + m * b ^ 2 ≠ 0)
    (hy1 : ContDiff ℝ 2 y₁) (hy2 : ContDiff ℝ 2 y₂)
    (hode : ∀ t, ChaplyginODE m m₁ J a b 0 g y₁ y₂ t) (t : ℝ) :
    y₁ t = y₁ 0 + deriv y₁ 0 * t ∧
      y₂ t = y₂ 0 + deriv y₂ 0 * t -
        (m * g * b) / (2 * ((m + m₁) * a ^ 2 + m * b ^ 2)) * t ^ 2 ∧
      ((m + m₁) * a ^ 2 + m * b ^ 2) * deriv y₂ t ^ 2 =
        2 * chaplyginEnergyIntegral m m₁ J a b 0 g y₁ y₂ t -
          2 * m * g * b * y₂ t - b ^ 2 * J * deriv y₁ 0 ^ 2 := by
  have hy1'' : ∀ s, deriv (deriv y₁) s = 0 := fun s ↦
    (mul_eq_zero.mp ((chaplyginODE_rho_zero_iff m m₁ J a b g y₁ y₂ s).mp (hode s)).1).resolve_left
      hJ
  obtain ⟨hy1', hy1_eq⟩ := quadratic_of_second_deriv_const hy1 hy1''
  set acc : ℝ := -(m * g * b) / ((m + m₁) * a ^ 2 + m * b ^ 2)
  have hy2'' : ∀ s, deriv (deriv y₂) s = acc := fun s ↦
    eq_div_of_mul_eq hM2 (by
      linarith [((chaplyginODE_rho_zero_iff m m₁ J a b g y₁ y₂ s).mp (hode s)).2])
  obtain ⟨_, hy2_eq⟩ := quadratic_of_second_deriv_const hy2 hy2''
  refine ⟨by simpa using hy1_eq t, ?_, ?_⟩
  · rw [hy2_eq t]; simp only [acc]; field_simp [hM2]; ring
  · rw [chaplyginEnergyIntegral_apply, hy1' t]; ring

/-- Hamel limit (`m₁ = J = C = 0`) of `ChaplyginODE` for `m ≠ 0, b ≠ 0`:
`ρ² ÿ₁ + (a ρ / b) ẏ₁ ẏ₂ = 0` and `(a² + b²) ÿ₂ - a b ρ ẏ₁² = -g b`. -/
theorem chaplyginODE_hamel_iff {m b : ℝ} (hm : m ≠ 0) (hb : b ≠ 0) (a ρ g : ℝ)
    (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    ChaplyginODE m 0 0 a b ρ g y₁ y₂ t ↔
      ρ ^ 2 * deriv (deriv y₁) t + (a * ρ / b) * deriv y₁ t * deriv y₂ t = 0 ∧
        (a ^ 2 + b ^ 2) * deriv (deriv y₂) t - a * b * ρ * deriv y₁ t ^ 2 = -(g * b) := by
  have _ := hb
  rw [chaplyginODE_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(mul_eq_zero.mp (by linear_combination h1 :
        m * (ρ ^ 2 * deriv (deriv y₁) t + (a * ρ / b) * deriv y₁ t * deriv y₂ t) = 0)).resolve_left
      hm, ?_⟩
    have h2' : m * ((a ^ 2 + b ^ 2) * deriv (deriv y₂) t - a * b * ρ * deriv y₁ t ^ 2 + g * b) =
        0 := by linear_combination h2
    linarith [(mul_eq_zero.mp h2').resolve_left hm]
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination m * h1, by linear_combination m * h2⟩

/-- Complete order reduction of the Hamel system (`m₁ = J = 0`) at `ρ = 0`: the first equation
vanishes identically while `(a² + b²) ÿ₂ = -g b`. -/
theorem chaplyginODE_hamel_rho_zero_degenerate {m b : ℝ} (hm : m ≠ 0) (hb : b ≠ 0) (a g : ℝ)
    (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    ChaplyginODE m 0 0 a b 0 g y₁ y₂ t ↔
      (a ^ 2 + b ^ 2) * deriv (deriv y₂) t = -(g * b) := by
  rw [chaplyginODE_hamel_iff hm hb]; simp

/-- Nondegenerate Hamel system (`m₁ = J = 0`, `ρ ≠ 0, b ≠ 0`): the first equation reduces to
`ÿ₁ + (a / (b ρ)) ẏ₁ ẏ₂ = 0`, so `ẏ₁` is not constant whenever `a ẏ₁ ẏ₂ ≠ 0`. -/
theorem chaplyginODE_hamel_rho_ne_zero {m b ρ : ℝ} (hm : m ≠ 0) (hb : b ≠ 0) (hρ : ρ ≠ 0)
    (a g : ℝ) (y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    ChaplyginODE m 0 0 a b ρ g y₁ y₂ t ↔
      deriv (deriv y₁) t + (a / (b * ρ)) * deriv y₁ t * deriv y₂ t = 0 ∧
        (a ^ 2 + b ^ 2) * deriv (deriv y₂) t - a * b * ρ * deriv y₁ t ^ 2 = -(g * b) := by
  rw [chaplyginODE_hamel_iff hm hb]
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have hcoeff : ρ ^ 2 * (a / (b * ρ)) = a * ρ / b := by field_simp [hρ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(mul_eq_zero.mp (by
      linear_combination h1 + deriv y₁ t * deriv y₂ t * hcoeff :
      ρ ^ 2 * (deriv (deriv y₁) t + (a / (b * ρ)) * deriv y₁ t * deriv y₂ t) = 0)).resolve_left
      hρ2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination ρ ^ 2 * h1 - deriv y₁ t * deriv y₂ t * hcoeff, h2⟩

/-- Qualitative contrast (degenerate case `ρ = 0`): for `b, g > 0`, every global `C²` solution of
the degenerate Hamel system (`m₁ = J = 0, ρ = 0`) is unbounded below (`y₂(t) → -∞`). -/
theorem chaplyginODE_hamel_rho_zero_unbounded_below {m a b g : ℝ}
    (hm : m ≠ 0) (hb : 0 < b) (hg : 0 < g) {y₁ y₂ : ℝ → ℝ} (hy2 : ContDiff ℝ 2 y₂)
    (hode : ∀ t, ChaplyginODE m 0 0 a b 0 g y₁ y₂ t) (B : ℝ) :
    ∃ t : ℝ, y₂ t < B := by
  have hab : 0 < a ^ 2 + b ^ 2 := by positivity
  set acc : ℝ := g * b / (a ^ 2 + b ^ 2)
  have hacc : 0 < acc := div_pos (mul_pos hg hb) hab
  have hy2'' : ∀ s, deriv (deriv y₂) s = -acc := fun s ↦ by
    have h := (chaplyginODE_hamel_rho_zero_degenerate hm hb.ne' a g y₁ y₂ s).mp (hode s)
    simp only [acc]; field_simp [hab.ne']; linarith
  obtain ⟨_, hy2_eq⟩ := quadratic_of_second_deriv_const hy2 hy2''
  let T : ℝ := max 1 ((2 * |deriv y₂ 0| + 2 * |y₂ 0 - B| + 2) / acc)
  refine ⟨T, ?_⟩
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT2 : (2 * |deriv y₂ 0| + 2 * |y₂ 0 - B| + 2) / acc ≤ T := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have haccT : 2 * |deriv y₂ 0| + 2 * |y₂ 0 - B| + 2 ≤ acc * T := by
    have h := (div_le_iff₀ hacc).mp hT2
    linarith
  have hmul : (|deriv y₂ 0| + |y₂ 0 - B| + 1) * T ≤ (acc / 2) * T ^ 2 := by
    have h := mul_le_mul_of_nonneg_right haccT hTpos.le
    linarith
  have hbound : |y₂ 0 - B| + 1 ≤ (|y₂ 0 - B| + 1) * T :=
    le_mul_of_one_le_right (by positivity) hT1
  have hdy : deriv y₂ 0 * T ≤ |deriv y₂ 0| * T :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hTpos.le
  have hy0 : y₂ 0 - B ≤ |y₂ 0 - B| := le_abs_self _
  rw [hy2_eq T]
  linarith

/-- Qualitative contrast (nondegenerate case `ρ > 0`): for `m, a, b, ρ, g > 0`, every global `C²`
solution of the Hamel system (`m₁ = J = 0`) with `ẏ₁(0) ≠ 0` remains confined in a bounded
vertical strip `L ≤ y₂(t) ≤ U` for all `t ∈ ℝ`, proving that the nondegenerate (`ρ ≠ 0`) and
degenerate (`ρ = 0`) motions differ essentially. -/
theorem chaplyginODE_hamel_rho_pos_bounded {m a b ρ g : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) (hg : 0 < g)
    {y₁ y₂ : ℝ → ℝ} (hy1 : ContDiff ℝ 2 y₁) (hy2 : ContDiff ℝ 2 y₂)
    (hode : ∀ t, ChaplyginODE m 0 0 a b ρ g y₁ y₂ t) (hinit : deriv y₁ 0 ≠ 0) :
    ∃ L U : ℝ, ∀ t : ℝ, L ≤ y₂ t ∧ y₂ t ≤ U := by
  have hM1 : m * ρ ^ 2 + 0 ≠ 0 := by positivity
  set C₂ : ℝ := chaplyginMomentumIntegral m 0 a b ρ y₁ y₂ 0
  set h : ℝ := chaplyginEnergyIntegral m 0 0 a b ρ g y₁ y₂ 0
  have hC2_ne : C₂ ≠ 0 := mul_ne_zero hinit (Real.exp_pos _).ne'
  have hC2_const : ∀ t, chaplyginMomentumIntegral m 0 a b ρ y₁ y₂ t = C₂ := fun t ↦
    chaplyginMomentumIntegral_eq_const hb.ne' hM1 hy1 (hy2.differentiable two_ne_zero) hode t 0
  have hh_const : ∀ t, chaplyginEnergyIntegral m 0 0 a b ρ g y₁ y₂ t = h := fun t ↦
    chaplyginEnergyIntegral_eq_const hb.ne' hy1 hy2 hode t 0
  set α : ℝ := 2 * a / (b * ρ)
  set K : ℝ := b ^ 2 * (m * ρ ^ 2) * C₂ ^ 2
  have hα : 0 < α := by positivity
  have hK : 0 < K := mul_pos (mul_pos (sq_pos_of_pos hb) (mul_pos hm (sq_pos_of_pos hρ)))
    (sq_pos_of_ne_zero hC2_ne)
  set Aq : ℝ := K * α ^ 2 / 4
  have hAq : 0 < Aq := by positivity
  set M : ℝ := max 1 ((2 * m * g * b + 2 * |h| + 1) / Aq)
  refine ⟨-M, h / (m * g * b), fun t ↦ ?_⟩
  have hquad := chaplygin_quadrature_y2_sq (hC2_const t) (hh_const t)
  have hkin : 0 ≤ ((m + 0) * a ^ 2 + m * b ^ 2) * deriv y₂ t ^ 2 := by positivity
  have hexp_eq : -(2 * a * ρ * m * y₂ t / (b * (m * ρ ^ 2 + 0))) = -(α * y₂ t) := by
    simp only [α]; field_simp [hm.ne', hb.ne', hρ.ne']; ring
  have hmain : 2 * m * g * b * y₂ t + K * Real.exp (-(α * y₂ t)) ≤ 2 * h := by
    rw [← hexp_eq]
    have hKeq : b ^ 2 * (m * ρ ^ 2 + 0) * C₂ ^ 2 = K := by simp [K]
    rw [hKeq] at hquad; linarith
  have hupper : y₂ t ≤ h / (m * g * b) := by
    have hKexp : 0 < K * Real.exp (-(α * y₂ t)) := mul_pos hK (Real.exp_pos _)
    rw [le_div_iff₀ (by positivity : 0 < m * g * b)]; linarith
  have hlower : -M ≤ y₂ t := by
    by_cases hy2_nonneg : 0 ≤ y₂ t
    · linarith [le_max_left (1 : ℝ) ((2 * m * g * b + 2 * |h| + 1) / Aq)]
    · push Not at hy2_nonneg
      set u : ℝ := -(α * y₂ t)
      have hu : 0 ≤ u := by
        simp only [u]
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le hy2_nonneg.le)
      have hexp_half : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      have hexp_sq : u ^ 2 / 4 ≤ Real.exp u := by
        have h1 : (u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hexp_half 2
        have h2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        linarith
      have hquad_le : Aq * y₂ t ^ 2 + 2 * m * g * b * y₂ t ≤ 2 * h := by
        have hAq_eq : Aq * y₂ t ^ 2 = K * (u ^ 2 / 4) := by simp only [Aq, u]; ring
        have hKu : K * (u ^ 2 / 4) ≤ K * Real.exp u := mul_le_mul_of_nonneg_left hexp_sq hK.le
        linarith
      by_contra hlt
      push Not at hlt
      have hM1' : (1 : ℝ) ≤ M := le_max_left _ _
      have hM2' : (2 * m * g * b + 2 * |h| + 1) / Aq ≤ M := le_max_right _ _
      have hAqM : 2 * m * g * b + 2 * |h| + 1 ≤ Aq * M := by
        have h' := (div_le_iff₀ hAq).mp hM2'
        linarith
      have hx : M < -y₂ t := by linarith
      have h1 : 2 * |h| + 1 < Aq * (-y₂ t) - 2 * m * g * b := by
        have := mul_lt_mul_of_pos_left hx hAq
        linarith
      have h2 : 1 * (2 * |h| + 1) < (-y₂ t) * (Aq * (-y₂ t) - 2 * m * g * b) :=
        mul_lt_mul'' (by linarith) h1 zero_le_one (by positivity)
      have h3 : (-y₂ t) * (Aq * (-y₂ t) - 2 * m * g * b) =
          Aq * y₂ t ^ 2 + 2 * m * g * b * y₂ t := by ring
      linarith [le_abs_self h]
  exact ⟨hlower, hupper⟩

end Papers.arxiv_1402_5827
